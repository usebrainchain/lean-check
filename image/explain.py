#!/usr/bin/env python3
"""Check the part of an explained proof that needs no judgement.

An explanation is a Markdown file about a proof the Lean check accepts. Every step of it names what it rests on (a
theorem the proof uses, or a named `have` inside one of the proof's own theorems) and states, in Lean, what that step
claims. This script re-checks the proof as check.py does, then has Lean and its kernel decide, step by step, that the
cited term proves exactly the stated claim with no axiom beyond propext, Classical.choice and Quot.sound, and that the
proof really uses it. It then checks coverage: every theorem and named `have` of the proof, and every library lemma
the proof's text names, is explained by a step or listed as skipped with a reason.

The generated file that checks the steps imports the proof, so what it prints can be reworded by the proof's
instances. It is compiled, and as check.py does for the claim, a step counts only once its theorem is read back from
the compiled constants: with nothing the compiles started still running, both modules alone in a fresh directory and
replayed by the kernel, a program that imports only Lean and loads them without their extensions confirms that the
step's theorem states its claim, which constant proves it, whether the proof's claim reaches that constant and the
axioms it rests on.

Whether the prose says what its claim says, and whether it reads well, is not decided here.

Prints a JSON report on stdout and a readable one on stderr. Exit 0 passed, 1 failed, 2 undecided.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import sys
import tempfile
import time
import unicodedata
from pathlib import Path

HERE = Path(__file__).resolve().parent
for home in (Path("/opt/lean-check"), HERE):
    if (home / "check.py").is_file():
        sys.path.insert(0, str(home))
        break
import check  # noqa: E402

FC = Path("/home/lean/fc")
MAX_BYTES = 60_000
MAX_STEPS = 100
MAX_CLAIM = 2_000
EXPLAIN = "BrainChainExplain"
IDENT = r"[^\W\d][\w'!?]*"
DECL = re.compile(rf"{IDENT}(?:\.{IDENT})*")
TAG = re.compile(rf"({DECL.pattern})(?:/({IDENT})(?:#([1-9]\d*))?)?")
FENCE = re.compile(r"^```lean[^\S\n]+(explains|step|skip)[^\S\n]*\n(.*?)^```[^\S\n]*$", re.M | re.S)
HEADING = re.compile(r"^#{1,6}\s+(.+?)\s*$", re.M)
# Words a claim may not contain: check.py's list, and everything that is a command or a tactic block rather than a
# statement. A claim is a type; it never needs to run anything.
CLAIM_BANNED = check.BANNED | {
    "by", "do", "where", "deriving", "termination_by", "decreasing_by", "set_option", "open", "namespace", "section",
    "end", "theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance", "variable", "universe",
    "noncomputable", "private", "protected", EXPLAIN,
}
# Lean names that are generated, never written: equation lemmas, matchers, auxiliary proofs.
GENERATED = re.compile(r"^(eq_\d+|eq_def|eq_unfold|induct|mutual_induct|fun_cases|match_\d+|proof_\d+|_.*)$")


class Undecided(Exception):
    pass


def problem_chars(text: str) -> list:
    out = []
    for index, ch in enumerate(text):
        if ch in "\n\t":
            continue
        if unicodedata.category(ch) in {"Cc", "Cf", "Cs", "Co", "Cn"}:
            line = text[:index].count("\n") + 1
            out.append(f"control, invisible or unassigned character U+{ord(ch):04X} on line {line}")
            break
    return out


def uncommented(text: str) -> tuple:
    """Text as check.py reads it with Left to Solve's lexer: with only its comments blanked, which is what Lean is given;
    with the insides of character literals blanked too, which is what the lint tokenizes; and what check.py finds wrong
    with it. Newlines are kept, so positions stay put."""
    spans, _ = check.lean_scan(text)
    out = [ch if ch == "\n" else " " for ch in text]
    for a, b in spans:
        out[a:b] = text[a:b]
    code, problems = check.code_of(text)
    return "".join(out), code, problems


def lint_claim(claim: str) -> tuple:
    """The claim as it goes into Lean (comments removed, on one line), or why it cannot."""
    if len(claim) > MAX_CLAIM:
        return None, f"the claim is longer than {MAX_CLAIM} characters"
    for ch, what in (('"', "a double-quote character"), ("`", "a backtick"), ("#", "a # character"),
                     ("‹", "‹›, which runs a tactic")):
        if ch in claim:
            return None, f"the claim contains {what}"
    stripped, code, lexical = uncommented(claim)
    if lexical:
        return None, f"the claim does not tokenize: {lexical[0]}"
    try:
        tokens = check.tokenize(code)
    except ValueError as exc:
        return None, f"the claim does not tokenize: {exc}"
    if not tokens:
        return None, "the claim is empty"
    depth = 0
    for i, tok in enumerate(tokens):
        nxt = tokens[i + 1] if i + 1 < len(tokens) else None
        if tok.word:
            hit = next((p for p in check.name_parts(tok.value) if p in CLAIM_BANNED), None)
            if hit:
                return None, f"{hit} is not allowed in a claim"
            if nxt is not None and nxt.value == "%" and nxt.line == tok.line and \
                    nxt.column == tok.column + len(tok.value):
                return None, f"the term elaborator {tok.value}% is not allowed in a claim"
        if tok.value == ":" and nxt is not None and nxt.value == "=":
            return None, ":= is not allowed in a claim"
        if tok.value == "@" and nxt is not None and nxt.value == "[":
            return None, "attributes are not allowed in a claim"
        if tok.value in check.OPEN:
            depth += 1
        elif tok.value in check.CLOSE:
            depth -= 1
            if depth < 0:
                return None, "the claim closes a bracket it did not open"
    if depth:
        return None, "the claim leaves a bracket open"
    return re.sub(r"\s+", " ", stripped).strip(), None


def fields(body: str, names: tuple) -> tuple:
    """`name: value` lines; a line without a known name continues the previous value."""
    out, problems, last = {}, [], None
    for raw in body.split("\n"):
        line = raw.rstrip()
        if not line.strip():
            continue
        match = re.match(r"^([a-z]+):\s?(.*)$", line)
        if match and match.group(1) in names:
            last = match.group(1)
            if last in out:
                problems.append(f"{last} is given twice")
            out[last] = match.group(2).strip()
        elif last is not None:
            out[last] += "\n" + line.strip()
        else:
            problems.append(f"unexpected line {line.strip()[:60]!r}")
    return out, problems


def parse(text: str) -> dict:
    """The explanation's pins, steps and skips, with whatever is wrong with its form."""
    doc = {"header": None, "steps": [], "skips": {}, "problems": []}
    problems = doc["problems"]
    if len(text.encode("utf-8")) > MAX_BYTES:
        problems.append(f"the explanation is larger than {MAX_BYTES} bytes")
    problems.extend(problem_chars(text))
    previous_end = 0
    for block in FENCE.finditer(text):
        kind, body = block.group(1), block.group(2)
        line = text[:block.start()].count("\n") + 1
        if kind == "explains":
            if doc["header"] is not None:
                problems.append(f"a second lean explains block on line {line}")
            header, bad = fields(body, ("decl", "commit", "proof", "open"))
            problems.extend(f"explains block: {b}" for b in bad)
            doc["header"] = header
        elif kind == "step":
            spec, bad = fields(body, ("cites", "claim"))
            before = text[previous_end:block.start()]
            headings = HEADING.findall(text[:block.start()])
            step = {"index": len(doc["steps"]) + 1, "line": line, "title": headings[-1] if headings else None,
                    "cites": spec.get("cites", "").strip(), "claim": spec.get("claim", ""), "problems":
                    [f"step block: {b}" for b in bad], "prose": len(re.sub(r"\s+", " ", before).strip())}
            if not step["cites"]:
                step["problems"].append("the step names no cites")
            elif not TAG.fullmatch(step["cites"]):
                step["problems"].append(f"cites {step['cites']!r} is not a declaration name or <declaration>/<have>")
            if not step["claim"].strip():
                step["problems"].append("the step states no claim")
            else:
                step["lean"], why = lint_claim(step["claim"])
                if why:
                    step["problems"].append(why)
            doc["steps"].append(step)
        else:
            for raw in body.split("\n"):
                if not raw.strip():
                    continue
                match = re.match(r"^\s*(\S+?):\s*(.*\S)\s*$", raw)
                if not match or not TAG.fullmatch(match.group(1)):
                    problems.append(f"skip line {raw.strip()[:60]!r}: write <declaration or have>: <reason>")
                elif match.group(1) in doc["skips"]:
                    problems.append(f"{match.group(1)} is skipped twice")
                else:
                    doc["skips"][match.group(1)] = match.group(2)
        previous_end = block.end()
    if doc["header"] is None:
        problems.append("the explanation has no lean explains block naming the proof")
    if not doc["steps"]:
        problems.append("the explanation has no steps")
    if len(doc["steps"]) > MAX_STEPS:
        problems.append(f"the explanation has more than {MAX_STEPS} steps")
    opens = (doc["header"] or {}).get("open", "").split()
    bad_open = [o for o in opens if not DECL.fullmatch(o)]
    if bad_open:
        problems.append(f"open {' '.join(bad_open)}: only namespace names")
    doc["open"] = [o for o in opens if DECL.fullmatch(o)]
    return doc


def lean_name(name: str) -> str:
    # A string, not a `name literal: a part such as `fun` or `have` is a keyword there and would break the file.
    return f'"{name}".toName'


def explain_file(doc: dict, claim: str) -> tuple:
    """The generated Lean file, the step each claim line belongs to, and the line the checking code starts on."""
    lines = [f"import {check.PROOF_MODULE}", "", "set_option autoImplicit false", "set_option Elab.async false", ""]
    opened = f"open {' '.join(doc['open'])} in " if doc["open"] else ""
    claim_lines = {}
    for step in doc["steps"]:
        lines.append(f"{opened}noncomputable def {EXPLAIN}.claim_{step['index']} : Prop := ({step['lean']})")
        claim_lines[len(lines)] = step["index"]
    entries = []
    for step in doc["steps"]:
        decl, local, occurrence = TAG.fullmatch(step["cites"]).groups()
        local_lean = f"some {lean_name(local)}" if local else "none"
        entries.append(f"⟨{step['index']}, {lean_name(decl)}, {local_lean}, {occurrence or 0}⟩")
    meta_line = len(lines) + 2
    lines.append(META.replace("@CLAIM@", lean_name(claim)).replace("@STEPS@", ", ".join(entries)))
    return "\n".join(lines) + "\n", claim_lines, meta_line


META = r"""
namespace BrainChainExplain
open Lean Meta

structure Step where
  index : Nat
  cited : Name
  local? : Option Name
  occurrence : Nat

structure Have where
  decl : Name
  name : Name
  levels : List Name
  type : Expr
  value : Expr

def reach (env : Environment) (roots : Array Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return seen

/-- The `have` closed over the hypotheses its proof uses, in the order the proof has them. Tactics such as omega
record every atom they saw, so a proof term can mention variables its statement never needs; those are replaced by a
default value, which keeps the term well typed and the statement free of binders it does not use. -/
def close (t v : Expr) : MetaM (Expr × Expr) := do
  let mut need : Array Expr := #[t, v]
  let mut deps : Array Expr := #[]
  for x in (← getLCtx).getFVars.reverse do
    if need.any (·.containsFVar x.fvarId!) then
      deps := deps.push x
      let d ← x.fvarId!.getDecl
      need := need.push d.type
      if let some val := d.value? true then need := need.push val
  let mut stated : Array Expr := #[t]
  let mut kept : Array Expr := #[]
  let mut unused : Array Expr := #[]
  let mut defaults : Array Expr := #[]
  for x in deps do
    let d ← x.fvarId!.getDecl
    let value := d.value? true
    let default? ← if stated.any (·.containsFVar x.fvarId!) || value.isSome || d.type.hasFVar || (← isProp d.type)
      then pure none
      else try some <$> mkAppOptM ``Inhabited.default #[some d.type, none] catch _ => pure none
    if let some e := default? then
      unused := unused.push x
      defaults := defaults.push e
    else
      kept := kept.push x
      stated := stated.push d.type
      if let some val := value then stated := stated.push val
  let v := v.replaceFVars unused defaults
  return (← mkForallFVars kept.reverse t, ← mkLambdaFVars kept.reverse v)

def named (n : Name) : Bool := !n.isAnonymous && !n.hasMacroScopes && !n.isInternal

partial def collect (out : IO.Ref (Array Have)) (decl : Name) (levels : List Name) (e : Expr) : MetaM Unit := do
  let record (n : Name) (t v : Expr) : MetaM Unit := do
    if named n && (← isProp t) then
      let (ct, cv) ← close t v
      out.modify (·.push { decl, name := n, levels, type := ct, value := cv })
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => collect out decl levels (b.instantiate1 x)
  | .letE n t v b nondep =>
    record n t v
    collect out decl levels v
    if nondep then
      withLocalDecl n .default t fun x => collect out decl levels (b.instantiate1 x)
    else
      withLetDecl n t v fun x => collect out decl levels (b.instantiate1 x)
  | .mdata _ e => collect out decl levels e
  | .proj _ _ e => collect out decl levels e
  | .app .. =>
    if e.isAppOfArity ``letFun 4 then
      let args := e.getAppArgs
      match args[3]! with
      | .lam n t b bi =>
        record n t args[2]!
        collect out decl levels args[2]!
        withLocalDecl n bi t fun x => collect out decl levels (b.instantiate1 x)
      | f =>
        collect out decl levels args[2]!
        collect out decl levels f
    else
      e.withApp fun f args => do
        collect out decl levels f
        for a in args do collect out decl levels a
  | _ => pure ()

def emit (record : String) (fields : List (String × Json)) : MetaM Unit :=
  logInfo m!"explain-json {(Json.mkObj (("record", Json.str record) :: fields)).compress}"

def pp (e : Expr) : MetaM Json := do return Json.str (toString (← ppExpr e))

def names (xs : Array Name) : Json := Json.arr (xs.map (Json.str ·.toString))

end BrainChainExplain

-- No heartbeat limit: a comparison that never ends is stopped by the run's timeout and fails the explanation.
set_option maxHeartbeats 0 in
open Lean Elab Command Meta in
#eval show CommandElabM Unit from liftTermElabM do
  let claim : Name := @CLAIM@
  let steps : Array BrainChainExplain.Step := #[@STEPS@]
  let env ← getEnv
  let some idx := env.getModuleIdx? `BrainChainRecheckProof
    | throwError "explain-environment the proof module is not loaded"
  let isOwn := fun (n : Name) => env.getModuleIdxFor? n == some idx
  let user := fun (n : Name) => privateToUserName n
  let generated := fun (n : Name) => (user n).isInternal || (user n).isInternalDetail || isMatcherCore env n ||
    isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n || isRecCore env n
  let own := env.constants.fold (fun acc n _ => if isOwn n then acc.push n else acc) (#[] : Array Name)
  let used := BrainChainExplain.reach env #[claim]
  let ownThms := own.filter fun n => used.contains n && !generated n && (env.find? n matches some (.thmInfo _))
  -- Library theorems the proof's own terms name directly, through the auxiliary declarations Lean made for them.
  let mut direct : NameHashSet := {}
  let mut seen : NameHashSet := {}
  let mut todo := own.filter used.contains
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for c in ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants) |>.getD #[]) do
      if isOwn c then todo := todo.push c
      else if !env.isProjectionFn c && env.find? c matches some (.thmInfo _) then direct := direct.insert c
  -- Every named `have` inside the proof's own theorems, lifted into a theorem of its own for the kernel.
  let out ← IO.mkRef (#[] : Array BrainChainExplain.Have)
  for n in ownThms do
    let some (.thmInfo v) := env.find? n | continue
    BrainChainExplain.collect out n v.levelParams v.value
  let haves ← out.get
  let mut lifted : Std.HashMap (Name × Name × Nat) (Name × BrainChainExplain.Have) := {}
  let mut seenHave : Std.HashMap (Name × Name) Nat := {}
  for h in haves do
    seenHave := seenHave.insert (h.decl, h.name) ((seenHave.getD (h.decl, h.name) 0) + 1)
  let mut count : Std.HashMap (Name × Name) Nat := {}
  let mut haveJson : Array Json := #[]
  for h in haves, i in [0:haves.size] do
    let k := (count.getD (h.decl, h.name) 0) + 1
    count := count.insert (h.decl, h.name) k
    let liftedName := Name.mkStr `BrainChainExplain.Lifted s!"have_{i}"
    try
      addDecl (.thmDecl { name := liftedName, levelParams := h.levels, type := h.type, value := h.value })
    catch e =>
      throwError "explain-environment the kernel did not accept the have {h.name} of {h.decl} on its own: {e.toMessageData}"
    lifted := lifted.insert (h.decl, h.name, k) (liftedName, h)
    let many := seenHave.getD (h.decl, h.name) 1 > 1
    if !many then lifted := lifted.insert (h.decl, h.name, 0) (liftedName, h)
    let tag := s!"{user h.decl}/{h.name}" ++ (if many then s!"#{k}" else "")
    haveJson := haveJson.push (Json.mkObj [("tag", Json.str tag), ("type", ← BrainChainExplain.pp h.type)])
  BrainChainExplain.emit "inventory" [("claim", Json.str claim.toString), ("own", BrainChainExplain.names (ownThms.map user)),
    ("haves", Json.arr haveJson), ("direct", BrainChainExplain.names direct.toArray)]
  let privates : Std.HashMap Name Name := own.foldl (fun m n => if isPrivateName n then m.insert (user n) n else m) {}
  for s in steps do
    let fail := fun (why : String) (more : List (String × Json)) =>
      BrainChainExplain.emit "step" ([("index", toJson s.index), ("ok", Json.bool false), ("problem", Json.str why)] ++ more)
    let claimName := Name.mkStr `BrainChainExplain s!"claim_{s.index}"
    let some (.defnInfo cdef) := env.find? claimName
      | fail "the claim does not elaborate" []
    if cdef.value.hasSorry then
      fail "the claim does not elaborate" []
      continue
    let real := if env.contains s.cited then some s.cited else privates[s.cited]?
    let some real := real
      | fail s!"{s.cited} is not a declaration in the proof's environment" []
    let source := Json.str ((← findModuleOf? real).map (·.toString) |>.getD "this file")
    let some ci := env.find? real
      | fail s!"{s.cited} is not a declaration in the proof's environment" []
    let mut target := default
    let mut kind := "theorem"
    let mut uses := "not used by the proof"
    match s.local? with
    | some h =>
      if !(isOwn real) then
        fail s!"{s.cited} is not one of the proof's own theorems, so it has no have to cite" [("source", source)]
        continue
      if s.occurrence == 0 && (seenHave.getD (real, h) 1) > 1 then
        fail s!"{user real} has {seenHave.getD (real, h) 1} haves named {h}: write {user real}/{h}#<n>" [("source", source)]
        continue
      let some (liftedName, _) := lifted[(real, h, s.occurrence)]? | do
        fail s!"{user real} has no have named {h} that proves a proposition" [("source", source)]
        continue
      target := ← mkConstWithFreshMVarLevels liftedName
      kind := "have"
      uses := "inside the proof"
    | none =>
      match ci with
      | .thmInfo _ => pure ()
      | .axiomInfo _ =>
        fail s!"{s.cited} is an axiom" [("source", source)]
        continue
      | .defnInfo _ =>
        fail s!"{s.cited} is a definition; a step cites a theorem or a have inside one" [("source", source)]
        continue
      | _ =>
        fail s!"{s.cited} is not a theorem" [("source", source)]
        continue
      target := ← mkConstWithFreshMVarLevels real
      uses := if isOwn real then (if used.contains real then "the proof's own theorem" else "not used by the proof")
        else if direct.contains real then "named in the proof"
        else if used.contains real then "used by the proof through other lemmas"
        else "not used by the proof"
    let stated ← inferType target
    let expected ← BrainChainExplain.pp (← instantiateMVars stated)
    let claimType := cdef.value
    let asStated ← withReducibleAndInstances (isDefEq stated claimType)
    let unfolds ← if asStated then pure true else isDefEq stated claimType
    let base := [("cited", Json.str (user real).toString), ("kind", Json.str kind), ("source", source),
      ("uses", Json.str uses), ("expected", expected), ("claim", ← BrainChainExplain.pp claimType)]
    if !unfolds then
      fail "the cited term proves the statement shown as cited, not the claim" base
      continue
    let value ← instantiateMVars target
    if value.hasMVar then
      fail "the cited term's universe levels could not be matched to the claim" base
      continue
    let stepName := Name.mkStr `BrainChainExplain s!"step_{s.index}"
    let levels := cdef.levelParams.map mkLevelParam
    try
      addDecl (.thmDecl { name := stepName, levelParams := cdef.levelParams, type := .const claimName levels, value })
    catch e =>
      fail s!"the kernel does not accept the cited term as a proof of the claim: {← e.toMessageData.toString}" base
      continue
    let now ← getEnv
    let axioms := (BrainChainExplain.reach now #[stepName]).toArray.filter fun n => now.find? n matches some (.axiomInfo _)
    BrainChainExplain.emit "step" ([("index", toJson s.index), ("ok", Json.bool true),
      ("match", Json.str (if asStated then "as stated" else "after unfolding definitions")),
      ("axioms", BrainChainExplain.names axioms)] ++ base)
"""

# Run with `lean --run` on the compiled explanation, after the kernel replay. Like check.py's RECHECK it imports only
# Lean and loads the modules as constants alone (`loadExts := false`), so nothing the proof declares takes part. For
# each step it prints whether its theorem is one the explanation declares, stating exactly its claim, which constant
# proves it, whether the proof's claim reaches that constant, and the axioms the theorem rests on.
CONFIRM = """import Lean
open Lean

def reach (env : Environment) (roots : Array Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return seen

def nameJson (n : Name) : Json :=
  json% {name: $(n.toString), parts: $(Json.arr (n.components.toArray.map fun
    | .str _ s => .str s
    | .num _ k => toJson k
    | .anonymous => .null))}

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n >>= (env.header.moduleNames[·.toNat]?)

def main (args : List String) : IO UInt32 := do
  let indices :: parts@(_ :: _) := args
    | IO.eprintln "usage: lean --run confirm.lean <step indices, comma separated> <name parts of the claim>"; return 2
  let claim := parts.foldl Name.str .anonymous
  let explain := `BrainChainExplain
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := explain }] {} (loadExts := false)
  let declared (n : Name) := moduleOf env n == some explain
  let used := reach env #[claim]
  let steps := (indices.splitOn ",").filterMap String.toNat? |>.toArray.map fun i =>
    let claimName := Name.mkStr explain s!"claim_{i}"
    let stepName := Name.mkStr explain s!"step_{i}"
    let claimDef := match env.find? claimName with
      | some (.defnInfo d) => if declared claimName && d.type.isProp then some d else none
      | _ => none
    match env.find? stepName, claimDef with
    | some (.thmInfo s), some d =>
      let states := declared stepName && s.levelParams == d.levelParams &&
        s.type == mkConst claimName (d.levelParams.map mkLevelParam)
      let cited := match s.value with
        | .const c _ => some c
        | _ => none
      let axioms := (reach env #[stepName]).toArray.filter fun n => env.find? n matches some (.axiomInfo _)
      json% {index: $i, step: $states, cited: $(cited.map nameJson), user: $(cited.map (nameJson ∘ privateToUserName)),
             lifted: $(cited.any fun c => declared c && (explain ++ `Lifted).isPrefixOf c),
             used: $(cited.any used.contains), axioms: $(Json.arr (axioms.qsort Name.lt |>.map nameJson))}
    | _, _ => json% {index: $i, step: false, cited: null, user: null, lifted: false, used: false, axioms: []}
  IO.println (Json.arr steps).compress
  return 0
"""
CONFIRM_FIELDS = {"index": int, "step": bool, "cited": (dict, type(None)), "user": (dict, type(None)),
                  "lifted": bool, "used": bool, "axioms": list}


def is_name(item) -> bool:
    return isinstance(item, dict) and isinstance(item.get("name"), str) and isinstance(item.get("parts"), list)


def read_confirm(stdout: str, indices: list) -> dict:
    """The driver's one line, held to its exact shape, by step index; anything else is the environment's fault."""
    lines = [line for line in stdout.splitlines() if line.strip()]
    if len(lines) != 1:
        raise Undecided("the step confirmation printed something other than one line:\n" + stdout[-2000:])
    found = json.loads(lines[0])
    if not isinstance(found, list) or [f.get("index") if isinstance(f, dict) else None for f in found] != indices:
        raise Undecided("the step confirmation printed an unexpected result:\n" + lines[0][:2000])
    for fact in found:
        if set(fact) != set(CONFIRM_FIELDS) or not all(isinstance(fact[k], t) for k, t in CONFIRM_FIELDS.items()) \
                or not all(is_name(fact[k]) for k in ("cited", "user") if fact[k] is not None) \
                or not all(is_name(a) for a in fact["axioms"]):
            raise Undecided("the step confirmation printed an unexpected result:\n" + lines[0][:2000])
    return {fact["index"]: fact for fact in found}


def compile_explain(lake, work: Path, doc: dict, steps: list, claim: str) -> dict:
    """Compile the generated file for these steps; its records and the errors on each step's claim line."""
    olean = work / f"{EXPLAIN}.olean"
    olean.unlink(missing_ok=True)
    source, claim_lines, meta_line = explain_file(dict(doc, steps=steps), claim)
    (work / f"{EXPLAIN}.lean").write_text(source, encoding="utf-8")
    result = lake.lean(work, "--json", "-R", str(work), "-o", str(olean), str(work / f"{EXPLAIN}.lean"))
    # The file imports the proof, whose code can run while it compiles; nothing it started may outlive the compile.
    check.clear_processes()
    if result["timed_out"]:
        return {"timeout": True}
    messages = check.messages_of(result["stdout"])
    claim_errors, other = {}, []
    for m in messages:
        if m["severity"] != "error":
            continue
        line = m["line"] or 0
        if min(claim_lines, default=meta_line) <= line < meta_line:
            owner = claim_lines[max(n for n in claim_lines if n <= line)]
            claim_errors.setdefault(owner, m["text"][:600])
        else:
            other.append(f"{m['line']}:{m['column']}: {m['text'][:800]}")
    if other:
        raise Undecided("the generated explanation file failed:\n" + "\n".join(other[:5]))
    records = []
    for m in messages:
        if m["severity"] == "information" and m["text"].startswith("explain-json "):
            records.append(json.loads(m["text"][len("explain-json "):]))
    return {"records": records, "claim_errors": claim_errors, "seconds": result["seconds"]}


def run_explain(doc: dict, proof: Path, claim: str, timeout: int) -> dict:
    """Compile the proof as check.py does, then the generated file; the inventory, each step's record, and for each
    step whose claim elaborates, what the compiled constants confirm."""
    lake = check.Lake(FC, timeout)
    work, trusted = Path(tempfile.mkdtemp(prefix="explain-")), None
    try:
        (work / f"{check.PROOF_MODULE}.lean").write_bytes(proof.read_bytes())
        build = lake.lean(work, "--json", "-R", str(work), "-o", str(work / f"{check.PROOF_MODULE}.olean"),
                          str(work / f"{check.PROOF_MODULE}.lean"))
        check.clear_processes()
        if build["timed_out"] or build["code"] != 0 or check.first_errors(check.messages_of(build["stdout"])):
            raise Undecided("the accepted proof did not compile a second time:\n"
                            + "\n".join(check.first_errors(check.messages_of(build["stdout"])) or
                                        [(build["stdout"] + build["stderr"])[-1500:]]))
        ran = compile_explain(lake, work, doc, doc["steps"], claim)
        if ran.get("timeout"):
            return ran
        claim_errors = ran["claim_errors"]
        # A claim that does not elaborate leaves no compiled file; the other steps are compiled again without it.
        steps = [s for s in doc["steps"] if s["index"] not in claim_errors]
        if claim_errors and steps:
            ran = compile_explain(lake, work, doc, steps, claim)
            if ran.get("timeout"):
                return ran
            if ran["claim_errors"]:
                raise Undecided("claims that elaborated once did not elaborate again")
        ran["claim_errors"] = claim_errors
        ran["facts"] = {}
        if not steps:
            return ran

        oleans = [work / f"{module}.olean" for module in (check.PROOF_MODULE, EXPLAIN)]
        if any(o.is_symlink() or not o.is_file() for o in oleans):
            raise Undecided("the compiles left no object file")
        trusted = Path(tempfile.mkdtemp(prefix="explain-"))
        for olean in oleans:
            shutil.copyfile(olean, trusted / olean.name)
        (trusted / "confirm.lean").write_text(CONFIRM, encoding="utf-8")
        for module in (check.PROOF_MODULE, EXPLAIN):
            replay = lake.lean(trusted, module, tool="leanchecker")
            if replay["timed_out"]:
                return {"timeout": True}
            if replay["code"] != 0:
                detail = (replay["stdout"] + replay["stderr"]).strip()[-1500:]
                if replay["code"] in (126, 127):
                    raise Undecided("leanchecker is not available:\n" + detail)
                return {"rejected": f"the kernel rejected a declaration of {module} on replay: {detail}"}
        indices = [s["index"] for s in steps]
        result = lake.lean(trusted, "--run", str(trusted / "confirm.lean"), ",".join(map(str, indices)),
                           *check.name_parts(claim))
        if result["timed_out"]:
            return {"timeout": True}
        if result["code"] != 0:
            raise Undecided("the step confirmation failed:\n" + (result["stdout"] + result["stderr"])[-2000:])
        ran["facts"] = read_confirm(result["stdout"], indices)
        return ran
    finally:
        shutil.rmtree(work, ignore_errors=True)
        if trusted:
            shutil.rmtree(trusted, ignore_errors=True)


def confirmed(step: dict, fact: dict) -> list:
    """What the compiled constants contradict in a step its record calls proved."""
    decl, local, _ = TAG.fullmatch(step["cites"]).groups()
    if not fact["step"]:
        return ["the compiled explanation has no theorem that proves the claim with the cited term"]
    if fact["cited"] is None:
        return ["the claim is proved by a term other than a constant"]
    if local and not fact["lifted"]:
        return [f"the claim is proved by {fact['cited']['name']}, not by a have of {decl}"]
    if not local and tuple(fact["user"]["parts"]) != check.name_parts(decl):
        return [f"the claim is proved by {fact['user']['name']}, not by {decl}"]
    problems = []
    outside = [a["name"] for a in fact["axioms"] if tuple(a["parts"]) not in check.ALLOWED]
    if outside:
        problems.append(f"rests on {', '.join(outside)}, outside propext, Classical.choice and Quot.sound")
    if not local and not fact["used"]:
        problems.append(f"{step['cites']} is not used by the proof")
    return problems


def source_words(text: str) -> set:
    """Every part of every name the proof's text writes: `Nat.coprime_comm.mp` writes coprime_comm, `h.trans` trans."""
    return {part for tok in check.tokenize(uncommented(text)[1]) if tok.word for part in check.name_parts(tok.value)}


def coverage(doc: dict, inventory: dict, steps: dict, words: set) -> dict:
    claim = inventory["claim"]
    own = sorted(inventory["own"])
    haves = [h["tag"] for h in inventory["haves"]]
    named = sorted(n for n in inventory["direct"] if n.rsplit(".", 1)[-1] in words and
                   not GENERATED.match(n.rsplit(".", 1)[-1]))
    required = own + haves + [n for n in named if n not in own]
    explained = {steps[s["index"]]["cited_tag"] for s in doc["steps"] if steps.get(s["index"], {}).get("ok")}
    skipped = doc["skips"]
    problems = []
    for tag in skipped:
        if tag not in required:
            problems.append(f"skips {tag}, which is not a theorem, have or named lemma of the proof")
    if claim in skipped:
        problems.append(f"skips {claim}: the conclusion is always explained")
    if claim not in explained:
        problems.append(f"no step explains the conclusion {claim}")
    proof_steps = own + haves
    skipped_own = [t for t in proof_steps if t in skipped]
    if len(skipped_own) > len(proof_steps) // 2:
        problems.append(f"skips {len(skipped_own)} of the proof's {len(proof_steps)} own theorems and haves; "
                        f"at most {len(proof_steps) // 2} may be skipped")
    missing = [t for t in required if t not in explained and t not in skipped]
    for tag in missing:
        problems.append(f"{tag} is neither explained nor skipped")
    return {"required": required, "explained": sorted(t for t in required if t in explained),
            "skipped": {t: r for t, r in skipped.items() if t in required}, "missing": missing,
            "problems": problems}


def report(decl: str, proof: Path, explanation: Path, timeout: int) -> tuple:
    started = time.monotonic()
    raw = proof.read_bytes()
    out = {"outcome": "failed", "decl": decl, "proofSha256": hashlib.sha256(raw).hexdigest(),
           "explanationSha256": hashlib.sha256(explanation.read_bytes()).hexdigest(), "problems": []}
    problems = out["problems"]

    def done(code):
        out["seconds"] = round(time.monotonic() - started, 1)
        if code == 0:
            out["outcome"] = "passed"
        elif code == 2:
            out["outcome"] = "undecided"
        return out, code

    try:
        text = explanation.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        problems.append("the explanation is not UTF-8")
        return done(1)
    doc = parse(text)
    header = doc["header"] or {}
    problems.extend(doc["problems"])
    if header.get("decl") and header["decl"] != decl:
        problems.append(f"the explanation explains {header['decl']}, and the proof is of {decl}")
    if header.get("proof") and header["proof"] != out["proofSha256"]:
        problems.append(f"the explanation names the proof {header['proof']}, and this file is {out['proofSha256']}")
    for key in ("decl", "commit", "proof"):
        if not header.get(key):
            problems.append(f"the lean explains block gives no {key}")
    out["steps"] = [{"index": s["index"], "title": s["title"], "cites": s["cites"], "problems": s["problems"]}
                    for s in doc["steps"]]
    if problems or any(s["problems"] for s in doc["steps"]):
        return done(1)

    # The proof first, exactly as the Lean check decides it: an explanation is only of an accepted proof.
    verdict, code = check.check(FC, decl, proof, timeout, False)
    out["check"] = {key: verdict.get(key) for key in ("accepted", "kind", "reason", "axioms", "upstream_commit")}
    if code == 2:
        raise Undecided(verdict.get("reason", "the proof check could not decide"))
    if code != 0:
        problems.append(f"the proof is not accepted: {verdict.get('reason')}")
        return done(1)
    if header["commit"] != verdict.get("upstream_commit"):
        problems.append(f"the explanation pins formal-conjectures {header['commit']}, and the checker holds "
                        f"{verdict.get('upstream_commit')}")
        return done(1)
    claim = "OMA.disproof" if verdict["kind"] == "refutation" else "OMA.solution"

    ran = run_explain(doc, proof, claim, timeout)
    if ran.get("timeout"):
        problems.append(f"the explanation's claims did not finish checking within {timeout} s")
        return done(1)
    if ran.get("rejected"):
        problems.append(ran["rejected"])
        return done(1)
    inventory = next((r for r in ran["records"] if r["record"] == "inventory"), None)
    if inventory is None:
        raise Undecided("the generated explanation file printed no inventory")
    by_index = {r["index"]: r for r in ran["records"] if r["record"] == "step"}
    for index, error in ran["claim_errors"].items():
        by_index[index] = {"index": index, "ok": False, "problem": f"the claim does not elaborate: {error}"}
    steps = {}
    for s in doc["steps"]:
        r = by_index.get(s["index"])
        if r is None:
            raise Undecided(f"step {s['index']} was not checked")
        r = dict(r)
        problems_here = [r["problem"]] if r.get("problem") else []
        fact = ran["facts"].get(s["index"])
        if r.get("ok"):
            # The record says proved; the axioms, the cited constant and its use are the compiled constants'.
            if fact is None:
                raise Undecided(f"step {s['index']} was not confirmed")
            r["axioms"] = [a["name"] for a in fact["axioms"]]
            problems_here.extend(confirmed(s, fact))
            if fact["step"] and fact["user"]:
                r["cited"] = fact["user"]["name"]
            if "/" not in s["cites"] and not fact["used"]:
                r["uses"] = "not used by the proof"
        r["ok"] = r.get("ok", False) and not problems_here
        r["problems"] = problems_here
        r["cited_tag"] = s["cites"] if "/" in s["cites"] else r.get("cited", s["cites"])
        steps[s["index"]] = r
    out["steps"] = []
    for s in doc["steps"]:
        r = steps[s["index"]]
        entry = {"index": s["index"], "title": s["title"], "cites": s["cites"], "ok": r["ok"],
                 "problems": r["problems"]}
        for key in ("kind", "source", "uses", "match", "axioms", "claim", "expected"):
            if key in r:
                entry[key] = r[key]
        if r["ok"] and r.get("match") == "as stated":
            entry.pop("expected", None)
        out["steps"].append(entry)
        problems.extend(f"step {s['index']}: {p}" for p in r["problems"])
    out["coverage"] = coverage(doc, inventory, steps, source_words(raw.decode("utf-8")))
    problems.extend(out["coverage"]["problems"])
    out["leanSeconds"] = ran["seconds"]
    return done(1 if problems else 0)


def readable(out: dict) -> str:
    lines = [f"explanation of {out['decl']} (proof {out['proofSha256'][:12]}): {out['outcome'].upper()}"]
    for s in out.get("steps", []):
        mark = "ok  " if s.get("ok") else "FAIL"
        title = f" {s['title']}" if s.get("title") else ""
        lines.append(f"  [{mark}] step {s['index']}{title}")
        lines.append(f"         cites {s['cites']}" + (f" ({s['kind']}, {s['uses']}, {s['source']})"
                                                         if s.get("uses") else ""))
        if s.get("match"):
            lines.append(f"         kernel: proves the claim {s['match']}; axioms {', '.join(s['axioms']) or 'none'}")
        for p in s.get("problems", []):
            lines.append(f"         {' '.join(p.split())}")
        if s.get("expected") and s.get("match") != "as stated":
            lines.append(f"         claim:    {s['claim']}")
            lines.append(f"         cited:    {s['expected']}")
    cov = out.get("coverage")
    if cov:
        lines.append(f"  coverage: {len(cov['explained'])} explained, {len(cov['skipped'])} skipped, "
                     f"{len(cov['missing'])} missing, of {len(cov['required'])}")
        for tag in cov["missing"][:8]:
            lines.append(f"    missing {tag}")
        if len(cov["missing"]) > 8:
            lines.append(f"    and {len(cov['missing']) - 8} more")
    for p in out["problems"]:
        if not p.startswith("step ") and not p.endswith("neither explained nor skipped"):
            lines.append(f"  {p}")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("proof", type=Path, help="the accepted Lean file")
    parser.add_argument("explanation", type=Path, help="the explanation, Markdown")
    parser.add_argument("--decl", required=True, help="the formal-conjectures theorem the proof proves")
    parser.add_argument("--timeout", type=int, default=1800, help="seconds allowed for each Lean run")
    args = parser.parse_args()
    try:
        out, code = report(args.decl, args.proof, args.explanation, args.timeout)
    except (Undecided, check.EnvironmentProblem) as exc:
        out, code = {"outcome": "undecided", "decl": args.decl, "reason": f"environment: {exc}"}, 2
    except Exception as exc:  # a crash here must never read as a failed explanation
        out, code = {"outcome": "undecided", "decl": args.decl, "reason": f"environment: crashed: {exc!r}"}, 2
    print(json.dumps(out, ensure_ascii=False, indent=2))
    print(readable(out) if "problems" in out else f"explanation of {args.decl}: UNDECIDED: {out['reason']}",
          file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())
