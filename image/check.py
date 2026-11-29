#!/usr/bin/env python3
"""Re-check a Left to Solve proof file against the pinned formal-conjectures statement.

Stages: lint the file against the board's rules, compile it inside the formal-conjectures
lake project and replay it through the kernel, then compile a generated file that imports
it, states the target itself and prints the axioms the result depends on.

Prints one JSON verdict on stdout. Exit 0 accepted, 1 rejected, 2 environment problem.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unicodedata
from pathlib import Path

ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance"}
COMMANDS = DECLARATIONS | {"open", "namespace", "section", "end", "variable", "universe", "set_option"}
MODIFIERS = {"private", "protected", "noncomputable"}
# Words that may open a line at top level without being a command of their own.
CONTINUATIONS = MODIFIERS | {"where", "deriving", "termination_by", "decreasing_by"}
OPTIONS = {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
BANNED = frozenset({
    "sorry", "admit", "sorryAx", "axiom", "axioms", "native_decide", "unsafe", "partial",
    "implemented_by", "extern", "macro", "macro_rules", "syntax", "syntax_rules",
    "declare_syntax_cat", "elab", "elab_rules", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "initialize", "builtin_initialize", "run_cmd", "run_tac", "run_elab",
    "run_meta", "by_elab", "attribute", "opaque", "import", "prelude", "module", "meta",
    "export", "mutual", "example", "class", "public",
    "nonrec", "omit", "include", "include_str", "include_bytes", "simproc", "dsimproc",
    "simproc_decl", "dsimproc_decl", "builtin_simproc", "register_simp_attr",
    "register_option", "add_decl_doc", "compile_inductive", "init_quot", "unseal", "seal",
    "irreducible_def", "alias", "ofReduceBool", "ofReduceNat", "trustCompiler", "_root_",
    "BrainChainRecheck", "BrainChainRecheckProof", "BrainChainRecheckTarget",
})
PROOF_MODULE = "BrainChainRecheckProof"
TARGET_MODULE = "BrainChainRecheckTarget"
TARGET = "BrainChainRecheck.target"
OPEN, CLOSE = "([{⟨⦃‹⟪", ")]}⟩⦄›⟫"
NAME_PART = r"(?:«[^«»\n]+»|[^\W\d][\w'!?]*)"
DECL_RE = re.compile(rf"{NAME_PART}(?:\.{NAME_PART})*")


class EnvironmentProblem(Exception):
    pass


class Token:
    __slots__ = ("value", "line", "column", "depth")

    def __init__(self, value, line, column, depth):
        self.value, self.line, self.column, self.depth = value, line, column, depth

    @property
    def word(self) -> bool:
        return self.value[0].isalpha() or self.value[0] in "_«"

    def __repr__(self):
        return f"{self.value}@{self.line}:{self.column}"


def name_parts(name: str) -> tuple:
    return tuple(p[1:-1] if p.startswith("«") else p for p in re.findall(r"«[^»]*»|[^.]+", name))


def strip_comments(text: str) -> str:
    """Blank out comments, keeping every newline so positions stay put."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(" " * (end - i))
            i = end
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise ValueError("unterminated block comment")
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def tokenize(code: str) -> list:
    tokens, depth = [], 0
    for line_no, line in enumerate(code.split("\n"), 1):
        col = 0
        while col < len(line):
            ch = line[col]
            if ch.isspace():
                col += 1
                continue
            if ch.isalpha() or ch in "_«":
                match = DECL_RE.match(line, col)
                value = match.group(0) if match else ch
                if not match and ch == "«":
                    raise ValueError(f"unterminated «» at {line_no}:{col + 1}")
            elif ch.isdecimal():
                value = re.match(r"\d[\w.]*", line[col:]).group(0)
            else:
                value = ch
            if value in CLOSE:
                depth = max(depth - 1, 0)
            tokens.append(Token(value, line_no, col + 1, depth))
            if value in OPEN:
                depth += 1
            col += len(value)
    return tokens


def lint(text: str, decl: str) -> dict:
    """Check the file against the board's rules. Returns {kind, module, problems}."""
    problems = []
    result = {"kind": None, "answer": None, "module": None, "problems": problems}
    if '"' in text:
        line = text[:text.index('"')].count("\n") + 1
        problems.append(f"double-quote character on line {line}")
    for index, ch in enumerate(text):
        if ch in "\n\r":
            continue
        if unicodedata.category(ch) in {"Cc", "Cf", "Cs", "Co", "Cn"}:
            line = text[:index].count("\n") + 1
            problems.append(f"control, invisible or unassigned character U+{ord(ch):04X} on line {line}")
            break
    try:
        toks = tokenize(strip_comments(text))
    except ValueError as exc:
        problems.append(str(exc))
        return result

    if not text.startswith("import ") or not toks or toks[0].value != "import":
        problems.append("the file must start with the import of the upstream module")
        return result
    k = 0
    imports = []
    while k + 1 < len(toks) and toks[k].value == "import":
        imports.append(toks[k + 1].value)
        k += 2
    upstream = imports[0]
    if name_parts(upstream)[:1] != ("FormalConjectures",):
        problems.append(f"first import {upstream} is not a formal-conjectures module")
    else:
        result["module"] = upstream
    for extra in imports[1:]:
        if name_parts(extra)[:1] != ("Mathlib",):
            problems.append(f"import {extra}: only Mathlib modules may be added")

    body = toks[k:]
    scopes, claims, answers = [], [], []
    for i, tok in enumerate(body):
        nxt = body[i + 1].value if i + 1 < len(body) else ""
        prev = body[i - 1].value if i else ""
        where = f"{tok.line}:{tok.column}"
        if tok.word:
            hit = next((p for p in name_parts(tok.value) if p in BANNED), None)
            if hit:
                problems.append(f"{hit} is not allowed ({where})")
        if tok.value == "#" and (nxt[:1].isalpha() or nxt[:1] == "_") and \
                body[i + 1].line == tok.line and body[i + 1].column == tok.column + 1:
            problems.append(f"#{nxt} command is not allowed ({where})")
        if tok.value == "decide" and nxt == ":" and body[i + 2:i + 4] and \
                [t.value for t in body[i + 2:i + 4]] == ["=", "true"]:
            problems.append(f"decide := true is not allowed ({where})")
        if tok.value == "native" and (prev == "+" or nxt == ":"):
            problems.append(f"native evaluation is not allowed ({where})")
        if tok.value == "local" and not (prev == "[" and nxt == "simp"):
            problems.append(f"local is only allowed as @[local simp] ({where})")
        if tok.value == "scoped" and prev != "open":
            problems.append(f"scoped is only allowed after open ({where})")
        if tok.value in MODIFIERS and nxt not in MODIFIERS | DECLARATIONS and \
                not (tok.value == "noncomputable" and nxt == "section"):
            problems.append(f"{tok.value} must be followed by a declaration ({where})")
        if tok.value == "deriving" and nxt == "instance":
            problems.append(f"deriving instance is not allowed ({where})")
        if tok.value == "@" and nxt == "[":
            close = next((j for j in range(i + 2, len(body)) if body[j].value == "]"), len(body))
            attrs = " ".join(t.value for t in body[i + 2:close])
            if attrs not in ("simp", "local simp"):
                problems.append(f"attribute @[{attrs}] is not allowed, only @[simp] and @[local simp] ({where})")
        if tok.value == "set_option":
            option = body[i + 1:i + 4]
            if len(option) < 3 or option[0].value not in OPTIONS or \
                    not option[1].value.isdigit() or option[2].value != "in":
                shown = " ".join(t.value for t in option)
                problems.append(f"set_option {shown}: only `set_option <{'|'.join(sorted(OPTIONS))}> <number> in` "
                                f"is allowed ({where})")
        if tok.depth == 0 and tok.column == 1 and tok.word and tok.value not in COMMANDS | CONTINUATIONS:
            problems.append(f"{tok.value} at the start of a line is not an allowed command ({where})")

        label = nxt if nxt and body[i + 1].line == tok.line and body[i + 1].word else ""
        if tok.value in ("namespace", "section"):
            scopes.extend((tok.value, part) for part in (name_parts(label) or ("",)))
        elif tok.value == "end" and tok.depth == 0:
            count = len(name_parts(label)) or 1
            if len(scopes) < count:
                problems.append(f"end without an open namespace or section ({where})")
            del scopes[len(scopes) - count:]
        elif tok.value in DECLARATIONS and tok.depth == 0 and label:
            prefix = [part for kind, part in scopes if kind == "namespace"]
            full = ".".join(prefix + list(name_parts(label)))
            if full in ("OMA.solution", "OMA.disproof"):
                claims.append((i, tok, full, bool(scopes)))
            elif full == "OMA.answer":
                answers.append((tok, bool(scopes)))

    if len(claims) != 1:
        problems.append("the file must declare exactly one of theorem OMA.solution or theorem OMA.disproof "
                        f"(found {len(claims)})")
        return result
    i, tok, full, scoped = claims[0]
    if tok.value != "theorem" or tok.column != 1 or scoped:
        problems.append(f"{full} must be a top-level theorem outside any namespace or section ({tok.line}:{tok.column})")
    assign = next((j for j in range(i + 2, len(body) - 1)
                   if body[j].value == ":" and body[j + 1].value == "=" and body[j].depth == 0), None)
    statement = " ".join(t.value for t in body[i + 2:assign]).replace("- >", "→") if assign else ""
    forms = {f"type_of % @ {decl}": "proof", f"{decl}.answer = OMA.answer → type_of % @ {decl}": "answer"} \
        if full == "OMA.solution" else {f"¬ ( type_of % @ {decl} )": "refutation"}
    form = forms.get(statement.replace("«", "").replace("»", "")[2:] if statement.startswith(": ") else "")
    if form is None:
        want = " or ".join(f"`{f.replace(' % @ ', '% @').replace('( ', '(').replace(' )', ')')}`" for f in forms)
        problems.append(f"{full} must state exactly {want} ({tok.line}:{tok.column})")
        return result
    if form == "answer":
        if len(answers) != 1 or answers[0][0].value not in ("def", "abbrev") or answers[0][1]:
            problems.append("an answer claim needs exactly one top-level def OMA.answer outside any namespace or section")
        result["answer"] = "OMA.answer"
    result["kind"] = "refutation" if form == "refutation" else "proof"
    return result


def run(cmd, cwd, env, timeout):
    start = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        timed_out = True
    return {"code": proc.returncode, "stdout": out, "stderr": err, "timed_out": timed_out,
            "seconds": round(time.monotonic() - start, 1)}


def messages_of(stdout: str) -> list:
    out = []
    for line in stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        pos = m.get("pos") or {}
        out.append({"severity": m.get("severity"), "line": pos.get("line"), "column": pos.get("column"),
                    "text": m.get("data", "")})
    return out


def first_errors(messages: list, limit: int = 5) -> list:
    return [f"{m['line']}:{m['column']}: {m['text'][:600]}" for m in messages if m["severity"] == "error"][:limit]


def module_path(module: str) -> str:
    return "/".join(name_parts(module)) + ".lean"


def target_file(decl: str, kind: str, answer: bool) -> str:
    """The generated file. Line 3 states the target; errors there mean the claim does not prove it.

    The #eval walks every constant the result reaches. For an answer claim it does not look
    inside the upstream placeholder `<decl>.answer`, whose value is `sorry` by construction, so
    the axioms it reports are those of the proof and of OMA.answer alone.
    """
    if kind == "refutation":
        claim, stated = "OMA.disproof", f"¬ (type_of% @{decl})"
    elif answer:
        claim, stated = "OMA.solution", f"{decl}.answer = OMA.answer → type_of% @{decl}"
    else:
        claim, stated = "OMA.solution", f"type_of% @{decl}"
    placeholder = f"`{decl}.answer" if answer else "Name.anonymous"
    return f"""import {PROOF_MODULE}

theorem {TARGET} : {stated} := @{claim}

#print axioms {TARGET}

open Lean in
def BrainChainRecheck.reach (env : Environment) (roots : Array Name) (sealed : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {{}}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    if n == sealed then continue
    match ci with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return seen

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let upstream := `{decl}
  let seen := BrainChainRecheck.reach env #[`{TARGET}] {placeholder}
  let axioms := seen.toList.filter fun n => env.find? n matches some (.axiomInfo _)
  let home ← findModuleOf? upstream
  logInfo m!"recheck-module {{(home.map (·.toString)).getD "none"}}"
  logInfo m!"recheck-upstream-used {{seen.contains upstream}}"
  logInfo m!"recheck-axioms {{axioms}}"
  if {"true" if answer else "false"} then
    let fromAnswer := BrainChainRecheck.reach env #[`OMA.answer] Name.anonymous
    let near := fromAnswer.toList.filter fun n => upstream.getRoot.isPrefixOf n
    logInfo m!"recheck-answer-reaches {{near}}"
"""


class Lake:
    def __init__(self, fc: Path, timeout: int):
        self.fc, self.timeout = fc, timeout
        if not shutil.which("lake"):
            raise EnvironmentProblem("lake is not on PATH")
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}

    def lean(self, work: Path, *args, tool="lean", timeout=None):
        # lake env sets up the project's LEAN_PATH; the work directory is added in front of it.
        env = dict(self.env, RECHECK_WORK=str(work))
        script = f'LEAN_PATH="$RECHECK_WORK:$LEAN_PATH" exec "$(lean --print-prefix)/bin/{tool}" "$@"'
        return run(["lake", "env", "sh", "-c", script, tool, *args], self.fc, env, timeout or self.timeout)

    def build(self, module: str):
        olean = self.fc / ".lake" / "build" / "lib" / "lean" / (module_path(module)[:-5] + ".olean")
        if olean.exists():
            return
        result = run(["lake", "build", module], self.fc, self.env, 3600)
        if result["code"] != 0 or not olean.exists():
            raise EnvironmentProblem(f"lake build {module} failed:\n" + (result["stdout"] + result["stderr"])[-3000:])


def check(fc: Path, decl: str, proof: Path, timeout: int, lint_only: bool) -> tuple:
    started = time.monotonic()
    raw = proof.read_bytes()
    verdict = {"accepted": False, "kind": None, "reason": None, "axioms": None, "seconds": None,
               "decl": decl, "answer": None, "upstream_commit": None, "sha256": hashlib.sha256(raw).hexdigest(),
               "stage": "lint", "errors": []}

    def done(code, reason, **extra):
        verdict.update(extra, reason=reason, accepted=code == 0,
                       seconds=round(time.monotonic() - started, 1))
        return verdict, code

    if not DECL_RE.fullmatch(decl):
        return done(2, f"{decl!r} is not a Lean declaration name")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return done(1, f"lint: the file is not UTF-8 ({exc})")
    linted = lint(text, decl)
    verdict["kind"], verdict["answer"] = linted["kind"], linted["answer"]
    if linted["problems"]:
        problems = list(dict.fromkeys(linted["problems"]))
        more = f"; and {len(problems) - 8} more" if len(problems) > 8 else ""
        return done(1, "lint: " + "; ".join(problems[:8]) + more, errors=problems)
    module = linted["module"]
    if lint_only:
        verdict, _ = done(0, "lint passed; not compiled")
        verdict["accepted"] = None
        return verdict, 0

    if not (fc / "lean-toolchain").is_file():
        return done(2, f"{fc} is not a formal-conjectures checkout")
    head = run(["git", "-C", str(fc), "rev-parse", "HEAD"], fc, None, 60)
    verdict["upstream_commit"] = head["stdout"].strip() or None
    if not (fc / module_path(module)).is_file():
        return done(1, f"lint: {module} is not a module of formal-conjectures at this commit")

    lake = Lake(fc, timeout)
    verdict["stage"] = "build upstream"
    lake.build(module)

    work = Path(tempfile.mkdtemp(prefix="recheck-"))
    try:
        (work / f"{PROOF_MODULE}.lean").write_bytes(raw)
        verdict["stage"] = "compile proof"
        build = lake.lean(work, "--json", "-R", str(work), "-o", str(work / f"{PROOF_MODULE}.olean"),
                          str(work / f"{PROOF_MODULE}.lean"))
        messages = messages_of(build["stdout"])
        verdict["compile_seconds"] = build["seconds"]
        if build["timed_out"]:
            return done(1, f"the proof did not compile within {timeout} s")
        if any("object file" in m["text"] and "does not exist" in m["text"] for m in messages):
            raise EnvironmentProblem("missing build products:\n" + "\n".join(first_errors(messages)))
        errors = first_errors(messages)
        if build["code"] != 0 or errors:
            detail = errors or [(build["stdout"] + build["stderr"])[-1500:].strip()]
            return done(1, "the proof file does not compile: " + detail[0], errors=detail)

        verdict["stage"] = "kernel replay"
        replay = lake.lean(work, PROOF_MODULE, tool="leanchecker")
        if replay["timed_out"]:
            return done(1, f"the kernel replay did not finish within {timeout} s")
        if replay["code"] != 0:
            detail = (replay["stdout"] + replay["stderr"]).strip()[-1500:]
            if replay["code"] in (126, 127):
                raise EnvironmentProblem("leanchecker is not available:\n" + detail)
            return done(1, "the kernel rejected a declaration on replay: " + detail, errors=[detail])

        verdict["stage"] = "check target"
        answer = linted["answer"] is not None
        (work / f"{TARGET_MODULE}.lean").write_text(target_file(decl, linted["kind"], answer), encoding="utf-8")
        result = lake.lean(work, "--json", "-R", str(work), str(work / f"{TARGET_MODULE}.lean"))
        messages = messages_of(result["stdout"])
        if result["timed_out"]:
            return done(1, f"the target check did not finish within {timeout} s")
        claim = "OMA.disproof" if linted["kind"] == "refutation" else "OMA.solution"
        stated = [m for m in messages if m["severity"] == "error" and m["line"] == 3]
        if stated:
            return done(1, f"{claim} does not prove the pinned statement: {stated[0]['text'][:600]}",
                        errors=first_errors(stated))
        if result["code"] != 0 or first_errors(messages):
            raise EnvironmentProblem("the generated target file failed:\n"
                                     + "\n".join(first_errors(messages) or [result["stderr"][-2000:]]))
        info = "\n".join(m["text"] for m in messages if m["severity"] == "information")
        printed = parse_axioms(info)
        found = {key: re.search(rf"recheck-{key} (.*)", info) for key in ("module", "upstream-used", "axioms")}
        reaches = re.search(r"recheck-answer-reaches (.*)", info)
        if printed is None or not all(found.values()) or (answer and not reaches):
            raise EnvironmentProblem("could not read the target file's output:\n" + info[-2000:])
        walked = names_of(found["axioms"].group(1))
        # For an answer claim the printed list includes the placeholder's sorryAx; the walk leaves it out.
        verdict["axioms"] = sorted(walked, key=lambda a: printed.index(a) if a in printed else len(printed)) \
            if answer else printed
        if answer:
            verdict["printed_axioms"] = printed
        verdict["stage"] = "axioms"
        home = found["module"].group(1).strip()
        if name_parts(home) != name_parts(module):
            return done(1, f"the file imports {module}, but {decl} is declared in {home}")
        reasons = []
        outside = [a for a in verdict["axioms"] if a not in ALLOWED_AXIOMS]
        if outside:
            reasons.append(f"depends on {', '.join(outside)}, outside {{{', '.join(ALLOWED_AXIOMS)}}}")
        if found["upstream-used"].group(1).strip() == "true":
            reasons.append(f"uses the upstream declaration {decl} itself")
        if answer and names_of(reaches.group(1)):
            reasons.append(f"builds OMA.answer from {', '.join(names_of(reaches.group(1))[:5])}")
        if reasons:
            return done(1, "axioms: the result " + " and ".join(reasons))
        verdict["stage"] = "done"
        if answer:
            return done(0, f"the kernel accepts OMA.solution: with OMA.answer in place of the placeholder "
                           f"{decl}.answer the pinned statement holds; a person must still check that "
                           f"OMA.answer is an explicit value")
        return done(0, f"the kernel accepts {claim} as a {linted['kind']} of the pinned statement {decl}")
    finally:
        shutil.rmtree(work, ignore_errors=True)


def names_of(listing: str) -> list:
    return [a for a in re.split(r"[\[\],\s]+", listing) if a]


def parse_axioms(info: str):
    if f"'{TARGET}' does not depend on any axioms" in info:
        return []
    match = re.search(rf"'{re.escape(TARGET)}' depends on axioms: \[([^\]]*)\]", info)
    if not match:
        return None
    return names_of(match.group(1))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("proof", type=Path, help="the proof file")
    parser.add_argument("--decl", required=True, help="upstream declaration, e.g. Erdos500.erdos_500")
    parser.add_argument("--fc", type=Path, help="formal-conjectures checkout (not needed with --lint-only)")
    parser.add_argument("--timeout", type=int, default=1200, help="seconds allowed for each Lean run")
    parser.add_argument("--lint-only", action="store_true", help="stop after the lint")
    parser.add_argument("--out", type=Path, help="also write the verdict here")
    args = parser.parse_args()
    if not args.lint_only and args.fc is None:
        parser.error("--fc is required unless --lint-only is given")
    try:
        verdict, code = check(args.fc.resolve() if args.fc else Path("."), args.decl, args.proof,
                              args.timeout, args.lint_only)
    except EnvironmentProblem as exc:
        verdict, code = {"accepted": False, "kind": None, "reason": f"environment: {exc}", "axioms": None,
                         "seconds": None, "decl": args.decl}, 2
    except Exception as exc:  # a crash here must never read as a rejected proof
        verdict, code = {"accepted": False, "kind": None, "reason": f"environment: checker crashed: {exc!r}",
                         "axioms": None, "seconds": None, "decl": args.decl}, 2
    text = json.dumps(verdict, indent=2, ensure_ascii=False)
    if args.out:
        args.out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return code


if __name__ == "__main__":
    sys.exit(main())
