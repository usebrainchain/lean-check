#!/usr/bin/env python3
"""Contract property tasks: a Lean theorem about a contract's deployed bytecode, checked against a pinned model.

A kit (format 2) pins the contract (chain, address, block and the SHA-256 of its runtime code), a Lean model that
certifies those bytes (a git base plus patches named by SHA-256, rebuilding a known commit), and Challenge.lean, the
statements a task can name. `admit` builds a kit once, with network: the model, its checks, the challenge. `check`
decides one delivery without network, against the admitted kit mounted read-only.

A delivery is a Solution.lean that states `theorem OMA.solution : type_of% @<decl>`, optionally with patches on the
model's head, named by SHA-256 and handed over beside it. The patches may only add files: the model's own files, and
with them every definition the statement unfolds to, stay as admitted. The rules for the files themselves are those
of check.py.

Prints {"code", "verdict"} as JSON. Exit 0 accepted, 1 rejected, 2 undecided.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sys
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
# check.py sits beside this file in the image, and in ../image in the repository.
sys.path[:0] = [str(HERE), str(HERE.parent / "image")]
import check  # noqa: E402

FORMAT = 2
CHALLENGE_MODULE = "BrainChainKit.Challenge"
# Lean finds a module under the first search path entry that has its root, so a delivery's modules get a root of their
# own: they can neither shadow the model's nor be shadowed by it.
DELIVERY_ROOT = "Solution"
PROOF_MODULE = check.PROOF_MODULE
MAX_RESULT_BYTES = 100_000
MAX_KIT_BYTES = 64 * 1024
MAX_FILE_BYTES = 100_000
MAX_PATCH_BYTES = 8 * 1024 * 1024
MAX_PATCHES_BYTES = 32 * 1024 * 1024
MAX_PATCHES = 200
LEAN_SECONDS = 1_800
CHECK_SECONDS = 3 * 3_600
ELAN_VERSION = "4.4.0"
ELAN_SHA256 = "0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2"
# What a model may not contain anywhere it changes its base: the trust surface stock-token-proofs' check.sh gates.
TRUST = re.compile(r"(?<![\w.'])(sorry|admit|native_decide|implemented_by|extern|axiom|opaque|unsafe)(?![\w'])")
HEX40, HEX64 = re.compile(r"^[0-9a-f]{40}$"), re.compile(r"^[0-9a-f]{64}$")
ADDRESS = re.compile(r"^0x[0-9a-fA-F]{40}$")
PART = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
WHOLE_FENCE = re.compile(r"^```(?:lean4?|json)?[^\S\n]*\n([\s\S]*?)\n?```$", re.I)
# check.lint's import rules are formal-conjectures'; a kit replaces them with its own.
FOREIGN = (re.compile(r"^first import \S+ is not a formal-conjectures module$"),
           re.compile(r"^import \S+: only Mathlib modules may be added$"))
ANSWER_FORM = re.compile(r" or `[^`]*\.answer = OMA\.answer → [^`]*`")
NO_CLAIM = re.compile(r"^the file must declare exactly one of theorem OMA\.solution or theorem OMA\.disproof \(found \d+\)$")
GIT = ["git", "-c", "safe.directory=*", "-c", "core.hooksPath=/dev/null", "-c", "user.name=check",
       "-c", "user.email=check@localhost", "-c", "advice.detachedHead=false"]


# Compare.lean, the file the check writes to state the target and list its axioms (see the README), and how its
# output is read.
TARGET = "BrainChainRecheck.target"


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


def names_of(listing: str) -> list:
    return [a for a in re.split(r"[\[\],\s]+", listing) if a]


def parse_axioms(info: str):
    if f"'{TARGET}' does not depend on any axioms" in info:
        return []
    match = re.search(rf"'{re.escape(TARGET)}' depends on axioms: \[([^\]]*)\]", info)
    if not match:
        return None
    return names_of(match.group(1))


class Rejected(Exception):
    def __init__(self, stage: str, reason: str, errors: list | None = None):
        super().__init__(reason)
        self.stage, self.reason, self.errors = stage, reason, errors or []


class TimedOut(Rejected):
    pass


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def kit_id(kit: dict) -> str:
    return sha256(canonical(kit).encode("utf-8"))


def kit_problem(kit) -> str | None:
    """Why a document is not a format 2 kit; None when it is."""
    if not isinstance(kit, dict) or kit.get("format") != FORMAT:
        return f"a kit is a JSON object with format {FORMAT}"
    if set(kit) - {"format", "name", "contract", "model", "challenge", "reference"}:
        return f"unknown kit fields: {sorted(set(kit) - {'format', 'name', 'contract', 'model', 'challenge', 'reference'})}"
    if not isinstance(kit.get("name"), str) or not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,62}", kit["name"]):
        return "name must be lowercase letters, digits and hyphens"
    c = kit.get("contract")
    if not isinstance(c, dict) or set(c) != {"chainId", "address", "block", "codeSha256", "codeBytes"}:
        return "contract takes chainId, address, block, codeSha256 and codeBytes"
    if not (isinstance(c["chainId"], int) and c["chainId"] > 0 and isinstance(c["address"], str) and ADDRESS.match(c["address"])
            and isinstance(c["block"], int) and c["block"] >= 0 and isinstance(c["codeSha256"], str) and HEX64.match(c["codeSha256"])
            and isinstance(c["codeBytes"], int) and 0 < c["codeBytes"] <= 49_152):
        return "contract: chainId and block are integers, address 0x and 40 hex, codeSha256 64 hex, codeBytes 1 to 49,152"
    m = kit.get("model")
    keys = {"repo", "base", "patches", "head", "tree", "library", "code", "modules"}
    if not isinstance(m, dict) or set(m) != keys:
        return f"model takes {', '.join(sorted(keys))}"
    if not (isinstance(m["repo"], str) and m["repo"].startswith("https://") and all(isinstance(m[k], str) and HEX40.match(m[k]) for k in ("base", "head", "tree"))):
        return "model: repo is an https URL, base, head and tree full git hashes"
    if not isinstance(m["library"], str) or not PART.match(m["library"]):
        return "model.library is the name of the library the model's modules live in"
    if not isinstance(m["code"], str) or not check.DECL_RE.fullmatch(m["code"]):
        return "model.code names the constant holding the certified bytes"
    if not isinstance(m["modules"], list) or not m["modules"] or not all(isinstance(x, str) and check.DECL_RE.fullmatch(x) for x in m["modules"]):
        return "model.modules lists the modules to build"
    patches = m["patches"]
    if not isinstance(patches, list) or len(patches) > MAX_PATCHES:
        return f"model.patches is a list of at most {MAX_PATCHES}"
    total = 0
    for p in patches:
        if not isinstance(p, dict) or set(p) - {"sha256", "bytes", "url"} or not isinstance(p.get("sha256"), str) or not HEX64.match(p["sha256"]):
            return "each patch is {sha256, bytes, url}"
        if not isinstance(p.get("bytes"), int) or not 0 < p["bytes"] <= MAX_PATCH_BYTES:
            return f"each patch is 1 to {MAX_PATCH_BYTES:,} bytes"
        if "url" in p and not (isinstance(p["url"], str) and p["url"].startswith("https://")):
            return "a patch url is https"
        total += p["bytes"]
    if total > MAX_PATCHES_BYTES:
        return f"the model's patches total more than {MAX_PATCHES_BYTES:,} bytes"
    for field in ("challenge", "reference"):
        f = kit.get(field)
        if f is None and field == "reference":
            continue
        want = {"sha256", "bytes"} | ({"decl"} if field == "reference" else set())
        if not isinstance(f, dict) or set(f) != want or not isinstance(f["sha256"], str) or not HEX64.match(f["sha256"]) \
                or not isinstance(f["bytes"], int) or not 0 < f["bytes"] <= MAX_FILE_BYTES:
            return f"{field} takes {', '.join(sorted(want))}; files are at most {MAX_FILE_BYTES:,} bytes"
    if "reference" in kit and not check.DECL_RE.fullmatch(kit["reference"]["decl"]):
        return "reference.decl names a theorem of Challenge.lean"
    return None


def delivery_of(raw: bytes) -> dict:
    """The solution and patches a result delivers: a JSON delivery, or the Solution.lean itself."""
    if len(raw) > MAX_RESULT_BYTES:
        raise Rejected("delivery", f"the delivery is {len(raw):,} bytes, over {MAX_RESULT_BYTES:,}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise Rejected("delivery", f"the delivery is not UTF-8 ({exc})")
    fenced = WHOLE_FENCE.match(text.strip())
    body = fenced.group(1) if fenced and "```" not in fenced.group(1) else text
    if not body.lstrip().startswith("{"):
        return {"solution": body if body is text else body + "\n", "patches": [], "tree": None}
    try:
        doc = json.loads(body)
    except json.JSONDecodeError as exc:
        raise Rejected("delivery", f"the delivery is not valid JSON ({exc})")
    if not isinstance(doc, dict) or doc.get("delivery") != FORMAT or set(doc) - {"delivery", "solution", "patches", "tree"}:
        raise Rejected("delivery", 'a delivery is {"delivery": 2, "solution", "patches", "tree"}')
    solution, patches, tree = doc.get("solution"), doc.get("patches", []), doc.get("tree")
    if not isinstance(solution, str) or not solution:
        raise Rejected("delivery", "solution must be the text of Solution.lean")
    if not isinstance(patches, list) or len(patches) > MAX_PATCHES or not all(isinstance(p, str) and HEX64.match(p) for p in patches):
        raise Rejected("delivery", f"patches must list at most {MAX_PATCHES} SHA-256 hashes, in the order they apply")
    if len(set(patches)) != len(patches):
        raise Rejected("delivery", "a patch is listed twice")
    if bool(patches) != isinstance(tree, str) or (tree is not None and not HEX40.match(tree)):
        raise Rejected("delivery", "tree names the git tree the patches produce, and only when there are patches")
    return {"solution": solution, "patches": patches, "tree": tree}


def imports_of(text: str) -> list:
    try:
        toks = check.tokenize(check.code_of(text)[0])
    except ValueError:
        return []
    names, k = [], 0
    while k + 1 < len(toks) and toks[k].value == "import":
        names.append(toks[k + 1].value)
        k += 2
    return names


def lint(text: str, decl: str, solution: bool) -> dict:
    """check.lint with a kit's import rules: a solution imports Challenge.lean first, and only it declares a claim."""
    linted = check.lint(text, decl)
    problems = []
    for p in dict.fromkeys(linted["problems"]):
        if any(r.match(p) for r in FOREIGN):
            continue
        if NO_CLAIM.match(p) and not solution:
            continue
        problems.append(ANSWER_FORM.sub("", p))
    if not solution:
        try:
            names = {t.value for t in check.tokenize(check.code_of(text)[0]) if t.word}
        except ValueError:
            names = set()
        if any(check.name_parts(n)[:1] == ("OMA",) for n in names):
            problems.append("a module may not declare OMA.solution or OMA.disproof, or use the OMA namespace at all")
    imports = imports_of(text)
    if solution and imports[:1] != [CHALLENGE_MODULE] and text.startswith("import "):
        problems.insert(0, f"the file must start with import {CHALLENGE_MODULE}")
    if solution and linted["answer"] is not None:
        problems.append("a contract property takes no OMA.answer")
    for name in imports[1:] if solution else imports:
        if name == CHALLENGE_MODULE and not solution:
            continue
        if check.name_parts(name)[:1] == ("BrainChainKit",):
            problems.append(f"import {name}: only {CHALLENGE_MODULE} is a kit module")
    return {"kind": linted["kind"], "problems": problems, "imports": imports}


def lake_env() -> dict:
    return {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}


def lean(model: Path, args: list, before: list, after: list, timeout: int, tool: str = "lean") -> dict:
    """A Lean tool in the model's lake environment, with `before` ahead of the model's LEAN_PATH and `after` behind it.

    Directories behind the model can add modules but never shadow one: a delivery cannot stand in for the model.
    """
    env = dict(lake_env(), RECHECK_BEFORE=":".join(map(str, before)), RECHECK_AFTER=":".join(map(str, after)))
    script = f'LEAN_PATH="$RECHECK_BEFORE:$LEAN_PATH:$RECHECK_AFTER" exec "$(lean --print-prefix)/bin/{tool}" "$@"'
    return check.run(["lake", "env", "sh", "-c", script, tool, *map(str, args)], model, env, timeout)


def lean_path(model: Path) -> list:
    out = check.run(["lake", "env", "printenv", "LEAN_PATH"], model, lake_env(), 300)
    if out["code"] != 0:
        raise check.EnvironmentProblem("lake env failed in the model:\n" + (out["stdout"] + out["stderr"])[-2000:])
    return [Path(p) for p in out["stdout"].strip().split(":") if p]


def code_file(code: str) -> str:
    return f"""import {CHALLENGE_MODULE}

def BrainChainRecheck.hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  (if d.length < 2 then '0' :: d else d).foldl String.push ""

#eval IO.println ("recheck-code 0x" ++ String.join (({code} : ByteArray).data.toList.map BrainChainRecheck.hexByte))
"""


def code_bytes(kit_dir: Path, work: Path, timeout: int) -> bytes:
    """The bytes the model certifies, as its code constant evaluates."""
    kit = json.loads((kit_dir / "kit.json").read_text())
    path = work / "BrainChainRecheckCode.lean"
    path.write_text(code_file(kit["model"]["code"]), encoding="utf-8")
    out = lean(kit_dir / "model", [path], [kit_dir / "challenge"], [], timeout)
    found = re.search(r"^recheck-code 0x([0-9a-f]*)$", out["stdout"], re.M)
    if out["code"] != 0 or not found:
        raise check.EnvironmentProblem("could not evaluate the model's code:\n" + (out["stdout"] + out["stderr"])[-2000:])
    return bytes.fromhex(found.group(1))


def git(*args, cwd: Path, timeout: int = 600) -> dict:
    return check.run([*GIT, *args], cwd, dict(os.environ, GIT_TERMINAL_PROMPT="0"), timeout)


def git_ok(*args, cwd: Path, timeout: int = 600) -> str:
    out = git(*args, cwd=cwd, timeout=timeout)
    if out["code"] != 0:
        raise check.EnvironmentProblem(f"git {' '.join(args[:2])} failed:\n" + (out["stdout"] + out["stderr"])[-2000:])
    return out["stdout"].strip()


def apply_patches(repo: Path, paths: list, as_author: bool) -> dict:
    """git am. As the first patch's author, at its dates, the patches rebuild the commits they came from."""
    env = None
    if as_author and paths:
        author = re.search(r"^From: (.*) <(.*)>$", paths[0].read_text(encoding="utf-8", errors="replace"), re.M)
        if author:
            env = dict(os.environ, GIT_COMMITTER_NAME=author.group(1), GIT_COMMITTER_EMAIL=author.group(2))
    args = [*GIT, "am", "-q", *(["--committer-date-is-author-date"] if as_author else []), *map(str, paths)]
    return check.run(args, repo, env or dict(os.environ), 900)


def module_of(path: str, library: str) -> str | None:
    parts = path[:-5].split("/") if path.endswith(".lean") else []
    if parts[:1] != [library] or len(parts) < 2 or not all(PART.match(p) for p in parts):
        return None
    return ".".join(parts)


def built(name: str, path: list) -> bool:
    rel = check.module_path(name)[:-5] + ".olean"
    return any((p / rel).is_file() for p in path)


def done_verdict(verdict: dict, started: float, code: int, reason: str, **extra) -> tuple:
    verdict.update(extra, reason=reason, accepted=code == 0, seconds=round(time.monotonic() - started, 1))
    return verdict, code


def decide(kit_dir: Path, decl: str, raw: bytes, blobs: Path, scratch: Path, timeout: int, budget: int) -> tuple:
    """One delivery against an admitted kit. Raises check.EnvironmentProblem when nothing can be decided."""
    started = time.monotonic()
    kit = json.loads((kit_dir / "kit.json").read_text())
    model = kit_dir / "model"
    verdict = {"accepted": False, "kind": None, "reason": None, "axioms": None, "seconds": None, "decl": decl,
               "sha256": sha256(raw), "kit": kit_id(kit), "solution_sha256": None, "patches": [], "tree": None,
               "modules": [], "code_sha256": None, "stage": "delivery", "errors": []}

    def left() -> int:
        remaining = budget - (time.monotonic() - started)
        if remaining <= 0:
            raise TimedOut(verdict["stage"], f"the check did not finish within {budget} s")
        return int(min(timeout, remaining)) or 1

    try:
        delivery = delivery_of(raw)
        solution = delivery["solution"].encode("utf-8")
        verdict.update(solution_sha256=sha256(solution), patches=delivery["patches"], tree=delivery["tree"])

        verdict["stage"] = "lint"
        linted = lint(delivery["solution"], decl, solution=True)
        verdict["kind"] = linted["kind"]
        if linted["problems"]:
            problems = linted["problems"]
            more = f"; and {len(problems) - 8} more" if len(problems) > 8 else ""
            raise Rejected("lint", "lint: " + "; ".join(problems[:8]) + more, problems)
        if linted["kind"] != "proof":
            raise Rejected("claim", f"claim: the file states a {linted['kind']}, and a contract property task asks for "
                                    f"theorem OMA.solution : type_of% @{decl}")

        verdict["stage"] = "bytes"
        work = scratch / "work"
        work.mkdir(parents=True, exist_ok=True)
        code = code_bytes(kit_dir, work, left())
        verdict["code_sha256"] = sha256(code)
        if verdict["code_sha256"] != kit["contract"]["codeSha256"] or len(code) != kit["contract"]["codeBytes"]:
            raise check.EnvironmentProblem(f"the model's {kit['model']['code']} is {len(code)} bytes with SHA-256 "
                                           f"{verdict['code_sha256']}, not the kit's {kit['contract']['codeSha256']}")

        verdict["stage"] = "patches"
        src, out = scratch / "src", scratch / "out"
        modules = {}
        if delivery["patches"]:
            paths, total = [], 0
            for digest in delivery["patches"]:
                blob = blobs / digest
                if not blob.is_file():
                    raise check.EnvironmentProblem(f"patch {digest} was not handed to the check")
                total += blob.stat().st_size
                if blob.stat().st_size > MAX_PATCH_BYTES:
                    raise Rejected("patches", f"patch {digest} is {blob.stat().st_size:,} bytes, over {MAX_PATCH_BYTES:,}")
                if total > MAX_PATCHES_BYTES:
                    raise Rejected("patches", f"the patches total more than {MAX_PATCHES_BYTES:,} bytes")
                if sha256(blob.read_bytes()) != digest:
                    raise check.EnvironmentProblem(f"the file handed over as patch {digest} has another SHA-256")
                paths.append(blob)
            # The model's objects, borrowed read-only: a clone would ask the model's repository, which another user owns.
            git_ok("init", "-q", str(src), cwd=scratch)
            (src / ".git" / "objects" / "info" / "alternates").write_text(f"{model / '.git' / 'objects'}\n")
            git_ok("checkout", "-q", "--detach", kit["model"]["head"], cwd=src)
            applied = apply_patches(src, paths, as_author=False)
            if applied["code"] != 0:
                raise Rejected("patches", "the patches do not apply to the model's head "
                                          f"{kit['model']['head'][:12]}: " + (applied["stdout"] + applied["stderr"]).strip()[-800:])
            tree = git_ok("rev-parse", "HEAD^{tree}", cwd=src)
            if tree != delivery["tree"]:
                raise Rejected("patches", f"the patches produce tree {tree}, and the delivery names {delivery['tree']}")
            raw_diff = git_ok("diff", "--raw", "--no-renames", "-z", kit["model"]["head"], "HEAD", cwd=src).split("\0")
            for meta, path in zip(raw_diff[0::2], raw_diff[1::2]):
                old_mode, new_mode, _, _, status = meta.lstrip(":").split()
                if status != "A":
                    raise Rejected("patches", f"the patches change {path}, a file of the pinned model; a delivery may only add files")
                if new_mode not in ("100644", "100755"):
                    raise Rejected("patches", f"the patches add {path} as mode {new_mode}; only regular files may be added")
                if any(part.startswith(".") for part in path.split("/")):
                    raise Rejected("patches", f"the patches add {path}; hidden paths may not be added")
                if not path.endswith(".lean"):
                    continue
                name = module_of(path, DELIVERY_ROOT)
                if not name:
                    raise Rejected("patches", f"the patches add {path}; the Lean files a delivery adds are modules under "
                                              f"{DELIVERY_ROOT}/, with names Lean can read")
                modules[name] = src / path

        verdict["stage"] = "lint"
        path = lean_path(model)
        texts, order, seen, problems = {}, [], set(), []

        def visit(name: str, chain: tuple) -> None:
            if name in chain:
                problems.append(f"modules import each other in a cycle: {' -> '.join(chain + (name,))}")
                return
            if name in seen:
                return
            seen.add(name)
            text = modules[name].read_bytes()
            if len(text) > MAX_PATCH_BYTES:
                problems.append(f"{name} is over {MAX_PATCH_BYTES:,} bytes")
                return
            try:
                text = text.decode("utf-8")
            except UnicodeDecodeError:
                problems.append(f"{name} is not UTF-8")
                return
            found = lint(text, decl, solution=False)
            problems.extend(f"{name}: {p}" for p in found["problems"])
            for imported in found["imports"]:
                follow(imported, chain + (name,), name)
            texts[name] = text
            order.append(name)

        def follow(name: str, chain: tuple, by: str) -> None:
            if name in modules:
                visit(name, chain)
            elif name != CHALLENGE_MODULE and not built(name, path):
                problems.append(f"{by} imports {name}, which neither the kit has built nor the delivery adds")

        for imported in linted["imports"][1:]:
            follow(imported, (), "Solution.lean")
        if problems:
            more = f"; and {len(problems) - 8} more" if len(problems) > 8 else ""
            raise Rejected("lint", "lint: " + "; ".join(problems[:8]) + more, problems)
        verdict["modules"] = order

        verdict["stage"] = "compile modules"
        for name in order:
            target = out / (check.module_path(name)[:-5] + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            seconds = left()
            built_module = lean(model, ["--json", "-R", src, "-o", target, modules[name]], [kit_dir / "challenge"], [out], seconds)
            if built_module["timed_out"]:
                raise TimedOut("compile modules", f"the module {name} did not compile within {seconds} s")
            errors = check.first_errors(check.messages_of(built_module["stdout"]))
            if built_module["code"] != 0 or errors:
                detail = errors or [(built_module["stdout"] + built_module["stderr"])[-1500:].strip()]
                raise Rejected("compile modules", f"the module {name} does not compile: {detail[0]}", detail)

        verdict["stage"] = "compile proof"
        (work / f"{PROOF_MODULE}.lean").write_bytes(solution)
        seconds = left()
        compiled = lean(model, ["--json", "-R", work, "-o", work / f"{PROOF_MODULE}.olean", work / f"{PROOF_MODULE}.lean"],
                        [kit_dir / "challenge"], [out, work], seconds)
        messages = check.messages_of(compiled["stdout"])
        verdict["compile_seconds"] = compiled["seconds"]
        if compiled["timed_out"]:
            raise TimedOut("compile proof", f"the proof did not compile within {seconds} s")
        if any("object file" in m["text"] and "does not exist" in m["text"] for m in messages):
            raise check.EnvironmentProblem("missing build products:\n" + "\n".join(check.first_errors(messages)))
        errors = check.first_errors(messages)
        if compiled["code"] != 0 or errors:
            detail = errors or [(compiled["stdout"] + compiled["stderr"])[-1500:].strip()]
            raise Rejected("compile proof", "the proof file does not compile: " + detail[0], detail)

        verdict["stage"] = "kernel replay"
        for name in [*order, PROOF_MODULE]:
            seconds = left()
            replay = lean(model, [name], [kit_dir / "challenge"], [out, work], seconds, tool="leanchecker")
            if replay["timed_out"]:
                raise TimedOut("kernel replay", f"the kernel replay of {name} did not finish within {seconds} s")
            if replay["code"] != 0:
                detail = (replay["stdout"] + replay["stderr"]).strip()[-1500:]
                if replay["code"] in (126, 127):
                    raise check.EnvironmentProblem("leanchecker is not available:\n" + detail)
                raise Rejected("kernel replay", f"the kernel rejected a declaration of {name} on replay: " + detail, [detail])

        verdict["stage"] = "check target"
        compare = work / "Compare.lean"
        compare.write_text(target_file(decl, "proof", False), encoding="utf-8")
        seconds = left()
        result = lean(model, ["--json", "-R", work, compare], [kit_dir / "challenge"], [out, work], seconds)
        messages = check.messages_of(result["stdout"])
        if result["timed_out"]:
            raise TimedOut("check target", f"the target check did not finish within {seconds} s")
        stated = [m for m in messages if m["severity"] == "error" and m["line"] == 3]
        if stated:
            raise Rejected("check target", f"OMA.solution does not prove the pinned statement: {stated[0]['text'][:600]}",
                           check.first_errors(stated))
        if result["code"] != 0 or check.first_errors(messages):
            raise check.EnvironmentProblem("Compare.lean failed:\n" + "\n".join(check.first_errors(messages) or [result["stderr"][-2000:]]))
        info = "\n".join(m["text"] for m in messages if m["severity"] == "information")
        printed = parse_axioms(info)
        found = {key: re.search(rf"recheck-{key} (.*)", info) for key in ("module", "upstream-used", "axioms")}
        if printed is None or not all(found.values()):
            raise check.EnvironmentProblem("could not read Compare.lean's output:\n" + info[-2000:])
        verdict["axioms"] = printed

        verdict["stage"] = "axioms"
        home = found["module"].group(1).strip()
        if check.name_parts(home) != check.name_parts(CHALLENGE_MODULE):
            raise Rejected("axioms", f"{decl} is declared in {home}, not in {CHALLENGE_MODULE}")
        reasons = []
        outside = [a for a in printed if a not in check.ALLOWED_AXIOMS]
        if outside:
            reasons.append(f"depends on {', '.join(outside)}, outside {{{', '.join(check.ALLOWED_AXIOMS)}}}")
        if found["upstream-used"].group(1).strip() == "true":
            reasons.append(f"uses the challenge's own statement {decl}, whose proof is sorry")
        if reasons:
            raise Rejected("axioms", "axioms: the result " + " and ".join(reasons))
        verdict["stage"] = "done"
        modules_note = f", with {len(order)} module{'s' if len(order) != 1 else ''} the delivery adds" if order else ""
        return done_verdict(verdict, started, 0, f"the kernel accepts OMA.solution as a proof of {decl} about the "
                                                 f"bytes with SHA-256 {kit['contract']['codeSha256']}{modules_note}")
    except Rejected as exc:
        verdict["stage"] = exc.stage
        verdict["timed_out"] = isinstance(exc, TimedOut)
        return done_verdict(verdict, started, 1, exc.reason, errors=exc.errors)


def undecided(decl: str, reason: str) -> tuple:
    return {"accepted": False, "kind": None, "reason": f"environment: {reason}", "axioms": None, "seconds": None,
            "decl": decl}, 2


def session(kit_dir: Path, decl: str, delivery: Path, blobs: Path, scratch: Path, timeout: int, budget: int) -> tuple:
    """One check as a task asks for it: the decl must be a statement of the kit, and a timeout rejects only when the
    kit's reference solution passes in the same session under the same limits."""
    admission = json.loads((kit_dir / "admission.json").read_text())
    if decl not in admission["decls"]:
        return undecided(decl, f"{decl} is not a theorem of this kit's Challenge.lean")

    def attempt(name, raw, where):
        shutil.rmtree(where, ignore_errors=True)
        where.mkdir(parents=True)
        try:
            return decide(kit_dir, name, raw, blobs, where, timeout, budget)
        except check.EnvironmentProblem as exc:
            return undecided(name, str(exc))
        except Exception as exc:  # a crash must never read as a rejected proof
            return undecided(name, f"checker crashed: {exc!r}")
        finally:
            shutil.rmtree(where, ignore_errors=True)

    verdict, code = attempt(decl, delivery.read_bytes(), scratch / "check")
    if code != 1 or not verdict.pop("timed_out", False):
        verdict.pop("timed_out", None)
        return verdict, code
    kit = json.loads((kit_dir / "kit.json").read_text())
    if "reference" not in kit:
        return undecided(decl, f"{verdict['reason']}, and the kit has no reference solution to tell a slow proof from "
                               "a slow machine")
    ref, ref_code = attempt(kit["reference"]["decl"], (kit_dir / "files" / kit["reference"]["sha256"]).read_bytes(),
                            scratch / "reference")
    if ref_code != 0:
        return undecided(decl, f"{verdict['reason']}, and the reference solution did not pass in the same session "
                               f"({ref.get('reason', 'no reason')})")
    verdict["reference"] = {"decl": kit["reference"]["decl"], "sha256": kit["reference"]["sha256"], "accepted": True,
                            "seconds": ref.get("seconds")}
    return verdict, 1


def fetch(url: str, digest: str, size: int, dest: Path) -> None:
    if dest.is_file() and sha256(dest.read_bytes()) == digest:
        return
    with urllib.request.urlopen(urllib.request.Request(url, headers={"user-agent": "lean-check"}), timeout=120) as response:
        data = response.read(size + 1)
    if len(data) != size or sha256(data) != digest:
        raise SystemExit(f"{url} is not the {size}-byte file with SHA-256 {digest}")
    dest.write_bytes(data)


def step(name: str, out: dict, log: Path, args: list, cwd: Path, timeout: int) -> dict:
    t0 = time.monotonic()
    result = check.run(args, cwd, dict(os.environ, GIT_TERMINAL_PROMPT="0"), timeout)
    log.write_text(result["stdout"] + result["stderr"], encoding="utf-8")
    out.setdefault("steps", {})[name] = round(time.monotonic() - t0, 1)
    print(f"{name}: {out['steps'][name]} s", file=sys.stderr, flush=True)
    if result["code"] != 0 or result["timed_out"]:
        raise SystemExit(f"{name} failed (log {log}):\n" + (result["stdout"] + result["stderr"])[-3000:])
    return result


def admit(kit_path: Path, files: Path, kit_dir: Path, jobs: int) -> dict:
    """Builds a kit into kit_dir, with network: the model at its pinned head, its trust surface, the bytes it
    certifies, Challenge.lean and a kernel replay of everything the model changes. The checks against the chain and
    the reference solution are the host's (host/admit-kit.sh)."""
    started = time.monotonic()
    raw = kit_path.read_bytes()
    if len(raw) > MAX_KIT_BYTES:
        raise SystemExit(f"the kit is over {MAX_KIT_BYTES:,} bytes")
    kit = json.loads(raw)
    problem = kit_problem(kit)
    if problem:
        raise SystemExit(f"not a kit: {problem}")
    m = kit["model"]
    logs, store = kit_dir / "logs", kit_dir / "files"
    for d in (logs, store, kit_dir / "challenge" / "BrainChainKit"):
        d.mkdir(parents=True, exist_ok=True)
    (kit_dir / "kit.json").write_text(canonical(kit) + "\n", encoding="utf-8")
    out = {"kit": kit_id(kit), "name": kit["name"]}

    for field in ("challenge", "reference"):
        if field in kit:
            digest = kit[field]["sha256"]
            source = files / digest
            if not source.is_file() or sha256(source.read_bytes()) != digest:
                raise SystemExit(f"{field}: no file with SHA-256 {digest} in {files}")
            shutil.copyfile(source, store / digest)

    elan = Path(os.environ["ELAN_HOME"])
    if not (elan / "bin" / "elan").is_file():
        tarball = kit_dir / "elan.tar.gz"
        url = f"https://github.com/leanprover/elan/releases/download/v{ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz"
        with urllib.request.urlopen(url, timeout=300) as response:
            tarball.write_bytes(response.read())
        if sha256(tarball.read_bytes()) != ELAN_SHA256:
            raise SystemExit("the elan release does not have the pinned SHA-256")
        step("elan", out, logs / "elan.log", ["sh", "-c", f'tar -xzf "{tarball}" -C /tmp && /tmp/elan-init -y --no-modify-path '
                                                     '--default-toolchain none && rm -f /tmp/elan-init'], kit_dir, 600)
        tarball.unlink()

    src = kit_dir / "model"
    if (src / ".git").is_dir() and git(*["rev-parse", "HEAD"], cwd=src)["stdout"].strip() != m["head"]:
        shutil.rmtree(src)
    if not (src / ".git").is_dir():
        git_ok("init", "-q", str(src), cwd=kit_dir)
        git_ok("fetch", "-q", "--depth", "1", m["repo"], m["base"], cwd=src, timeout=1800)
        git_ok("checkout", "-q", "--detach", "FETCH_HEAD", cwd=src)
        if git_ok("rev-parse", "HEAD", cwd=src) != m["base"]:
            raise SystemExit(f"{m['repo']} did not give {m['base']}")
        paths = []
        for i, p in enumerate(m["patches"]):
            dest = store / p["sha256"]
            if not (dest.is_file() and sha256(dest.read_bytes()) == p["sha256"]):
                source = files / p["sha256"]
                if source.is_file():
                    shutil.copyfile(source, dest)
                elif "url" in p:
                    fetch(p["url"], p["sha256"], p["bytes"], dest)
            if not dest.is_file() or sha256(dest.read_bytes()) != p["sha256"] or dest.stat().st_size != p["bytes"]:
                raise SystemExit(f"model patch {i + 1}: no {p['bytes']}-byte file with SHA-256 {p['sha256']}")
            paths.append(dest)
        applied = apply_patches(src, paths, as_author=True)
        if applied["code"] != 0:
            raise SystemExit("the model's patches do not apply:\n" + (applied["stdout"] + applied["stderr"])[-2000:])
    head, tree = git_ok("rev-parse", "HEAD", cwd=src), git_ok("rev-parse", "HEAD^{tree}", cwd=src)
    if head != m["head"] or tree != m["tree"]:
        raise SystemExit(f"the patches produce commit {head} with tree {tree}, and the kit pins {m['head']} and {m['tree']}")
    out.update(head=head, tree=tree, lean=(src / "lean-toolchain").read_text().strip().split(":")[-1])

    changed = [p for p in git_ok("diff", "--name-only", m["base"], "HEAD", cwd=src).splitlines() if p.endswith(".lean")]
    hits = []
    for p in changed:
        if not (src / p).is_file():
            continue
        for n, line in enumerate(check.code_of((src / p).read_text(encoding="utf-8"))[0].split("\n"), 1):
            if TRUST.search(line):
                hits.append(f"{p}:{n}: {line.strip()[:160]}")
    if hits:
        raise SystemExit("the model's changes use sorry, admit, native_decide, implemented_by, extern, axiom, opaque or "
                         "unsafe:\n" + "\n".join(hits[:20]))
    out["changed"] = changed

    if "mathlib" in (src / "lake-manifest.json").read_text():
        step("mathlib cache", out, logs / "cache.log", ["lake", "exe", "cache", "get"], src, 3600)
    step("build", out, logs / "build.log", ["lake", "build", *m["modules"]], src, 4 * 3600)
    path = lean_path(src)
    missing = [name for name in m["modules"] if not built(name, path)]
    if missing:
        raise SystemExit(f"built, but no .olean for {', '.join(missing)}")

    challenge = kit_dir / "challenge" / "BrainChainKit" / "Challenge.lean"
    shutil.copyfile(store / kit["challenge"]["sha256"], challenge)
    problems = [p for p in lint(challenge.read_text(encoding="utf-8"), "_", solution=False)["problems"]
                if not p.startswith("sorry is not allowed")]
    if problems:
        raise SystemExit("Challenge.lean breaks the rules a statement file follows:\n" + "\n".join(problems[:20]))
    t0 = time.monotonic()
    compiled = lean(src, ["--json", "-R", kit_dir / "challenge", "-o", challenge.with_suffix(".olean"), challenge], [], [], 3600)
    if compiled["code"] != 0 or check.first_errors(check.messages_of(compiled["stdout"])):
        raise SystemExit("Challenge.lean does not compile:\n" + "\n".join(check.first_errors(check.messages_of(compiled["stdout"]))
                                                                          or [compiled["stderr"][-2000:]]))
    out.setdefault("steps", {})["challenge"] = round(time.monotonic() - t0, 1)

    probe = kit_dir / "logs" / "Decls.lean"
    probe.write_text(DECLS, encoding="utf-8")
    listed = lean(src, ["--json", probe], [kit_dir / "challenge"], [], 1800)
    info = "\n".join(x["text"] for x in check.messages_of(listed["stdout"]) if x["severity"] == "information")
    decls = {}
    for name, axioms in re.findall(r"^recheck-theorem (\S+) \[(.*)\]$", info, re.M):
        decls[name] = names_of(axioms)
    if listed["code"] != 0 or not decls:
        raise SystemExit("could not list Challenge.lean's theorems:\n" + (listed["stdout"] + listed["stderr"])[-2000:])
    loose = {n: [a for a in ax if a not in check.ALLOWED_AXIOMS] for n, ax in decls.items()}
    loose = {n: ax for n, ax in loose.items() if ax}
    if loose:
        raise SystemExit(f"a statement of Challenge.lean depends on axioms beyond the standard three: {loose}")
    if "reference" in kit and kit["reference"]["decl"] not in decls:
        raise SystemExit(f"reference.decl {kit['reference']['decl']} is not a theorem of Challenge.lean")
    out["decls"] = sorted(decls)

    work = kit_dir / "logs" / "code"
    work.mkdir(exist_ok=True)
    code = code_bytes(kit_dir, work, 1800)
    out.update(codeSha256=sha256(code), codeBytes=len(code))
    if out["codeSha256"] != kit["contract"]["codeSha256"] or len(code) != kit["contract"]["codeBytes"]:
        raise SystemExit(f"{m['code']} is {len(code)} bytes with SHA-256 {out['codeSha256']}, and the kit pins "
                         f"{kit['contract']['codeBytes']} bytes with {kit['contract']['codeSha256']}")
    shutil.rmtree(work)

    modules = []
    for p in changed:
        name = module_of(p, m["library"])
        if name and built(name, path):
            modules.append(name)
    t0 = time.monotonic()

    def replay(name):
        r = lean(src, [name], [kit_dir / "challenge"], [], 3600, tool="leanchecker")
        return name, r["code"] == 0 and not r["timed_out"], (r["stdout"] + r["stderr"])[-1000:]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failed = [(n, why) for n, ok, why in pool.map(replay, [*modules, CHALLENGE_MODULE]) if not ok]
    if failed:
        raise SystemExit("kernel replay failed:\n" + "\n".join(f"{n}: {why}" for n, why in failed))
    out["steps"]["kernel replay"] = round(time.monotonic() - t0, 1)
    out["replayed"] = [*modules, CHALLENGE_MODULE]
    out["seconds"] = round(time.monotonic() - started, 1)
    (kit_dir / "admission.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


# Every theorem Challenge.lean declares, with the axioms its statement reaches: a statement that unfolds to a sorry
# would say nothing.
DECLS = f"""import {CHALLENGE_MODULE}

open Lean in
def BrainChainRecheck.statementAxioms (env : Environment) (n : Name) : List Name := Id.run do
  let mut seen : NameHashSet := {{}}
  let mut todo : Array Name := #[n]
  let mut first := true
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    todo := todo ++ ci.type.getUsedConstants
    if first then
      first := false
      continue
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return seen.toList.filter fun c => env.find? c matches some (.axiomInfo _)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{CHALLENGE_MODULE} | throwError "no {CHALLENGE_MODULE}"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    if n.isInternal then continue
    if let some (.thmInfo _) := env.find? n then
      logInfo m!"recheck-theorem {{n}} {{BrainChainRecheck.statementAxioms env n}}"
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    a = sub.add_parser("admit", help="build a kit (network)")
    a.add_argument("kit", type=Path)
    a.add_argument("--files", type=Path, default=Path("/in/files"), help="files named by SHA-256: Challenge.lean, the reference, patches")
    a.add_argument("--out", type=Path, default=Path("/kit"))
    a.add_argument("--jobs", type=int, default=4, help="kernel replays at once (about 3 GB each)")
    c = sub.add_parser("check", help="decide one delivery (no network)")
    c.add_argument("delivery", type=Path)
    c.add_argument("--decl", required=True)
    c.add_argument("--kind", default="contract", choices=["contract"])
    c.add_argument("--kit", type=Path, default=Path("/kit"))
    c.add_argument("--blobs", type=Path, default=Path("/in/blobs"))
    c.add_argument("--scratch", type=Path, default=Path("/scratch"))
    c.add_argument("--timeout", type=int, default=LEAN_SECONDS, help="seconds allowed for each Lean run")
    c.add_argument("--budget", type=int, default=CHECK_SECONDS, help="seconds allowed for the whole check")
    args = parser.parse_args()
    if args.command == "admit":
        print(json.dumps(admit(args.kit, args.files, args.out, args.jobs), indent=2))
        return 0
    try:
        verdict, code = session(args.kit, args.decl, args.delivery, args.blobs, args.scratch, args.timeout, args.budget)
    except Exception as exc:  # anything here is the session's fault, never the delivery's
        verdict, code = undecided(args.decl, f"session crashed: {exc!r}")
    print(json.dumps({"code": code, "verdict": verdict}, ensure_ascii=False))
    return code


if __name__ == "__main__":
    sys.exit(main())
