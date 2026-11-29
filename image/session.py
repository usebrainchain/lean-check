#!/usr/bin/env python3
"""One check, in a fresh container with no network: check.py's verdict on a proof file, held to the kind of claim
the task asks for, with a reference run after a timeout.

A timeout rejects only when the reference proof passes in the same session under the same limit; otherwise the
session is undecided. Prints {"code", "verdict"} as JSON. Exit 0 accepted, 1 rejected, 2 undecided.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check  # noqa: E402

FC = Path("/home/lean/fc")
# What check.py says when a Lean run is stopped by its timeout.
TIMEOUTS = ("the proof did not compile within", "the kernel replay did not finish within",
            "the target check did not finish within")
# The claims check.py's lint reads, by the kind a task asks for.
CLAIMS = {"proof": {"proof"}, "disproof": {"refutation"}, "either": {"proof", "refutation"}}
FORMS = {"proof": "theorem OMA.solution : type_of% @{decl}", "disproof": "theorem OMA.disproof : ¬ (type_of% @{decl})",
         "either": "theorem OMA.solution : type_of% @{decl} or theorem OMA.disproof : ¬ (type_of% @{decl})"}


def undecided(decl: str, reason: str) -> tuple:
    return {"accepted": False, "kind": None, "reason": f"environment: {reason}", "axioms": None, "seconds": None,
            "decl": decl}, 2


def run(decl: str, proof: Path, timeout: int) -> tuple:
    try:
        return check.check(FC, decl, proof, timeout, False)
    except check.EnvironmentProblem as exc:
        return undecided(decl, str(exc))
    except Exception as exc:  # a crash must never read as a rejected proof
        return undecided(decl, f"checker crashed: {exc!r}")


def claim_problem(text: str, decl: str, kind: str) -> str | None:
    """Why the file's claim is not the one the task asks for; None when it is, or when the lint will say why not."""
    linted = check.lint(text, decl)
    if linted["problems"] or linted["kind"] is None:
        return None
    if linted["answer"] is not None:
        return ("the file gives OMA.answer for a value problem, and this task asks for "
                + FORMS[kind].format(decl=decl))
    if linted["kind"] not in CLAIMS[kind]:
        return f"the file states a {linted['kind']}, and this task asks for " + FORMS[kind].format(decl=decl)
    return None


def session(decl: str, kind: str, proof: Path, timeout: int, reference: dict | None) -> tuple:
    raw = proof.read_bytes()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        text = None
    problem = claim_problem(text, decl, kind) if text is not None else None
    if problem:
        verdict, _ = check.check(FC, decl, proof, timeout, True)
        verdict.update(accepted=False, reason=f"claim: {problem}", stage="claim")
        return verdict, 1

    verdict, code = run(decl, proof, timeout)
    if code != 1 or not str(verdict.get("reason", "")).startswith(TIMEOUTS):
        return verdict, code
    if reference is None:
        return undecided(decl, f"{verdict['reason']}, and no reference proof is configured to tell a slow proof "
                               "from a slow machine")
    ref, ref_code = run(reference["decl"], Path(reference["file"]), timeout)
    seen = {"decl": reference["decl"], "sha256": ref.get("sha256"), "accepted": ref_code == 0,
            "seconds": ref.get("seconds")}
    if ref_code != 0:
        return undecided(decl, f"{verdict['reason']}, and the reference proof did not pass in the same session "
                               f"({ref.get('reason', 'no reason')})")
    verdict["reference"] = seen
    return verdict, 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--decl", required=True)
    parser.add_argument("--kind", required=True, choices=sorted(CLAIMS))
    parser.add_argument("--timeout", type=int, default=1200, help="seconds allowed for each Lean run")
    parser.add_argument("--reference", type=Path, default=HERE / "reference.json",
                        help='{"decl", "file"}: a proof that passes, run after a timeout')
    args = parser.parse_args()
    reference = json.loads(args.reference.read_text()) if args.reference.is_file() else None
    if reference is not None:
        reference["file"] = str((args.reference.parent / reference["file"]).resolve())
    try:
        verdict, code = session(args.decl, args.kind, args.proof, args.timeout, reference)
    except Exception as exc:  # anything here is the session's fault, never the proof's
        verdict, code = undecided(args.decl, f"session crashed: {exc!r}")
    print(json.dumps({"code": code, "verdict": verdict}, ensure_ascii=False))
    return code


if __name__ == "__main__":
    sys.exit(main())
