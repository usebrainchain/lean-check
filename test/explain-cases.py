#!/usr/bin/env python3
"""The explanations in explain-cases/cases.json, each checked against the proof they explain:

    python3 -I test/explain-cases.py <proof file> [--image <image>] [case id ...]

Without --image, image/explain.py runs here, against formal-conjectures at /home/lean/fc as the image lays it out;
with it, through host/run-explain.sh. Exit 1 when a case ends with another code or other failing steps than expected.
"""

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("proof", type=Path)
    parser.add_argument("--image")
    parser.add_argument("only", nargs="*")
    args = parser.parse_args()
    spec = json.loads((HERE / "explain-cases" / "cases.json").read_text(encoding="utf-8"))
    if hashlib.sha256(args.proof.read_bytes()).hexdigest() != spec["proof"]:
        print(f"{args.proof} is not the proof the cases explain ({spec['proof']})", file=sys.stderr)
        return 2
    misses = 0
    for case in spec["cases"]:
        if args.only and case["id"] not in args.only:
            continue
        explanation = (HERE / "explain-cases" / case["explanation"]).resolve()
        if args.image:
            cmd = [str(ROOT / "host" / "run-explain.sh"), args.image, spec["decl"], str(args.proof), str(explanation)]
        else:
            cmd = [sys.executable, "-I", str(ROOT / "image" / "explain.py"), "--decl", spec["decl"], str(args.proof),
                   str(explanation)]
        started = time.monotonic()
        run = subprocess.run(cmd, capture_output=True, text=True)
        try:
            report = json.loads(run.stdout)
        except json.JSONDecodeError:
            report = {}
        failing = [s["cites"] for s in report.get("steps", []) if s.get("problems") or s.get("ok") is False]
        ok = run.returncode == case["code"] and failing == case["failing"]
        misses += not ok
        print(f"{'ok  ' if ok else 'MISS'} {case['id']}: exit {run.returncode}, {len(failing)} failing step(s) "
              f"in {time.monotonic() - started:.1f} s")
        print("\n".join("     " + line for line in run.stderr.strip().splitlines()))
    return 1 if misses else 0


if __name__ == "__main__":
    sys.exit(main())
