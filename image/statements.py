#!/usr/bin/env python3
"""Turn formal-conjectures' extract_names output (stdin) into the statement index the brain and the service read.

Every categorised theorem, by declaration: its module, category, the statement as Lean prints it, its docstring,
whether a sorry-free proof exists upstream, and whether it is a value problem (its statement names the placeholder
`<decl>.answer`, which a person has to fill).
"""

from __future__ import annotations

import argparse
import json
import sys

MAX_DOCSTRING = 4000


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--lean", required=True)
    args = parser.parse_args()
    source = json.load(sys.stdin)
    statements = {}
    for problem in source["problems"]:
        decl = problem["theorem"]
        statement = problem["statement"]
        value = problem.get("question") == "value" or f"{decl}.answer" in statement or \
            f"{decl.rsplit('.', 1)[-1]}.answer" in statement
        entry = {"module": problem["module"], "category": problem["category"], "statement": statement,
                 "proved": bool(problem.get("hasSorryFreeProof")), "value": value}
        docstring = (problem.get("docstring") or "").strip()
        if docstring:
            entry["docstring"] = docstring[:MAX_DOCSTRING]
        if decl in statements:
            print(f"{decl} is listed twice", file=sys.stderr)
            return 1
        statements[decl] = entry
    json.dump({"commit": args.commit, "lean": args.lean, "statements": dict(sorted(statements.items()))},
              sys.stdout, ensure_ascii=False, separators=(",", ":"))
    print(f"{len(statements)} statements", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
