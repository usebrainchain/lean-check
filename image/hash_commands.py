#!/usr/bin/env python3
"""The #-commands a proof file could reach: every string literal "#<letter>..." in the Lean sources it can import.

At a `#`, Lean reads the longest token in its table that the text starts with. A command such as #eval is one token,
"#eval", declared by a string literal in a syntax, macro, elab or parser definition. So a `#` in a proof file is a
command only where the text starts with one of these literals. check.py refuses exactly those places (HASH_COMMANDS),
which lets `#s` and `#(s ∩ t)`, Mathlib's notation for a Finset's card, through.

The list is a superset: it takes every such literal in the library sources, whatever it is used for. Test directories
are left out, since a proof file cannot import them.

    hash_commands.py <dir>...          print the literals found, one per line
    hash_commands.py --check <dir>...  exit 1 if one is not in check.py's HASH_COMMANDS

The image runs --check on the toolchain's sources and on formal-conjectures with its packages, so a commit whose
sources declare a command check.py does not know fails to build.
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

LITERAL = re.compile(r'"(#[A-Za-z][^"\s\\]*)')
TESTS = re.compile(r"(?i)^(tests?|.*test|testing|scripts|docs?|examples?|benchmarks?|bench)$")


def literals(roots) -> set:
    found = set()
    for root in roots:
        for top, dirs, files in os.walk(root):
            dirs[:] = sorted(d for d in dirs if not TESTS.match(d) and not d.startswith("."))
            for name in files:
                if name.endswith(".lean"):
                    text = Path(top, name).read_text(encoding="utf-8", errors="replace")
                    found.update(LITERAL.findall(text))
    return found


def main(argv) -> int:
    check = argv[:1] == ["--check"]
    roots = argv[1:] if check else argv
    if not roots:
        print(__doc__, file=sys.stderr)
        return 2
    missing = [root for root in roots if not Path(root).is_dir()]
    if missing:
        print(f"not a directory: {', '.join(missing)}", file=sys.stderr)
        return 2
    found = literals(roots)
    if not check:
        print("\n".join(sorted(found)))
        return 0
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check import HASH_COMMANDS  # noqa: E402

    known = set(HASH_COMMANDS)
    # A literal is covered when one HASH_COMMANDS entry is a prefix of it: the text then starts with that entry too.
    uncovered = sorted(lit for lit in found if not any(lit.startswith(command) for command in known))
    if uncovered:
        print("#-commands check.py does not refuse: " + " ".join(uncovered), file=sys.stderr)
        return 1
    print(f"{len(found)} #-literals, all refused by check.py")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
