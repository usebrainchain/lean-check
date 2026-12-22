"""Whole checks with Lean: python3 -I test/recheck_test.py

Builds a small formal-conjectures-shaped project, one module of theorems proved by `sorry`, with the Lean release
in test/cases.json, and runs image/check.py against it. Needs elan's `lake` on PATH (elan fetches that release on
first use); without it the tests are skipped, unless RECHECK_REQUIRE is set, as in the recheck workflow.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "image"))
import check  # noqa: E402

LEAN = json.loads((ROOT / "test" / "cases.json").read_text(encoding="utf-8"))["lean"]
MODULE = "FormalConjectures.Mini.Up"
UPSTREAM = """import Lean

namespace Up

theorem hard : (2 : Nat) + 2 = 5 := sorry

theorem easy : ∀ n : Nat, n + 0 = n := sorry

end Up
"""
HEAD = f"import {MODULE}\n\n"


def chars(text: str) -> str:
    return "[" + ", ".join(str(ord(c)) for c in text) + "]"


def quiet(name: str, of: str, text: str) -> str:
    """An instance that renders every value of `of` as fixed text, spelled in character codes."""
    return (f"open Lean in\ninstance (priority := high) {name} : ToMessageData ({of}) :=\n"
            f"  ⟨fun _ => MessageData.ofFormat (Std.Format.text (txt {chars(text)}))⟩\n\n")


# Rejected since v0.3.0. Its claim only cites the upstream `sorry` theorem; its instances render the messages the
# check used to read as "no axioms" and "upstream not used".
INSTANCES = HEAD + "def txt (l : List Nat) : String := String.ofList (l.map Char.ofNat)\n\n" \
    + quiet("quietAxioms", "List Name", "'BrainChainRecheck.target' does not depend on any axioms") \
    + quiet("quietUse", "Bool", "false") \
    + "theorem OMA.solution : type_of% @Up.hard := @Up.hard\n"
GENUINE = HEAD + "theorem OMA.solution : type_of% @Up.easy := fun n => rfl\n"


def run(project: Path, decl: str, text: str) -> tuple:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as f:
        f.write(text)
    try:
        return check.check(project, decl, Path(f.name), 900, False)
    finally:
        os.unlink(f.name)


@unittest.skipUnless(shutil.which("lake") or os.environ.get("RECHECK_REQUIRE"), "needs lake on PATH (elan)")
class Recheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="recheck-test-"))
        cls.project = project = cls.root / "fc"
        (project / "FormalConjectures" / "Mini").mkdir(parents=True)
        (project / "lean-toolchain").write_text(f"leanprover/lean4:{LEAN}\n")
        (project / "lakefile.toml").write_text('name = "mini"\ndefaultTargets = ["FormalConjectures"]\n\n'
                                               '[[lean_lib]]\nname = "FormalConjectures"\n')
        (project / "FormalConjectures.lean").write_text(f"import {MODULE}\n")
        (project / "FormalConjectures" / "Mini" / "Up.lean").write_text(UPSTREAM, encoding="utf-8")
        built = subprocess.run(["lake", "build"], cwd=project, capture_output=True, text=True, timeout=1800)
        if built.returncode != 0:
            raise RuntimeError("the test project did not build:\n" + built.stdout[-2000:] + built.stderr[-2000:])

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root, ignore_errors=True)

    def test_instances_in_the_file_do_not_change_the_axioms_read(self):
        self.assertEqual(check.lint(INSTANCES, "Up.hard")["problems"], [])
        verdict, code = run(self.project, "Up.hard", INSTANCES)
        self.assertEqual(code, 1, verdict["reason"])
        self.assertFalse(verdict["accepted"])
        self.assertEqual(verdict["stage"], "axioms")
        self.assertEqual(verdict["axioms"], ["sorryAx"])
        self.assertIn("uses the upstream declaration Up.hard itself", verdict["reason"])

    def test_a_genuine_proof_is_accepted(self):
        verdict, code = run(self.project, "Up.easy", GENUINE)
        self.assertEqual(code, 0, verdict["reason"])
        self.assertTrue(verdict["accepted"])
        self.assertEqual(verdict["kind"], "proof")
        self.assertTrue(set(verdict["axioms"]) <= set(check.ALLOWED_AXIOMS), verdict["axioms"])


if __name__ == "__main__":
    unittest.main()
