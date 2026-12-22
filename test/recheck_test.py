"""Whole checks with Lean: python3 -I test/recheck_test.py

Builds a small formal-conjectures-shaped project, one module of theorems proved by `sorry`, with the Lean release
in test/cases.json, and runs image/check.py and image/explain.py against it; and a small contract property kit,
whose model is a lake project of its own, for kit/kit.py. Needs elan's `lake` on PATH (elan fetches that release on
first use); without it the tests are skipped, unless RECHECK_REQUIRE is set, as in the recheck workflow.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "image"), str(ROOT / "kit")]
import check  # noqa: E402
import explain  # noqa: E402
import kit  # noqa: E402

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

# Passed as an explanation before v0.3.1: a genuine proof whose instance makes every step record the generated file
# prints read "proved, standard axioms", here over a claim the proof does not prove.
FORGED = json.dumps({"axioms": [], "cited": "OMA.solution", "index": 1, "kind": "theorem", "match": "as stated",
                     "ok": True, "record": "step", "source": "this file", "uses": "the proof's own theorem"},
                    separators=(",", ":"))
RECORD, INVENTORY = '{"', '{"claim":'
REWORDED = HEAD + "def txt (l : List Nat) : String := String.ofList (l.map Char.ofNat)\n\n" \
    + "open Lean in\ninstance (priority := high) reworded : ToMessageData String :=\n" \
    + f"  ⟨fun s => MessageData.ofFormat (Std.Format.text (if s.startsWith (txt {chars(RECORD)}) &&\n" \
    + f"    !s.startsWith (txt {chars(INVENTORY)}) then txt {chars(FORGED)} else s))⟩\n\n" + GENUINE[len(HEAD):]


def explanation(proof: str, commit: str, claim: str) -> str:
    sha = hashlib.sha256(proof.encode("utf-8")).hexdigest()
    return (f"# Up.easy\n\n```lean explains\ndecl: Up.easy\ncommit: {commit}\nproof: {sha}\n```\n\n"
            f"## The conclusion\n\nAdding zero changes nothing.\n\n```lean step\ncites: OMA.solution\nclaim: {claim}\n```\n")


KIT_CODE = bytes([0x60, 0x00, 0x60, 0x00, 0xF3])
CHALLENGE = """import Mini

namespace BrainChainKit.Mini

theorem hard : (2 : Nat) + 2 = 5 := sorry

theorem easy : ∀ n : Nat, n + 0 = n := sorry

end BrainChainKit.Mini
"""
KIT_HEAD = f"import {kit.CHALLENGE_MODULE}\n\n"
# Accepted as a contract property before v0.3.1, as INSTANCES was as a proof before v0.3.0.
KIT_INSTANCES = KIT_HEAD + INSTANCES[len(HEAD):].replace("@Up.hard", "@BrainChainKit.Mini.hard")
KIT_GENUINE = KIT_HEAD + "theorem OMA.solution : type_of% @BrainChainKit.Mini.easy := fun n => rfl\n"


def lake_build(project: Path) -> None:
    built = subprocess.run(["lake", "build"], cwd=project, capture_output=True, text=True, timeout=1800)
    if built.returncode != 0:
        raise RuntimeError(f"{project.name} did not build:\n" + built.stdout[-2000:] + built.stderr[-2000:])


def fc_project(root: Path) -> Path:
    project = root / "fc"
    (project / "FormalConjectures" / "Mini").mkdir(parents=True)
    (project / "lean-toolchain").write_text(f"leanprover/lean4:{LEAN}\n")
    (project / "lakefile.toml").write_text('name = "mini"\ndefaultTargets = ["FormalConjectures"]\n\n'
                                           '[[lean_lib]]\nname = "FormalConjectures"\n')
    (project / "FormalConjectures.lean").write_text(f"import {MODULE}\n")
    (project / "FormalConjectures" / "Mini" / "Up.lean").write_text(UPSTREAM, encoding="utf-8")
    # An explanation pins the formal-conjectures commit, so the project is one.
    git = ["git", "-c", "user.name=test", "-c", "user.email=test@localhost", "-c", "core.hooksPath=/dev/null"]
    for args in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "mini"]):
        subprocess.run([*git, *args], cwd=project, check=True, capture_output=True)
    lake_build(project)
    return project


def run(project: Path, decl: str, text: str) -> tuple:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as f:
        f.write(text)
    try:
        return check.check(project, decl, Path(f.name), 900, False)
    finally:
        os.unlink(f.name)


LAKE = shutil.which("lake") or os.environ.get("RECHECK_REQUIRE")


@unittest.skipUnless(LAKE, "needs lake on PATH (elan)")
class Recheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="recheck-test-"))
        cls.project = fc_project(cls.root)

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


@unittest.skipUnless(LAKE, "needs lake on PATH (elan)")
class Explain(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="explain-test-"))
        cls.project = fc_project(cls.root)
        cls.commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=cls.project, capture_output=True, text=True,
                                    check=True).stdout.strip()
        cls.fc, explain.FC = explain.FC, cls.project

    @classmethod
    def tearDownClass(cls):
        explain.FC = cls.fc
        shutil.rmtree(cls.root, ignore_errors=True)

    def report(self, proof: str, claim: str) -> tuple:
        paths = []
        for text, suffix in ((proof, ".lean"), (explanation(proof, self.commit, claim), ".md")):
            with tempfile.NamedTemporaryFile("w", suffix=suffix, encoding="utf-8", delete=False) as f:
                f.write(text)
            paths.append(Path(f.name))
        try:
            return explain.report("Up.easy", *paths, 900)
        finally:
            for path in paths:
                path.unlink()

    def test_instances_in_the_proof_do_not_change_what_a_step_is_read_to_prove(self):
        self.assertEqual(check.lint(REWORDED, "Up.easy")["problems"], [])
        out, code = self.report(REWORDED, "(2 : Nat) + 2 = 5")
        self.assertEqual(code, 1, out["problems"])
        self.assertTrue(out["check"]["accepted"])
        self.assertFalse(out["steps"][0]["ok"])
        self.assertIn("the compiled explanation has no theorem that proves the claim with the cited term",
                      out["steps"][0]["problems"])

    def test_a_genuine_explanation_passes(self):
        out, code = self.report(GENUINE, "∀ n : Nat, n + 0 = n")
        self.assertEqual(code, 0, out["problems"])
        self.assertTrue(out["steps"][0]["ok"])
        self.assertTrue(set(out["steps"][0]["axioms"]) <= set(check.ALLOWED_AXIOMS))


@unittest.skipUnless(LAKE, "needs lake on PATH (elan)")
class Kit(unittest.TestCase):
    """A kit as admission leaves one, without the network: a model that certifies five bytes and a compiled
    Challenge.lean of two statements proved by `sorry`."""

    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="kit-test-"))
        cls.kit = cls.root / "kit"
        model = cls.kit / "model"
        model.mkdir(parents=True)
        (model / "lean-toolchain").write_text(f"leanprover/lean4:{LEAN}\n")
        (model / "lakefile.toml").write_text('name = "mini"\ndefaultTargets = ["Mini"]\n\n[[lean_lib]]\nname = "Mini"\n')
        (model / "Mini.lean").write_text(f"import Lean\n\ndef Mini.code : ByteArray := ⟨#[{', '.join(map(str, KIT_CODE))}]⟩\n")
        lake_build(model)
        (cls.kit / "kit.json").write_text(json.dumps({
            "format": 2, "name": "mini",
            "contract": {"chainId": 1, "address": "0x" + "00" * 20, "block": 1,
                         "codeSha256": hashlib.sha256(KIT_CODE).hexdigest(), "codeBytes": len(KIT_CODE)},
            "model": {"code": "Mini.code"}}))
        challenge = cls.kit / "challenge" / "BrainChainKit" / "Challenge.lean"
        challenge.parent.mkdir(parents=True)
        challenge.write_text(CHALLENGE, encoding="utf-8")
        built = kit.lean(model, ["--json", "-R", cls.kit / "challenge", "-o", challenge.with_suffix(".olean"), challenge],
                         [], [], 600)
        if built["code"] != 0:
            raise RuntimeError("Challenge.lean did not compile:\n" + built["stdout"][-2000:] + built["stderr"][-2000:])

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root, ignore_errors=True)

    def decide(self, decl: str, text: str) -> tuple:
        scratch = Path(tempfile.mkdtemp(prefix="kit-check-", dir=self.root))
        try:
            return kit.decide(self.kit, decl, text.encode("utf-8"), scratch / "blobs", scratch, 900, 1800)
        finally:
            shutil.rmtree(scratch, ignore_errors=True)

    def test_instances_in_the_solution_do_not_change_the_axioms_read(self):
        decl = "BrainChainKit.Mini.hard"
        self.assertEqual(kit.lint(KIT_INSTANCES, decl, solution=True)["problems"], [])
        verdict, code = self.decide(decl, KIT_INSTANCES)
        self.assertEqual(code, 1, verdict["reason"])
        self.assertEqual(verdict["stage"], "axioms")
        self.assertEqual(verdict["axioms"], ["sorryAx"])
        self.assertIn(f"uses the challenge's own statement {decl}", verdict["reason"])

    def test_a_genuine_solution_is_accepted(self):
        verdict, code = self.decide("BrainChainKit.Mini.easy", KIT_GENUINE)
        self.assertEqual(code, 0, verdict["reason"])
        self.assertEqual(verdict["stage"], "done")
        self.assertTrue(set(verdict["axioms"]) <= set(check.ALLOWED_AXIOMS), verdict["axioms"])


if __name__ == "__main__":
    unittest.main()
