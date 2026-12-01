"""The parts of image/explain.py that need no Lean: the explanation's form and the claim rules."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "image"))
import explain  # noqa: E402

GOOD = (ROOT / "examples" / "zelinsky" / "explanation.md").read_text(encoding="utf-8")


def with_claim(claim: str) -> str:
    return GOOD.replace("claim: ∀ {a b c d : ℕ}, a ∣ b → c ∣ d → a * c ∣ b * d", f"claim: {claim}", 1)


class Form(unittest.TestCase):
    def test_example_parses(self):
        doc = explain.parse(GOOD)
        self.assertEqual(doc["problems"], [])
        self.assertEqual(len(doc["steps"]), 9)
        self.assertEqual([s["problems"] for s in doc["steps"]], [[]] * 9)
        self.assertEqual(doc["steps"][2]["cites"], "OMA.solution/hcop")
        self.assertEqual(doc["open"], ["Nat"])
        self.assertIn("OMA.solution/hp2", doc["skips"])

    def test_claim_goes_into_lean_on_one_line(self):
        lean, why = explain.lint_claim("∀ n : ℕ, -- any n\n  n ≤ n")
        self.assertIsNone(why)
        self.assertEqual(lean, "∀ n : ℕ, n ≤ n")

    def test_no_header(self):
        doc = explain.parse(GOOD.replace("```lean explains", "```lean", 1))
        self.assertIn("the explanation has no lean explains block naming the proof", doc["problems"])

    def test_bad_tags(self):
        for tag in ("OMA.solution/", "«weird name»", "OMA.solution/h#0", "1abc"):
            doc = explain.parse(GOOD.replace("cites: Nat.mul_dvd_mul", f"cites: {tag}", 1))
            self.assertTrue(doc["steps"][5]["problems"], tag)

    def test_invisible_characters(self):
        doc = explain.parse(GOOD.replace("d(n₀) divides n₀", "d(n₀) divides‮ n₀", 1))
        self.assertTrue(any("U+202E" in p for p in doc["problems"]))


class Claims(unittest.TestCase):
    def rejected(self, claim: str) -> str:
        doc = explain.parse(with_claim(claim))
        problems = doc["steps"][5]["problems"]
        self.assertTrue(problems, claim)
        return problems[0]

    def test_breaking_out_of_the_declaration(self):
        self.rejected("True) := trivial\n#eval 1\ndef x : Prop := (True")
        self.assertIn("bracket", self.rejected("True) ∧ (True"))
        self.assertIn("bracket", self.rejected("(True"))

    def test_code_that_runs(self):
        for claim, why in (("True := by trivial", ":="), ("∀ n, (by exact n) = n", "by"),
                           ("type_of% @OMA.solution", "type_of%"), ("‹True›", "‹›"), ("`(True)", "backtick"),
                           ("sorry", "sorry"), ("run_tac 1", "run_tac"), ("open Nat in True", "open"),
                           ("BrainChainExplain.claim_1", "BrainChainExplain")):
            self.assertIn(why, self.rejected(claim), claim)

    def test_strings_and_hash(self):
        self.assertIn("double-quote", self.rejected('"a" = "a"'))
        self.assertIn("#", self.rejected("#check True"))

    def test_mod_is_an_operator(self):
        lean, why = explain.lint_claim("∀ n : ℕ, n % 2 < 2")
        self.assertIsNone(why)


if __name__ == "__main__":
    unittest.main()
