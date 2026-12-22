# Changelog

## v0.3.1, 22 December 2026

- The v0.3.0 fix in the other two checks. `kit/kit.py` read a contract property's axioms from the messages of a generated file that imported the solution; it now reads the claim and its axioms as `image/check.py` does, with `RECHECK` on the compiled constants after stopping every process the compiles started. `image/explain.py` read each step's result from messages the proof's instances could reword; the generated file is now compiled, and a step counts only once a program that loads the compiled proof and explanation without their extensions confirms its theorem, the constant that proves it, its use and its axioms. `test/recheck_test.py` covers both.

## v0.3.0, 22 December 2026

- A soundness fix found through the bug hunt. The check read a claim's axioms from the messages Lean printed for a generated file that imported the proof, and the proof file could change how those messages render. It now reads the claim and its axioms from the compiled constants, in a program that loads none of the proof file's extensions, after stopping every process the compile started. `test/recheck_test.py` covers the case. BrainChain's checking service has run this check since 22 December, and every proof it had accepted before then passes again under it.
- Files are read with Left to Solve's Lean lexer, so a double quote may stand in a comment. Files may be up to 524,288 bytes, and each Lean run has 1,800 seconds for a task posted from release 19 on (#4).

## v0.2.0, 1 December 2026

- Contract properties: a Lean proof checked against the exact bytecode a contract runs on chain, starting with the Stock kit.
- Explained proofs: `image/explain.py` checks each step of an explanation against the proof it explains.
