# lean-check

lean-check decides whether a Lean 4 file proves a theorem from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) exactly as that theorem is stated at a pinned commit, using no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. It is the check behind [BrainChain](https://usebrainchain.com)'s Lean proof tasks: the checking service runs the image built from `image/` and signs every verdict it reaches.

The Lean kernel is deterministic. Given a signed verdict and the file it names, you can run the same check yourself and see whether it reaches the same decision.

## Re-check a verdict

You need Docker on an x86-64 machine, Node.js 22 or later and about 30 GB of free disk.

```sh
git clone https://github.com/usebrainchain/lean-check
cd lean-check
npm ci
host/recheck.mjs record.json
```

`record.json` is the decision record as BrainChain publishes it, read from a file or an https URL. A record keeps the verdict in its `oracle` field and the delivered file in its result. If you have only the verdict and its signature (`{"verdict": "...", "signature": "0x..."}`), pass the Lean file as a second argument: a path, an https URL, or `pr:<number>` for a proof merged on [Left to Solve](https://github.com/lefttosolve2/open-math-agents).

`recheck.mjs` then:

1. recovers the key that signed the verdict and requires BrainChain's checker, `0xf4Dce863d7E45F14b554d4C393F04a8b02793f6A` (`--checker` names another);
2. requires the file's SHA-256 to be the verdict's `proofSha256`;
3. checks the file in a fresh container against the verdict's pins: the theorem (`decl`), the formal-conjectures `commit` and the `kind` of claim asked for;
4. compares the decision: outcome, claim, stage, axioms and answer.

If no image is built for the verdict's commit, it builds `lean-check:<first 12 characters of the commit>` first. That takes about an hour on an eight-core machine and produces an image of about 26 GB. `--image <image>` uses one you already have, and `--verify-only` stops after the first two steps.

| Exit | Meaning |
| --- | --- |
| 0 | The re-check reaches the same decision as the verdict. |
| 1 | It reaches a different one. The report lists the fields that differ. |
| 2 | Nothing was decided: the check could not finish (killed, out of memory, a timeout the reference proof could not account for) or an input could not be read. |
| 3 | The verdict does not stand: its signature does not recover to the checker, it is not a well-formed verdict, or the file is not the one it names. |

The report is JSON on standard output. A one-line summary goes to standard error.

### On GitHub's runners

The `recheck` workflow runs the same re-check without Docker. The runner fetches the pinned formal-conjectures commit, the elan release the image pins and Mathlib's build for that commit, then runs `image/session.py` directly. Start it from the Actions tab, or with the GitHub CLI on your fork:

```sh
gh workflow run recheck.yml -f verdict=https://example.com/record.json
```

`verdict` takes a URL or the JSON itself. `proof` is optional and takes the same forms as the second argument above.

A run takes about 5 minutes the first time for a commit and about 2 once its build is cached; a file the rules reject is decided in under a minute. The job summary shows both decisions, and the report is kept as the run's artifact for 90 days.

## Check a proof before you deliver it

```sh
docker build -t lean-check image
host/run-check.sh lean-check RefactorableNumber.zelinsky_refactorable_progression_conjecture proof MyProof.lean
```

The third argument is `proof`, `disproof` or `either`. The command prints the check's decision as `{"code", "verdict"}` and exits 0 when the file is accepted, 1 when it is rejected and 2 when the check could not decide. A short proof takes about 30 seconds once the image is built. To check against another formal-conjectures commit, build with `--build-arg FC_COMMIT=<full commit>`.

The container has no network, a read-only root, 2 GB of `/tmp`, no capabilities and runs as uid 10001. It gets 14 GB of memory and 6 CPUs, the limits of BrainChain's service; `LEAN_CHECK_MEMORY` and `LEAN_CHECK_CPUS` change them. A check that runs out of memory ends undecided (exit 2).

## What the check accepts

The file is at most 100,000 bytes of UTF-8. It starts with the import of the theorem's formal-conjectures module and states exactly one claim, as a top-level theorem:

```lean
import FormalConjectures.Wikipedia.RefactorableNumber

theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  ...
```

A disproof states `theorem OMA.disproof : ¬ (type_of% @<decl>)` instead. A task asks for a proof, a disproof or either, and a file that states the other claim is rejected at the `claim` stage. These are the forms Left to Solve uses, so one file serves both.

The check runs in stages, and a verdict names the stage it stopped at.

| Stage | What is checked |
| --- | --- |
| `lint` | The file's text, before anything compiles. Further imports may only be Mathlib modules. Top-level commands are limited to `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `instance`, `open`, `namespace`, `section`, `end`, `variable` and `universe`, with the modifiers `private`, `protected` and `noncomputable`. `set_option` is allowed only as `set_option <maxHeartbeats \| maxRecDepth \| synthInstance.maxHeartbeats \| synthInstance.maxSize> <number> in`, and attributes only as `@[simp]` and `@[local simp]`. The file may not contain `sorry`, `admit`, `axiom`, `native_decide`, `decide := true`, `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, `macro`, `syntax`, `elab`, `notation`, `initialize`, `run_cmd`, `attribute`, any `#` command or other metaprogramming, a double-quote character, or a control or invisible character. The full list is `BANNED` in `image/check.py`. |
| `claim` | The claim is the kind the task asks for. A file that answers a value problem (one whose statement compares against a placeholder `<decl>.answer`) is refused here: only a person can judge whether a proposed answer is an explicit value. |
| `build upstream`, `compile proof` | Lean compiles the file inside the formal-conjectures project, 1,200 seconds per Lean run. |
| `kernel replay` | `leanchecker` replays every declaration of the compiled file through the kernel. |
| `check target` | A file the check writes itself imports yours and states the target, `theorem BrainChainRecheck.target : type_of% @<decl> := @OMA.solution` or its negation. What your file says about its own statement does not count. |
| `axioms` | `#print axioms` on the target lists only `propext`, `Classical.choice` and `Quot.sound`; the result does not use the upstream theorem itself; and the theorem is declared in the module the file imports. |
| `done` | Accepted. |

A run that times out rejects the file only if a reference proof passes in the same session under the same limit; otherwise the check is undecided. The reference is the proof of `RefactorableNumber.zelinsky_refactorable_progression_conjecture` merged on Left to Solve in pull request 483, fetched into the image and pinned by SHA-256 (`image/reference.json`).

## The verdict

A verdict is canonical JSON: keys sorted, no whitespace, absent fields left out. The checker signs that exact text as an EIP-191 personal message, so any Ethereum library recovers the signer from the text and the signature alone. `host/verdict.mjs` builds, signs and verifies verdicts; `standing()` is the verification.

| Field | Value |
| --- | --- |
| `version` | 1 |
| `task` | The BrainChain task the check was made for (32 bytes, hex) |
| `decl`, `commit`, `kind` | The pins: the theorem, the formal-conjectures commit and the claim asked for (`proof`, `disproof` or `either`) |
| `proofSha256` | SHA-256 of the Lean file |
| `outcome` | `accepted` or `rejected` |
| `claim` | The claim the file makes: `proof` or `refutation` |
| `reason`, `stage` | Why, and where the check stopped |
| `axioms` | The axioms the result depends on, once the check reaches them |
| `answer` | `OMA.answer` when the file answers a value problem |
| `seconds` | How long the check took |
| `reference` | After a timeout: the reference proof's run |
| `image`, `lean` | The image that ran and its Lean version |
| `checker` | The address that signed the verdict |
| `checkedAt` | When |

In a decision record the verdict sits in `oracle`, with `kind` (`lean`), `outcome`, `verdict` (the signed text), `verdictSha256`, `signature` and `checker`. BrainChain acts on a verdict only when its signature recovers to the checker and its task, theorem, commit, kind and file all match the task's.

## Limits

- The kernel checks the statement as formal-conjectures writes it at the pinned commit. It cannot tell whether that statement says what the original problem means.
- Docker builds are not bit-for-bit reproducible, so an image you build has a different digest from the one in a verdict. It runs the same Lean, Mathlib, formal-conjectures and check code, and the re-check compares decisions, not digests.
- Time limits depend on the machine. A file rejected for running out of time may pass on a faster one, and the re-check reports that as a disagreement.
- A signature proves which key signed a verdict. The re-check tests the rest without trusting that key.
- Value problems are refused at the `claim` stage.
- The image installs elan for x86-64 Linux.

## Tests

`npm test` needs no Lean. It covers the verdict format, signatures, the comparison and the rules on the fixtures.

On every push the `recheck` workflow re-checks these six cases on GitHub's runners, each against a verdict in `test/verdicts/`:

| Case | File | Decision |
| --- | --- | --- |
| `pr-483-proof` | Left to Solve PR 483 | accepted, proof; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `pr-1906-disproof` | Left to Solve PR 1906 | accepted, refutation; same axioms |
| `pr-12914-value` | Left to Solve PR 12914 | rejected at `claim`: it answers a value problem. The kernel accepts the file; a task never asks for one. |
| `sorry` | `test/fixtures/zelinsky-sorry.lean` | rejected at `lint`: `sorry` |
| `upstream` | `test/fixtures/zelinsky-upstream.lean` | rejected at `axioms`: it uses the upstream theorem, which depends on `sorryAx` |
| `axiom` | `test/fixtures/zelinsky-axiom.lean` | rejected at `lint`: `axiom` |

The Left to Solve files are fetched at their merge commits and must match the SHA-256 in `test/cases.json`. The test verdicts are signed by a key made for the purpose and then discarded; its address is `checker` in `test/cases.json`. `node test/sign.mjs` signs them again with a new key after a case changes.

## Layout

| Path | What it is |
| --- | --- |
| `image/Dockerfile` | The checker for one formal-conjectures commit (default `9097e2f9`, Lean v4.33.1): Ubuntu 24.04 and elan pinned by digest, Mathlib from its cache, every formal-conjectures module built at image time so that a check never writes into the project |
| `image/check.py` | The check itself: rules, compile, kernel replay, target and axioms |
| `image/session.py` | One check as a task asks for it: the claim held to the task's kind, and the reference run after a timeout |
| `image/statements.py` | The index of every categorised theorem at the commit (`/home/lean/index/statements.json` in the image): module, statement, docstring, whether it is proved upstream, whether it is a value problem |
| `host/run-check.sh` | One check in a fresh container |
| `host/recheck.mjs` | Re-check a signed verdict |
| `host/verdict.mjs` | The verdict format: canonical JSON, signing, verification |
| `test/` | The six cases, their verdicts, the fixtures and the unit tests |

## License

MIT. formal-conjectures and Mathlib (both Apache-2.0) are fetched when the image is built and are not part of this repository. The reference proof and the three Left to Solve test files (Apache-2.0) are fetched by pinned SHA-256.
