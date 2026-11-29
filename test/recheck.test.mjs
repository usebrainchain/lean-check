import assert from "node:assert/strict";
import { mkdtemp, readFile, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { generatePrivateKey, privateKeyToAccount } from "viem/accounts";

import { AGREES, DIFFERS, recheck, UNDECIDED, UNSOUND } from "../host/recheck.mjs";
import { canonical, sha256, signVerdict, standing, verdictOf } from "../host/verdict.mjs";

const cases = JSON.parse(await readFile(new URL("cases.json", import.meta.url), "utf8"));
const fixture = (name) => new URL(`fixtures/${name}.lean`, import.meta.url).pathname;
const account = privateKeyToAccount(generatePrivateKey());
const COMMIT = cases.commit;
const DECL = "RefactorableNumber.zelinsky_refactorable_progression_conjecture";
const PROOF = `import FormalConjectures.Wikipedia.RefactorableNumber\n\ntheorem OMA.solution : type_of% @${DECL} := by\n  exact proved\n`;
const AXIOMS = ["propext", "Classical.choice", "Quot.sound"];

const accepted = (proof, overrides = {}) => ({
  code: 0,
  verdict: { accepted: true, kind: "proof", reason: "the kernel accepts", stage: "done", axioms: AXIOMS, answer: null, seconds: 30, sha256: sha256(proof), upstream_commit: COMMIT, ...overrides },
});

async function signed(proof, session, extra = {}) {
  const request = { task: `0x${"ab".repeat(32)}`, decl: DECL, commit: COMMIT, kind: "proof", proofSha256: sha256(proof) };
  const { verdict } = verdictOf(request, session, { image: "sha256:feed", lean: cases.lean, checker: account.address, checkedAt: "2026-11-29T00:00:00.000Z" });
  return { ...(await signVerdict(account, verdict)), ...extra };
}

async function files(doc, proof) {
  const dir = await mkdtemp(join(tmpdir(), "lean-check-test-"));
  await writeFile(join(dir, "verdict.json"), JSON.stringify(doc));
  if (proof !== undefined) await writeFile(join(dir, "proof.lean"), proof);
  return { verdict: join(dir, "verdict.json"), proof: proof === undefined ? undefined : join(dir, "proof.lean") };
}

const stub = (session) => {
  const calls = [];
  return { calls, run: async (args) => (calls.push(args), session) };
};

async function rejects(promise, code, message) {
  await assert.rejects(promise, (error) => error.code === code && message.test(error.message));
}

test("canonical JSON sorts keys at every level and drops undefined", () => {
  assert.equal(canonical({ b: 1, a: [{ d: null, c: "x" }], e: undefined }), '{"a":[{"c":"x","d":null}],"b":1}');
});

test("a verdict stands only for its signer, as signed, in canonical form", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  assert.equal((await standing(s.text, s.signature, [account.address])).signer, account.address);
  assert.match((await standing(s.text, s.signature)).problem, /not a checker/);
  assert.match((await standing(s.text.replace("accepted", "rejected"), s.signature, [account.address])).problem, /not a checker/);
  const pretty = JSON.stringify(JSON.parse(s.text), null, 1);
  assert.match((await standing(pretty, await account.signMessage({ message: pretty }), [account.address])).problem, /canonical/);
  assert.match((await standing(s.text, "0x1234", [account.address])).problem, /65-byte/);
});

test("the committed test verdicts are the cases, signed by the checker cases.json names", async () => {
  for (const c of cases.cases) {
    const { verdict: text, signature } = JSON.parse(await readFile(new URL(`verdicts/${c.id}.json`, import.meta.url), "utf8"));
    const { verdict, problem } = await standing(text, signature, [cases.checker]);
    assert.equal(problem, undefined, c.id);
    assert.deepEqual(
      { decl: verdict.decl, commit: verdict.commit, kind: verdict.kind, proofSha256: verdict.proofSha256, outcome: verdict.outcome, claim: verdict.claim, stage: verdict.stage, axioms: verdict.axioms, answer: verdict.answer, reason: verdict.reason },
      { decl: c.decl, commit: COMMIT, kind: c.kind, proofSha256: c.proofSha256, outcome: c.outcome, claim: c.claim, stage: c.stage, axioms: c.axioms, answer: c.answer, reason: c.reason },
    );
    if (c.proof.startsWith("test/")) assert.equal(sha256(await readFile(new URL(`../${c.proof}`, import.meta.url))), c.proofSha256, c.id);
  }
});

test("a re-run that reaches the same decision agrees, with the axioms in any order", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  const { calls, run } = stub(accepted(PROOF, { axioms: [...AXIOMS].reverse(), seconds: 99, reason: "worded otherwise" }));
  const { code, report } = await recheck({ ...(await files({ verdict: s.text, signature: s.signature }, PROOF)), checkers: [account.address], native: true, run });
  assert.equal(code, AGREES);
  assert.deepEqual(report.differences, []);
  assert.deepEqual({ decl: calls[0].decl, kind: calls[0].kind, native: calls[0].native }, { decl: DECL, kind: "proof", native: true });
});

test("a re-run that decides otherwise does not agree, and names what differs", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  const rejected = { code: 1, verdict: { ...accepted(PROOF).verdict, accepted: false, stage: "axioms", axioms: [...AXIOMS, "sorryAx"], reason: "axioms: sorryAx" } };
  const { code, report } = await recheck({ ...(await files({ verdict: s.text, signature: s.signature }, PROOF)), checkers: [account.address], native: true, run: stub(rejected).run });
  assert.equal(code, DIFFERS);
  assert.deepEqual(report.differences, ["outcome", "stage", "axioms"]);
});

test("nothing is decided when the re-run is undecided, checks another file or another commit", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  const inputs = { ...(await files({ verdict: s.text, signature: s.signature }, PROOF)), checkers: [account.address], native: true };
  await rejects(recheck({ ...inputs, run: stub({ code: 2, reason: "the reference proof did not pass" }).run }), UNDECIDED, /could not decide/);
  await rejects(recheck({ ...inputs, run: stub(accepted("other")).run }), UNDECIDED, /another|SHA-256/);
  await rejects(recheck({ ...inputs, run: stub(accepted(PROOF, { upstream_commit: "f".repeat(40) })).run }), UNDECIDED, /pins/);
});

test("a verdict does not stand for another file, or with no signature", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  const { calls, run } = stub(accepted(PROOF));
  await rejects(recheck({ ...(await files({ verdict: s.text, signature: s.signature }, `${PROOF}\n`)), checkers: [account.address], run }), UNSOUND, /SHA-256/);
  await rejects(recheck({ ...(await files(JSON.parse(s.text), PROOF)), checkers: [account.address], run }), UNSOUND, /no signed verdict/);
  assert.equal(calls.length, 0);
});

test("a decision record gives the verdict and, unless it was served without the work, the file", async () => {
  const s = await signed(PROOF, accepted(PROOF));
  const oracle = { kind: "lean", outcome: "accepted", verdict: s.text, verdictSha256: s.sha256, signature: s.signature, checker: account.address };
  const fenced = { oracle, request: { state: JSON.stringify({ result: `\`\`\`lean\n${PROOF.trimEnd()}\n\`\`\`` }) } };
  const { code } = await recheck({ ...(await files(fenced)), checkers: [account.address], native: true, run: stub(accepted(PROOF)).run });
  assert.equal(code, AGREES);
  const withheld = { oracle, request: { state: JSON.stringify({ result: "(withheld)" }) } };
  await rejects(recheck({ ...(await files(withheld)), checkers: [account.address], run: stub(accepted(PROOF)).run }), UNDECIDED, /pass the proof file/);
});

test("the rules decide the sorry and axiom fixtures with no Lean installed, and a verdict saying otherwise does not agree", async () => {
  for (const id of ["sorry", "axiom"]) {
    const { code, report } = await recheck({ verdict: new URL(`verdicts/${id}.json`, import.meta.url).pathname, proof: fixture(`zelinsky-${id}`), checkers: [cases.checker], native: true });
    assert.equal(code, AGREES, id);
    assert.equal(report.rerun.reason, cases.cases.find((c) => c.id === id).reason);
  }
  const proof = await readFile(fixture("zelinsky-sorry"));
  const s = await signed(proof, accepted(proof));
  const { code, report } = await recheck({ ...(await files({ verdict: s.text, signature: s.signature }, proof)), checkers: [account.address], native: true });
  assert.equal(code, DIFFERS);
  assert.deepEqual(report.differences, ["outcome", "stage", "axioms"]);
});
