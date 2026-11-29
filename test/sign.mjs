// Signs the test cases' verdicts the way the service signs a check (verdictOf, then signVerdict), with a key made
// for the run and then dropped: test/verdicts/<id>.json and the checker address in cases.json. Run it again after
// changing a case; the new key replaces the old one.
import { readFile, writeFile } from "node:fs/promises";

import { generatePrivateKey, privateKeyToAccount } from "viem/accounts";

import { sha256, signVerdict, verdictOf } from "../host/verdict.mjs";

const path = new URL("cases.json", import.meta.url);
const cases = JSON.parse(await readFile(path, "utf8"));
const account = privateKeyToAccount(generatePrivateKey());

for (const c of cases.cases) {
  const request = { task: `0x${sha256(`lean-check test ${c.id}`)}`, decl: c.decl, commit: cases.commit, kind: c.kind, proofSha256: c.proofSha256 };
  const session = {
    code: c.outcome === "accepted" ? 0 : 1,
    verdict: {
      accepted: c.outcome === "accepted",
      kind: c.claim,
      reason: c.reason,
      stage: c.stage,
      axioms: c.axioms,
      answer: c.answer,
      seconds: null,
      sha256: c.proofSha256,
      upstream_commit: c.stage === "lint" || c.stage === "claim" ? null : cases.commit,
    },
  };
  const { verdict, problem } = verdictOf(request, session, { image: null, lean: cases.lean, checker: account.address, checkedAt: "2026-11-29T00:00:00.000Z" });
  if (problem) throw new Error(`${c.id}: ${problem}`);
  const signed = await signVerdict(account, verdict);
  await writeFile(new URL(`verdicts/${c.id}.json`, import.meta.url), `${JSON.stringify({ verdict: signed.text, signature: signed.signature, checker: account.address }, null, 2)}\n`);
}
cases.checker = account.address;
await writeFile(path, `${JSON.stringify(cases, null, 2)}\n`);
console.log(`signed ${cases.cases.length} verdicts as ${account.address}`);
