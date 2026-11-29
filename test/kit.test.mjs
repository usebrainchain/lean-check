import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { generatePrivateKey, privateKeyToAccount } from "viem/accounts";

import { checkCode, readCode } from "../host/chain.mjs";
import { canonical, kitCheckId, kitVerdictOf, sha256, signVerdict, standing } from "../host/verdict.mjs";

const root = new URL("..", import.meta.url).pathname;
const kit = JSON.parse(await readFile(new URL("../kits/stock/kit.json", import.meta.url), "utf8"));
const cases = JSON.parse(await readFile(new URL("kit-cases/cases.json", import.meta.url), "utf8"));
const account = privateKeyToAccount(generatePrivateKey());
const CODE = "0x" + "60".repeat(10);
const codeSha = sha256(Buffer.from(CODE.slice(2), "hex"));

/** A JSON-RPC node that answers from `answers`, keyed by method and, for eth_getCode, block. */
function node(answers) {
  const calls = [];
  const fetcher = async (_url, init) => {
    const { method, params } = JSON.parse(init.body);
    calls.push([method, ...params]);
    const key = method === "eth_getCode" ? `${method}:${params[1]}` : method;
    const answer = answers[key];
    const body = answer instanceof Error ? { jsonrpc: "2.0", id: 1, error: { code: -32000, message: answer.message } } : { jsonrpc: "2.0", id: 1, result: answer };
    return new Response(JSON.stringify(body), { status: 200 });
  };
  return { calls, fetcher };
}

const python = (code) => {
  const run = spawnSync("python3", ["-I", "-c", `import sys, json; sys.path.insert(0, ${JSON.stringify(`${root}kit`)}); import kit\n${code}`], { encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  return JSON.parse(run.stdout);
};

test("the kit's id is the same in kit.py and verdict.mjs", () => {
  const id = python(`print(json.dumps(kit.kit_id(json.load(open(${JSON.stringify(`${root}kits/stock/kit.json`)})))))`);
  assert.equal(id, sha256(Buffer.from(canonical(kit), "utf8")));
});

test("kit.py takes the Stock kit and refuses broken ones", () => {
  const problems = python(`
k = json.load(open(${JSON.stringify(`${root}kits/stock/kit.json`)}))
out = [kit.kit_problem(k)]
for change in ("k['contract']['codeSha256'] = 'zz'", "k['model']['patches'][0]['bytes'] = 9 * 1024 * 1024", "k['extra'] = 1",
               "del k['model']['tree']", "k['model']['repo'] = 'http://example.com/x.git'"):
    b = json.loads(json.dumps(k)); exec(change, {'k': b}); out.append(kit.kit_problem(b))
print(json.dumps(out))`);
  assert.equal(problems[0], null);
  assert.deepEqual(problems.slice(1).map((p) => typeof p === "string"), [true, true, true, true, true]);
});

test("a delivery is a Solution.lean, a fenced one, or a JSON delivery within the limits", () => {
  const out = python(`
def d(raw):
    try:
        r = kit.delivery_of(raw.encode())
        return {"patches": len(r["patches"]), "starts": r["solution"][:6]}
    except kit.Rejected as e:
        return {"stage": e.stage, "reason": e.reason}
sha = "ab" * 32
print(json.dumps([
  d("import BrainChainKit.Challenge\\n"),
  d("\`\`\`lean\\nimport BrainChainKit.Challenge\\n\`\`\`"),
  d(json.dumps({"delivery": 2, "solution": "import X\\n", "patches": [sha], "tree": "cd" * 20})),
  d(json.dumps({"delivery": 2, "solution": "import X\\n", "patches": [sha]})),
  d(json.dumps({"delivery": 2, "solution": "import X\\n", "patches": [sha, sha], "tree": "cd" * 20})),
  d(json.dumps({"delivery": 1, "solution": "x"})),
  d("x" * 100001),
]))`);
  assert.deepEqual(out.slice(0, 3).map((x) => x.patches), [0, 0, 1]);
  assert.equal(out[1].starts, "import");
  assert.match(out[3].reason, /tree/);
  assert.match(out[4].reason, /twice/);
  assert.match(out[5].reason, /"delivery": 2/);
  assert.match(out[6].reason, /over 100,000/);
});

test("the lint holds solutions and modules to check.py's rules, with a kit's imports", () => {
  const decl = "BrainChainKit.Stock.pause_requires_role";
  const out = python(`
decl = ${JSON.stringify(decl)}
sol = lambda body, first="import BrainChainKit.Challenge": f"{first}\\n\\ntheorem OMA.solution : type_of% @{decl} :=\\n  {body}\\n"
mod = lambda body: f"import Blanc.Lift.Stock.Pause\\n\\n{body}\\n"
cases = {
  "reference": kit.lint(open(${JSON.stringify(`${root}kits/stock/Reference.lean`)}).read(), decl, True),
  "other first import": kit.lint(sol("x", "import Blanc.Lift.Stock.Pause"), decl, True),
  "kit module": kit.lint(sol("x", "import BrainChainKit.Challenge\\nimport BrainChainKit.Other"), decl, True),
  "disproof": kit.lint(f"import BrainChainKit.Challenge\\n\\ntheorem OMA.disproof : ¬ (type_of% @{decl}) := x\\n", decl, True),
  "module": kit.lint(mod("theorem helper : True := trivial"), decl, False),
  "module sorry": kit.lint(mod("theorem helper : True := sorry"), decl, False),
  "module claim": kit.lint(mod(f"theorem OMA.solution : type_of% @{decl} := x"), decl, False),
  "module macro": kit.lint(mod("macro x:term : term => x"), decl, False),
}
print(json.dumps(cases))`);
  assert.deepEqual(out.reference.problems, []);
  assert.equal(out.reference.kind, "proof");
  assert.match(out["other first import"].problems[0], /must start with import BrainChainKit\.Challenge/);
  assert.match(out["kit module"].problems.join(), /only BrainChainKit\.Challenge/);
  assert.equal(out.disproof.kind, "refutation");
  assert.deepEqual(out.module.problems, []);
  assert.match(out["module sorry"].problems.join(), /sorry is not allowed/);
  assert.match(out["module claim"].problems.join(), /may not declare OMA\.solution/);
  assert.match(out["module macro"].problems.join(), /macro is not allowed/);
});

test("the cases' deliveries name their patches, and every patch is in the blobs by its SHA-256", async () => {
  for (const c of cases.cases) {
    if (!c.delivery.endsWith(".json")) continue;
    const delivery = JSON.parse(await readFile(new URL(`kit-cases/${c.delivery}`, import.meta.url), "utf8"));
    for (const patch of delivery.patches) assert.equal(sha256(await readFile(new URL(`kit-cases/blobs/${patch}`, import.meta.url))), patch);
  }
});

test("the chain read: the pinned block, the latest block when the node keeps no state that old, and other bytes", async () => {
  const contract = { ...kit.contract, codeSha256: codeSha, codeBytes: 10, block: 100 };
  const pinned = node({ eth_chainId: "0x1237", "eth_getCode:0x64": CODE });
  assert.deepEqual(await readCode(contract, { rpc: "https://rpc", fetch: pinned.fetcher }), { chainId: 4663, address: contract.address, block: 100, readAt: 100, codeSha256: codeSha, codeBytes: 10 });

  const pruned = node({ eth_chainId: "0x1237", "eth_getCode:0x64": new Error("historical state 1234 is not available"), eth_blockNumber: "0xc8", "eth_getCode:0xc8": CODE });
  const later = await checkCode({ contract }, { rpc: "https://rpc", fetch: pruned.fetcher });
  assert.equal(later.read.readAt, 200);
  assert.equal(later.matches, true);

  const other = node({ eth_chainId: "0x1237", "eth_getCode:0x64": "0x6080" });
  assert.equal((await checkCode({ contract }, { rpc: "https://rpc", fetch: other.fetcher })).matches, false);

  const wrongChain = node({ eth_chainId: "0x1" });
  assert.match((await readCode(contract, { rpc: "https://rpc", fetch: wrongChain.fetcher })).problem, /chain 1, not 4663/);

  const down = node({ eth_chainId: "0x1237", "eth_getCode:0x64": new Error("rate limited") });
  assert.match((await readCode(contract, { rpc: "https://rpc", fetch: down.fetcher })).problem, /rate limited/);
});

test("a contract property verdict binds the kit, the delivery and the chain read, and stands as version 2", async () => {
  const delivery = Buffer.from("import BrainChainKit.Challenge\n");
  const request = { task: `0x${"ab".repeat(32)}`, kit: sha256(Buffer.from(canonical(kit))), decl: "BrainChainKit.Stock.pause_requires_role", deliverySha256: sha256(delivery) };
  const session = { code: 0, verdict: { accepted: true, kind: "proof", stage: "done", reason: "accepted", axioms: ["propext"], seconds: 9, sha256: request.deliverySha256, kit: request.kit, code_sha256: kit.contract.codeSha256, patches: [], tree: null, modules: [] } };
  const chain = { readAt: 125852958, codeSha256: kit.contract.codeSha256 };
  const meta = { contract: kit.contract, image: "sha256:feed", lean: "v4.35.0", checker: account.address, checkedAt: "2026-11-29T00:00:00.000Z" };
  const built = kitVerdictOf(request, session, chain, meta);
  assert.equal(built.verdict.version, 2);
  assert.equal(built.verdict.kind, "contract");
  const signed = await signVerdict(account, built.verdict);
  const stood = await standing(signed.text, signed.signature, [account.address]);
  assert.equal(stood.verdict.deliverySha256, request.deliverySha256);
  assert.equal(stood.verdict.chain.readAt, 125852958);

  assert.match(kitVerdictOf(request, session, { ...chain, codeSha256: "00".repeat(32) }, meta).problem, /chain holds bytes/);
  assert.match(kitVerdictOf(request, { ...session, verdict: { ...session.verdict, code_sha256: "11".repeat(32) } }, chain, meta).problem, /model certifies/);
  assert.match(kitVerdictOf({ ...request, kit: "22".repeat(32) }, session, chain, meta).problem, /ran kit/);
  const rejected = kitVerdictOf(request, { code: 1, verdict: { ...session.verdict, accepted: false, stage: "patches", code_sha256: null } }, chain, meta);
  assert.equal(rejected.verdict.outcome, "rejected");

  const loose = { ...built.verdict, kit: "not a hash" };
  const resigned = await signVerdict(account, loose);
  assert.match((await standing(resigned.text, resigned.signature, [account.address])).problem, /contract property/);
  assert.notEqual(kitCheckId(request), kitCheckId({ ...request, decl: "BrainChainKit.Stock.supply" }));
});
