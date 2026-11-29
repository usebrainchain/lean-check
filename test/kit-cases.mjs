#!/usr/bin/env node
// The contract property cases in kit-cases/cases.json, each through host/run-kit-check.sh against an admitted kit:
//   node test/kit-cases.mjs <kit dir> [case id ...]
// Exit 1 when a case reaches another outcome or stage than expected.
import { spawnSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const [kitDir, ...only] = process.argv.slice(2);
if (!kitDir) {
  console.error("usage: node test/kit-cases.mjs <kit dir> [case id ...]");
  process.exit(2);
}
const { cases } = JSON.parse(await readFile(join(here, "kit-cases", "cases.json"), "utf8"));
let misses = 0;
for (const c of cases.filter((x) => !only.length || only.includes(x.id))) {
  const started = Date.now();
  const run = spawnSync(join(here, "..", "host", "run-kit-check.sh"), [kitDir, c.decl, join(here, "kit-cases", c.delivery), join(here, "kit-cases", "blobs")], { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
  const out = JSON.parse(run.stdout.trim().split("\n").at(-1) || "{}");
  const v = out.verdict ?? {};
  const outcome = out.code === 0 ? "accepted" : out.code === 1 ? "rejected" : "undecided";
  const ok = outcome === c.outcome && v.stage === c.stage;
  if (!ok) misses += 1;
  const seconds = ((Date.now() - started) / 1000).toFixed(1);
  console.log(`${ok ? "ok  " : "MISS"} ${c.id}: ${outcome} at ${v.stage} in ${seconds} s (check ${v.seconds} s)${v.axioms ? `, axioms ${v.axioms.join(", ")}` : ""}\n     ${String(v.reason).slice(0, 300)}`);
}
process.exit(misses ? 1 : 0);
