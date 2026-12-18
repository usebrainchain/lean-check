#!/usr/bin/env node
// Re-checks a signed verdict from its pins. The signature must recover to a checker BrainChain publishes, the file
// must be the one the verdict names, and a fresh check of that file against the same pinned statement must reach the
// same decision: outcome, claim, stage, axioms and answer.
import { spawn, spawnSync } from "node:child_process";
import { realpathSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { canonical, CHECKERS, KIT_VERDICT_VERSION, sha256, standing } from "./verdict.mjs";

const ROOT = dirname(dirname(fileURLToPath(import.meta.url)));
// Left to Solve (lefttosolve2/open-math-agents), addressed by id so that a rename cannot point it elsewhere.
const BOARD = "https://api.github.com/repositories/1471973920";
// The same repository over git, for when GitHub throttles its contents API. The file is still held to the verdict's
// proofSha256, so the name matters less here.
const BOARD_GIT = "https://github.com/lefttosolve2/open-math-agents";
const MAX_INPUT = 4 * 1024 * 1024;
const MAX_OUTPUT = 1024 * 1024;
// A delivered result is the Lean file, or one ```lean fence holding it: the rule BrainChain applies to deliveries.
const WHOLE_FENCE = /^```(?:lean4?)?[^\S\n]*\n([\s\S]*?)\n?```$/i;
const FIELDS = ["outcome", "claim", "stage", "axioms", "answer"];

export const AGREES = 0;
export const DIFFERS = 1;
export const UNDECIDED = 2;
export const UNSOUND = 3;

const USAGE = `usage: host/recheck.mjs [--native | --image <image>] [--checker <address>] [--timeout <seconds>] [--verify-only]
                         [--kit <admitted kit dir> [--blobs <patches dir>]] <verdict> [<proof>]

  <verdict>  a decision record, its oracle, or the check's answer: a JSON file, an https URL, or the JSON itself
  <proof>    the Lean file the verdict names: a file, an https URL, or pr:<n> for a Left to Solve pull request;
             read from the decision record when left out. For a contract property verdict (version 2), the delivery,
             re-checked against the kit in --kit, with its patches in --blobs
  --timeout  seconds per Lean run: 1800 (the default) for tasks posted from release 19 on, 1200 for tasks posted before

Exit 0 the re-run agrees with the verdict, 1 it does not, 2 nothing was decided (the re-run could not decide, or an
input could not be read), 3 the verdict does not stand (signature, checker, form, or the file is not the one it names).`;

class Exit extends Error {
  constructor(code, message) {
    super(message);
    this.code = code;
  }
}

const parse = (text) => {
  try {
    return JSON.parse(text);
  } catch {
    return undefined;
  }
};

export function proofOf(result) {
  const fenced = WHOLE_FENCE.exec(result.trim())?.[1];
  return fenced !== undefined && !fenced.includes("```") ? `${fenced}\n` : result;
}

async function get(url, raw = false) {
  const headers = { "user-agent": "lean-check" };
  if (url.startsWith(`${BOARD}/`)) {
    headers.accept = raw ? "application/vnd.github.raw+json" : "application/vnd.github+json";
    if (process.env.GITHUB_TOKEN) headers.authorization = `Bearer ${process.env.GITHUB_TOKEN}`;
  }
  let response;
  for (const wait of [5_000, 20_000, 0]) {
    try {
      response = await fetch(url, { headers, signal: AbortSignal.timeout(60_000) });
    } catch (error) {
      throw new Exit(UNDECIDED, `could not fetch ${url}: ${error.cause?.message ?? error.message}`);
    }
    if (response.status !== 429 && response.status < 500) break;
    if (wait) await new Promise((resolve) => setTimeout(resolve, wait));
  }
  if (!response.ok) throw new Exit(UNDECIDED, `${url} answered ${response.status}`);
  const bytes = Buffer.from(await response.arrayBuffer());
  if (bytes.length > MAX_INPUT) throw new Exit(UNDECIDED, `${url} is larger than ${MAX_INPUT} bytes`);
  return bytes;
}

async function read(source, what) {
  if (source.startsWith("https://")) return get(source);
  try {
    return await readFile(source);
  } catch (error) {
    throw new Exit(UNDECIDED, `cannot read the ${what} ${source}: ${error.code ?? error.message}`);
  }
}

async function fromBoard(pr, decl) {
  const path = `proofs/${decl}.lean`;
  let pull;
  try {
    pull = parse(await get(`${BOARD}/pulls/${pr}`));
  } catch (error) {
    if (!(error instanceof Exit)) throw error;
    // The file is held to the verdict's proofSha256 either way; only the merge check is lost.
    console.error(`${error.message}; reading pull request ${pr}'s head over git instead`);
    return fromGit(`refs/pull/${pr}/head`, path, error.message);
  }
  if (!pull?.merged || !pull.merge_commit_sha) throw new Exit(UNDECIDED, `Left to Solve pull request ${pr} is not merged`);
  try {
    return await get(`${BOARD}/contents/proofs/${encodeURIComponent(decl)}.lean?ref=${pull.merge_commit_sha}`, true);
  } catch (error) {
    if (!(error instanceof Exit)) throw error;
    return fromGit(pull.merge_commit_sha, path, error.message);
  }
}

async function fromGit(ref, path, why) {
  const dir = await mkdtemp(join(tmpdir(), "lean-check-board-"));
  const git = (...args) => spawnSync("git", ["-C", dir, ...args], { maxBuffer: MAX_INPUT + 1, timeout: 300_000 });
  try {
    if (git("init", "-q").status !== 0 || git("fetch", "-q", "--depth", "1", "--filter=blob:none", BOARD_GIT, ref).status !== 0) {
      throw new Exit(UNDECIDED, `${why}, and git could not fetch ${ref} either`);
    }
    const shown = git("show", `FETCH_HEAD:${path}`);
    if (shown.status !== 0) throw new Exit(UNDECIDED, `${why}, and ${ref} holds no ${path}`);
    if (shown.stdout.length > MAX_INPUT) throw new Exit(UNDECIDED, `${path} is larger than ${MAX_INPUT} bytes`);
    return shown.stdout;
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}

/** The signed verdict a document holds, and the delivered result when it is a decision record. */
function signedOf(doc) {
  const signed = doc?.oracle ?? doc;
  if (typeof signed?.verdict !== "string" || typeof signed.signature !== "string") {
    throw new Exit(UNSOUND, "the input holds no signed verdict: a decision record with an oracle, or { verdict, signature }");
  }
  const result = doc.oracle ? parse(doc.request?.state ?? "")?.result : undefined;
  return { text: signed.verdict, signature: signed.signature, result: typeof result === "string" ? result : undefined };
}

function imageFor(commit) {
  const tag = `lean-check:${commit.slice(0, 12)}`;
  if (spawnSync("docker", ["image", "inspect", tag], { stdio: "ignore" }).status === 0) return tag;
  console.error(`building ${tag} for formal-conjectures ${commit}; the first build takes about an hour and 30 GB of disk`);
  const built = spawnSync("docker", ["build", "--build-arg", `FC_COMMIT=${commit}`, "-t", tag, join(ROOT, "image")], { stdio: ["ignore", 2, 2] });
  if (built.error) throw new Exit(UNDECIDED, `docker is not available: ${built.error.message}`);
  if (built.status !== 0) throw new Exit(UNDECIDED, `the image for ${commit} did not build`);
  return tag;
}

/** One session, in a fresh container (host/run-check.sh) or on this machine: its { code, verdict } or { code: 2, reason }. */
export function runSession({ native, image, decl, kind, proofPath, timeout }) {
  const [command, args] = native
    ? ["python3", ["-I", join(ROOT, "image", "session.py"), "--decl", decl, "--kind", kind, "--timeout", String(timeout), proofPath]]
    : [join(ROOT, "host", "run-check.sh"), [image, decl, kind, proofPath, String(timeout)]];
  return new Promise((resolve) => {
    const child = spawn(command, args, { stdio: ["ignore", "pipe", "inherit"] });
    let stdout = "";
    child.stdout.on("data", (chunk) => (stdout = (stdout + chunk).slice(-MAX_OUTPUT)));
    child.on("error", (error) => resolve({ code: 2, reason: `the check could not start: ${error.message}` }));
    child.on("close", (code, signal) => {
      const session = parse(stdout.trim().split("\n").at(-1) ?? "");
      if ((code === 0 || code === 1) && session?.code === code && session.verdict) return resolve(session);
      if (code === 2 && session?.verdict) return resolve({ code: 2, reason: String(session.verdict.reason ?? "undecided") });
      resolve({ code: 2, reason: code === 137 ? "the check was killed (memory cap?)" : `the check exited ${code ?? signal}` });
    });
  });
}

const sorted = (axioms) => (Array.isArray(axioms) ? [...axioms].sort() : null);

/** One contract property session (host/run-kit-check.sh), read like runSession's. */
export function runKitSession({ kitDir, decl, deliveryPath, blobs, timeout }) {
  return new Promise((resolve) => {
    const child = spawn(join(ROOT, "host", "run-kit-check.sh"), [kitDir, decl, deliveryPath, blobs ?? "", String(timeout)], { stdio: ["ignore", "pipe", "inherit"] });
    let stdout = "";
    child.stdout.on("data", (chunk) => (stdout = (stdout + chunk).slice(-MAX_OUTPUT)));
    child.on("error", (error) => resolve({ code: 2, reason: `the check could not start: ${error.message}` }));
    child.on("close", (code) => {
      const session = parse(stdout.trim().split("\n").at(-1) ?? "");
      if ((code === 0 || code === 1) && session?.code === code && session.verdict) return resolve(session);
      resolve({ code: 2, reason: String(session?.verdict?.reason ?? `the check exited ${code}`) });
    });
  });
}

async function recheckKit({ verdict, signer, signed, proofSource, kitDir, blobs, verifyOnly, timeout, runKit }) {
  const pins = { kit: verdict.kit, decl: verdict.decl, kind: verdict.kind, deliverySha256: verdict.deliverySha256, task: verdict.task, contract: verdict.contract, checker: signer };
  const delivery = proofSource !== undefined ? await read(proofSource, "delivery") : signed.result === undefined ? undefined : Buffer.from(signed.result, "utf8");
  if (!delivery) throw new Exit(UNDECIDED, "the input does not hold the delivery the verdict names; pass it as the second argument");
  if (sha256(delivery) !== verdict.deliverySha256) throw new Exit(UNSOUND, `the delivery's SHA-256 is ${sha256(delivery)}, and the verdict names ${verdict.deliverySha256}`);
  if (verifyOnly) return { code: AGREES, report: { stands: true, ...pins, outcome: verdict.outcome } };
  if (!kitDir) throw new Exit(UNDECIDED, "a contract property verdict is re-checked against an admitted kit: pass --kit <dir> (host/admit-kit.sh)");
  const held = sha256(Buffer.from(canonical(JSON.parse(await readFile(join(kitDir, "kit.json"), "utf8"))), "utf8"));
  if (held !== verdict.kit) throw new Exit(UNDECIDED, `${kitDir} holds kit ${held}, and the verdict names ${verdict.kit}`);
  const work = await mkdtemp(join(ROOT, ".recheck-"));
  let session;
  try {
    const deliveryPath = join(work, "delivery");
    await writeFile(deliveryPath, delivery);
    session = await runKit({ kitDir, decl: verdict.decl, deliveryPath, blobs, timeout });
  } finally {
    await rm(work, { recursive: true, force: true });
  }
  if (session.code === 2) throw new Exit(UNDECIDED, `the re-run could not decide: ${session.reason}`);
  const v = session.verdict;
  const before = { outcome: verdict.outcome, claim: verdict.claim ?? null, stage: verdict.stage ?? null, axioms: sorted(verdict.axioms), answer: null };
  const after = { outcome: session.code === 0 ? "accepted" : "rejected", claim: v.kind ?? null, stage: v.stage ?? null, axioms: sorted(v.axioms), answer: null };
  const differences = FIELDS.filter((field) => canonical(before[field]) !== canonical(after[field]));
  return {
    code: differences.length ? DIFFERS : AGREES,
    report: { agrees: !differences.length, ...pins, differences, signed: { ...before, reason: verdict.reason }, rerun: { ...after, reason: String(v.reason ?? ""), seconds: v.seconds ?? null } },
  };
}

export async function recheck({ verdict: verdictSource, proof: proofSource, checkers = CHECKERS, verifyOnly = false, native = false, image, timeout = 1800, run = runSession, kit: kitDir, blobs, runKit = runKitSession }) {
  const doc = parse(verdictSource.trimStart().startsWith("{") ? verdictSource : (await read(verdictSource, "verdict")).toString("utf8"));
  const signed = signedOf(doc);
  const { verdict, signer, problem } = await standing(signed.text, signed.signature, checkers);
  if (problem) throw new Exit(UNSOUND, problem);
  if (verdict.version === KIT_VERDICT_VERSION) return recheckKit({ verdict, signer, signed, proofSource, kitDir, blobs, verifyOnly, timeout, runKit });
  const pins = { decl: verdict.decl, commit: verdict.commit, kind: verdict.kind, proofSha256: verdict.proofSha256, task: verdict.task, checker: signer };

  let proof;
  if (proofSource !== undefined) {
    const pr = /^pr:(\d+)$/.exec(proofSource);
    proof = pr ? await fromBoard(Number(pr[1]), verdict.decl) : await read(proofSource, "proof file");
    if (sha256(proof) !== verdict.proofSha256) throw new Exit(UNSOUND, `the file's SHA-256 is ${sha256(proof)}, and the verdict names ${verdict.proofSha256}`);
  } else {
    proof = signed.result === undefined ? undefined : Buffer.from(proofOf(signed.result), "utf8");
    if (!proof || sha256(proof) !== verdict.proofSha256) throw new Exit(UNDECIDED, "the input does not hold the file the verdict names; pass the proof file as the second argument");
  }
  if (verifyOnly) return { code: AGREES, report: { stands: true, ...pins, outcome: verdict.outcome } };

  const work = await mkdtemp(join(ROOT, ".recheck-"));
  let session;
  try {
    const proofPath = join(work, "proof.lean");
    await writeFile(proofPath, proof);
    session = await run({ native, image: native ? undefined : (image ?? imageFor(verdict.commit)), decl: verdict.decl, kind: verdict.kind, proofPath, timeout });
  } finally {
    await rm(work, { recursive: true, force: true });
  }
  if (session.code === 2) throw new Exit(UNDECIDED, `the re-run could not decide: ${session.reason}`);
  const v = session.verdict;
  if (v.sha256 !== verdict.proofSha256) throw new Exit(UNDECIDED, `the re-run checked a file with SHA-256 ${v.sha256}`);
  // A file the rules reject never reaches formal-conjectures, so only a compiled check names the commit it ran on.
  if (v.upstream_commit ? v.upstream_commit !== verdict.commit : session.code === 0) {
    throw new Exit(UNDECIDED, `the re-run used formal-conjectures ${v.upstream_commit}, and the verdict pins ${verdict.commit}`);
  }

  const before = { outcome: verdict.outcome, claim: verdict.claim ?? null, stage: verdict.stage ?? null, axioms: sorted(verdict.axioms), answer: verdict.answer ?? null };
  const after = { outcome: session.code === 0 ? "accepted" : "rejected", claim: v.kind ?? null, stage: v.stage ?? null, axioms: sorted(v.axioms), answer: v.answer ?? null };
  const differences = FIELDS.filter((field) => canonical(before[field]) !== canonical(after[field]));
  return {
    code: differences.length ? DIFFERS : AGREES,
    report: { agrees: !differences.length, ...pins, differences, signed: { ...before, reason: verdict.reason }, rerun: { ...after, reason: String(v.reason ?? ""), seconds: v.seconds ?? null } },
  };
}

function summary({ code, report }) {
  const where = report.kit ? `the kit ${report.kit.slice(0, 12)}` : `formal-conjectures ${report.commit.slice(0, 8)}`;
  if (report.stands) return `the verdict stands: ${report.outcome}, signed by ${report.checker}, for ${report.decl} at ${where}`;
  const { outcome, stage, axioms } = report.rerun;
  const decided = `${outcome} at ${stage}${axioms ? `, axioms ${axioms.join(", ") || "none"}` : ""}`;
  if (code === AGREES) return `agrees: ${decided} (${report.decl} at ${where})`;
  return `does not agree: ${report.differences.map((field) => `${field} ${JSON.stringify(report.signed[field])} signed, ${JSON.stringify(report.rerun[field])} re-run`).join("; ")}`;
}

async function main() {
  let parsed;
  try {
    parsed = parseArgs({
      allowPositionals: true,
      options: {
        native: { type: "boolean" },
        image: { type: "string" },
        checker: { type: "string", multiple: true },
        timeout: { type: "string" },
        "verify-only": { type: "boolean" },
        kit: { type: "string" },
        blobs: { type: "string" },
        help: { type: "boolean", short: "h" },
      },
    });
  } catch (error) {
    console.error(`${error.message}\n\n${USAGE}`);
    return UNDECIDED;
  }
  const { values, positionals } = parsed;
  if (values.help) {
    console.log(USAGE);
    return AGREES;
  }
  const timeout = Number(values.timeout ?? 1800);
  if (positionals.length < 1 || positionals.length > 2 || (values.native && values.image) || !Number.isInteger(timeout) || timeout <= 0) {
    console.error(USAGE);
    return UNDECIDED;
  }
  try {
    const result = await recheck({
      verdict: positionals[0],
      proof: positionals[1],
      checkers: values.checker ?? CHECKERS,
      verifyOnly: values["verify-only"] ?? false,
      native: values.native ?? false,
      image: values.image,
      timeout,
      kit: values.kit,
      blobs: values.blobs,
    });
    console.log(JSON.stringify(result.report, null, 2));
    console.error(summary(result));
    return result.code;
  } catch (error) {
    if (!(error instanceof Exit)) throw error;
    console.log(JSON.stringify({ agrees: false, error: error.message }, null, 2));
    console.error(error.message);
    return error.code;
  }
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) process.exitCode = await main();
