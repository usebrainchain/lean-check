// The verdict a check ends in: canonical JSON (keys sorted, no spaces), signed as an EIP-191 message with the
// checker's key. Anyone can recover the signer from the text and the signature alone, and the text names everything
// the verdict binds: the task, the pinned statement, the proof's SHA-256 and the image that ran.
import { createHash } from "node:crypto";

import { recoverMessageAddress } from "viem";

export const VERDICT_VERSION = 1;
/** Contract property verdicts: the statement is a theorem of a kit's Challenge.lean about a contract's bytes. */
export const KIT_VERDICT_VERSION = 2;
export const KINDS = ["proof", "disproof", "either"];
export const MAX_PROOF_BYTES = 100_000;
export const MAX_DELIVERY_BYTES = 100_000;
/** The keys whose verdicts BrainChain stands behind: the lean-check service's, which only that service holds. */
export const CHECKERS = ["0xf4Dce863d7E45F14b554d4C393F04a8b02793f6A"];

export const sha256 = (bytes) => createHash("sha256").update(bytes).digest("hex");

export function canonical(value) {
  if (Array.isArray(value)) return `[${value.map(canonical).join(",")}]`;
  if (value !== null && typeof value === "object") {
    return `{${Object.keys(value)
      .filter((key) => value[key] !== undefined)
      .sort()
      .map((key) => `${JSON.stringify(key)}:${canonical(value[key])}`)
      .join(",")}}`;
  }
  return JSON.stringify(value);
}

/** The id of a check: the same request is the same check, however often it is sent. */
export const checkId = (request) => sha256(canonical({ commit: request.commit, decl: request.decl, kind: request.kind, proofSha256: request.proofSha256, task: request.task }));

/**
 * The verdict document for a session that decided (code 0 or 1), or why it cannot stand as one. A session whose
 * verdict names another file or another upstream commit decided nothing about this request.
 */
export function verdictOf(request, session, meta) {
  const v = session.verdict ?? {};
  if (v.sha256 !== request.proofSha256) return { problem: `the session checked a file with SHA-256 ${v.sha256}, not ${request.proofSha256}` };
  if (session.code === 0 && v.upstream_commit !== request.commit) return { problem: `the image holds formal-conjectures ${v.upstream_commit}, not ${request.commit}` };
  if (session.code === 0 && v.accepted !== true) return { problem: "the session exited 0 without accepting" };
  return {
    verdict: {
      version: VERDICT_VERSION,
      task: request.task,
      decl: request.decl,
      commit: request.commit,
      kind: request.kind,
      proofSha256: request.proofSha256,
      outcome: session.code === 0 ? "accepted" : "rejected",
      claim: v.kind ?? null,
      reason: String(v.reason ?? ""),
      stage: v.stage ?? null,
      axioms: v.axioms ?? null,
      answer: v.answer ?? null,
      seconds: v.seconds ?? null,
      ...(v.reference ? { reference: v.reference } : {}),
      image: meta.image,
      lean: meta.lean,
      checker: meta.checker,
      checkedAt: meta.checkedAt,
    },
  };
}

export const kitCheckId = (request) => sha256(canonical({ decl: request.decl, deliverySha256: request.deliverySha256, kind: "contract", kit: request.kit, task: request.task }));

/**
 * The verdict for a contract property session (kit/kit.py) that decided, or why it cannot stand as one. `chain` is the
 * code read from the chain for this check (host/chain.mjs), which must be the kit's bytes before anything is accepted.
 */
export function kitVerdictOf(request, session, chain, meta) {
  const v = session.verdict ?? {};
  if (v.sha256 !== request.deliverySha256) return { problem: `the session checked a delivery with SHA-256 ${v.sha256}, not ${request.deliverySha256}` };
  if (v.kit !== request.kit) return { problem: `the session ran kit ${v.kit}, not ${request.kit}` };
  if (session.code === 0 && v.accepted !== true) return { problem: "the session exited 0 without accepting" };
  if (session.code === 0 && v.code_sha256 !== meta.contract.codeSha256) return { problem: `the session's model certifies bytes with SHA-256 ${v.code_sha256}, not the kit's` };
  if (chain?.codeSha256 !== meta.contract.codeSha256) return { problem: `the chain holds bytes with SHA-256 ${chain?.codeSha256}, not the kit's ${meta.contract.codeSha256}` };
  return {
    verdict: {
      version: KIT_VERDICT_VERSION,
      task: request.task,
      kit: request.kit,
      decl: request.decl,
      kind: "contract",
      deliverySha256: request.deliverySha256,
      contract: meta.contract,
      chain: { readAt: chain.readAt, codeSha256: chain.codeSha256 },
      solutionSha256: v.solution_sha256 ?? null,
      patches: v.patches ?? [],
      tree: v.tree ?? null,
      modules: v.modules ?? [],
      outcome: session.code === 0 ? "accepted" : "rejected",
      claim: v.kind ?? null,
      reason: String(v.reason ?? ""),
      stage: v.stage ?? null,
      axioms: v.axioms ?? null,
      seconds: v.seconds ?? null,
      ...(v.reference ? { reference: v.reference } : {}),
      image: meta.image,
      lean: meta.lean,
      checker: meta.checker,
      checkedAt: meta.checkedAt,
    },
  };
}

export async function signVerdict(account, verdict) {
  const text = canonical(verdict);
  return { text, sha256: sha256(Buffer.from(text, "utf8")), signature: await account.signMessage({ message: text }) };
}

const same = (a, b) => typeof a === "string" && typeof b === "string" && a.toLowerCase() === b.toLowerCase();

/**
 * The verdict a signed text stands for, or why it does not stand: the signature must recover to one of `checkers`,
 * the text must be a version 1 or 2 verdict in canonical form, and it must name the key that signed it.
 */
export async function standing(text, signature, checkers = CHECKERS) {
  if (typeof text !== "string" || typeof signature !== "string" || !/^0x[0-9a-f]{130}$/i.test(signature)) return { problem: "a signed verdict is its text and a 65-byte hex signature" };
  let signer;
  try {
    signer = await recoverMessageAddress({ message: text, signature });
  } catch {
    return { problem: "the signature is not an EIP-191 signature of the verdict" };
  }
  if (!checkers.some((key) => same(key, signer))) return { problem: `the verdict is signed by ${signer}, which is not a checker (${checkers.join(", ")})` };
  let verdict;
  try {
    verdict = JSON.parse(text);
  } catch {
    return { problem: "the verdict is not JSON" };
  }
  if (verdict === null || typeof verdict !== "object" || ![VERDICT_VERSION, KIT_VERDICT_VERSION].includes(verdict.version)) return { problem: `the verdict is not a version ${VERDICT_VERSION} or ${KIT_VERDICT_VERSION} verdict` };
  if (canonical(verdict) !== text) return { problem: "the verdict is not in canonical form" };
  if (!same(verdict.checker, signer)) return { problem: `the verdict names the checker ${verdict.checker}, and ${signer} signed it` };
  if (verdict.outcome !== "accepted" && verdict.outcome !== "rejected") return { problem: "the verdict's outcome is neither accepted nor rejected" };
  if (verdict.version === KIT_VERDICT_VERSION) {
    const c = verdict.contract;
    if (verdict.kind !== "contract" || !/^[0-9a-f]{64}$/.test(verdict.kit) || !/^[0-9a-f]{64}$/.test(verdict.deliverySha256) || typeof verdict.decl !== "string"
      || c === null || typeof c !== "object" || !Number.isInteger(c.chainId) || typeof c.address !== "string" || !/^[0-9a-f]{64}$/.test(c.codeSha256)) {
      return { problem: "the verdict does not pin a contract property: kit, decl, the contract and the delivery's SHA-256" };
    }
  } else if (!KINDS.includes(verdict.kind) || !/^[0-9a-f]{40}$/.test(verdict.commit) || !/^[0-9a-f]{64}$/.test(verdict.proofSha256) || typeof verdict.decl !== "string") {
    return { problem: "the verdict does not pin a statement: decl, a full commit, a kind and the proof's SHA-256" };
  }
  return { verdict, signer };
}
