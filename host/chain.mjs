#!/usr/bin/env node
// The chain half of a contract property check: the contract's runtime code, read with eth_getCode, must hash to the
// SHA-256 the kit pins. It reads at the kit's block; a node that keeps no state that old (most non-archive nodes keep
// a few thousand blocks) is asked at its latest block instead, and the read names the block it used. Read-only: the
// only calls are eth_chainId, eth_blockNumber and eth_getCode.
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

export const RPC = { 4663: "https://rpc.mainnet.chain.robinhood.com" };
const STATE_GONE = /historical state|missing trie node|header not found|state.*not available|pruned/i;

class RpcError extends Error {}

async function call(url, method, params, fetcher) {
  let response;
  try {
    response = await fetcher(url, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
      signal: AbortSignal.timeout(30_000),
    });
  } catch (error) {
    throw new RpcError(`${method}: ${error.cause?.message ?? error.message}`);
  }
  const body = await response.json().catch(() => undefined);
  if (body?.error) throw new RpcError(`${method}: ${body.error.message ?? JSON.stringify(body.error)}`);
  if (!response.ok || typeof body?.result !== "string") throw new RpcError(`${method}: HTTP ${response.status}`);
  return body.result;
}

/**
 * The code at `address`, at `block` or, when the node keeps no state that old, at its latest block:
 * { chainId, address, block, readAt, codeSha256, codeBytes }, or { problem } when it cannot be read.
 */
export async function readCode({ chainId, address, block }, { rpc = RPC[chainId], fetch: fetcher = fetch } = {}) {
  if (!rpc) return { problem: `no RPC for chain ${chainId}; set RPC_URL` };
  try {
    const seen = Number.parseInt(await call(rpc, "eth_chainId", [], fetcher), 16);
    if (seen !== chainId) return { problem: `the RPC serves chain ${seen}, not ${chainId}` };
    let readAt = block;
    let hex;
    try {
      hex = await call(rpc, "eth_getCode", [address, `0x${block.toString(16)}`], fetcher);
    } catch (error) {
      if (!(error instanceof RpcError) || !STATE_GONE.test(error.message)) throw error;
      readAt = Number.parseInt(await call(rpc, "eth_blockNumber", [], fetcher), 16);
      if (!(readAt >= block)) return { problem: `the node is at block ${readAt}, before the kit's ${block}` };
      hex = await call(rpc, "eth_getCode", [address, `0x${readAt.toString(16)}`], fetcher);
    }
    if (!/^0x([0-9a-f]{2})*$/i.test(hex)) return { problem: "eth_getCode did not return hex bytes" };
    const bytes = Buffer.from(hex.slice(2), "hex");
    return { chainId, address, block, readAt, codeSha256: createHash("sha256").update(bytes).digest("hex"), codeBytes: bytes.length };
  } catch (error) {
    if (error instanceof RpcError) return { problem: error.message };
    throw error;
  }
}

/** The read, and whether it is the kit's code: { read, matches }, or { problem }. */
export async function checkCode(kit, options) {
  const read = await readCode(kit.contract, options);
  if (read.problem) return read;
  return { read, matches: read.codeSha256 === kit.contract.codeSha256 && read.codeBytes === kit.contract.codeBytes };
}

async function main() {
  const [path] = process.argv.slice(2);
  if (!path) {
    console.error("usage: host/chain.mjs <kit.json>    (RPC_URL overrides the chain's default RPC)\nexit 0 the chain holds the kit's bytes, 1 it holds others, 2 it could not be read");
    return 2;
  }
  const kit = JSON.parse(await readFile(path, "utf8"));
  const result = await checkCode(kit, { rpc: process.env.RPC_URL || RPC[kit.contract?.chainId] });
  console.log(JSON.stringify(result.read ?? result));
  if (result.problem) {
    console.error(`the chain could not be read: ${result.problem}`);
    return 2;
  }
  const { read } = result;
  const where = read.readAt === read.block ? `block ${read.block}` : `block ${read.readAt} (the node keeps no state at ${read.block})`;
  console.error(`${read.address} on chain ${read.chainId} at ${where}: ${read.codeBytes} bytes, SHA-256 ${read.codeSha256}${result.matches ? ", the kit's bytes" : `; the kit pins ${kit.contract.codeSha256}`}`);
  return result.matches ? 0 : 1;
}

if (process.argv[1] && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) process.exitCode = await main();
