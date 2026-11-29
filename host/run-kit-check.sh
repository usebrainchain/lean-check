#!/usr/bin/env bash
# Usage: run-kit-check.sh <kit dir> <decl> <delivery> [blobs dir] [seconds per Lean run]
# One contract property check. First the chain: the contract's code, read on this machine (host/chain.mjs), must be
# the kit's bytes. Then the check, in a fresh container: no network, a read-only root and kit, tmpfs scratch, a memory
# cap, no capabilities. <kit dir> is one admit-kit.sh built; <blobs dir> holds the delivery's patches, each named by
# its SHA-256. Prints kit.py's {"code", "verdict"} and exits with its code: 0 accepted, 1 rejected, 2 undecided.
set -euo pipefail
kit=$1 decl=$2 delivery=$3 blobs=${4:-} timeout=${5:-1800}
here=$(cd "$(dirname "$0")/.." && pwd)
image=${LEAN_CHECK_KIT_IMAGE:-lean-check-kit}
node "$here/host/chain.mjs" "$kit/kit.json" >/dev/null || {
  echo '{"code":2,"verdict":{"accepted":false,"reason":"environment: the chain did not return the kit'\''s bytes"}}'
  exit 2
}
empty=
if [[ -z $blobs ]]; then empty=$(mktemp -d) blobs=$empty; fi
trap '[[ -z $empty ]] || rmdir "$empty"' EXIT
docker run --rm --network none --read-only --tmpfs /tmp:rw,nosuid,size=2g \
  --tmpfs "/scratch:rw,nosuid,size=${LEAN_CHECK_SCRATCH:-8g}" \
  --memory "${LEAN_CHECK_MEMORY:-24g}" --memory-swap "${LEAN_CHECK_MEMORY:-24g}" --cpus "${LEAN_CHECK_CPUS:-6}" \
  --pids-limit 1024 --cap-drop ALL --security-opt no-new-privileges --user 10001:10001 \
  -v "$(realpath "$kit"):/kit:ro" -v "$(realpath "$blobs"):/in/blobs:ro" -v "$(realpath "$delivery"):/in/delivery:ro" \
  "$image" check --decl "$decl" --timeout "$timeout" /in/delivery
