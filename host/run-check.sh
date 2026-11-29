#!/usr/bin/env bash
# Usage: run-check.sh <image> <decl> <proof|disproof|either> <proof file> [seconds per Lean run]
# One check in a fresh container: no network, a read-only root, a memory cap, no capabilities. Prints session.py's
# {"code", "verdict"} and exits with its code. BrainChain's service runs the same command for every check.
set -euo pipefail
image=$1 decl=$2 kind=$3 proof=$4 timeout=${5:-1200}
exec docker run --rm --network none --read-only --tmpfs /tmp:rw,nosuid,size=2g \
  --memory "${LEAN_CHECK_MEMORY:-14g}" --memory-swap "${LEAN_CHECK_MEMORY:-14g}" --cpus "${LEAN_CHECK_CPUS:-6}" \
  --pids-limit 512 --cap-drop ALL --security-opt no-new-privileges --user 10001:10001 \
  -v "$(realpath "$proof"):/in/proof.lean:ro" "$image" --decl "$decl" --kind "$kind" --timeout "$timeout" /in/proof.lean
