#!/usr/bin/env bash
# Usage: run-explain.sh <image> <decl> <proof file> <explanation file> [seconds per Lean run]
# Checks an explanation of an accepted proof in a fresh container, with the limits run-check.sh sets. The image
# runs image/explain.py from this checkout until an image is built with it. Prints the JSON report on stdout and a
# readable one on stderr; exits 0 passed, 1 failed, 2 undecided.
set -euo pipefail
image=$1 decl=$2 proof=$3 explanation=$4 timeout=${5:-1200}
here=$(dirname "$(realpath "$0")")
exec docker run --rm --network none --read-only --tmpfs /tmp:rw,nosuid,size=2g \
  --memory "${LEAN_CHECK_MEMORY:-14g}" --memory-swap "${LEAN_CHECK_MEMORY:-14g}" --cpus "${LEAN_CHECK_CPUS:-6}" \
  --pids-limit 512 --cap-drop ALL --security-opt no-new-privileges --user 10001:10001 \
  -v "$(realpath "$here/../image/explain.py"):/opt/explain/explain.py:ro" \
  -v "$(realpath "$proof"):/in/proof.lean:ro" -v "$(realpath "$explanation"):/in/explanation.md:ro" \
  --entrypoint python3 "$image" -I /opt/explain/explain.py --decl "$decl" --timeout "$timeout" \
  /in/proof.lean /in/explanation.md
