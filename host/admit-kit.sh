#!/usr/bin/env bash
# Usage: admit-kit.sh <kit.json> <files dir> <kit dir>
# Builds a kit so that checks can run against it: the chain must hold the bytes the kit pins (host/chain.mjs), the
# model is fetched, patched and built in the kit image with network (kit.py admit: about 15 minutes and 12 GB for the
# Stock kit), and the kit's reference solution must then pass a check exactly as deliveries get one. <files dir> holds
# Challenge.lean and the reference solution under any name (kits/stock is one); they are found by SHA-256. The model's
# patches come from their URLs when absent.
set -euo pipefail
kit=$1 files=$2 out=$3
here=$(cd "$(dirname "$0")/.." && pwd)
image=${LEAN_CHECK_KIT_IMAGE:-lean-check-kit}
node "$here/host/chain.mjs" "$kit" || { echo "the chain does not hold the kit's bytes" >&2; exit 1; }
named=$(mktemp -d)
trap 'rm -rf "$named"' EXIT
python3 -I -c '
import hashlib, pathlib, shutil, sys
for f in pathlib.Path(sys.argv[1]).iterdir():
    if f.is_file():
        shutil.copyfile(f, pathlib.Path(sys.argv[2]) / hashlib.sha256(f.read_bytes()).hexdigest())
' "$files" "$named"
mkdir -p "$out/home"
docker run --rm --user "$(id -u):$(id -g)" --memory "${LEAN_CHECK_MEMORY:-28g}" \
  -v "$(realpath "$out"):/kit" -v "$(realpath "$kit"):/in/kit.json:ro" -v "$named:/in/files:ro" \
  "$image" admit /in/kit.json --jobs "${REPLAY_JOBS:-4}"
decl=$(python3 -I -c 'import json, sys; k = json.load(open(sys.argv[1])); print(k.get("reference", {}).get("decl", ""))' "$out/kit.json")
[[ -n $decl ]] || exit 0
sha=$(python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["reference"]["sha256"])' "$out/kit.json")
"$here/host/run-kit-check.sh" "$out" "$decl" "$out/files/$sha" | tee "$out/reference.json"
python3 -I -c 'import json, sys; assert json.load(open(sys.argv[1]))["code"] == 0, "the reference solution did not pass"' "$out/reference.json"
