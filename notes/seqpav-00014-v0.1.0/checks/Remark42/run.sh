#!/usr/bin/env bash
# bash run.sh PROJECT_DIR, after `lake build Aporilume.SeqPAV.Cap Aporilume.SeqPAV.Variable`
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=${OUT:-$(mktemp -d)}
base=$(cd "$1" && lake env printenv LEAN_PATH)
export LEAN_PATH="$base:$out"
cd "$here"
for f in Expected Bridge Controls; do lean -DwarningAsError=true -o "$out/$f.olean" "$f.lean"; done
lean -DwarningAsError=true Audit.lean
