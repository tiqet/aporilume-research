# usage: bash run.sh PROJECT_DIR   (project built with lake build Aporilume.SeqPAV.Cap)
set -e
HERE=$(cd "$(dirname "$0")" && pwd); LP=$(cd "$1" && lake env printenv LEAN_PATH); OUT=${OUT:-$(mktemp -d)}; cd "$HERE"
for f in Expected Bridge Controls; do
  LEAN_PATH="$LP:$OUT" lean -DwarningAsError=true -R . -o "$OUT/$f.olean" $f.lean; done
LEAN_PATH="$LP:$OUT" lean Axioms.lean
