#!/usr/bin/env bash
set -euo pipefail
root=$PWD
cd lean
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version
lake --version
lake build Aporilume.SeqPAV.Cap Aporilume.SeqPAV.Variable Aporilume.SeqPAV.Q1 Aporilume.SeqPAV.Two
lake build Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.FinCases
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
compare() {
    local expected=$1
    shift
    "$@" > "$work/actual"
    cmp "$expected" "$work/actual"
    printf 'Matched %s\n' "${expected#"$root/"}"
}
for group in Verify Remark42 QOne; do
    check="$root/checks/$group"
    log=audit.txt
    if [[ $group == Verify ]]; then log=axioms.txt; fi
    mkdir "$work/$group"
    compare "$check/$log" env OUT="$work/$group" bash "$check/run.sh" "$PWD"
    compare "$check/consumer/audit.txt" lake env lean -DwarningAsError=true "$check/consumer/Consumer.lean"
    if [[ $group != Verify ]]; then
        compare "$check/consumer/all.txt" lake env lean -DwarningAsError=true "$check/consumer/All.lean"
    fi
done
printf 'All eight transcripts matched, including axiom lists.\n'
