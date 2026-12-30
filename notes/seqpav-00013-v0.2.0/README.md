# Research Note 00013 · v0.2.0 · Reproduction

APORILUME (2026). How fast must winning scores fall in sequential PAV? Research Note 00013, v0.2.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00013-v0.2.0

See [changes from v0.1.1](Changes.md).

See [the manuscript](note.md), [terms](LICENSE.md) and [notices](THIRD_PARTY_NOTICES.md). In the standalone ZIP first check the external digest against the release sidecar, extract into a new directory and run `sha256sum -c SHA256SUMS` inside the extracted edition directory before running code. The ZIP additionally supplies the dated PDF, offline reader, icons and citation script. Open the HTML with the script beside it; external links need connectivity.

Use Bash, Python 3.11+ (standard library, assertions enabled) and diff. From this directory:

```sh
set -eo pipefail
python3 -IBS audit50.py | diff -u results.txt -
python3 -IBS audit150.py | diff -u results150.txt -
```

The second check reads `profile150.json` beside the program and verifies all 540 cross-block comparisons of Example 3.4 with rational arithmetic. The first verifies the supplied multipliers by two exact passes, with exhaustive small controls. The first, looser vector and its maximizing ballot are for length 50; the last three rows give normalized upper bounds and positive margins at 5, 43 and 50. See §7. Search for multipliers is not needed for verification. The displayed decimal is informational. No claim of optimality or verification by Lean.

## Formal replay

Use Lean and Lake 4.37.0 with the pinned packages below. The first build can fetch dependencies; alternatively provision those revisions and their compatible build products locally. Do not update the lock. Start with no project build. From this directory run:

```sh
set -eo pipefail
cd lean
lake build Aporilume.SeqPAV
lake build Aporilume.SeqPAV.Two
lake build
lake env lean -DwarningAsError=true Consumer2.lean | diff -u consumer2.txt -
lake env lean -DwarningAsError=true Consumer.lean | diff -u consumer.txt -
lake build Mathlib.Topology.Instances.Real.Lemmas Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases
out=$(mktemp -d)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$out"
for f in Expected Bridge Examples; do
  lean -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done | diff -u comparison.txt -
for f in Expected2 Bridge2; do
  lean -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done | diff -u comparison2.txt -
```

The import root brings in only the four SeqPAV modules. Consumer checks the earlier bound. Consumer2 checks `uniform_two`, `threshold_two` and `alpha_half` for the same election and threshold definitions. Expected, Bridge, Examples, Expected2 and Bridge2 check a second formulation, including the conditional statement about a limit. They do not prove convergence. See §7 for limitations, including strictness, the finite computations and applications. Replay does not establish independent validation or originality.

## Dependency pins and licenses

Mathlib is the direct dependency. The other packages are transitive dependencies. The table gives the resolved revisions from `lake-manifest.json` and each package’s top-level `LICENSE`. Compare `git -C .lake/packages/<name> rev-parse HEAD` with the corresponding revision. The Lean 4 toolchain is distributed under Apache-2.0 with separate notices for bundled components. External packages and toolchain binaries are not included; their licenses do not license the SeqPAV sources.

| Package | Git revision | License |
| --- | --- | --- |
| [`mathlib`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE) | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | Apache-2.0 |
| [`plausible`](https://github.com/leanprover-community/plausible/blob/a8bf4891aaf66ddc65658bd750547a9bf92d24e9/LICENSE) | `a8bf4891aaf66ddc65658bd750547a9bf92d24e9` | Apache-2.0 |
| [`LeanSearchClient`](https://github.com/leanprover-community/LeanSearchClient/blob/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c/LICENSE) | `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c` | Apache-2.0 |
| [`importGraph`](https://github.com/leanprover-community/import-graph/blob/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4/LICENSE) | `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4` | Apache-2.0 |
| [`proofwidgets`](https://github.com/leanprover-community/ProofWidgets4/blob/b73b2425e20b658d63cd5ae2ed30be6348834470/LICENSE) | `b73b2425e20b658d63cd5ae2ed30be6348834470` | Apache-2.0 |
| [`aesop`](https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/LICENSE) | `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2` | Apache-2.0 |
| [`Qq`](https://github.com/leanprover-community/quote4/blob/18f91fdfbd847b5caa9f53cab0431d61a070bb7e/LICENSE) | `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` | Apache-2.0 |
| [`batteries`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/LICENSE) | `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` | Apache-2.0 |
| [`Cli`](https://github.com/leanprover/lean4-cli/blob/34f029c3662d55f9d83b8231c636030769aaa555/LICENSE) | `34f029c3662d55f9d83b8231c636030769aaa555` | MIT |
