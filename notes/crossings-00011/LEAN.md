# Crossings: checking the Lean proofs

The standalone library contains 19 proof modules under `Aporilume/`. The generated `Aporilume.lean` contains only `import Aporilume.CrossingDP`. That import reaches all 19 modules; the entry point adds no proof.

## What the proofs establish

- **Normalization (Theorem 2).** `Aporilume.Crossing.normalization_margins` proves `HasBarrier u v ↔ OneCell u v` for finite ordered natural-number counts of zeros, positive width and at most three zeros per column. Both sides quantify over realizations of the same margins. A left-to-right eight-neighbor zero crossing can be replaced by a crossing selecting one zero per column in a possibly **different** realization. The theorem does not assume the margins are consistent.
- **Thresholds and order.** For positive width and consistent margins with at most two zeros per column, `two_test` gives the characterization and `order_invariant` proves invariance under column permutation. `order_sensitive` checks the example at three zeros per column; `four_failure` checks the counterexample to normalization at four.
- **Dynamic programming (§7).** `DP.hard_min` and `DP.mono_min` justify keeping an attained minimum for a nonempty score set at a fixed key and suffix. `DP.maximum_test` and `DP.mono_exact` justify the prior-maximum test under the local bounds. `DP.capped` justifies saturating quota counters.

The proofs do **not** establish planar crossing duality, completeness of the dynamic programs, the correspondence between transitions and witnesses, implementation correctness, running times, NP/coNP or parameterized hardness, ETH transfer, or frontier upper bounds.

## Rebuild

Start in a fresh copy of the directory containing `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Use Git and the Lean toolchain `leanprover/lean4:v4.37.0` (Lean commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, bundled Lake `5.0.0-src+8ace68f`). Keep the manifest unchanged; do not run `lake update`.

For an offline check, install the toolchain beforehand and provide a copy of the pinned package checkouts under `.lake/packages/<name>` with their Git metadata and compatible dependency build products. Do not copy any project build products. Without provisioned dependencies Lake may need network access; `--no-cache` disables build-cache downloads, not Git fetches. The following Bash commands assume the offline prerequisites are present:

```bash
set -eu
lean --version
lake --version
test ! -e .lake/build
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=''
lake --no-cache build Aporilume.CrossingDP >crossings-build.log 2>&1
lake --no-cache build >crossings-root.log 2>&1
grep '^info: Aporilume/Crossing.*depends on axioms:' crossings-build.log >crossings-axioms.txt
test "$(wc -l <crossings-axioms.txt)" -eq 49
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' crossings-axioms.txt)" -eq 49
```

Both builds should exit successfully. The first builds the proof modules; the second checks the library entry point. Inspect the complete logs if a command fails. Compare the declaration names below, not the order of parallel build messages. Each of the 49 `#print axioms` reports lists exactly `propext`, `Classical.choice` and `Quot.sound`. These reports concern the named declarations, not every statement in the accompanying text.

## Module and declaration index

Module names omit `Aporilume.`. Declaration names omit `Aporilume.Crossing.` except in the `CrossingArithmetic` row, where they omit `Aporilume.CrossingArithmetic.`.

| Module | Declarations with axiom reports |
| --- | --- |
| `CrossingArithmetic` | `conflict_low`, `no_new_conflict`, `heavy_reserve`, `conflicting_row_unsaturated`, `hard_nonanchor_bound`, `hard_anchor_bound`, `pair_budget`, `short_window_budget` |
| `CrossingBlocks` | `Blocks.telescope`, `Blocks.move_loss` |
| `CrossingBridge` | `Blocks.nonhard_word`, `Blocks.realize` |
| `CrossingCharges` | `Hard.plan` |
| `CrossingCuts` | `hall`, `small_cuts` |
| `CrossingDP` | `DP.mono_exact`, `DP.capped`, `DP.hard_min`, `DP.mono_min`, `DP.maximum_test` |
| `CrossingGaps` | `paid_window`, `fewer_switches`, `quota`, `extend_gap` |
| `CrossingGeometry` | `extract_interval`, `word_barrier`, `interval_image` |
| `CrossingHall` | `completion` |
| `CrossingHard` | `Hard.hard_word`, `normalization` |
| `CrossingInitial` | `Blocks.initial`, `Blocks.region_quota`, `Blocks.allocate` |
| `CrossingLedger` | `Hard.deficits` |
| `CrossingMargins` | `normalization_margins`, `two_test`, `order_invariant` |
| `CrossingNormal` | `Blocks.normalize_nonhard`, `Blocks.two_characterization` |
| `CrossingRepair` | `Blocks.repair`, `Blocks.terminal`, `Blocks.give` |
| `CrossingRoute` | `interpolate` |
| `CrossingSlab` | `Hard.slab_budget` |
| `CrossingThreshold` | `order_sensitive`, `four_failure`, `indivisible`, `normalize_one` |
| `CrossingWord` | `selected_hall` |

## Dependency pins and licenses

Mathlib is the direct dependency. The other packages are transitive dependencies. The table gives the resolved revisions from `lake-manifest.json` and each package’s top-level `LICENSE`. Compare `git -C .lake/packages/<name> rev-parse HEAD` with the corresponding revision. The Lean 4 toolchain is distributed under Apache-2.0 with separate notices for bundled components. External packages and toolchain binaries are not included; their licenses do not license the Crossings sources.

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
