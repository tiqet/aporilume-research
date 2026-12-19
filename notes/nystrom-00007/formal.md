## 6. Formal verification

Lean checks selected implications, not the full matrix results. The table separates each checked step from the mathematical arguments needed to apply it. Declaration names are relative to `Aporilume`; each submodule adds its file name to that namespace.

### Proof map

| Argument | Checked in Lean | Outside the proof |
|---|---|---|
| Two levels | [Root](lean/Aporilume.lean): `tilt_mean`, `marked_sum` give the tilt inequality and marked reindexing; `ratio_lower`, `pivot_pos` give positive pivots. `recover` turns equal triangular rows into equal values by size; `spectral_recovery` specializes to zero rows and specified diagonals. | Determinant expansion, differentiation, identification with minors, classification and double-spike conclusions. |
| Two spikes | [Anisotropic](lean/Aporilume/Anisotropic.lean): `threshold` factors the cleared endpoint test; `gap` combines supplied defect and row estimates; `squares` certifies the quadratic under coefficient inequalities. | Schur reduction, estimates, feasibility and frame construction. |
| Interior orders | [Interior](lean/Aporilume/Interior.lean): `pair_injective` recovers a symmetric zero-diagonal array from vanishing totals on all k-sets for 2 ≤ k ≤ n−2. `threshold` is a cleared polynomial identity. | Reduction to pair totals, equalizer classification, realizability and quantitative bounds. |
| Polarization | [Polar](lean/Aporilume/Polar.lean): `affine_step` accounts for the constant term; `mass_error` bounds normalization loss given marginal errors and a representation; `extrapolate` iterates supplied step and leaf bounds. | Existence and conditioning of representations, determinant identities, pair obstruction and leaf estimates. |
| Signed lift | [Inertia](lean/Aporilume/Inertia.lean): `window` gives both homogeneous coefficient bounds for nonempty subsets; `balanced` bounds a signed sum; `bridge` uses a linear map to smaller dimension, kernel nonnegativity, positive energy and a form upper bound. | Lift, negative-coordinate factorization, projection cost and derivation of the form estimates. |
| Fixed trace | [Trace](lean/Aporilume/Trace.lean): `aggregate` uses a strict-low count and an m-set lower bound; `sign_count` supplies that bound from individual floors; `capacity` proves the threshold inequality for a capped allocation. | Inertia count, spectral trace and diagonal formulas, optimal threshold selection and quadratic update. |

### Joint capacity

[Bridge.aggregate_trace](lean/Aporilume/Bridge.lean) replaces the assumed m-set floor in `Trace.aggregate` with explicit finite data. Let n = |S|, m < n and k ≤ n. Assume:

- At most m entries of v are strictly below −kε.
- On a family of k-subsets of S, signed weights z sum to zero and their positive mass is at most ε.
- The nonnegative array $p$ has unit row sums and column sums at most one. For each row, $v_i=C+2\sum_b p_{ib}a_b+2\eta\sum_{I\ni i}z_I$.

For **every** real $\theta$, put $P(\theta)=m\theta+\sum_b\min(0,a_b-\theta)$ and $w=\min(k,m)-\max(0,k+m-n)$. The checked conclusion is

$$-\sum_i v_i+mC+2P(\theta)\le(2w|\eta|+(n-m)k)\varepsilon.$$

For each m-set J the proof derives the caps and mass of the selected column sums, applies `Trace.capacity`, rewrites the marginal sum using |I∩J|, proves its coefficient window and applies `Inertia.balanced` in both signs. This includes m = 0. No sorting or division is required. Identifying the data with a spectral instance, proving the count, attaining the smallest-cost sum and converting ε to an optimized gap remain external.

### Reproducing the checks

From the package root, use the [pinned Lean toolchain](lean/lean-toolchain) and [locked dependencies](lean/lake-manifest.json):

```sh
cd lean
export LEAN_NUM_THREADS=2
lake build
printf 'import Aporilume\n#print axioms Aporilume.tilt_mean\n#print axioms Aporilume.marked_sum\n' | lake env lean --stdin
```

The build checks 19 declarations with `#print axioms`. The final command checks the two auxiliary results `tilt_mean` and `marked_sum`, bringing the total to 21. The [recorded output](axioms.txt) lists the dependencies of each declaration. Only `propext`, `Classical.choice` and `Quot.sound` appear. These checks report logical dependencies; they do not establish that the matrix problem satisfies the hypotheses in the table.
