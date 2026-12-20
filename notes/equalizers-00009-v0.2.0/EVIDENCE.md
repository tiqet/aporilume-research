# Evidence · Note 00009 · v0.2.0

APORILUME Research Note 00009 · v0.2.0 · 20 December 2026 · Unreviewed research note · No human review reported or established

Use the [manuscript](note.md), [replay guide](REPLAY.md) and [full enclosure record](experiments/witness9-run.txt). The earlier public edition remains v0.1.0. No human review reported or established. The identity and independence of the supplied critic are unknown. Internal AI checks are not external validation.

## Claims and boundaries

| Claim | Evidence | What does not follow |
|---|---|---|
| Two and four columns attain the mean separately throughout 0 < t ≤ 6.2 × 10⁻¹⁰ for ordered centered directions within 10⁻⁵⁰ in max norm | §§2–3; 124 integer polynomial enclosures, spectral leading minors, uniform self-map and contraction. At zero, the onto derivative produces a nearby regular additive trial. The first grid comparison is relaxed to 1.1 × 10⁻⁶ against the exact start to account for rounding. | No stitching into one continuous branch, common orientation, maximal contrast or numerical stability theorem. |
| Every orientation admits a triple beating the mean; finite 6.043 − 500t < Δ₃/t³ < 7 through 10⁻⁴ | §4. Weighted centering, residual projection, sign parity and a triangle law with uniform pair marginals give a lower bound. The additive trial gives only the upper bound. | Neither computed triple trials nor feasible orientations certify a lower bound by themselves. |
| Pointwise limiting coefficient strictly between 6.043 and 6.046 | §5. Semialgebraic limit, LP duality and realized pair corrections at a regular trial. | No uniform convergence; generic exactness is not established at the named center. |
| Sharing costs more than 10⁻⁶t² on the full common interval | §6. Vertex 2 gives deviation 0.0236, contradicting the common-orientation upper estimate below 0.003. | No global ratio bound. |
| The same conclusions extend to radius 10⁻⁴² around the replacement center | Corollary 6.3, a post hoc deduction from the actual margins. Only the target trace rows shift; the stated perturbation leaves the contraction unchanged. | Not the preregistered radius and not containment of the previous ball. |

## Proposal, pilot and full check

The supplied critique proposed the parameters and endpoint and reported a one-point interval test. That listing was not run or bundled. A reported wider example outside the spectral tube did not supply the matched triple guarantee. This example was preferred to the old one for its certified contrast reach, not as a global optimum. The pilot compared the same row-normalized trace differential at both centers. Its two caps and the older failures in §7 remain evidence against extrapolating from individual numerical successes.

The pilot preceded the frozen uniform plan. That plan fixed 62 intervals per size, degree 34, radius 10⁻⁵⁰, residual ≤ 10⁻³⁰, right factor norm ≤ 10¹⁰, defect ≤ 1/2, endpoint minor discrepancy < 10⁻⁴⁰ and at most three dyadic subdivisions. The certificate run used no subdivision. The initial checker SHA-256 was `17eec4160ca48558b99b8a37725b6063bb828edb8fbd5e28b6a58d07a784cb08`. The bundled checker adds a typing cast and writes subtraction instead of addition of a negative. Its replay matched the entire original output, SHA-256 `409a63b344a60ec36e4194af49db696da114ed819a6f0363e63d4662d9f671ff`. Same-code replay is not independent replication.

The original R1 panel at the previous spectrum lacked required cases; its four-column run at 10⁻¹⁰ reached the iteration cap. C stopped at 5.0390625 × 10⁻¹¹ at both precisions, not the target. An outside report of difficulty near 5.08 × 10⁻¹¹ has not been independently reproduced. Compare `logs/R.txt` lines 25–36 and `logs/C.txt` lines 1025, 2050–2051. These records are not proof that the original branch ends.

## Separately implemented endpoint check (reported by an AI reviewer)

The scientific reviewer treated each of the 20 printed coordinates per size as an exact rational, bounded the radical targets with integer square roots and used directed BigInt rounding at scale 10⁹⁰. The reviewer recomputed 14 Schur differences with interval Gauss–Jordan inverses, five trace discrepancies and the 19 × 20 Jacobian including the completed diagonal. A different right factor came from fixed-point elimination on the row Gram matrix. Its accuracy was checked through the product defect, not assumed.

| k | Residual upper bound in units of 10⁻⁹⁰ | Factor row norm below | Defect below |
|---|---:|---:|---:|
| 2 | 128695042847381268522784695334686513948486705394 | 2.147 × 10⁸ | 7.574 × 10⁻⁷⁰ |
| 4 | 80923786834238747934526691763961252830983158699 | 2.251 × 10⁸ | 1.240 × 10⁻⁷⁰ |

This supports endpoint existence with Lemma 3.2 and the target allowance. Different factors need not satisfy the smaller maxima in the chart table. The reviewer also reported a separate 64th-power spectral bound below 0.04984 + 60 × 10⁻¹², checked all interval labels and ceilings, inspected the enclosure logic and challenged the post hoc extension. That implementation was not supplied. The reviewer did not regenerate the 124 chart polynomials, rerun the Decimal pilot or integrated suite, verify the final package or perform a fresh novelty search. This is a separate calculation on shared inputs, not independent full-interval replication.

## Prior work and formal scope

See §§1, 5 and 8 and references [1]–[11]. Earlier constructions obtained equality separately at spectra produced by the construction. The question here is simultaneous prescription of one spectrum for both sizes with different orientations. The indexed Zenodo description concerns a maximum-variance law, not by itself the feasibility of zero variance or the minimax gap. The record returned HTTP 410; the paper and full overlap remain unverified. Priority is undetermined. The prior Lean result is a conditional lifting implication only, not a verification of these enclosures or the full proof. No Lean installation is needed for this replay.
