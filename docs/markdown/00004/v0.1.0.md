# The cost of protecting every time window

APORILUME · Research Note 00004 · v0.1.0 · Candidate results

A system can have good coverage since launch and still fail systematically over a recent period. How tight a guarantee can we require on **every** period, without losing the usual statistical rate when data really are IID?

**Contribution and limits.** [Gui, Barber and Ma](https://arxiv.org/html/2611.21542), §§2 and 6, evaluate disagreement with a calibrated oracle under adversarial constraints on prefixes. We retain that loss but require a one-sided upper quota on every contiguous interval. Their square-root prefix result does not price this stronger localization; we do not require their lower quota. Our candidate result identifies when protection of all windows preserves the square-root statistical rate, including different log-log thresholds for rare and common misses. It also gives a conservative implementation of the guard with polylogarithmic state. Neither the additive loss representation nor the scan length scales are claimed as new (§5). Priority is unresolved.

## Claim

Fix a target miss probability p in (0,1), c>0 and γ≥0. Write

    L(t,m) = 2+γ+log(t/m),   H(t,m) = L(t,m)+γ log L(t,m),
    b(t,m) = floor(pm + c sqrt(m H(t,m))).

Use natural logs. Before each outcome issue a prediction set, then observe the outcome, with full feedback. Require at most b(t,m) misses on the last m rounds at every t, every 1≤m≤t, on **every stream**. This is one-sided, not a lower quota on errors. The rule knows neither the horizon nor the law. Allow full and empty sets.

On IID data with any fixed measurable atomless real score (atomless under the evaluation law), compare to the population (1−p)-quantile score set. Loss is expected cumulative disagreement of miss indicators through T. For predictable thresholds on that score it equals summed expected absolute training-conditional miscoverage error. More generally the latter is no larger. Condition before seeing the current example, including any decision randomization in the past information. Our lower bound holds for disagreement against **any** oracle with conditional miss probability p given each past, even with the law available to the predictor. We do not infer a lower bound for arbitrary nonnested sets under the weaker conditional-error metric.

Precisely, the oracle miss at t is measurable at time t and has conditional probability p given the preceding filtration, which contains **all previous oracle misses**. This includes the population score oracle. Conditioning only on past examples while hiding shared oracle randomness would not suffice: repeating a single independent Bernoulli(p) bit has the right conditional mean given those examples but is not IID.

**Candidate minimax theorem.** Put

    v = (1−2p)/(2 log((1−p)/p)) for p<1/2,   v=p(1−p) otherwise,
    ρ=c²/(2v),   U=log T.

Formally, take the infimum over admissible online rules of the supremum over IID laws with an atomless score of the expected sum of absolute differences between the rule’s and the population oracle’s miss indicators. The predictor receives no information about future observations. A single horizon-free rule gives the upper bounds; the lower bounds hold even at a known horizon. Assume the law class is nonempty.

Up to positive factors depending only on the fixed parameters, the minimax loss is as follows (large T):

| Regime | p<1/2 | p≥1/2, with a=2 at equality and a=3 above |
|---|---|---|
| ρ<1/2 | T^(1−ρ) U^[ρ(1−γ)] | T^(1−ρ) U^[1−a/2+ρ(a−γ)] |
| ρ=1/2 | √T (1+U^[(1−γ)/2]) | √T times U^(2−γ/2) for γ<4, log U for γ=4, and 1 for γ>4 |
| ρ>1/2 | √T | √T |

In particular at c=√v, the first-order boundary alone (γ=0) costs an extra √log T at ordinary small miss rates but **(log T)²** at the median. Adding one log-log unit suffices in the first case; even four leave a log-log loss in the second. Constants are not uniform as p approaches 1/2. These are rates for an absolute count, not high-probability statements or savings in set size.

## 1. Reduction to disjoint excess, not the largest violation

For a bit string x and interval I ending at t write b_I=b(t,|I|), x(I) for its sum, and

    D(x) = max over disjoint families Σ_I (x(I)−b_I)_+.

Every feasible output differs from x at least D(x) times. Conversely, before round t force coverage (output the entire space) if another miss would violate any suffix quota; otherwise keep the baseline set. Use all observations for subsequent baseline updates. This is feasible because b(t,m) is nondecreasing under right extension: both m and mH increase (at fixed t the derivative of mH in m is H−1−γ/L>0). A deleted baseline miss has a suffix witness whose **output** sum equals its integer cap. Take the last deletion, keep its witness and repeat strictly to the left of the witness. These disjoint witnesses account for all deletions exactly, proving equality. This greedy deletion/packing identity also works for arbitrary nonnegative integer interval caps monotone under right extension. Direct implementation scans previous prefix counts, O(t) work per round, O(t) memory besides the baseline.

D is 1-Lipschitz in Hamming distance. Thus disagreement of the guarded baseline with an oracle bit string z is at most D(z) plus twice the baseline disagreement. Use the empirical (1−p)-quantile of all previous scores, rounding the rank up and using the full set initially. By the uniform order statistic mean and variance its expected disagreement at t is O(t^−1/2). Every exact oracle has IID Bernoulli(p) errors by iterated conditioning. Hence it suffices to estimate E D(z); the whole-horizon interval alone contributes Ω(√T) by the central limit theorem. This also transfers the guard to any better baseline without assuming its own errors are independent.

**Negative direction.** We discarded an attempted two-sided extension: an opposite correction inside a witness need not reset its surplus. Overlapping signed witnesses invalidate the deletion accounting. No two-sided claim. A bound on the single largest excess misses simultaneous costs on disjoint windows.

To see the constant explicitly, put σ²=p(1−p) and d=c√(2+γ+γ log(2+γ)). On the full interval the centered boundary divided by √T tends to d, since rounding changes it by at most 1/√T. For a standard normal Z, the expected positive excess on this interval divided by √T converges to E[(σZ−d)₊]. Indeed the central limit theorem gives convergence in distribution and bounded second moments give uniform integrability. This limit is strictly positive for every fixed p,c,γ, though it may be very small.

## 2. Upper bound

For a lower bound we can replace t by T throughout (looser caps). For an upper bound group right endpoints into epochs N/2<t≤N for dyadic N up to the first power of two ≥T, extending the IID sequence if needed. Within one epoch replace t by N and subtract a fixed constant from H: indeed H(N,m)−H(t,m)≤(1+γ/(2+γ))log 2. Thus for the upper estimate we work with boundary c√(m(H(N,m)−C₀))−1 on centered sums S_I=z(I)−pm, where C₀ is this last constant; the −1 covers rounding. Sum epoch bounds geometrically (positive power of N times powers of logs or log-log). Below L_m,H_m use N, and constants in O, ≲, ≍ may depend on p,c,γ.

### Tilt facts

Let ψ(λ)=log E exp(λ(z₁−p)), g(λ)=vλ²/2−ψ(λ) for λ≥0. For p<1/2 the Kearns–Saul inequality and [Schlemm, Theorem 1.1](https://arxiv.org/html/1405.4496v1) give g≥0 with unique positive contact λ∗=2 log((1−p)/p). There ψ′(λ∗)=vλ∗=1−2p and g″(λ∗)=v−p(1−p)>0 (strict by sinh x>x for x>0). At zero g is quadratic to leading order in this case. For p≥1/2 the tilted success probability increases from p, so ψ″ strictly decreases for positive λ. The first nonzero term of g is positive of degree 4 for p=1/2 and 3 for p>1/2 (differentiate the tilted variance). Consequently on bounded λ-ranges, g≳λ^(2+2/(a−1)) in the latter two cases.

A sum of r Bernoulli variables under common bounded exponential tilt has maximal atom O(r^−1/2) by Stirling, uniformly since the tilted success probability stays in a compact subset of (0,1). Summing the geometric tail after tilting gives, for any real y, 0<λ≤constant,

    Pr(S_r≥y) ≲ exp(r ψ(λ)−λ y)/(λ√r).

The bound holds after conditioning on any independent remainder and shifting y accordingly. Integration for positive excess gives another factor 1/λ.

### Short windows

Write W=log N. Lengths smaller than δW cannot contribute for sufficiently small fixed δ>0, since the boundary exceeds m(1−p). For δW≤m≤KW with any sufficiently large fixed K use λ_m=(c/v)√(H_m/m). Tilting at the unmodified boundary loses only a bounded factor from C₀ and rounding. Each window contributes expected excess at most

    O(W^−1/2 exp(−ρH_m−m g(λ_m))).

For p<1/2 set A=(c/(vλ∗))². The real solution m₀=A H_{m₀} is asymptotic to AW; take δ<A<K. On this compact scale range |λ_m−λ∗|≍|m−m₀|/W by differentiation. Hence the sum over lengths costs only O(√W) times the peak, by a Gaussian sum. Multiplying by N starts gives O(N^(1−ρ) W^[ρ(1−γ)]). For p≥1/2 the strictly positive gap on this compact range gives an additional exp(−Ω(W)) over the naive sum.

### Longer windows

Take dyadic length bands M≤m<2M above KW (a partial first band is harmless); put L=L_M, H=H_M. For each disjoint family group windows by the two endpoint cells of width h=max(1,floor(M/(8L))). A cell pair contains at most one selected interval because all such intervals overlap. There are O(NM/h²)=O(N L²/M) pairs. In a pair all intervals share a fixed core of length r≥M−2h, with up to 2h optional edge observations. Use integer endpoints for (i,j].

Let m be a representative length in the pair. Every centered sum is at most the core sum plus two independent maxima of centered partial sums, one read backwards. At λ=λ_m each maximum has bounded exponential moment: apply the L² maximal inequality to the nonnegative submartingale exp(λS_j), using hλ²=O(1). The edge maxima are independent of the core. The smallest boundary in the pair differs from c√(m H_m) by O(1/λ), by differentiation, rounding and the fixed epoch shift. Thus the tilted core bound, integrated over excess and averaged over the edges, gives an expected maximum positive excess per pair at most

    O((√M/L) exp(−ρH−r g(λ))).

Indeed r≤m, H_m=H+O(1), λ√r≍√L. For p<1/2 take K large enough that λ≤λ∗/2 throughout these bands. Then r g(λ)≳L. For p≥1/2 it is at least a constant times (L^a/M)^(1/(a−1)). The resulting per-band upper bound is

    O(N^(1−ρ) M^(ρ−1/2) L^(1−ργ) exp(−r g(λ)))

using the stated uniform gap lower bounds in the exponential.

For p<1/2 the extra exponential in L makes the long-band sum O(√N) at and above criticality; below it the sum is negligible next to the short-window rate (split at √N). For p≥1/2 and ρ>1/2 the sum is O(√N) by geometric decay in L. At equality sum L^(1−γ/2) in unit-order steps from constant to O(W). Below criticality bands M>√N are negligible; otherwise L≍W and the dyadic sum of M^(ρ−1/2) times the gap factor is O((W^a)^(ρ−1/2)), by geometric decay above W^a and faster decay below it. This proves all upper orders.

## 3. Lower bound: packing rare crossings

Use N=T and the looser fixed-endpoint boundary. Only ρ≤1/2 needs work. We construct candidate intervals with events

    A_I = { S_I ≥ c√(m H_m) + √(m/L_m) },   m=|I|.

A hit costs at least √(m/L_m). The task is to keep a constant fraction in expectation **without counting overlapping costs twice**.

* For p<1/2 take every start and every integer length within √W of m₀. Call this one band M=m₀ with grid spacing h=1.
* For p≥1/2 below criticality take M=ceil(W^a). At criticality take M=ceil(W^a) times successive powers of a large fixed integer B, stopping at M≤N exp(−L₀), where L₀ is a large fixed constant. In each band take both endpoints on a grid of spacing h=floor(M/L_M), lengths M to 2M. Here M/L_M tends to infinity, and the number of intervals is ≍ N L_M²/M.

In both cases h≍M/L_M. For each candidate,

    Pr(A_I) ≍ exp(−ρH_m)/√L_m.                                      (1)

For the lower estimate put x=c√(H_m/m). In the first case x differs from x∗=1−2p by O(W^−1/2). The centered Bernoulli rate function K(x)=KL(p+x || p) agrees with x²/(2v) in value and derivative at x∗ by tilt contact. Thus mK(x)=ρH_m+O(1). In the other cases x tends to zero, and K(x)=x²/(2v)+O(x^(2+2/(a−1))) by Taylor expansion (the cubic vanishes at symmetry); M≥W^a makes the remainder times m bounded. All relevant probabilities p+x stay away from 0 and 1. Count lattice points between mx+√(m/L_m) and mx+3√(m/L_m)+2. At each, the exponent changes by O(1) since K′(x)=O(√(L_m/m)) and K″ is bounded. Stirling gives mass ≍exp(−ρH_m)/√m per point. The reverse bound follows by the tilt estimate.

### A joint estimate that retains the tail prefactor

Write Y_I=S_I/√m, u_I=c√H_m, and r=|I∩J|/√(m|J|). For nonnegative tilts s,t the log moment of sY_I+tY_J is at most v(s²+t²+2rst)/2 by independence. For overlapping candidate intervals with |J|≥m take s≍√L_m and t=O(√L_{|J|}). Then

    Pr(A_I∩A_J) ≲ exp(−s u_I−t u_J+v(s²+t²+2rst)/2)/√L_m.          (2)

Here are uniform constants for both choices of tilt below. All candidate lengths m satisfy m≥dW for some fixed d>0 (take d=min(1,A/2) in the short case, d=1 otherwise), for large N. We have H_m≤(1+γ)L_m and L_m≤2W eventually. For the same band, lengths lie in [M/2,2M] and L_{|J|}≥L_m/2, since their ratio is at most four and we can take L₀≥4. Thus both here and across bands

    s ≥ c√L_m/(2√2 v),   0≤s≤u_I/v,   0≤t≤u_J/v.

On at least m/2 sites of I the coefficient w in Q=sY_I+tY_J is identical (take the larger of I∩J and I minus J). It lies between s/√m and K₀=2(c/v)√(2(1+γ)/d). Under exponential tilt by Q these sites remain independent of the rest and their success probability is between p and p exp(K₀)/(1−p+p exp(K₀))<1. Hence their count has maximum atom ≤C(p,K₀)/√m. Put y=s u_I+t u_J. Conditional on the remainder, the possible values of Q−y have spacing w. The tilted expectation of exp(−(Q−y)) on Q≥y is at most

    C(p,K₀)/(√m (1−exp(−w))) ≤ C(p,K₀)(1+K₀)/(w√m).

Multiplying by exp(log E exp Q−y) proves (2), uniformly even when the intervals coincide or the remainder is empty. Dropping this prefactor would lose a power of log.

In one band set s=t=min(u_I,u_J)/(v(1+r)). As H varies by O(1), (2) divided by (1) is at most

    C exp(−c₁ L_M(1−r)) ≤ C exp(−c₂ |I△J|/h)

Indeed put H′=min(H_m,H_{|J|}). The exponent after division is at most

    ρ(H_m−H′) − ρH′(1−r)/(1+r) ≤ O(1) − (ρ/4)L_M(1−r),

since H′≥L_M/2 and H_m−H′≤(1+γ)log 4. For endpoint sets of integer observations,

    2(1−r) = ‖1_I/√m − 1_J/√|J|‖₂² ≥ |I△J|/(2M).

Each site belonging to just one interval contributes at least 1/(2M). For M=m₀ we have hL_M/M→1/A; on the other grids hL_M/M≥1/2 eventually. Thus take c₁=ρ/4 and c₂=ρδ₀/16, where δ₀=1/(2A) in the short band and 1/2 otherwise. For overlapping intervals the symmetric difference equals the sum of absolute endpoint displacements. Each displacement is a multiple of h; summing the bound costs at most C[(1+exp(−c₂))/(1−exp(−c₂))]², independent of the scale.

Across bands only larger J will be charged to I. For R=|J|/m≥B/2 we have r≤R^(−1/2) and H_m/H_{|J|}≤1+(1+γ)log R. Choose B so large that r u_I≤u_J/2. With s=u_I/v and t=(u_J−r u_I)/v, (2) divided by (1) is at most C exp(−ρH_{|J|}/4). There are O(L_{M′}²) larger candidates overlapping I in any band M′. Summing the exponential times this polynomial over geometrically increasing M′ costs a constant, since L_{M′} changes by log B per step.

Consequently, conditional on any hit, the expected number of overlapping hits of at least its length is bounded by an absolute-in-T constant C. Independently mark each hit with probability 1/(2+2C), and retain it only if marked and no **other** overlapping hit of at least its length is marked. The retained intervals are disjoint and every hit survives with probability bounded below conditional on that hit, by the union bound. This random marking proves existence inside the offline maximum; it is not part of the prediction policy.

This thinning is directional: a long hit may meet many shorter hits. We never need to bound their number conditional on the long hit. Removing both endpoints of every marked conflict would not follow from these estimates.

### Summation

For p<1/2 there are Θ(N√W) candidates with constant-order cost per hit and (1) supplies the claimed short-window term. For p≥1/2 multiplying grid size, (1) and the minimum cost gives per band at least a constant times

    N^(1−ρ) M^(ρ−1/2) L_M^(1−ργ).

Below criticality substitute M≍W^a. At equality the arithmetic progression of L_M from W−O(log W) down to constant gives the stated power, log-log or constant. The whole-window lower bound covers any smaller terms. This completes the candidate proof.

## 4. A guard with polylogarithmic state

Exact greedy deletion is not necessary for the statistical rates. In a real-arithmetic model with unit-cost log and square root, the extra guard can use O(log²(2t)) words and work per round. This is **guard overhead only**. The empirical quantile baseline can retain all previous scores, using linear storage; we do not give a polylogarithmic bound for the whole predictor or claim optimal pathwise editing for the compressed guard.

Write Y_i for cumulative **output** misses through i minus pi (p times i), and f_t(m)=c√(mH(t,m)). Exact admission requires Y_{t−1}+1−p ≤ Y_i+f_t(t−i) for every prefix index 0≤i<t. Partition these indices into maximal aligned dyadic buckets. Singletons are always eligible; a complete bucket of size h≥2 with youngest index j is eligible when

    t−j ≥ h (2+γ+log(t/h)).

Store the minimum Y_i per bucket and admit only if the left side passes against **min Y_i + f_t(t−j)** in every bucket. Otherwise predict the whole space. Since f_t increases with age, admission is safe; forced coverage is safe by right extension. At the next step append the new prefix and merge eligible siblings by minimum. Eligibility persists (the left side grows at rate 1, the right at h/t≤1) and implies child eligibility since the right side increases in h. A left-to-right stack pass with repeated sibling merges gives the maximal partition. For an explicit count, fix h with 2h≤t and set F=2+γ+log(t/(2h)). A surviving size-h bucket with a complete parent has an ineligible parent: its youngest index j satisfies t−j<2hF. Its oldest index j−2h+1 therefore has age less than 2h(F+1). All such disjoint children fit within that suffix, giving at most ⌈2(F+1)⌉ children, plus at most one with an incomplete parent. If 2h>t there is at most one bucket. Summing over 1+floor(log₂ t) levels gives O(log²(2t)) buckets for fixed γ. Each merge decreases stack size; the pass costs at most a constant times the incoming bucket count plus one.

At a deleted miss choose the minimizing index in a failing bucket. For m=t−i and l=t−j, either l=m or m−l<h≤l/L(t,l), hence m≤2l. Differentiating gives

    0 ≤ f_t(m)−f_t(l) ≲ (m−l)√(L(t,l)/l) ≲ √(m/L(t,m)).

The output count on this witness therefore exceeds pm+f_t(m)−1−C√(m/L(t,m)). Repeat the last-deletion proof with this relaxed **real** boundary to upper-bound total deletions by disjoint excess. Its expectation under the oracle obeys the same upper proof: on each short length or endpoint pair the added relaxation costs O(1/λ) in threshold, hence only a constant factor after tilting; lengths below δW remain impossible for large W. Lipschitz transfer still applies. Thus even the critical log-log thresholds survive compression. The key is to store a centered minimum rather than lose an entire bucket of uncentered counts.

### Conservative arithmetic variant

The binary64 diagnostic is not a safe implementation at a quota tie. For fixed rational p and γ, assume either (i) c² is a fixed positive rational or (ii) c² is specified by the critical formula v(p), not assumed rational. In either case the guard alone can instead use polylogarithmic **bit** cost and storage without deciding equality of transcendental numbers:

* Merge a parent only when its youngest age is at least h(2+γ+⌈log₂(t/h)⌉), using integer comparisons. Never split an existing bucket. This stricter test implies exact eligibility at creation, which persists even if the stricter test later jumps. A surviving bucket whose complete parent passes the stricter test must have merged: the stricter right side is nondecreasing along dyadic sizes, so both children are available by induction. The same count holds with F=2+γ+⌈log₂(t/(2h))⌉, since only ineligibility of a complete parent at the current step is needed.
* Keep the centered minima exactly as rationals. For youngest age l use a nonnegative rational lower bound on c²H(t,l) within one unit, and compare the positive part of the required slack squared against l times this bound. This never admits an unsafe miss. The extra loss in slack is at most √l/(c√H(t,l)) by rationalizing the difference. Only the exact quota needs right-extension monotonicity, not its computational lower bound. Thus the same witness proof applies.
* Such enclosures need no precision search near an integer quota. For x≥1 rational, normalize x=2^k y with 1≤y<2; sum 2Σ_{j=0}^{r−1} z^(2j+1)/(2j+1), z=(y−1)/(y+1), with remainder in [0,2z^(2r+1)/(1−z²)]. Use the same formula at y=2 for log 2. Bound log L by applying it at the two rational endpoints. For p<1/2 bound the fixed positive log in v similarly, using its upper endpoint for a lower bound on v. Since z≤1/3 and H=O(log(2t)), r a sufficiently large fixed multiple of ⌈log₂(2t)⌉ suffices even after these products and divisions. Exact finite sums of these rational powers have polynomial bit length in log(2t) (even multiplying all denominators); nesting depth is fixed. This is a construction argument, not a tested production implementation.

## 5. Relation to earlier results

**The disjoint sum has a direct precedent.** Le Boudec and Thiran, [Network Calculus, §9.1.1, pp. 229–231, (9.6)](https://leboudec.github.io/netcal/latex/netCalBook.pdf) ([chapter DOI](https://doi.org/10.1007/3-540-45318-0_9)), represent cumulative losses by an upper bound which is an equality for a greedy shaper. Writing A for cumulative arrivals, β for the shaping curve and X for buffer capacity, the expression is the supremum over disjoint intervals (s,t] of the sum of

    A(t)−A(s)−β(t−s)−X.

Deleting nonpositive terms does not change the supremum. On integer endpoints, identifying A(t)−A(s) with x((s,t]) and the cap with β(t−s)+X gives exactly the functional in §1 for matched time-invariant caps. For the fixed-N relaxation, set X=0 and use its length-only cap as β in that sum; we do not assume a rounded cap meets continuous shaper hypotheses. Our actual caps also depend on the right endpoint. The discrete witness argument supplies the causal prediction interpretation; we claim no priority for greedy clipping, disjoint excess or a generalization to time-varying traffic. The representation by itself does not estimate its expectation for the Bernoulli, scale-dependent problem here.

**A scan is not a sum of repairs.** [Kabluchko and Wang](https://arxiv.org/abs/1211.3301) identify the logarithmic and superlogarithmic length scales for a maximum standardized random-walk increment. We use this distinction, not a limiting-law assertion for a lattice walk. The matching estimate here requires simultaneous disjoint contributions across scales, hence the directional overlap calculation in §3. [Scale-dependent scanning](https://arxiv.org/abs/2107.08296) and [online changepoint grids](https://arxiv.org/abs/2504.09573) are related to the discretization, not guarantees of conservative admission for every stream.

**Different losses.** [Liu](https://arxiv.org/abs/2611.22646) prices prediction-set size with a hard prefix constraint. [Bhatnagar et al.](https://proceedings.mlr.press/v202/bhatnagar23a.html) target strongly adaptive quantile regret. Neither metric is interchangeable with the number of disagreements against the population oracle.

## 6. Evidence and limits

The full-set fallback can be uninformative. The pathwise quota survives drift, not the IID risk calculation. No two-sided guarantee, informative volume bound, field savings or deployment claim is made. The change at p=1/2 is for fixed p; it is not a uniform approximation for sequences of p approaching the median.

Finite checks compared the exact guard, packing and exhaustive nearest feasible sequence on 5,110 binary string/cap pairs, plus 80 exact expectation checks. A separate binary64 diagnostic compared compressed and exact admission limits for 9,216 decisions to tolerance 10^−10. All passed. These checks do not certify the conservative arithmetic construction, asymptotics or priority. In `notes/window-00004` run `python3 -B -m unittest -v test_window_coverage`.

AI-assisted derivation, implementation and critique under founder direction. No independent human verification or priority determination.

**Suggested citation.** APORILUME. The cost of protecting every time window. Research Note 00004, v0.1.0. https://aporilume.com/
