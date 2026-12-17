# Buying before a deadline without knowing the price distribution

APORILUME · Research Note 00003 · v0.1.0 · Candidate results

A buyer must take one of n independent offers from the same unknown law.
How much does the buyer lose, in the worst case, by not seeing future
prices? We obtain the same order as for a buyer who knows the law, using
only the horizon and the price range. We also quantify the cost of limiting
the number of distinct acceptance prices before the last offer.

**Problem.** Observe n≥2 IID costs in [1,b] in sequence, take one irrevocably,
forced to take the last if necessary. Compare expected cost to the expected
minimum P, not the expectation of the realized ratio. Write V for the minimum
expected online cost knowing the law. Set q=1−1/n, a=q^n, L=ln b and
D=min(n,1+L). The two theorem bounds use absolute constants.

**Contribution relative to prior work.** For the same bounded IID offers
and compulsory purchase, [Li and Wu](https://arxiv.org/html/2609.06464v1)
(Theorems 1.1 and 1.3, §6, Appendix C) give a no-sample schedule but leave
a factor 1+L between b^a/(1+L) and b^a. We rescale their cutoffs and use
one Hardy integral across all decisions to match the informed worst-case
order uniformly in n and b. The two-sided bound for deterministic fixed
schedules quantifies how many prices suffice to retain that order. Its
converse does not cover randomized or adaptive schedules. The informed
region is classical (§4); priority of the estimates remains unresolved.

**Candidate theorem.** Put R=b^a / D^(1−a). For every n≥2 and b≥1,

    R/2 ≤ sup_law V/P ≤ inf_policy sup_law C_policy/P ≤ 17 R,

where C_policy is expected cost and the infimum is over policies knowing
only b,n. No continuity assumption is needed. The last bound is attained
as a guarantee by an explicit
deterministic threshold policy. For bounded L use the unscaled Li–Wu schedule,
and for large L use the rescaled one below. The reason is
that the same survival function cannot saturate the separate Hölder bounds
at all the dynamic-programming cutoffs. Only D scales need to be paid for.

## 1. A matching hard distribution

Write G(x)=Pr[X>x]. The prophet pays P=1+∫₁ᵇ G^n and the online recursion
is v₀=b, vᵢ=1+∫₁^{vᵢ₋₁} G, with V=vₙ. First suppose L≤n. Use survival
G(x)=(Dx)^(−1/n) on [1,b), putting the residual masses at 1 and b.
This is just max(1,Z/D) for Z drawn from Li–Wu §3.2 at endpoint Db.
Then P=1+L/D≤2 and vᵢ≥D^(−1/n) vᵢ₋₁^q by integrating the lower bound
G(vᵢ₋₁−) on the entire interval from zero. Iteration gives the claim.

For L>n the continuous law would waste mass between the n cutoffs. Start
w₀=b and set wᵢ=n^(−1/n) wᵢ₋₁^q for i=1,…,n. If wₙ≤1 then the trivial
ratio one suffices. Otherwise on [wᵢ,wᵢ₋₁) use the constant survival
(n wᵢ₋₁)^(−1/n); on [1,wₙ) extend the innermost step. Each step costs
at most 1/n of prophet integral, including the extension in the last step.
By induction vᵢ≥wᵢ, since the survival below wᵢ₋₁ is at least wᵢ/wᵢ₋₁.
Thus V/P≥wₙ/2=b^a/(2D^(1−a)).

## 2. What is the price of limiting the number of thresholds?

Allow at most k distinct predetermined cutoffs before the compulsory last
draw, 1≤k≤n−1. Accept at equality. Let W_k be the infimum over these
deterministic law-independent schedules of their worst-case ratio. Divide
n−1 into k positive integers m₁,…,m_k, balanced (differ by at most one),
largest first. Append m_{k+1}=1 for the forced draw. Define

    H = ∏_{j=1}^k (1+m_j/(n−1)),   E = q/H,
    B = min(k+1,1+L),               T = (bB)^E/B.

**Second candidate theorem:** T/3 ≤ W_k ≤ 21T. This recovers the single
threshold exponent q/2 (Li–Wu, Theorem 1.2) and gives E=a, B=D for
k=n−1. Count the forced draw separately when comparing with their Appendix C.
It is not a lower bound against randomized mixtures, adaptive thresholds
or law-dependent schedules for restricted k.

### A schedule-specific adversary

Clip cutoffs to [1,b] (accepting 1 cannot hurt), then sort increasingly.
Indeed swapping consecutive cutoffs h>l saves, conditional on arrival,
Pr(l<X≤h) Pr(X≤l) times the difference of the respective conditional means
(zero for an empty event); the continuation probability is unchanged.
Group equal pre-final cutoffs with multiplicities r_i, and append b even if
already present. Write x_j for each cutoff, u_j=ln(B x_j) and

    M = max_j [q u_j − Σ_{i<j} r_i u_i/n].

Each u_j ≤ (M+Σ_{i<j} r_i u_i/n)/q. Hence the numerator on the right
grows by at most a factor 1+r_j/(n−1) per block. Applying this through
the final cutoff gives ln(Bb)≤MH/q: splitting a positive integer part
in two increases the product, and balancing any pair increases it when
their difference exceeds one. Thus exp(M)/B≥T.

Take a maximizing j (never the second of duplicate b's unless all scores
are zero, when take the first). Construct a law ending at x_j with
G(x_i)≥(B x_i)^(−1/n) for i<j and mass ≥(B x_j)^(−1/n) at x_j.
If L≤k+1 truncate the earlier power law with D replaced by B at x_j;
P≤1+L/B≤2. Otherwise B=k+1. For i<j choose endpoints y_i strictly
between x_i and x_{i+1}, at most 2x_i. Set y₀=1, y_j=x_j, and on
[y_{i−1},y_i) use survival (B x_i)^(−1/n), i=1,…,j, zero thereafter.
Each interval adds at most 2/B to P, hence P≤3. For x_j=1 simply use
the point mass. Reaching block j and drawing x_j immediately contributes
at least exp(M)/B to expected cost. This proves the restricted lower bound.

### The shared-mass upper bound

For x>0 define A(x)=(1/x)∫₀ˣ G and F(x)=x A(x)^n. Hölder gives F(x)≤P,
but the required fact is an **integrated** bound

    ∫₀ᵇ F(x) dx/x ≤ (n/(n−1))^n P ≤ 4P.

This is Hardy's inequality. Directly, integrate (∫₀ˣG)^n x^(−n) by parts,
discard the nonpositive upper boundary term (the lower term vanishes), then
apply Hölder to (n/(n−1))∫ A^(n−1)G.

Take S=B for L≥16, otherwise S=1. Accept at or below θ_j throughout
block j, where

    θ_{k+1}=b,   ln(S θ_j)=ln(S θ_{j+1})/(1+m_j/(n−1)).

All cutoffs are at least one since H≤e and L/e≥ln(1+L) for L≥16.
For k=n−1 this is θ_j=(bS)^(q^(n−j))/S, precisely Li–Wu §4.3 at endpoint
bS divided by S. Applying their guarantee directly to SX gives only (bS)^a
for the ratio: the prophet cost scales too. The integrated estimate below
recovers the missing factor S up to constants. Put t_j=(S θ_j)^q/S,
so t₁=(bS)^E/S and t_{j+1}/t_j=(S θ_j)^(m_j/n).

In one block abbreviate θ=θ_j, m=m_j, c=(Sθ)^(1/n), u=G(θ), y=cu,
z=cA(θ), Z=max(1,z). Then 0≤u≤y≤z. With continuation charged at t_{j+1},
the expected cost conditional on entering, divided by t_j, is

    (z−y) Σ_{i=0}^{m−1} u^i + y^m ≤ Z^m.

Indeed the accepted first moment is θ(A−u), including ties, and
Z^m−y^m=(Z−y)Σ Z^{m−1−i}y^i dominates the first term. In the last
block u=0 so no continuation is needed. By backward induction, inflating
the continuation by any factor ≥1 inflates total cost by at most that
factor. Consequently, with weights p_j=m_j/n, weighted AM–GM gives

    C ≤ t₁ ∏ max(1,S F(θ_j))^p_j ≤ t₁ (1+S Σ p_j F(θ_j)).

When S=1 the product itself is ≤P, giving C/P≤b^E≤17T for L<16.
Otherwise partition (0,b] at the cutoffs. With h_j=ln(θ_j/θ_{j−1})
(h₁ infinite), monotonicity of A gives mass ∫ F(x) dx/x on interval j
at least (1−exp(−h_j)) F(θ_j). For j>1,

    h_j = m_{j−1} ln(B θ_{j−1})/(n−1) ≥ p_j L/e,

using the decreasing block sizes and H≤e. Since 1/(1−exp(−h))≤1+1/h,

    B Σ p_j F(θ_j) ≤ 4P B (max p_j + e/L).

Here (k+1)max p_j≤2: if m₁≥2 then n≥k(m₁−1)+2,
and if m₁=1 all sizes are one. Thus C/P≤[1+4(2+17e/16)]T≤21T.
For k=n−1 replace 2 by 1, giving ≤17R. The informed lower bound
applies even against randomized policies by backward induction.

Thus a single explicit deterministic policy, using neither samples nor the
law, matches the worst-case order of the informed optimum simultaneously
in n and b. This does not imply a constant ratio to the informed policy on
each individual law.

## 3. The threshold scale matters

Here is a stress case for the actual unscaled policy, not just its published
bound. Let L→∞ and n≥L², and use a two-point law on 1 and x=b^(q^(n−1)),
with Pr[X=x]=x^(−1/n). The first unscaled threshold equals x, so its expected
cost is at least x^q=b^a while P=1+(x−1)/x<2. Thus the worst-case improvement
factor grows as D^(1−a); the previously known policy cannot be rescued just
by reanalyzing its guarantee. With strict inequality acceptance use x just
below the threshold. On the other hand a law concentrated at a single point
gives ratio one for every feasible forced policy. No distributional or field
performance gain is inferred.

**Threshold complexity.** Write N=n−1. Along a sequence of instances there
exist deterministic fixed schedules with at most k pre-final cutoffs attaining
the informed worst-case order iff L(1/k−1/N) stays bounded. The comparison
constant can depend on that uniform bound. Indeed
ln(E/a)=Σ [m_j ln(1+1/N)−ln(1+m_j/N)] over pre-final
blocks. Each bracket is between m_j(m_j−1)/(8N²) and m_j(m_j−1)/(2N²):
sum successive drops of the log increments using 1/4≤−ln''(1+x)≤1
on [0,1] (second derivative with respect to x). The sum of m_j(m_j−1)
is at least N(N/k−1) by Cauchy and at most twice this: for N/k≥2 use
m_j−1≤N/k; otherwise the sum is 2(N−k). Since 1/4≤a≤E≤1, E−a is thus
comparable to 1/k−1/N. Now T/R=(bB)^(E−a)(D/B)^(1−a). If the condition
holds then D/B is bounded: either k≥N/2 or L/k is bounded. Conversely
T/R≥exp((E−a)L). In particular when L grows but L=o(n), order ln b
cutoffs suffice and fewer by a diverging factor do not.

## 4. What follows from the classical informed region?

For b>1 write X=1+(b−1)U. Let t and p denote the optimal online cost and
expected minimum for IID U in [0,1]. For rewards 1−U the corresponding
optimal stopping value and expected maximum are 1−t and 1−p. Thus the
complete IID region of [Kertz (1986)](https://doi.org/10.1016/0047-259X(86)90095-3)
already determines the exact informed answer. See also Saint-Mont (2002),
[A Simple Derivation of a Complicated Prophet Region](https://doi.org/10.1006/jmva.2000.1972).
If H_n(p) is the largest
feasible t at p, then that answer is

    sup_{0≤p≤1} [1+(b−1)H_n(p)] / [1+(b−1)p].

Here H_n is the reflected inverse boundary, not the block product H.
The following derivation evaluates its order directly from the feasible
region, without assuming asymptotics from Kertz's recursive formulas.
For 0<p≤1 put J=ln(1/p), d=min(n,1+J). Uniformly,

    H_n(p) ≍ (p/d)^(1−a),

where ≍ means bounded above and below by absolute constant multiples.
At p=0 both costs vanish. To see the upper bound, reuse G,A,F for U.
Start v₀=1, v_{i+1}=v_i A(v_i), v_n=t. The values decrease weakly and

    t = ∏_{i=0}^{n−1} F(v_i)^{q^(n−1−i)/n}.

If J≤1 then F≤p suffices. If t≤p^(7/8), the bound also follows since
1−a≤3/4 and exp(−J/8)(1+J)^(3/4) is bounded. Otherwise J>1 and
A(v_i)^n≤p/v_i≤p/t<p^(1/8). Thus each interval [v_{i+1},v_i]
contributes at least (1−exp(−J/(8n)))F(v_i) to the Hardy integral by
monotonicity of A. Summing yields Σ F(v_i)≤4p(1+8n/J).
The product weights sum to 1−a and are at most 1/n. Weighted AM–GM gives

    t ≤ [4p(1+8n/J)/(n(1−a))]^(1−a) ≲ (p/d)^(1−a).

Conversely take δ=p/(4d). Start w₀=1 and set w_{i+1}=δ^(1/n) w_i^q,
so w_n=δ^(1−a). For d=n put survival w_{i+1}/w_i on [w_{i+1},w_i),
i=0,…,n−1, extending the last interval down to zero. This costs at most
nδ in prophet expectation. For d=1+J use survival min(1,(δ/x)^(1/n))
on (0,1), costing δ(1+ln(1/δ))≤p since ln(4d)≤3d. In both cases survival
is zero at 1 and at least w_{i+1}/w_i below w_i. Hence v_i≥w_i by induction.
If the prophet expectation is p′<p, replace U by λ+(1−λ)U with
λ=(p−p′)/(1−p′); the minimum now has expectation p and t cannot decrease.
At p=1 this adjustment gives the point mass at one.

Substituting p=1/b gives the informed lower order R. For b≥2 and
p≤b^(−1/2), d≥D/2, so the ratio is at most a constant times
1+R (bp)^(1−a)/(1+bp), with R bounded away from zero since a≥1/4.
For p>b^(−1/2) use t≤p^(1−a) to bound the ratio by p^(−a)≤b^(a/2)=O(R).
Bounded b is immediate. Thus the informed rate is an estimate of a classical
boundary. This argument alone gives neither a law-independent stopping rule
nor a lower bound with a restricted cutoff budget stronger than the informed one.

## 5. Scope, evidence and attribution

The unrestricted cutoffs and power-law example are rescalings, not new
families. The joint guarantee uses the integral budget and block inequality;
the restricted converse lets the adverse law depend on the deterministic
schedule. No claim concerns optimal constants, dependent offers,
unknown support, or observed purchasing savings.

[The IID Prophet Inequality with Limited Flexibility](https://arxiv.org/abs/2210.05634)
studies reward maximization. An α approximation to the reflected maximum
only gives cost ≤αP+(1−α)b, not the asserted uniform rate for fixed α<1.
[Livanos and Mehta](https://arxiv.org/abs/2411.19851) study fixed-law
asymptotics; [Azar and Biran](https://arxiv.org/abs/2611.39782) supply
extra copies. [The Price of Universality](https://arxiv.org/abs/2612.18802)
allows knowledge of the distributions and varies utility and arrival order.
These are different information or resource constraints.

The Kertz region statement was checked against the abstract, not the full
1986 text. The estimate in §4 is proved here, not attributed as a quoted
asymptotic theorem. Priority remains unresolved. AI agents developed the arguments, wrote the diagnostics and prepared this note under founder direction. Model critiques are not independent human verification.

Exact Python diagnostics cover finite cases only. In the accompanying
`notes/prophet-00003` directory run `python3 -B -m unittest -v test_prophet`.
The checks do not certify the proofs or the literature assessment.

**Suggested citation.** APORILUME. Buying before a deadline without knowing the price distribution. Research Note 00003, v0.1.0. https://aporilume.com/
