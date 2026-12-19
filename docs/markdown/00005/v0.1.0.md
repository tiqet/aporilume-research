# The cost of restricting an estimator to sample-dependent linear weights

APORILUME · Research Note 00005 · v0.1.0 · December 2026 · Unreviewed research note

A randomized survey can select strongly dependent samples, and the target itself can change with the sample. Can an arbitrary nonlinear rule be arbitrarily better than the best choice of linear weights for each realized sample and target?

## 1. Contribution relative to prior work

[Chen, G. Valiant and P. Valiant (2020)](https://proceedings.neurips.cc/paper/2020/file/d34a281acc62c6bec66425f0ad6dd645-Paper.pdf), Theorem 1, Fact 1 and the discussion on p. 4, give an efficient approximation relative to the optimal semilinear scheme, exhibit a strict gap, and conjecture a small constant bound relative to unrestricted estimation. [Brown-Cohen (2021)](https://arxiv.org/abs/2112.13832) gives faster semilinear approximations and a combinatorial sufficient condition for large risk. The semidefinite program (SDP), minimax interchange and Gaussian sign rounding are prior ingredients. Our candidate contribution is to lower-bound **every** estimator using the same SDP, without multiplying two approximation losses. We use Gaussian projection on the estimator itself, not just rounding the quadratic objective of a fixed rule.

## 2. Minimax comparison

Fix a known finite design: state s of probability q_s>0 reveals its identity and the coordinates A_s of an unknown fixed x in [−1,1]^n. The state law is independent of x. The requested answer is b_sᵀx, for any specified real b_s. In particular b_s may average a nonempty target subset B_s; overlap with A_s is allowed. Risk is the supremum over fixed x of expected squared error over the design. Estimator randomization can be averaged out by Jensen. Let R be the infimum over arbitrary rules f_s(x_{A_s}) and L the infimum over linear rules a_sᵀx with a_s supported on A_s. Set

    M(a) = Σ_s q_s (a_s−b_s)(a_s−b_s)ᵀ,
    D = inf_a max_{G positive semidefinite, diag G=1} tr(G M(a)).

Then

    R ≤ L ≤ D ≤ (π/2) R.

In words, when R>0 the best semilinear rule has worst-case mean squared error at most π/2 times that of the best unrestricted rule. When R=0 all three values vanish. This is a bound on L/R, not a proof that π/2 is sharp.

The elliptope is the set of positive semidefinite matrices with unit diagonal. The SDP in [Chen et al., extended version, equations (8)–(9)](https://www.cs.purdue.edu/homes/pvaliant/RCWC.pdf) permits diagonal entries at most one. For any such G, adding the diagonal matrix with entries 1−G_ii preserves positive semidefiniteness and increases the trace objective weakly for every a, since M(a) has nonnegative diagonal. Thus the two maximizations agree. We compare this existing relaxation with all estimators; we do not introduce a new solver.

**Optional unbiased version.** The same chain holds if both estimator classes and the SDP are required to be design-unbiased: Σ q_s f_s(x_{A_s}) = Σ q_s b_sᵀx for every x. In the SDP impose Σ q_s(a_s−b_s)=0. Assume feasibility, equivalently each coordinate with nonzero average target weight is observed with positive probability (necessity by varying that coordinate; sufficiency by inverse inclusion weighting). This compares like with like, not unbiased risk to unrestricted biased risk.

## 3. Proof by projection

For fixed weights the risk is max_x xᵀM(a)x, attained on sign vectors by convexity. Their rank-one Gram matrices are feasible, proving L≤D. For the other direction, the elliptope is compact convex. The objective is continuous, affine in G and convex in a on the allowed linear or affine space. [Sion’s minimax theorem](https://msp.org/pjm/1958/8-1/p14.xhtml) gives D=max_G inf_a tr(G M(a)); the compact side is the maximizer. In fact the outer primal infimum is attained since G=I controls Σ q_s ‖a_s−b_s‖².

Fix **any** feasible G. Choose unit vectors u_i with Gram matrix G and a standard normal vector g in their ambient Euclidean space. Use the same prior for every state:

    X_i = sign⟨u_i,g⟩,    κ=√(2/π),    E[g X_i]=κ u_i.

The last identity follows by resolving g along u_i and using E|N(0,1)|=κ. For any rule define w_s=E[g f_s(X_{A_s})]/κ. This lies in the span of the observed u_i: every orthogonal Gaussian coordinate is independent of all observed signs and has mean zero. Thus write w_s=Σ_i a_{si}u_i using only A_s. The coefficients may depend on G. For Z_s=f_s(X_{A_s})−b_sᵀX, Bessel's inequality for the orthonormal coordinates of g gives

    E Z_s² ≥ ‖E[g Z_s]‖² = (2/π)(a_s−b_s)ᵀG(a_s−b_s).

No linearity of the conditional mean of a sign is presumed. There is no inverse Gram matrix in this step. With no unbiasedness requirement this also covers singular G directly.

**Unbiasedness and singular matrices.** In the unbiased version take G strictly positive definite first. Applying E[g ·]/κ to the pointwise design identity shows Σ_i [Σ_s q_s(a_{si}−b_{si})]u_i=0. Independence in the linear-algebra sense forces all bracketed coefficients to vanish. For singular G use G_ε=(1−ε)G+εI: the infimum of the trace objective under the same affine constraint at G_ε is at least (1−ε) times its value at G by positivity. This direction avoids assuming continuity of optimal coefficients as the rank drops.

For every f, its worst-case risk dominates its risk averaged over X. Sum the displayed inequality with weights q_s, lower-bound by the inner infimum, then take the supremum over G (letting ε decrease to zero if necessary). This proves R≥(2/π)D. In particular, different projected rules for different G do **not** give a single linear rule by themselves; the minimax interchange is essential.

## 4. Consequences and limits

* With an explicit list of states the usual elliptope dual gives a convex program: minimize Σ d_i subject to diag(d) ≽ M(a) with the same support and optional unbiasedness constraints. Strong duality follows from G=I; the Schur complement with an identity block and columns √q_s(a_s−b_s) makes the constraint affine. A feasible solution within additive η of D has worst risk ≤(π/2)R+η. The explicit program uses the state probabilities. Theorem 1 of Chen et al. uses sample access to the design; we do not establish a new sample-access or polynomial bit-complexity guarantee. Applying a second approximation to L could multiply factors; the displayed bound instead compares D directly to R.
* The inequalities hold pointwise in the design, hence also after optimizing over **the same** allowed collection of designs. This does not make an exponentially large design space efficient to search. In particular it applies to bounded potential-outcome tables with exogenous random assignment and known exposure labels: each assignment reveals coordinates, the causal contrast is fixed. See [Minimax designs and estimators for causal inference under network interference](https://arxiv.org/abs/2611.08560). General bounded intervals first require midpoint centering, hence affine predictions in the original coordinates.
* The sign prior is supported on cube vertices; it suffices for the lower bound. If the population is restricted by relations between coordinates the prior may be invalid. A general linear observation can reveal several signs outside the corresponding Gaussian span; the argument is for coordinate access, not arbitrary sketches. No sharpness, field improvement, adaptive value-dependent design or nonsquared-loss claim.

## 5. Checks and provenance

The finite diagnostic computes conditional Bayes risks from sign patterns independently of the projection argument. It uses three planar unit vectors at 0°, 60° and 120° and an orthogonal fourth vector. For all 16 observation subsets and 81 targets with entries in {−1,0,1}, the Bayes risk was at least 7/11 times the squared distance of the target vector combination from the observed span. This rational factor is slightly weaker than 2/π. With no observations and target (1,1,0,0), the Bayes risk is 8/3 and the squared distance is 3. Thus replacing the factor by one fails in this comparison. That example is not itself a separation of the minimax risks.

For an equally likely single draw of either of two coordinates targeting their mean, pointwise unbiasedness forces the outputs to be x₁+h and x₂−h for a constant h, by separation of variables. Worst risk (1+|h|)² has minimum 1. With h=0 and correlation −1+ε the trace equals 1−ε/2, illustrating the direction of the singular-limit inequality.

Run `python3 -B -m unittest -v test_semilinear_gap` in `notes/semilinear-00005`. The finite checks do not certify the universal proof. The result addresses the stated 2020 conjecture; it does not establish that the question remained open or that this proof has priority. AI agents developed the argument, wrote the diagnostics and prepared this note. The founder set the research direction and authorized publication. APORILUME is the issuing project, not a human author. No independent human verification or empirical savings claim.

**Suggested citation.** APORILUME (2026). The cost of restricting an estimator to sample-dependent linear weights. Research Note 00005, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00005-v0.1.0
