# Weak-Contrast Asymptotics of Nyström Approximation: Quadratic and Cubic Spectral Obstructions

APORILUME · Research Note 00008 · v0.1.0 · December 2026 · Unreviewed research note · Priority undetermined

**Abstract.** When all eigenvalues approach one along a fixed ray, how far can optimal column selection fall below the volume-sampling mean in the worst orientation? We identify the quadratic coefficient as a minimax over weighted cuts. Its vanishing is independent of the interior subset size and equivalent to an additive structure on squared off-diagonal entries. On that zero set, for 3 ≤ k ≤ n − 3, the cubic coefficient exists even for disconnected representatives. Triangle products give a lower bound that survives optimization. For nontrivial two-level spectra admitting real equiangular Parseval frames in this range we prove strict cubic order and compute the coefficient for triples and their complements. A six-dimensional construction certifies strict cubic order also for infinitely many simple spectra. These are local results, not a solution of the general sharp-ratio problem.

## 1. The orbit problem and its expansion

For real positive definite $K$ and $I\subseteq[n]$ of cardinality $k$, let $E_I$ be the trace of the Nyström residual

$$K-K_{:I}K_{II}^{-1}K_{I:}.$$

We take $n\ge4$, $2\le k\le n-2$, and a fixed nonzero $a\in\mathbb R^n$ with $\sum_i a_i=0$. Let $O(a)$ denote the real symmetric matrices of spectrum $a$, and put $K=\mathrm{Id}+\varepsilon X$ with $X\in O(a)$ and $0<\varepsilon<1/\max_i|a_i|$. The spectrum $\lambda=1+\varepsilon a$ is prescribed, including multiplicities. In the notation of Simons Problem 4.7 [1], with $e_j$ elementary symmetric,

$$x_k=\max_{X\in O(a)}\min_I E_I,\qquad y_k=(k+1)\frac{e_{k+1}(\lambda)}{e_k(\lambda)},\qquad \Delta_k=y_k-x_k.$$

For fixed orientation, multiplying $E_I$ by $\det K_{II}$ gives the sum of determinants of one-index extensions by Schur complementation. Summing counts each extension $k+1$ times. Thus $y_k$ is the mean under probabilities proportional to those positive selected determinants [2]. In particular $\Delta_k\ge0$, with equality precisely if there is an orientation equalizing all errors: the orbit is compact, all functions continuous and the law has full support. We consider the **difference**, not the supremum of $y_k/x_k$ over spectra [3]. Limits below are one-sided at zero with $n,k,a$ fixed. The zero ray is trivial. No uniform contrast threshold is asserted.

**Dependence of results.** Section 2 derives the common zero criterion from the cut limit. Section 3 uses it to establish the cubic limit and its obstructions. Sections 4 and 5 are separate applications: two spectral levels and a simple spectrum. Sections 6–9 separate formal proofs, diagnostic evidence, prior work and references.

### 1.1. A uniform expansion

Write $N=\binom nk$, $D_I=\sum_{i\in I} X_{ii}$ and $C_I=\sum_{i\in I,j\notin I}X_{ij}^2$, counting each crossing edge once. Set

$$C_0=\frac{k(n-k)\sum_i a_i^2}{n(n-1)},\qquad Y_3=\frac{k(k-1)(n-k)\sum_i a_i^3}{n(n-1)(n-2)}.$$

Put $Z_I=\operatorname{tr}(X_{II}X_{I,I^c}X_{I^c,I})$ and $U_I=Y_3-Z_I$. Uniformly over the orbit and subsets,

$$v_I:=y_k-E_I=\varepsilon D_I+\varepsilon^2(C_I-C_0)+\varepsilon^3 U_I+O(\varepsilon^4).$$

**Proof.** The trace on the unselected block is $n-k-\varepsilon D_I$ before subtracting the Schur correction. In that correction expand $(\mathrm{Id}+\varepsilon X_{II})^{-1}$ as identity minus $\varepsilon X_{II}$ plus $\varepsilon^2 X_{II}^2(\mathrm{Id}+\varepsilon X_{II})^{-1}$. The final contribution to the error is nonpositive, with magnitude at most $\varepsilon^4 C_I M^2/(1-\varepsilon M)$ for $M=\max_i|a_i|$. The coefficient of $\varepsilon^j$ in $e_l(\lambda)$ is $\binom{n-j}{l-j}e_j(a)$, taking invalid binomials as zero. Substituting $e_1(a)=0$, $e_2(a)=-\sum_i a_i^2/2$ and $e_3(a)=\sum_i a_i^3/3$ into the quotient gives $y_k=n-k-\varepsilon^2 C_0+\varepsilon^3Y_3+O(\varepsilon^4)$.

## 2. The quadratic coefficient

Let $O_0(a)$ be the hollow (zero-diagonal) part of the orbit. It is nonempty: a traceless symmetric form has a unit vector of Rayleigh quotient zero, and compression to its orthogonal complement preserves zero trace, allowing induction. Write $c(I)=\sum_{i\in I}c_i$. A centered vector has coordinate sum zero.

**Theorem 2.1 (balanced cuts).** The following minimum is attained:

$$G_k(a):=\lim_{\varepsilon\downarrow0}\frac{\Delta_k}{\varepsilon^2}=\min_{B\in O_0(a),\ \sum c_i=0}\max_I[c(I)+C_I(B)-C_0].$$

It is nonnegative and invariant under $k\mapsto n-k$. For fixed $B$ the inner minimum equals the largest expectation of $C_I(B)-C_0$ under a law on the $k$-sets with every vertex included with probability $k/n$.

**Proof.** In the uniform law, an ordered edge crosses in the specified direction with probability $k(n-k)/(n(n-1))$. For hollow $B$ this gives mean cut $C_0$. Complementation negates $c(I)$ and preserves the cut. For centered $c$, conditional on including vertex $i$, the mean of $c(I)$ is $(n-k)c_i/(n-1)$. Thus an upper bound on the maximum subset sum bounds every coordinate above and hence below. Nonnegative cuts give compact sublevels. The epigraph LP for fixed $B$ has dual weights summing to one whose vertex marginals annihilate every centered vector. They must all equal $k/n$. Finite LP duality [10] applies since uniform is feasible and the primal has a finite minimum. An extreme law needs at most $n$ atoms, as normalization follows from the marginals.

For the lower limit, minimize $\max_I v_I$ over the orbit. Any fixed hollow trial gives $O(\varepsilon^2)$. At optimizers the expansion therefore bounds $\max_I D_I/\varepsilon$ above. The conditional mean argument bounds the scaled diagonal. Along a subsequence realizing the lower limit take $X\to B\in O_0(a)$ and $\operatorname{diag} X/\varepsilon\to c$. The limit of the finite maximum is at least the stated minimum.

For the upper limit suppose first that the nonzero-edge support of $B$ is connected. For skew $A$ the diagonal of $[A,B]=AB-BA$ has entries $2\sum_j A_{ij}B_{ij}$. Each edge supplies a multiple of a coordinate difference; a spanning tree spans the centered space [5]. Choose $A$ giving $c$ and conjugate by $\exp(\varepsilon A)$, preserving the spectrum and realizing diagonal $\varepsilon c+O(\varepsilon^2)$.

Connected hollow representatives are dense here. For a disconnected one rotate an incident vertex toward a vertex of another component. The corresponding principal two-by-two block vanishes, so the diagonal stays zero. Small nonzero angles preserve old edges and introduce a joining edge to a neighbor of the first vertex. Repeat finitely with arbitrarily small total displacement. At fixed $c$, first take the contrast to zero for each fixed connected approximation, then pass to $B$. No uniform bound on the skew generator or smooth optimizing branch is needed.

### 2.2. A distance estimate and the common zero set

For any $X$ write the unordered edge weights as

$$X_{ij}^2=\alpha_i(X)+\alpha_j(X)+R_{ij}(X),\qquad \sum_{j\ne i}R_{ij}=0.$$

This is the orthogonal projection onto additive weights and its residual: degrees of the additive part are $(n-2)\alpha_i+\sum_j\alpha_j$, an invertible linear map. Do not impose nonnegativity on individual $\alpha_i$. The additive cut is $(n-2k)\alpha(I)+k\sum_i\alpha_i$. Define $W_kR(I)=-2\sum_{i<j,\ i,j\in I}R_{ij}$. This is the residual cut. It is centered and orthogonal to vertex scores, by summing first over sets containing each vertex. Using Euclidean norms (each pair counted once),

$$\|W_kR\|^2=4\binom{n-4}{k-2}\|R\|^2.$$

Indeed in the ordered product expansion the sums over identical, incident-distinct and disjoint edge pairs are respectively $1,-2,1$ times $\|R\|^2$ by zero row sums. Their multiplicities are $\binom{n-j}{k-j}$ for $j=2,3,4$. This is the degree-two slice decomposition [7].

**Theorem 2.2 (common zero criterion).** Put $\rho=\min_{B\in O_0(a)}\|R(B)\|$ and $h=\binom{n-4}{k-2}$. Then

$$2\rho\sqrt{\frac{h}{N(N-1)}}\le G_k(a)\le 2\rho\sqrt{\frac{h(N-1)}{N}}.$$

Thus $G_k=0$ at one interior size iff the set $\mathcal A$ of hollow orbit representatives with additive squares is nonempty, iff it vanishes at every interior size.

**Proof.** A centered $N$-vector of maximum $b$ has squared norm between $Nb^2/(N-1)$ and $N(N-1)b^2$: apply Cauchy to the other entries for the first bound, and concentrate the nonnegative slacks from $b$ for the second. Every corrected score retains the residual component. Conversely at a minimizing hollow matrix choose

$$c_i=-(n-2k)(\alpha_i-\bar\alpha),\qquad \bar\alpha=\frac1n\sum_i\alpha_i.$$

Only the residual remains. The two norm bounds now give the result. Equivalently a constant corrected cut homogenizes to zero pair totals on each $k$-set; pair inclusion is injective [6]. On a fixed norm sphere, exceptional spectra form a compact set by continuity of eigenvalues on the bounded closed hollow additive-square set, including permutations. Strict directions therefore have open neighborhoods, but this gives no common contrast threshold.

## 3. What remains when the quadratic term vanishes?

Assume $3\le k\le n-3$ and $G_k=0$. Let $\Pi$ project orthogonally off the pair inclusion columns $I\mapsto 1_{p\subseteq I}$, one per unordered pair $p$. Their span contains constants and vertex columns by summation. Write $u$ for the uniform law on the $k$-sets, and $\mathcal P$ for laws giving every pair inclusion probability $k(k-1)/(n(n-1))$. For each triple $T=\{i,j,l\}$ put $t_T(X)=X_{ij}X_{jl}X_{li}$ and $f_X(I)=\sum_{T\subseteq I,\ |T|=3}t_T(X)$.

**Theorem 3.1 (cubic limit and lower bounds).** The following finite one-sided limit exists:

$$L_k(a)=\lim_{\varepsilon\downarrow0}\Delta_k/\varepsilon^3.$$

It satisfies

$$L_k\ge\min_{B\in\mathcal A}\max_{p\in\mathcal P}6(\mathbb E_p-\mathbb E_u)f_B\ge\frac{6\min_{B\in\mathcal A}\|\Pi f_B\|}{\sqrt{N(N-1)}}.$$

A positive bound proves strict cubic order. Zero is inconclusive. The minimum over **all** representatives matters: one nonzero projection alone is not a certificate.

**Proof: the surviving component.** The first two orders of the expansion are in the pair span, including for nonhollow matrices, since a cut is the sum of selected degrees minus twice the internal weight. In the identity

$$Z_I=\operatorname{tr}(X_{II}(X^2)_{II})-\operatorname{tr}(X_{II}^3)$$

the first trace and the repeated-index terms of the second use at most two selected indices. Six ordered terms remain per distinct triple. Thus

$$\Pi v=6\varepsilon^3\Pi f_X+O(\varepsilon^4).$$

At actual optimizers, the proof of Theorem 2.1 gives $\operatorname{diag} X=O(\varepsilon)$. Every cluster point lies in $\mathcal A$: extract also the scaled diagonal, then the limiting corrected scores have zero maximum and zero mean, forcing additive squares. The uniform mean of $v$ is $O(\varepsilon^4)$. Indeed the mean of $D$ is zero and the mean of $C-C_0$ is $-k(n-k)\|\operatorname{diag} X\|^2/[n(n-1)]$. In the sum for $Z_I$, two indices are selected and one excluded. The distinct ordered triples occur with probability $k(k-1)(n-k)/[n(n-1)(n-2)]$; the terms in the full trace of $X^3$ with coincident indices cost $O(\varepsilon)$. Hence the mean of $U$ is $O(\varepsilon)$.

All laws in $\mathcal P$ agree with uniform on the pair span. Subtract the uniform expectation and bound each expected score above by the maximum. Along a subsequence realizing the lower limit, pass first to a cluster point $B$, then maximize over laws. This gives the first lower bound. For fixed $B$ the inner value is also the minimum of $\max_I(U_I(B)+h_I)$ over centered pair-span vectors $h$, by the same LP duality as before. Here $U(B)$ is centered and has projection $6\Pi f_B$. The centered norm bound of §2.2 gives the second inequality.

**Proof: recovering the cubic scale.** Fix $B\in\mathcal A$ and choose $c$ as in §2.2. A connected representative admits a rotation realizing diagonal $\varepsilon c+O(\varepsilon^2)$ and changing squared entries by $O(\varepsilon)$. The quadratic score cancels, so $\Delta_k=O(\varepsilon^3)$. For $n=2k$ no rotation is required. Density alone does not give the needed rate for disconnected support.

In the disconnected case partition into a component and its complement. All cross pairs have $\alpha_i+\alpha_j=0$, so the two sides have opposite constant parameters. If both had size at least two, both parameters would be nonnegative and hence zero, impossible. There is one isolate and a nonzero clique, $B=0\oplus H$. Label the isolate 0. The traceless block $H$ is indefinite. Choose a unit vector $w$ in it with Rayleigh value $\lambda_*$ of the sign of $c_0$; if $c_0=0$ skip the first rotation. Rotate the isolate toward $w$ with $\sin^2\theta=\varepsilon c_0/\lambda_*$, taking the small angle. The isolate diagonal becomes $\varepsilon c_0$ exactly. The clique becomes

$$QHQ=H+\varepsilon J+O(\varepsilon^2),\qquad Q=\mathrm{Id}+(\cos\theta-1)ww^T,$$

with $\operatorname{tr}J=-c_0$. The new cross entries are $O(\sqrt\varepsilon)$ but their **squares** are $O(\varepsilon)$. A second rotation within the clique supplies the remaining centered first diagonal correction $c_{\mathrm{rest}}-\operatorname{diag} J$ by connectivity. This proves the upper order without a differentiable path assumption.

**Proof: existence.** The bounded normalized optimum is semialgebraic for fixed real parameters. Characteristic coefficients specify the orbit, principal determinants are positive and all errors are rational for sufficiently small contrast. Real quantifiers express attainment and optimality; apply Tarski–Seidenberg [9]. A level strictly between two distinct subsequential limits would produce a strict sublevel set alternating infinitely near zero, impossible for a finite union of points and intervals. This classical argument yields existence, not positivity.

### 3.2. Which corrections are accessible?

**Theorem 3.2 (limiting correction space).** Put $b(X)=(n-2k)(\alpha(X)-\bar\alpha(X)\mathbf{1})$. Let $\mathcal J$ consist of finite triples $(B,r,z)$ for which $(0,B,r,z)$ belongs to the Euclidean closure of

$$\left\{\left(t,X,\frac{R(X)}t,\frac{\operatorname{diag}X+t b(X)}{t^2}\right):t>0,\ X\in O(a)\right\}.$$

Then

$$L_k=\min_{(B,r,z)\in\mathcal J}\max_I[U_I(B)+W_k r(I)+z(I)].$$

**Proof.** Any sequence defining a point of the fiber has diagonal $O(t)$ and $B\in\mathcal A$. Its mean cut differs from $C_0$ by $O(t^2)$. Decomposing the cut as in §2.2 and taking $t=\varepsilon$ gives convergence of the normalized scores to the displayed vector. Since the optimum has a limit, each candidate bounds it above. Conversely at optimizers every score is $O(\varepsilon^3)$ by the bound on the maximum and the mean, with fixed $N$. After removal of the bounded cubic term and mean, the scaled residual and vertex components are orthogonal. Their coordinates are bounded by the slice norm identity and injectivity of centered vertex sums (swap one vertex). A convergent subsequence realizes the minimum. The fiber uses only the orbit and squared entries; it need not be cheap to compute.

**Corollary 3.3 (sufficient regularity).** Suppose some minimizer $B$ of the first lower bound in Theorem 3.1 has orbit differential of $X\mapsto(\operatorname{diag}X,R(X))$ onto the product of centered vectors and zero-row-sum edges. Then that lower bound equals $L_k$.

**Proof.** Choose skew $A$ giving first derivatives $(-b(B),r)$ for arbitrary residual $r$. In conjugation by $\exp(tA+t^2F)$ the second diagonal coefficient is the diagonal of $[F,B]+[A,[A,B]]/2$. The derivative of $b$ is fixed by $A$, so diagonal surjectivity allows any $z$ by choice of skew $F$. Thus all centered pair-span corrections are accessible: decompose pair weights into residual and additive parts; internal additive totals are vertex scores. Use the dual characterization in Theorem 3.1. No regularity is presumed in what follows.

## 4. Two levels and exact endpoint coefficients

Now let $a$ have $r$ entries $1-d$ and $n-r$ entries $-d$, with $d=r/n$ and $1<r<n-1$. Then $X=P-d\mathrm{Id}$ with $P$ a rank-$r$ orthogonal projector. In a hollow representative the weighted degrees are all $d(1-d)$, since

$$X^2=(1-2d)X+d(1-d)\mathrm{Id}.$$

Additivity therefore forces all squared off-diagonals equal to $q=d(1-d)/(n-1)$. This is precisely existence of a real equal-norm equiangular Parseval frame (ETF): factor $P$ as a Gram matrix of rows of an orthonormal-column matrix. Conversely such a frame gives additive squares. Thus $\mathcal A$ is finite, since only signs remain. In the absence of an ETF the quadratic coefficient is positive.

**Theorem 4.1 (ETF obstruction).** Suppose an ETF exists and $3\le k\le n-3$. For $B\in\mathcal A$ write $P=B+d\mathrm{Id}$ and let $T_B$ consist of symmetric hollow $H$ satisfying $PH+HP=H$. Put $J_I(B,H)=2\sum_{i\in I,j\notin I} B_{ij}H_{ij}$. Then

$$L_k=\min_{B\in\mathcal A,\ H\in T_B,\ \sum c_i=0}\max_I[U_I(B)+J_I(B,H)+c(I)]>0.$$

With $\mu=(1-2d)q/(n-2)$ the endpoints are

$$L_3=6(q^{3/2}-\mu),\qquad L_{n-3}=6(q^{3/2}+\mu).$$

By contrast the ETF gives exact equality for $k=2,n-2$ at positive contrast: every selected pair block has the same eigenvalues and the projector identity determines its cross product; for complementary pairs the inverse of $K$ is affine in $P$ and its unselected block determines the Schur error. See also [2].

**Proof: localization.** Use exact optimizers. By Theorem 3.2 their diagonal and residual are $O(\varepsilon)$. The square identity gives degrees $d(1-d)+O(\varepsilon)$, hence all off-diagonal squares are $q+O(\varepsilon)$ by degree inversion. Cuts now differ from $C_0$ by $O(\varepsilon)$. Since all scores are $O(\varepsilon^3)$, subset sums of the diagonal are $O(\varepsilon^2)$, as is the diagonal itself. Pass to fixed signs; since $q>0$ we have $X=B+O(\varepsilon)$ for some $B\in\mathcal A$. Extract limits $H$ of $(X-B)/\varepsilon$ and $c$ of $\operatorname{diag}X/\varepsilon^2$. The projector identity gives $H\in T_B$. Substitution gives the stated score at the limit.

An objective error of $O(\varepsilon^3)$ suffices for these localization estimates, but could change the normalized limit. To recover the optimal coefficient by substitution, use exact optimizers as above or require error $o(\varepsilon^3)$.

Conversely for any such $H$, $PHP=0$ and $A=HP-PH$ satisfies $[A,P]=H$. As in Corollary 3.3 choose a second skew correction to realize any centered $c$, now by complete support. This proves attainment and the formula, a finite collection of LPs without an efficiency claim.

**Proof: positivity and exact values.** The sum of $t_T(B)$ over triangles through a fixed pair is $(1-2d)q$ by the square identity. Thus $s_T=t_T-\mu$ has zero pair sums. It is not identically zero. Otherwise all triangle signs agree; switch signs to make edges from one vertex positive. All other edges then have the common triangle sign. If negative, switch the first vertex again. A projector with constant diagonal and constant off-diagonal acts by a scalar on the orthogonal complement of the all-ones vector, forcing rank or corank one. This is the classical real frame obstruction [8]. Both signs must occur.

The first trace in the formula for $Z$ is constant at fixed size by the square identity. Since $B$ is hollow and $U(B)$ has mean zero,

$$U_I(B)=6\sum_{T\subseteq I,\ |T|=3}s_T.$$

For a fixed pair the sums of $s$ over triples meeting it in two, one or zero vertices all vanish by the zero pair sums. Extension multiplicities depend only on this intersection size, so $U$ is orthogonal to the pair span. Triple inclusion has full column rank [6] here, so $U$ is nonzero. Neither correction cancels it. All scores are centered since $\operatorname{tr}(BH)=0$ by tangency. The attained maximum is therefore positive.

At $k=3$ each pair has the same number of positive completions. Uniform on positive triangles is pair-balanced and attains the largest $U$ in expectation, annihilating both corrections. Zero correction matches it. At $k=n-3$, inclusion-exclusion using zero pair sums gives the sum of $s$ on the selected set as $-s_{I^c}$. Complement the uniform law on negative triangles. This proves both formulas. For a symmetric order-six conference matrix with square $5\mathrm{Id}$, scaling the centered rank-three projector by $2\sqrt5$ gives $L_3=6$ by cubic homogeneity.

## 5. A simple spectrum with a certified cubic gap

**Theorem 5.1 (six-dimensional neighborhood).** Let $n=6$, $k=3$, $\mathcal A$ nonempty and $\delta=\max_i|a_i^2-5|\le1/8$. Then

$$L_3\ge6(1-4\delta/5)^{3/2}>24/5.$$

**Proof.** For every $B\in\mathcal A$, the operator norm of $B^2-5\mathrm{Id}$ equals $\delta$. Degrees are $5+e_i$ with $|e_i|\le\delta$, so $\alpha_i=1/2+(e_i-\sum_j e_j/10)/4$. Thus $|B_{ij}^2-1|\le4\delta/5\le1/10$ off diagonal. For the hollow sign matrix $S$, each of the four nonzero summands of $(S^2)_{ij}$ differs from its counterpart for $B$ by at most $1/10$, since magnitudes are geometric means of squared entries. The entry is even and its magnitude is bounded by $\delta+4/10<2$, so $S^2=5\mathrm{Id}$. Each pair has two positive and two negative triangle completions by the square identity. Uniform on the ten positive triangles is pair-balanced. Its excess mean product over uniform is at least $(1-4\delta/5)^{3/2}$, half the difference of the two sign-class means. Apply Theorem 3.1. Spectral proximity alone does not guarantee additive feasibility.

**Example 5.2 (simple rays).** Use vertices 0 through 5, with a positive hub 0, positive edges of the cycle 1–2–3–4–5–1 and other edges negative. The symmetric hollow sign matrix squares to $5\mathrm{Id}$: every nonhub row has zero sum on the cycle vertices and for two distinct cycle vertices the three remaining cycle products sum to minus one. Keep these signs and assign magnitudes 1 within $\{0,1\}$, $b$ within the other group, and $m$ across, where

$$m=1+\frac{4-2s}{s^2-2},\qquad b=1+s(m-1).$$

Near $s=2$ these are positive with $1+b^2=2m^2$, hence additive squares with parameters $1/2,b^2/2$. Call the matrix $B(s)$. At $s=5/2$, $m=13/17$ and $b=7/17$. The characteristic polynomial of $17B(s)$ is $g(X^2)$, where determinant expansion gives

$$g(u)=u^3-1935u^2+1046075u-154846125.$$

Its cubic discriminant is 25349152000000000 and $g(0)\ne0$, so $g(X^2)$ is squarefree. The rational family discriminant is not identically zero. All sufficiently close $s\ne2$ have simple spectrum and satisfy the neighborhood bound by continuity. There are infinitely many distinct spectra even over rational parameters, since $\operatorname{tr}(B(s)^2)=2(1+6b^2+8m^2)$ is nonconstant.

At **s = 2001/1000** exact polynomial gcd gives squarefreeness, and the maximum absolute row sum of $B(s)^2-5\mathrm{Id}$ is $h=96144056004/4016020008001<1/8$ (§7). By symmetry this row sum bounds the spectral norm. Since $36(1-4h/5)^3>(28/5)^2$, Theorem 5.1 gives $L_3>28/5$ for this simple ray. The uniform tube bound remains $24/5$. Neither bound evaluates the optimum. Here $G_2=G_3=G_4=0$; no finite-contrast equality for pairs follows.

**Why regularity cannot be presumed.** The reflection fixing 1 and interchanging 2 with 5 and 3 with 4 preserves this representative. Vary the six additive parameters locally, taking positive square roots for magnitudes. Each reflection-odd variation has a hollow derivative with zero residual derivative. Its matrix changes sign under the reflection and hence has zero diagonal in a common eigenbasis of the matrix and reflection. At simple spectrum it is an orbit tangent: divide off-diagonal entries by eigenvalue differences to obtain a skew generator. Two independent odd variations remain independent since magnitudes are positive and pair sums determine the parameters. The orbit has dimension 15, the target in Corollary 3.3 dimension 5+9=14. A kernel of dimension at least two rules out surjectivity at this representative. This does not exclude exactness by another argument.

## 6. What the formal checks establish

The Lean files are part of the reproducibility package, not a formalization of the entire paper. The relevant declarations are in the namespace `Aporilume`.

**Section 2.** In `Ray.lean`, `Ray.cut_of_additive` computes the cut of additive weights. `Ray.correctable_iff_additive` proves that on a finite set, at any fixed interior size, symmetric zero-diagonal real weights admit a centered vertex correction making all cuts constant if and only if the off-diagonal weights are additive. Apply this to squared entries of a hollow representative. Necessity uses `Interior.pair_injective` from `Interior.lean` after converting corrected cuts to internal pair sums. This does not prove that the weights arise from a prescribed spectrum or establish the limiting minimax exchange.

**Sections 3–4.** In `Cubic.lean`, `Cubic.inclusion_pairing` transposes the summation over all subsets of a prescribed size. `Cubic.triangle_pairing` cancels any pair-supported term when tested against weights with zero pair marginals, leaving the prescribed multiple of the triangle sum. In Theorem 3.1 take the difference between a pair-balanced law and uniform. The factor six and the Schur expansion are supplied analytically, not inferred by Lean. `Cubic.centered_sq_bound` proves the upper squared-norm inequality of §2.2 under centering and an entrywise upper bound. Apply it to the scores minus their mean.

**Outside Lean.** The orbit geometry, limiting arguments, LP duality, slice norm identity, triple rank, semialgebraic projection, frame classification and spectral enclosure are mathematical arguments, not machine-verified conclusions. Numerical checks do not close these gaps in formal coverage.

### Replay

In the supplied tree, from `mathematics/lean`, use the pinned Lean 4.37.0 toolchain and `lake-manifest.json` revisions. A fresh build requires the specified mathlib dependencies; no downloaded packages, binaries or cache are distributed. With the dependencies available, run:

```sh
LEAN_NUM_THREADS=2 lake build Aporilume.Interior Aporilume.Ray Aporilume.Cubic
```

The local build reported only `propext`, `Classical.choice` and `Quot.sound` for the six named declarations. The scalar two-spike polynomial identity also printed by `Interior.lean` is not used in this paper.

**Provenance.** APORILUME is the research project. Its founder set priorities and authorized resources. AI systems contributed arguments, implementation, assembly and internal critical review. No independent human review, verified priority or practical speedup is implied.

## 7. Reproducibility and limits

### Replay the two diagnostic panels

Run in Bash from the extracted archive root containing `expected.txt`, `simulations/` and `tests/`. The replay used Linux, CPython 3.14.4 with assertions enabled, standard library only (including `resource`), and read-only Bubblewrap isolation without network access. No downloads, random seeds or fitted parameters. Both protocols specified a stop at the first discrepancy, 180 seconds and 1.5 GB per Python run and a four CPU-hour exploratory ceiling each.

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -B -m unittest discover -s tests -p test_ray.py
python3 -B -m unittest discover -s tests -p test_cubic.py
{
  python3 -B -m simulations.ray &&
  python3 -B -m simulations.cubic
} | sed 's/ resource[.]struct_rusage(.*$//' | diff -u expected.txt -
```

Expect four tests per module, both `OK`, and no diff. `expected.txt` preserves both programs’ stdout in order, removing only the variable resource records. Unit-test reports go to stderr. Counts below exclude regressions and repeat runs.

### Fixed-ray checks

`ray` uses exact rational Schur elimination on every k-set, 2 ≤ k ≤ n−2, at ε = 1/16 and 1/128. Each output row gives family, n and primary count. Inputs are hollow and symmetric:

- A five-vertex path with weights 1, 2, 3, 4; three disjoint edges of weights 1, 2, 3 on six vertices; one unit edge and three isolates on five vertices. Both disconnected inputs also run after joining components by plane rotations with cosine 4/5 and sine 3/5.
- A five-vertex unit star and the six-vertex conference matrix (positive hub and five-cycle, negative remaining edges).
- For n = 6, 9, 12, repeat the rows and columns of ((2,1,−1),(1,2,1),(−1,1,2)) cyclically, divide by n and subtract (2/n)Id.

All 9,684 primary checks passed, with 9,410 additional next-size determinant evaluations for the volume mean. Checks cover cut averages and complements, the Schur remainder through cubic order, and a tree flow realizing (1,…,1,1−n) on connected supports. The star’s raw pair cuts vary but the correction equalizes them. The conference test checks the second diagonal correction, both triangle signs, pair balance and the fixed-frame triple gap against coefficient 6. The repeated three-line tests match the exact pair formula and quadratic coefficients 1/30, 1/54 and 1/88, respectively.

### Cubic checks

`cubic` uses ε = 1/128 and all k-sets for 3 ≤ k ≤ n−3. For n = 6, 7 the off-diagonal entries are ((i+1)(j+1) mod 7)−3, indexed from zero, with diagonal zero or 2i−n+1. A hollow all-ones off-diagonal control tests zero projection. At n = 6 the panel also isolates the conference hub and separately tests the conic family at s = 2, 2001/1000, 201/100, 21/10 and 5/2.

All 390 subsets passed. Principal minors by permutation expansion supply series coefficients independently of direct Schur elimination. Checks include the mean expansion, nonhollow terms, remainder, constant cuts on the conic family, Newton traces and polynomial gcd. Rational Gram–Schmidt removes pair columns: the first two orders vanish and the cubic residual equals the projection of six times the triangle sum. The printed squared norms refer to this full cubic residual: 432 at n = 6 and 439272/5 at both n = 7 sizes for either diagonal, zero for constant controls (inconclusive), 180 for the isolate and 720 for the repeated conference base.

All four nonbase samples are simple with positive residual at the displayed orientation. Only 2001/1000 passes the sufficient row-sum test among them: 96144056004/4016020008001 < 1/8. The bounds for 201/100, 21/10 and 5/2 exceed 1/8; this test leaves optimized strictness undecided there. Even on the certified simple ray the actual coefficient is unknown. Reflection symmetry prevents the displayed representative from satisfying the sufficient surjectivity test; this does not disprove LP exactness.

### Failed checks and repairs

Both suites initially failed to import the not-yet-written modules. The original ray panel passed, but a later single-edge regression on vertices 2 and 3 with leading isolates stalled at the progress assertion: vertex 0 was isolated. The helper now chooses an incident root and rejects the zero matrix with `ValueError`. In the first cubic run three unit tests passed before the panel stopped at the mean assertion. Integer division with `/` introduced floats into the series. Explicit `Fraction` quotients in series division and the Newton recurrence, plus a conference regression, addressed the error. Both corrected panels reused the frozen inputs; these were development replays, not fresh samples.

### Separate AI reviewer reports

The ChatGPT reviewer reported local exact Python checks without importing the supplied modules. The reviewer implementation is unavailable; these counts are neither replayed here nor included in `expected.txt`. Seeds alone do not reconstruct the random inputs.

- Preliminary checks: 501 direct Schur subsets across the three repeated-line pair examples at ε = 1/10, 1/100, 1/1000 and a hollow alternating sign matrix with entries (−1)^max(i,j) off diagonal at n = 6, k = 2, 3, 4 and ε = 1/100, 1/1000, 1/10000. The former matched the pair formula; the latter gave only fixed-orientation upper bounds. Separately, Newton traces, rational gcd and constant triple cuts covered 80 subsets at the four nonbase conic samples above.
- Fixed-ray review: seed 94129, three rational hollow symmetric matrices per n = 4,…,8, all interior sizes, ε = 1/97. Full Schur elimination checked 1,278 subsets for cut and cubic means and remainder, alongside 45 quadratic slice norm and orthogonality checks. A rank-ten frame on 16 vertices used P = (Id+H/4)/2, Hᵢⱼ = (−1)^(iᵀJj) on binary four-vectors with two symplectic blocks in J. The reviewer checked the projector, triangle pair sums, pair orthogonality and cubic norm identity over 17,630 scores at k = 3, 4, 8, 12, 13. At k = 3, 13 another 1,120 Schur checks at ε = 1/1000 gave scaled fixed-frame gaps near 3/224 and 9/896. Total: 2,398 direct checks.
- General cubic review: seed 96129, two hollow and two centered nonhollow rational symmetric matrices per n = 6, 7, 8, all sizes 3 through n−3, ε = 1/101. Direct elimination checked 1,088 subsets for remainder, cut mean and pair-plus-triangle decomposition. Another 80 Schur checks used s = 2, 2001/1000, 20001/10000, 5/2, with constant cuts, principal-minor elimination and rational gcd. The reviewer recovered the first simple enclosure and reported a second squarefree example at 20001/10000 with bound 96014400560004/40016002000080001. Finally, 480 checks used one isolate and a signed unit nine-clique, k = 3, 7, unit eigenvector (1/3,…,1/3), half-angle tangents 1/25 and 1/100 and ε = sin²(θ)λ/c₀ for eigenvalue λ and isolate correction c₀. They tested orthogonal conjugation and diagonal corrections. Total: 1,648 direct checks.
- Consolidated manuscript review: seed 98129, one hollow and one centered nonhollow symmetric matrix per n = 6, 7, 8. Independent off-diagonal draws above the diagonal were `randint(-5,5)/7`; the nonhollow diagonal was (2i−n+1)/7 with i starting at zero. At ε = 1/113 and all sizes 3 through n−3, 544 direct Schur eliminations passed the uniform remainder, mean cut identity and cubic decomposition into a pair-supported term plus six times the triangle sum. The hollow mean cubic score was zero.
- Separately in that review, 60 constant-cut evaluations covered s = 2, 2001/1000 and 5/2. Gaussian elimination on principal minors supplied characteristic coefficients; rational polynomial gcd confirmed the repeated base and simple nonbase cases. The reviewer recovered the integer-scaled polynomial at 5/2 and the radius bound r = 96144056004/4016020008001 at 2001/1000, checking exactly that 36(1−4r/5)³ > (28/5)². At 5/2 the radius test failed, so the tube gives no positivity conclusion there.

The consolidated reviewer had no access to the actual archive or rendered pages and did not rebuild the Lean project. The reviewer reported no contradictions and did not rerun the full packaged suite. These are finite diagnostics, not independent human verification or optimization over the orbit. The asymptotic claims concern fixed real spectral rays with positive definite matrices for sufficiently small positive ε. They give no common contrast threshold, finite-contrast equality classification for simple rays or solution of general Problem 4.7.

## 8. Prior work and scope

**Which quantity is fixed?** Problem 4.7 asks how tightly the volume mean bounds the worst orientation’s best subset error.[1] Holden bounds the supremum of their ratio over positive spectra by O(√k).[3] Here the spectrum is prescribed at every contrast: only the orientation can adapt. We study the difference as ε decreases to zero. Exact finite-contrast results already settle special cases: Holden’s earlier analysis treats (L,L,1,1), and Note 00007 gives the two-equal-spike optimum for k = 2 when 3 divides n.[3][2] Expanding those answers gives checks, not new cases.

**The pair calculation is already known.** In Continuable Intelligence’s perturbation I + εB + ε² diag(s), put dᵢ = Σⱼ Bᵢⱼ² and h = d + s. Their scaled pair error at zero is Σₗ sₗ − hᵢ − hⱼ + 2Bᵢⱼ².[4] For centered s this is the negative of the pair’s cut weight plus correction, −(cut + sᵢ + sⱼ). Constancy already forces additive off-diagonal squares. They vary off-diagonal entries to obtain exact two-column equality for some simple positive spectrum in each dimension n ≥ 5.[4] The eigenvalues of B + ε diag(s) need not stay fixed. Here the quadratic limit optimizes over hollow representatives of a given spectrum and centered diagonal corrections, and the same zero criterion holds for every 2 ≤ k ≤ n−2.

**Real rotations and diagonal motion.** Tam proves continuous lifting with prescribed unitary endpoints and describes both the differential and square-root behavior at singular points.[5] At a real symmetric matrix, rotating a nonzero edge transfers diagonal velocity between its endpoints. These differences span exactly the vectors summing to zero on each connected component. A unitary lift does not supply the real rotations needed here: for disconnected support we separately construct the square-root-scale motion that transfers trace between components.

**Balancing and projection.** For fixed B, linear programming duality turns the minimum over centered corrections into the maximum expected cut over laws on k-sets with every inclusion probability k/n, less the uniform mean cut.[10] This is the fixed-inclusion sampling program of Hasler, Eustache and Tillé with cost equal to minus the cut; here the outer minimization also varies B.[11] Gottlieb’s inclusion rank makes summation within each k-set injective on pair weights and, for 3 ≤ k ≤ n−3, on triple weights.[6] Orthogonality on the slice explains the cubic projection: subtracting the projection onto pair sums removes degrees zero through two from a triple sum.[7] Semialgebraic projection and one-variable monotonicity give an extended one-sided limit for the normalized gap.[9] On the quadratic-zero locus, nonnegativity and the cubic upper bound make that limit finite.

**What remains after quadratic cancellation.** Note 00007 classifies two-level equality at positive contrast.[2] Real equiangular frames, regular two-graphs and switching-invariant triangle signs already occur in frame erasure theory, where the loss is an operator norm.[8] Neither an equality test nor one representative’s triangle signs determine the optimized trace gap. The projection bound here minimizes over all additive-square representatives. For nontrivial two-level frame rays we obtain a positive cubic limit throughout 3 ≤ k ≤ n−3 and evaluate it for triples and their complements. For the certified simple six-point rays at k = 3 the bounds prove positivity, not the actual coefficient. Failure of the sufficient regularity test alone decides neither positivity nor equality.

**Search log (19 December 2026 UTC).** We screened the first five results of each English-language web query below. The comparison required a prescribed spectrum at each contrast, optimization over real orientations and a coefficient of the trace difference, rather than a ratio bound or equality for a freely chosen spectrum.

- “Nyström volume sampling prescribed spectrum weak contrast cubic gap” led to the open-problem collection. We compared the problem statement, the all-spectrum bound and the exact special cases.[1][3][2]
- “fixed spectrum column subset selection perturbation worst matrix volume sampling equality” returned general subset-selection results. The closest perturbation argument among the texts checked was the two-column construction discussed above.[4]
- “site:zenodo.org Nyström volume sampling worst spectrum Problem 4.7” surfaced the earlier trace-residual variance lead, Zenodo record 25040852. The record again returned HTTP 410. Its contents and possible overlap remain unassessed.

**Access and limits.** The linked texts of [1]–[4] were accessible. The formal sources accompanying [4] were inspected, not rebuilt. Text extraction from the scan of [6] was incomplete. We did not treat search snippets or abstracts as proof of a match or exclusion. No equivalent fixed-ray result was identified in the material checked. This bounded search was neither an exhaustive citation survey nor independent verification of the cited proofs. Priority remains undetermined. We claim neither a uniform contrast threshold nor a general solution of Problem 4.7.

## 9. References

[1] Noah Amsel et al. [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/html/2602.05394v3). arXiv:2602.05394v3, §4.2, Problem 4.7, (15)–(17).

[2] APORILUME. [When is the Nyström volume mean sharp? Equality and spectral gap certificates](https://aporilume.com/nystrom-00007-v0.1.0.html). Research Note 00007, v0.1.0, §§1–3, especially Theorem 3.1.

[3] Sidney Holden. [TR-03: an all-spectrum upper bound](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/manuscript.tex). 14 September 2026, Theorem 1.1 and §§6–7; [submission archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03), earlier analysis, §§4–6.

[4] Continuable Intelligence (SOTA Project). [Volume sampling and the worst matrix with a given spectrum: equality for two columns at distinct eigenvalues](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/two-column-equality.pdf). Theorem 1, Proposition 2, Lemma 3 and Propositions 6 and 9.

[5] Tin-Yau Tam. [Path Lifting for the Schur–Horn Map](https://arxiv.org/html/2612.03004v1). arXiv:2612.03004v1, Theorem 2.4, Proposition 4.1, Example 4.5 and Remark 6.2.

[6] Daniel Henry Gottlieb. [A certain class of incidence matrices](https://www.math.purdue.edu/~gottlieb/Bibliography/5.pdf). Proceedings of the American Mathematical Society 17 (1966), 1233–1237, Corollary 1(b).

[7] Yuval Filmus and Elchanan Mossel. [Harmonicity and invariance on slices of the Boolean cube](https://arxiv.org/html/1507.02713). arXiv:1507.02713, §§3.1–3.2.

[8] Bernhard G. Bodmann and Vern I. Paulsen. [Frames, Graphs and Erasures](https://arxiv.org/pdf/math/0406134). arXiv:math/0406134v3, Theorem 4.8 and Corollary 5.5.

[9] Alex Ghorbani. [The Tame Geometry of O-Minimal Structures](https://www.its.caltech.edu/~matilde/SemialgebraicSetsOStructures.pdf). Theorems 2.4 and 4.1.

[10] Stephen Boyd and Lieven Vandenberghe. [Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf). Cambridge University Press, 2004, §5.2 (strong duality for linear programs).

[11] Caren Hasler, Esther Eustache and Yves Tillé. [In Search of the Most Balanced Sampling Design](https://arxiv.org/html/2607.26544v1). arXiv:2607.26544v1, §2, (6)–(7).

### Citation and reuse

APORILUME (2026). Weak-Contrast Asymptotics of Nyström Approximation: Quadratic and Cubic Spectral Obstructions. Research Note 00008, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00008-v0.1.0 · https://aporilume.com/

Eligible research text and original data: CC BY 4.0. Eligible original code: MIT. Third-party works and dependencies are excluded.

[Read online](https://aporilume.com/weak-contrast-00008-v0.1.0.html) · [Download PDF](https://github.com/tiqet/aporilume-research/releases/download/note-00008-v0.1.0/weak-contrast-00008-v0.1.0.pdf) · [Download ZIP](https://github.com/tiqet/aporilume-research/releases/download/note-00008-v0.1.0/aporilume-00008-v0.1.0.zip) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/note-00008-v0.1.0) · [Scientific feedback](https://aporilume.com/weak-contrast-00008-v0.1.0.html#scientific-feedback)
