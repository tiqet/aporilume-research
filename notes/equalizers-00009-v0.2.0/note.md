# Nyström Equality on Fixed Spectral Rays: Incompatible Equalizers for Pairs and Their Complements

APORILUME · Research Note 00009 · v0.2.0 · 20 December 2026 · Unreviewed research note

**Abstract.** Take a hollow six-by-six matrix with the signs of a symmetric conference matrix and squared edge magnitudes given by pair sums of $(5024,5038,4966,5076,5013,5033)/10000$. At contrast $6.2\cdot10^{-10}$ its spectral direction admits two different orientations: one equalizes all fifteen pair errors, the other all fifteen four-column errors. Integer polynomial enclosures and a contraction prove this for every smaller positive contrast and for centered spectral directions within $10^{-50}$ in max norm. No one orientation works for both sizes. For triples every orientation admits a subset beating the volume mean, with a cubic gap whose optimized limiting coefficient lies strictly between 6.043 and 6.046. This is a local separation, not a practical algorithm or a sharp global ratio. Two earlier solver tests on a different spectrum failed.

## 1. The question and the quantitative result

For a real positive definite $K$, let $E_I(K)$ be the trace of the Schur complement of its selected principal block $K_{II}$. This is the trace error after Nyström approximation using the columns in $I$. For eigenvalues $\lambda$ and elementary symmetric functions $e_j=e_j(\lambda)$ put

$$x_k=\max_{K:\,\mathrm{spec}(K)=\lambda}\min_{|I|=k} E_I(K),\qquad y_k=(k+1)e_{k+1}/e_k,\qquad \Delta_k=y_k-x_k.$$

The adversary chooses an orthogonal orientation **before** the subset is chosen [1]. Bordering a principal minor gives $w_I E_I=\sum_{j\notin I}w_{I\cup\{j\}}$, where $w_I=\det K_{II}$. Summing counts each extension $k+1$ times. Thus $y_k$ is the mean with weights $w_I$ [2]. The scores $v_I=y_k-E_I$ have weighted mean zero, so $\Delta_k=\min_K\max_I v_I\ge0$. Compactness and positive weights make equality equivalent to some orientation equalizing all errors at that size.

Write $K=\mathrm{Id}+tX$, where $X$ is symmetric with centered spectrum $a$ and $t>0$. For $n>4$ define $J_*$ by minimizing the maximum score over **both** sizes $2,n-2$ with just one $X$. Each size uses its own $y_k$.

**Why this matters for Problem 4.7.** If the eigenvalues are fixed but the eigenvectors are not, how much better can the best subset be than a random subset sampled by volume? At the very same spectrum the answer can be “no better in the worst case” for two or four columns, but “strictly better, whatever the orientation” for three. Moving from two to four also changes which matrices are worst. This settles a local tightness question, not the best bound across all spectra, dimensions or subset sizes.

**Theorem 1 (quantitative separation).** Label vertices 0 through 5. Let $S$ be hollow and symmetric, positive one on the edges from 0 and on the cycle 1–2–3–4–5–1, negative one on the other edges. Put $\alpha=(5024,5038,4966,5076,5013,5033)/10000$. Define

$$B_{ii}=0,\qquad B_{ij}=S_{ij}\sqrt{\alpha_i+\alpha_j}\quad(i\ne j),\qquad a^*=\mathrm{spec}_{\uparrow}(B).$$

For every nondecreasing centered $a$ with $\|a-a^*\|_\infty\le10^{-50}$, the spectrum is simple. At $\lambda=1+ta$ the following conclusions hold, with **different ranges**:

| Quantity | Conclusion | Range |
|---|---|---|
| Separate optima | $x_2=y_2$ and $x_4=y_4$ | $0<t\le6.2\cdot10^{-10}$ |
| Common orientation | $J_*>10^{-6}t^2$ | $0<t\le6.2\cdot10^{-10}$ |
| Triple optimum | $6.043-500t<\Delta_3/t^3<7$ | $0<t\le10^{-4}$ |
| Fixed-ray limit | $6.043<L_3(a)=\lim_{t\downarrow0}\Delta_3/t^3<6.046$ | Each fixed $a$ |

In particular no single orientation gives the two equalities in the first row. The last row does not assert uniform convergence. The third row is a direct finite estimate. The small common interval is a sufficient inner bound, not a measured transition or a maximal radius.

**What changed.** The first edition [3] proved qualitative separation, the rank criterion, a shared-loss limit and generic sharpness of a variational bound. Note 00008 [4] supplied the weak-contrast theory. This revision gives explicit local scales, an all-orientation finite triple obstruction, a narrow limit bracket and a quantitative shared-loss corollary. We derive the needed implications below. The constants are analytical deductions, not preregistered estimates of the optimum.

## 2. Cuts, triangle terms and prescription

Write $b=\mathrm{diag}(X)$, $D_I=b(I)=\sum_{i\in I}b_i$, $u$ for the uniform law at the indicated size and $w_{ij}'=X_{ij}^2$ for unordered edges. Set

$$C_I=\sum_{i\in I,j\notin I}X_{ij}^2,\qquad Z_I=\operatorname{tr}(X_{II}(X^2)_{II})-\operatorname{tr}(X_{II}^3).$$

**Lemma 2.1 (score expansion).** Up to an additive constant independent of $I$ at each size,

$$v_I=tD_I+t^2C_I-t^3Z_I+t^4R_I,\qquad |R_I|\le C_I M^2/(1-tM),\quad M=\|X\|_2,$$

for $tM<1$. The actual quadratic term is $C_I-C_0$ with $C_0=k(n-k)\operatorname{tr}(X^2)/(n(n-1))$.

**Proof.** The unselected trace is $n-k-tD_I$. In the Schur correction expand the inverse of $\mathrm{Id}+tX_{II}$ through its linear term, retaining the exact remainder $t^2 X_{II}^2(\mathrm{Id}+tX_{II})^{-1}$. The squared Frobenius norm of the crossing block is $C_I$, giving the bound and $|Z_I|\le M C_I$. Since $w_I=1+tD_I+O(t^2)$ and $E_uD=0$, the quadratic correction to the weighted mean error is $-E_u(C+D^2)$. With $h=k(n-k)/(n(n-1))$, counting a directed crossing gives $E_u C=h(\operatorname{tr}X^2-\|b\|_2^2)$. Sampling without replacement gives $E_u D^2=(k/n-k(k-1)/(n(n-1)))\|b\|_2^2=h\|b\|_2^2$. The diagonal variance cancels. All remainders are uniform on bounded sets near zero.

**Lemma 2.2 (edge decomposition).** Write $w'=A\alpha+r$, with $(A\alpha)_{ij}=\alpha_i+\alpha_j$ and $r$ of zero row sums. This orthogonal decomposition is unique: $A^T$ takes degrees and $A^TA=(n-2)\mathrm{Id}+\mathbf1\mathbf1^T$. The cut is

$$C_I=(n-2k)\alpha(I)+k\sum_i\alpha_i+Wr(I),\qquad Wr(I)=-2\sum_{i<j\,\in I}r_{ij}.$$

Indeed, sum selected degrees and subtract twice the internal weights. The residual is orthogonal to constants and vertex sums by counting sets containing a given vertex. For a selected or omitted pair it is $-2r_{ij}$. For triples in six dimensions it is complement-even, whereas $D$ is odd, and $\|Wr\|_2^2=8\|r\|_2^2$ in counting norms. In the square of the internal sum an equal edge occurs four times and distinct incident edges once. The ordered incident products sum to $-2\|r\|_2^2$ by zero degrees; disjoint edges cannot occur. This proves the identity.

A hollow representative with $r=0$ is called **additive**. Its parameters need not be nonnegative. It has full support if all pair sums are positive. Call it regular if the orbit differential of $\Phi(X)=(b,r)$ surjects onto centered vectors and zero-degree edges.

**Proposition 2.3 (prescription [3]).** At a full-support additive $Y$, regularity together with simple spectrum is equivalent to rank $n-1$ of

$$J_{mi}=m\sum_{j\ne i}(Y^{m-1})_{ij}/Y_{ij},\qquad 2\le m\le n.$$

Under that condition the two sizes $2,n-2$ admit separate analytic equalizers for nearby centered spectra and sufficiently small contrast.

**Proof.** In traceless symmetric space $D\Phi$ is onto: choose the diagonal and lift a residual $s$ by off-diagonal entries $s_{ij}/(2Y_{ij})$. Its kernel consists of hollow variations with additive variation of squared entries. These are precisely variations of the fixed-sign square-root chart. Differentiating $T=(\operatorname{tr}X^m)_{m=2}^n$ on this chart gives $J$ by cyclicity; the two symmetric entries cancel the factor one half. Full rank forces simplicity: otherwise the monic product over distinct eigenvalues annihilates $Y$ and has degree at most $n-1$. Taking the trace against arbitrary traceless variations kills the constant coefficient and gives a nontrivial dependence of trace derivatives. At simple spectrum Vandermonde inversion including trace gives surjectivity of $DT$ and identifies its kernel with variations hollow in an eigenbasis. These are orbit tangents by division by eigenvalue differences in the skew commutator. Lifting $D\Phi$ first and correcting $DT$ in its kernel proves joint surjectivity from full chart rank. Conversely, regularity lets us subtract an orbit tangent matching the $D\Phi$ data of any trace lift.

Index by selected or omitted pair. Centered vertex sums $Vb$ are $\pm(b_i+b_j)$, and $Wr=-2r_{ij}$. Their images split the complement of constants orthogonally; denote the projections by $P_1,P_2$. By Lemmas 2.1–2.2,

$$\big(V^{-1}P_1v/t,\ W^{-1}P_2v/t^2\big)$$

extends analytically to $\Phi$ at zero, with inverses on the images. Lower coefficients vanish identically in the ambient neighborhood. Adjoin the prescribed trace powers and restrict increments to a complement of the joint kernel. The analytic implicit function theorem supplies each section. Newton identities and trace zero fix the characteristic polynomial. Constant scores vanish by the weighted mean. Intersect the two neighborhoods; this is not a common choice of orientation.

## 3. Certifying a continuum with local polynomials

Let $z$ contain fifteen upper off-diagonal **entries** $u_{ij}$ in lexicographic order and five coordinates $d_0,\ldots,d_4$, completing $d_5=-\sum_{i<5}d_i$. Set $X_{ij}=u_{ij}$ off diagonal symmetrically and $b_i=t d_i$. For $A_I=\mathrm{Id}+tX_{II}$ and $H_I=X_{I,I^c}$ define

$$Q_I=d(I)+\operatorname{tr}(H_I^T A_I^{-1}H_I),\qquad E_I=6-k-t^2Q_I.$$

For each size form the 19-vector $F$: fourteen differences of $Q_I$ from the last lexicographic value and the five trace discrepancies $\operatorname{tr}(X^m)-\sum_i a_i^m$ for $m=2,\ldots,6$. This avoids subtracting nearly equal unscaled errors. Write $J_z$ for its 19 by 20 Jacobian. The Schur part uses $W=A_I^{-1}H_I$ (local notation): its differential is the sum of the diagonal-coordinate differential and $2\langle W,dH_I\rangle-\langle WW^T,dA_I\rangle$. The trace differential is $m\operatorname{tr}(X^{m-1}dX)$.

**Lemma 3.1 (finite certificate).** Put $h=10^{-11}$. On each $[ih,(i+1)h]$, $i=0,\ldots,61$, let $s=2t/h-2i-1$. For each size there are polynomials $z(s)$ and $P(s)$ of degrees at most 34 and 12 respectively, with $P$ of size 20 by 19, satisfying throughout the interval and the stated spectral ball

$$\|z\|_\infty<1.5,\qquad \|F(z)\|_\infty\le10^{-30},\qquad \|P\|_\infty\le10^{10},\qquad \|\mathrm{Id}-J_zP\|_\infty\le1/2.$$

Matrix infinity norms are maximum absolute row sums. At zero each free coordinate differs by less than $1.1\cdot10^{-6}$ from the exact starting values $u=B_{ij}$ and $d_i=(2k-6)(\alpha_i-0.5025)$. Also $\|B^2-5\mathrm{Id}\|_2<0.0499999$. Consequently $M<2.25$, $\delta<0.05$ and $|q-1.005|<10^{-50}$ throughout the ball by the mean value theorem, with $q,\delta$ as in §4.

**Computer-assisted proof.** The [integer checker](simulations/tube9.py) generates proposals by Decimal midpoint Newton solves and formal series corrections. It uses no accuracy assumption on the proposals. The [full run](experiments/witness9-run.txt) contains all 124 enclosure records. The following are conservative ceilings, not exact maxima.

| Size | Residual | Right factor norm | Identity defect |
|---|---:|---:|---:|
| 2 | $5\cdot10^{-43}$ | $2.15\cdot10^8$ | $3\cdot10^{-6}$ |
| 4 | $3\cdot10^{-43}$ | $2.24\cdot10^8$ | $2\cdot10^{-6}$ |

The initial comparison on the integer grid gives less than $10^{-6}$. The 85-digit starting radicals and diagonal data have absolute errors below $10^{-80}$ (the mean and diagonal arithmetic are exact here); scaling and truncation add less than $2\cdot10^{-75}$. We allow $1.1\cdot10^{-6}$ in Lemma 3.1.

Use common denominator $10^{75}$. Integer square root with one last-place unit of uncertainty encloses each radical. Strict positivity of all leading minors of $0.0499999\mathrm{Id}\pm(B^2-5\mathrm{Id})$ proves the spectral bound. For the target trace powers allow another $10^5\cdot10^{-50}$, since $6m3^{m-1}<10^5$. The exact mean edge square is twice the mean parameter.

Each polynomial carries an absolute uniform remainder. For multiplication charge the product of the two coefficient one-norms including remainders, minus the sum of absolute products of retained coefficient pairs; add one rounding unit per retained coefficient. Thus every discarded power and input error is charged, with no assumption on series convergence. To enclose $W$, substitute the polynomial proposal into $A_IW-H_I$ and enlarge each entry by twice the maximum entry residual. Indeed the completed diagonal has magnitude at most $7.5t$ and each off-diagonal entry is below 1.5 in magnitude, so the inverse row norm is below two by a geometric series.

For the defect, form coefficients of $J_zP$ through degree 12 explicitly. In degree zero the product costs one floor per entry; at positive degrees split off the constant Jacobian times the current inverse coefficient, costing two floors per entry in total. The coefficient chosen for $P$ is itself an exact grid value, not an uncertain inverse. Sum the row norms of the defects, charge higher terms by products of coefficient row norms for all index sums above 12, and charge the Jacobian remainder by its row norm times the sum of the factor norms. No polynomial interpolation between tested nodes is presumed valid. See the [run record](REPLAY.md) for reproduction.

**Lemma 3.2 (uniform existence).** Fix a chart, $s$, and a target. Write $z_0=z(s)$, $P=P(s)$. In the 19-dimensional max ball of radius $3\cdot10^{-30}$ use the map

$$u\mapsto u-F(z_0+Pu,t,a).$$

The displacement in physical coordinates is at most $3\cdot10^{-20}$. For $\|z\|_\infty\le2$ and fixed $t$, $X$ and its first derivative in unit max directions have spectral norms below 11 and 6 respectively by row sums, and the second derivative vanishes. The trace second derivatives are bounded by $6\cdot30\cdot11^4\cdot6^2<10^8$. For $A_I$ the first derivative has norm at most $6t$; its inverse has norm below 2 and first and second derivative norms at most $24t$ and $576t^2$. The Schur differences have second derivatives bounded by $12(2\cdot6^2\cdot2+4\cdot6\cdot11\cdot24t+11^2\cdot576t^2)<10^8$. Thus the map has Lipschitz constant at most $1/2+10^8(3\cdot10^{-20})10^{10}=0.53$. Its value at zero has norm at most $10^{-30}$, so it maps the ball into itself. Its fixed point gives an exact root. This is uniqueness in the correction ball only. There is no need to glue the chart choices continuously.

At every root $J_zP$ is invertible. Trace zero and the five power sums prescribe the spectrum by Newton identities. For positive $t$ all fifteen errors are equal and hence equal their mean. At zero Lemma 2.2 splits the score differences into vertex and residual parts. The zero root is hollow additive, and a tangent preserving the differences must have zero squared-edge residual variation, since the free diagonal variation enters only the vertex part. Surjectivity onto the trace rows with the differences held fixed therefore gives full trace rank on the additive chart. All edges stay nonzero. Proposition 2.3 gives simplicity and a regular representative $B'$ within $10^{-5}$ entrywise of $B$ for every target, as needed in §§4–5.

**Example 3.3.** Use the exact radical spectrum and $t=6.2\cdot10^{-10}$. Evaluate the last chart at $s=1$. The two `center` rows in the run file give all fifteen edge entries followed by the five free diagonal parameters. For example $X_{01}$ is approximately 1.002685285 for pairs and 1.003969909 for four columns. Complete the diagonal as above and iterate Lemma 3.2 from correction zero; the exact limiting matrices differ from these full centers by at most $3\cdot10^{-20}$ per free coordinate. The printed centers alone are not asserted isospectral. Even here every orientation has a three-column subset improving on the mean by more than $(6.043-500t)t^3$, while the two separate equalizers cannot be shared.

## 4. A finite obstruction for every orientation

**Proposition 4.1.** Suppose $a$ is centered in dimension six and

$$\delta=\max_i|a_i^2-5|\le0.05,\qquad 1.004999\le q=\sum_i a_i^2/30\le1.005001.$$

Then for $0<t\le10^{-4}$, $\Delta_3/t^3>6.043-500t$, without any additive-feasibility hypothesis. This includes Theorem 1 by Lemma 3.1, $q(a^*)=1.005$ and the mean value theorem.

**Proof.** Fix $X$. Lemma 2.1 gives $|Z_I|\le35$ and $|R_I|\le80$ since $M<2.25$ and $C_I\le\operatorname{tr}(X^2)/2\le15.15$. We need only consider $\max v\le7t^3$. The determinant weight ratio is at most $((1+2.25t)/(1-2.25t))^3\le1+14t$. Weighted centering gives $|v_I|\le19(1+14t)7t^3<140t^3$. Comparing positive and negative parts gives $E_u|v|\le(2+14t)7t^3<15t^3$. Dividing weights by their minimum now gives $|E_u v|\le210t^4$.

Subtract complementary scores: the cut cancels and $|D_I|\le176t^2$. Swapping vertices and centering gives $|b_i|\le352t^2$. Projecting onto the residual space in Lemma 2.2 gives

$$\sqrt8\|r\|_2\le\sqrt{20}(140+35+80t)t,\qquad \|r\|_2\le300t.$$

Let $g_i=(X^2)_{ii}-b_i^2$ be the weighted degrees and $m=\bar g/5=q-\sum_i b_i^2/30$ the mean squared edge. Then $1.00499<m<1.00501$ and $|g_i-5|<0.050001$. Since $g_i=4\alpha_i+\sum_j\alpha_j$ and $\|Ac\|^2=4\|c\|^2$ for centered $c$,

$$\sum_{i<j}(w_{ij}'-m)^2=\tfrac14\sum_i(g_i-\bar g)^2+\|r\|^2\le6(0.050001)^2/4+0.03^2<0.005.$$

It follows that $|w_{ij}'-1|<0.08$. Let $S_X$ be the hollow sign matrix. Off-diagonal entries of $S_X^2$ are even integers. Comparing the four products with those of $X^2$ bounds their magnitudes by $0.05+4(0.08)+2(352t^2)\sqrt{1.08}<2$. Hence $S_X^2=5\mathrm{Id}$. Each pair lies in two triangles of each sign. Uniform on the ten positive triangles gives a law $p$ with the same pair marginals as $u$.

For $f_X(ijl)=X_{ij}X_{jl}X_{li}$, only $6f_X$ in $-Z$ survives subtraction of expectations: the first trace in $Z$ and repeated-index terms of the other involve at most two selected indices. Since $(E_p-E_u)f_X=E_u|f_X|$,

$$\max v/t^3\ge6 E_u|f_X|-(210+160)t.$$

Put $x_e=w'_e/m-1$. Then $|x_e|<0.09$ and $\sum x_e=0$. Integrating the deviation of $1/(1+x)$ from one gives $\log(1+x)\ge x-0.56x^2$ here. Apply $\exp z\ge1+z$ to the sum of the three half-logarithms and use pair probability $1/5$:

$$E_u|f_X|\ge m^{3/2}(1-0.28\sum_e x_e^2/5)\ge1.00499^{3/2}(1-0.28\cdot0.005/5).$$

Six times this exceeds 6.043 by a fixed positive margin (square both sides). The earlier case $\max v>7t^3$ also clears this bound. Minimizing proves the proposition.

**Proposition 4.2 (upper trial).** Throughout Theorem 1's neighborhood and the same contrast interval, $\Delta_3/t^3<7$.

**Proof.** At the additive trial $B'$ we have $D=0$ and constant cut. The edge squares satisfy $|w'/q-1|<0.0072$ by §3: the original squares lie between 0.9979 and 1.0114, and each changes by less than 0.000022. Since $B'$ is hollow, counting ordered triples gives $E_u Z=0.15\operatorname{tr}((B')^3)$, bounded in magnitude by $0.15\cdot6\cdot2.25\cdot0.05$ by centering. The trace identity gives $|Z|\le6\sqrt{1.04}\cdot0.05+6(1.04)^{3/2}<6.68$. Its weighted mean differs from uniform by at most $14t\cdot6.68$. Subtract the weighted mean in Lemma 2.1, allowing $160t$ for the normalized remainder. The result is below seven. A feasible orientation bounds the minimum from above only.

## 5. The limiting coefficient

The finite bounds give boundedness. For fixed $a$ the normalized optimum is semialgebraic: characteristic coefficients define the orbit, the Schur expressions have positive denominators, and quantifiers express attainment and optimality. By Tarski–Seidenberg [5], a strict sublevel set is a finite union of intervals and points. Two distinct cluster values would force infinitely many alternations at an intermediate level near zero. Thus $L_3$ exists pointwise. Proposition 4.1 retains a strict constant margin in the limit.

**Lemma 5.1 (pair corrections [4]).** Let $\mathcal A(a)$ be all additive representatives and $\mathcal P$ the laws on triples with every pair included with probability $1/5$. Define $H(Y)=\max_{p\in\mathcal P}6(E_p-E_u)f_Y$. Then

$$\min_{Y\in\mathcal A(a)}H(Y)\le L_3(a)\le H(B')$$

for any regular additive trial $B'$ in this neighborhood.

**Proof.** At optimal orientations the bounds in §4 force $b\to0$ and $r\to0$, so cluster points are additive. Subtract the uniform mean against each law in $\mathcal P$ as in §4, then pass to a cluster point and maximize over laws. This proves the lower inequality. Conversely, at a hollow additive trial the cubic score is $U=E_u Z-Z$ by weighted centering. Let $h$ vary over centered linear combinations of pair indicators. The finite epigraph linear program minimizing $\max_I(U_I+h_I)$ has dual probability weights annihilating this space, precisely $\mathcal P$. Uniform is feasible and the primal is finite; strong duality [6] gives value $H(B')$ since only $6f$ survives subtraction.

Each $h$ is $c(I)+Ws(I)$ for centered $c$ and zero-degree $s$ by splitting pair coefficients as in Lemma 2.2. At a regular trial the orbit submersion gives a local choice approaching $B'$ with $(b,r)=(t^2c,ts)$. In the score the nonconstant lower orders then contribute exactly $t^3h$. Subtracting the weighted mean gives normalized limit $U+h$. This proves the upper inequality without assuming a global minimizer is regular.

**Proposition 5.2 (upper bracket).** For the specific $B'$ from §3, put $x_e=w'_e/q-1$ and let $\bar x_T$ average the three values on a triangle. For every $p\in\mathcal P$, $E_p\bar x_T=0$. Arithmetic-geometric mean and Taylor's bound (half the second derivative below 0.4) give

$$E_p f\le E_p|f|\le q^{3/2} E_p(1+\bar x_T)^{3/2}\le q^{3/2}(1+0.4\cdot0.0072^2).$$

Both sign classes have uniform pair marginals by §4's sign test with $b=0$. For either class the half-log inequality gives $E|f|\ge q^{3/2}(1-3\cdot0.28\cdot0.0072^2)$. Half the difference of the two class means of $|f|$ equals $E_u f$. Bounding even the full difference yields

$$L_3\le H(B')\le6(1.00501)^{3/2}(1+(2\cdot0.4+3\cdot0.28)\cdot0.0072^2)<6.046.$$

The last comparison again follows by squaring. This proves the bracket without solving the outer minimization.

**Relation to the first edition.** For an arbitrary hollow additive representative in the wider tube $\delta\le1/8$, degree inversion gives $|w'-1|\le4\delta/5$. The sign test still applies since $1/8+4/10<2$. The positive-class argument then gives $6(1-4\delta/5)^{3/2}\ge6(9/10)^{3/2}>24/5$ because $(9/10)^3>(4/5)^2$. That reserve was not an estimate of the optimum. The new lower argument controls the average loss in triangle magnitude rather than assigning the worst possible magnitude to every triangle.

In the relative interior of our neighborhood the lower inequality of Lemma 5.1 is generically exact [3]. On each fixed-sign chart with positive pair sums and simple spectrum, the ordered spectral map has rank equal to that of $J$ by Vandermonde. Sard's theorem [7] makes the union of critical images over the finitely many signs null. Within the interior it is relatively closed: along a convergent sequence take a fixed sign subsequence, then bounded representatives and bounded parameters by degree inversion. Pair sums stay at least 0.9 and the limit spectrum is simple, so rank deficiency persists within the chart. Thus on a relatively open dense full-measure subset every representative is regular. Compactness gives a minimizing one and Lemma 5.1 gives equality there. We do not locate $a^*$ relative to the exceptional set.

## 6. Why sharing costs more

**Proposition 6.1 (general limit [3]).** For $n>4$ and fixed centered $a$, with $O_0(a)$ the hollow representatives,

$$\lim_{t\downarrow0}J_*/t^2=\min_{Y\in O_0(a)}\max_{|I|=2}(C_I(Y)-C_0).$$

**Proof.** A hollow trial exists by successive zero-Rayleigh unit vectors and compression preserving zero trace. Such a trial gives the upper limit because complementary cuts and means agree through second order. Thus $0\le J_*=O(t^2)$. At minimizers the opposite first terms of complementary scores force all diagonal pair sums to be $O(t)$ and every cluster point to be hollow. Averaging the two scores cancels their linear terms. Maximizing over pairs and passing to a cluster point realizing the lower limit proves the reverse bound. Positivity is not automatic in this general result.

**Corollary 6.2 (shared loss).** Fix $0<t\le6.2\cdot10^{-10}$ and put $\epsilon=10^{-6}$. Suppose one $X$ of spectrum $a$ gives both maxima at most $\epsilon t^2$. At either size the determinant ratio is at most $((1+2.25t)/(1-2.25t))^4<1.01$. Weighted centering over fifteen sets bounds each negative magnitude by $14(1.01)\epsilon t^2$, hence $|v|<16\epsilon t^2$. At both sizes $C\le\mathrm{tr}(X^2)/2\le15.15$, so Lemma 2.1 gives $|Z|\le35$, $|R|\le80$.

For pair $P$ compare $(v_P\pm v_{P^c})/2$ across two pairs. The size-dependent constants disappear. The plus choice keeps $t^2 C_P$ and the minus choice keeps $tD_P$ because the trace vanishes. Thus each of $\operatorname{range} C$ and $\operatorname{range} D/t$ is bounded by

$$32\epsilon+70t+160t^2<33\epsilon.$$

Swapping a vertex and using centering gives $|b_i|<33\epsilon t$. Write $g_i=\sum_{j\ne i}X_{ij}^2$, $w'_{ij}=X_{ij}^2$. Summing $C_{ij}=g_i+g_j-2w'_{ij}$ over $j\ne i$ gives $2g_i+\sum_jg_j$. Hence the degree range is below $5(33\epsilon)/2$ and the edge range below $3(33\epsilon)$ (keep the unrounded degree bound). Since the edge mean is $q-\|b\|^2/30$, every $|w'_{ij}-q|<0.00011$.

Let $S_X$ be the hollow sign matrix. Each of the four distinct-index product magnitudes in an off-diagonal entry of $X^2$ lies within 0.00011 of $q$ by geometric averaging. The two diagonal terms together cost at most $66\epsilon t\sqrt{1.01}$. Thus $|(X^2-qS_X^2)_{ij}|<0.00045$ off diagonal. Since $|(X^2)_{ij}|\le\delta$, the even integer $(S_X^2)_{ij}$ must vanish. On the diagonal $|(X^2)_{ii}-5q|<0.00056$ including $b_i^2$. Row sums give $\|X^2-5q\mathrm{Id}\|_2<0.003$.

But this norm is $\max_i|a_i^2-5q|$. At the center it is at least $5.025-5.0014=0.0236$ by the vertex-2 Rayleigh quotient, and it changes by less than $10^{-48}$ on the ball. Contradiction. Compact attainment gives **$J_*>10^{-6}t^2$** throughout the stated interval. No claim is made beyond this sufficient interval.

The relative interior has five centered dimensions; identifying positive rescalings leaves four dimensions of rays. Fix one positive $t$ in the common interval. The image of the interior under $a\mapsto1+ta$ is relatively open at trace six. Pulling it back by $\lambda\mapsto6\lambda/\sum_i\lambda_i$ gives an open cone patch with the same equality and strictness pattern by homogeneity. This argument does not extend the quantitative interval to larger contrasts on a fixed ray.

**Corollary 6.3 (radius comparison, post hoc).** All four conclusions of Theorem 1 also hold with radius $10^{-42}$ around the **new** center. This is a deduction from the actual margins, not the preregistered radius. Only the five target traces change in the system. Starting at the center, the largest residual bound in §3 is at most $5\cdot10^{-43}$. Adding $10^5\cdot10^{-42}$ still leaves it below $10^{-30}$. The Jacobian at the proposed center and the contraction estimates are unchanged, including at zero, so the regular trial remains available. The perturbations of $a_i^2$ and $q$ are below $5\cdot10^{-42}$ and $10^{-42}$ respectively. These preserve the spectral tube and all the numerical hypotheses in §§4–5. The vertex-2 deviation decreases by at most $10^{-41}$, still contradicting the shared bound in §6. This compares radii, not containment of the two different neighborhoods.

## 7. Numerical evidence and negative results

**Worked endpoint.** The new direction has approximate ordered entries $(-2.24705537,-2.24213678,-2.23574704,2.23580981,2.24199610,2.24713328)$. Do not substitute these rounded numbers for the radicals. At the centers of Example 3.3 an 85-digit check computed every Schur error by summing ratios of bordering determinants, comparing against the mean computed from the target matrix's principal minors. Maximum absolute differences were below $6\cdot10^{-65}$ for pairs and $4\cdot10^{-65}$ for complements; maximum trace-power discrepancies were below $1.3\cdot10^{-43}$ and $8.1\cdot10^{-44}$ respectively. These are decimal diagnostics, not the proof. The proof covers all contrasts down to zero by enclosures, not by success at a single endpoint.

**Choice of example.** A supplied critique proposed the replacement parameters and reported a one-point interval test. We did not execute that implementation. The replacement keeps the required triple tube and improves the smallest singular value of the row-normalized trace chart from about $3.98\cdot10^{-7}$ to $2.18\cdot10^{-6}$. The comparison uses the same normalization on both examples, not the spectrum of the matrix itself. In a separate exploratory continuation both sizes reached $6.8\cdot10^{-10}$ then hit the iteration cap at $6.9\cdot10^{-10}$. Right-inverse norms rose sharply near the last accepted steps. We retained the proposed endpoint below this numerical difficulty. This is the strongest fully matched example checked here, not a proof of optimality. A reported larger contrast outside the tube lacks the required triple comparison.

**Why the old attempt was fragile.** The old parameters were $(5000,5010,5020,5030,5040,5050)/10000$. Near a rank loss, a small residual change can require a large correction. The supplied critique reports losing a four-column solution near $5.08\cdot10^{-11}$, close to the last accepted point below. A turning point or termination of the tracked branch before the target is plausible. Neither solver proves that explanation or rules out another branch. The following records refer only to the old spectrum and retain their original verdicts.

**R1 — failed panel.** At 90 and 120 decimal digits, undamped Newton with the fixed gauge solved the zero starts. At $10^{-10}$ the pair case passed after 13 updates; the retained 120-digit center passed the rational defect check and its maximum direct Schur discrepancy was $2\cdot10^{-119}$. The four-column case reached 20 updates without convergence. At $10^{-6}$ and $10^{-4}$ both sizes left the box. The missing cases prevented the planned full comparison, and 90-digit centers were not printed. The positive pair calculation is not used in Theorem 1. At those three positive contrasts the feasible triple values for the old matrix, divided by $t^3$, were approximately 6.052071931, 6.052071959 and 6.052074744. They are numerical trials, not optimized coefficients.

**C — failed continuation.** A separately frozen scaled minimum-norm predictor and backtracked corrector targeted four columns at $10^{-10}$ only. At each precision six of eighteen nodes were accepted before the cap of 300 directions. The last accepted contrast was $5.0390625\cdot10^{-11}$. The recorded vectors differ by about $1.15\cdot10^{-74}$ in max norm. This is not a certified intermediate root, an endpoint comparison or a continuous-path proof. No endpoint inverse, direct Schur check or certificate was obtained. No retuning followed. Neither failure bounds the true domain of equality.

## 8. Prior work and scope

Continuable Intelligence [8,9] already constructs equality at distinct eigenvalues for pairs and, separately, for complements. In particular the additive-square idea and local inversion are not new here. Those constructions take the resulting spectra as outputs. Our constraint is to prescribe one spectrum in advance for both problems while permitting different orientations. Holden [10] bounds a worst-case ratio across spectra; local difference bounds do not resolve its sharp value. The bounded comparison on 20 December 2026 found no equivalent combination of quantifiers. Priority is undetermined.

He [11] studies the same random residual according to the indexed description. Its conditional-expectation representation gives a convex-order upper law attained at diagonal input, hence a maximum variance. Here all subset weights are positive: equality of minimum and mean is equivalent to zero variance. Thus we ask whether the **minimum** variance over orientations vanishes and, if not, how far the best subset beats the mean. The indexed upper law does not by itself answer this. The record was removed (HTTP 410); we did not verify the full paper or exclude further overlap.

APORILUME is the issuing project. AI systems developed and challenged the arguments and prepared the software and draft; the founder directed the work. The supplied critique has no established reviewer identity or independence. No independent human verification is claimed. The existing Lean result `Aporilume.Transverse.joint` proves a conditional linear lifting implication, not the spectral hypotheses, contraction, inequalities or full theorem. No human review reported or established.

## References

[1] Amsel et al. [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/html/2602.05394v3), §4.2, Problem 4.7, (15)–(16).

[2] APORILUME. [When is the Nyström volume mean sharp?](https://aporilume.com/nystrom-00007-v0.1.0.html), Note 00007 v0.1.0, §1.

[3] APORILUME. [Nyström Equality on Fixed Spectral Rays](https://aporilume.com/equalizers-00009-v0.1.0.html), Note 00009 v0.1.0, §§2–7. [Pinned proof](https://raw.githubusercontent.com/tiqet/aporilume-research/4dc50bf7bfe4a41858132b2f023c0311dbe6fc8a/notes/equalizers-00009/note.md).

[4] APORILUME. [Weak-Contrast Asymptotics of Nyström Approximation](https://aporilume.com/weak-contrast-00008-v0.1.0.html), Note 00008 v0.1.0, §§1–3,5. [Pinned proof](https://raw.githubusercontent.com/tiqet/aporilume-research/d4d8c4012d8e079d6e2956f432c72bf4554f6dda/notes/weak-contrast-00008/note.md).

[5] A. Ghorbani. [The Tame Geometry of O-Minimal Structures](https://www.its.caltech.edu/~matilde/SemialgebraicSetsOStructures.pdf), Theorems 2.4 and 4.1.

[6] S. Boyd and L. Vandenberghe. [Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), §5.2.

[7] T. Mrowka. [Geometry of Manifolds](https://math.mit.edu/~mrowka/math965lectnote.pdf), §12, Theorem 12.3.

[8] Continuable Intelligence. [Volume sampling and the worst matrix with a given spectrum: equality for two columns at distinct eigenvalues](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/two-column-equality.pdf), Proposition 6.

[9] Continuable Intelligence. [The worst matrix with a given spectrum and volume sampling: equality for n − 2 columns and the value of R₄,₂](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/seidel-volume-sampling/seidel-volume-sampling.pdf), Theorem 4.

[10] S. Holden. [TR-03: an all-spectrum upper bound](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/manuscript.tex), Theorem 1.1.

[11] Z. He. *The exact law and sharp variance of the volume-sampling trace residual*, v1.0 (2026), [Zenodo 25040852](https://doi.org/10.5281/zenodo.25040852). Deleted record; indexed description only.


## Version and reuse

This revision adds explicit local scales, a finite triple obstruction, a limiting bracket and a quantitative shared-loss bound. It records both failed numerical procedures. This revision supersedes v0.1.0 (19 December 2026). [Original edition](https://aporilume.com/equalizers-00009-v0.1.0.html)

CC BY 4.0 for eligible original research text and results; MIT for eligible original software including JavaScript. Third-party rights remain separate.
