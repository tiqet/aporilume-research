# Nyström Equality on Fixed Spectral Rays: Incompatible Equalizers for Pairs and Their Complements

APORILUME · Research Note 00009 · v0.1.0 · December 2026 · Unreviewed research note · Priority undetermined

**Abstract.** Can the best column subset match the volume-sampling mean for two and four columns yet strictly improve on it for three, at the same prescribed spectrum? In dimension six we prove this for an open set of centered simple spectral parameters, at sufficiently small positive contrast on each ray. The parameters have five degrees of freedom; the rays have four after removing positive scaling. A trace Jacobian lets us impose the spectrum inside the equalization equations. The best common orientation incurs a quadratic loss, whereas the optimized triple gap is cubic. We establish generic exactness of a previous cubic lower bound. We use the cubic limit and spectral bound from Research Note 00008.

## 1. One spectrum, three subset sizes

For real positive definite $K$ with eigenvalues $\lambda$, let $E_I$ be the trace of the Schur complement after selecting the columns indexed by $I$. Let $x_k$ be the largest, over orthogonal orientations of this spectrum, of the least error over $k$-sets. With $e_j$ the elementary symmetric polynomial, write

$$y_k=(k+1)e_{k+1}(\lambda)/e_k(\lambda),\qquad \Delta_k=y_k-x_k.$$

Multiplying the error by the selected principal determinant gives the sum of determinants of one-index extensions. Summing counts each extension $k+1$ times. Thus $y_k$ is the mean under probabilities proportional to those positive selected determinants. Compactness gives attainment. Consequently $\Delta_k\ge0$, with equality exactly when some orientation equalizes all errors of size $k$ [1,2].

**Theorem 1.1 (separation).** There is a nonempty relatively open set $U$ of strictly increasing centered six-tuples $a$, of dimension five. For each fixed $a\in U$, at $\lambda_i=1+\varepsilon a_i$ and all sufficiently small $\varepsilon>0$,

$$x_2=y_2,\qquad x_4=y_4,\qquad \Delta_3=L_3(a)\varepsilon^3+o(\varepsilon^3),\qquad L_3(a)>24/5.$$

The equalities require different orientations. The equality and strict inequality pattern also holds on a nonempty open set in the full positive simple spectral cone.

The key distinction is between prescribing the spectrum and reading it off after solving for equal errors. Sections 2–3 treat the prescription in general dimension. Section 4 supplies the rank certificate. Sections 5–6 prove separation and incompatibility. Section 7 concerns the cubic coefficient, not another equality of errors. No uniform contrast threshold for the combined conclusion is asserted.

## 2. A differential test for prescription

Let $n\ge4$. Write $M$ for traceless symmetric matrices, $H$ for centered vertex vectors, and $Z$ for unordered edge arrays of zero row sums. Write $(A\alpha)_{ij}=\alpha_i+\alpha_j$ for distinct indices. The map $A$ is injective by considering three vertices; its transpose takes row sums. Resolve squared off-diagonal entries orthogonally as

$$X_{ij}^2=\alpha_i(X)+\alpha_j(X)+R_{ij}(X),\qquad R(X)\in Z.$$

Define $\Phi(X)=(\operatorname{diag} X,R(X))$ and $T(X)=(\operatorname{tr}X^m)_{m=2}^n$. A hollow matrix has zero diagonal. An additive representative of $a$ means a hollow matrix of spectrum $a$ with $R=0$. It is regular if the derivative of $\Phi$ on its isospectral orbit is onto $H\times Z$.

**Theorem 2.1 (rank test).** At a full-support additive representative $B$, fix the symmetric off-diagonal signs $S$ and write $B_{ij}=S_{ij}\sqrt{\alpha_i+\alpha_j}$, where all pair sums are positive. The matrix

$$J_{mi}=m\sum_{j\ne i}\frac{(B^{m-1})_{ij}}{B_{ij}},\qquad 2\le m\le n,$$

has rank $n-1$ exactly when the spectrum is simple and the representative is regular.

**Proof.** The ambient derivative $D\Phi$ is onto: choose any centered diagonal and, for requested residual $r$, put $Y_{ij}=r_{ij}/(2B_{ij})$ off diagonal. Its kernel is precisely the tangent to the signed parameter family, since $Y$ must be hollow with $2B_{ij}Y_{ij}$ additive. Differentiating the trace on this family gives $J$: cyclicity gives $m\operatorname{tr}(B^{m-1}Y)$, and the two symmetric entries cancel the factor one half.

Full rank forces simplicity. Otherwise the monic product over the distinct eigenvalues has degree at most $n-1$ and annihilates $B$. Taking the trace against arbitrary traceless perturbations removes the constant coefficient and gives a nontrivial dependence of the trace derivatives. At a simple spectrum, Vandermonde inversion including the trace shows that $DT$ is onto and its kernel consists of matrices hollow in an eigenbasis. These are precisely orbit tangents: divide off-diagonal entries by eigenvalue differences to obtain a skew commutator generator.

If $J$ has full rank, $DT$ maps $\ker D\Phi$ onto the trace target. Lift any requested $\Phi$ data first, then correct the trace discrepancy inside that kernel. Hence $(D\Phi,DT)$ is onto, and setting the desired trace derivative to zero gives regularity. Conversely, at simple spectrum, subtract from any ambient trace lift an orbit tangent matching its $D\Phi$ data. This proves full rank. This test is not a necessary condition for finite-contrast equality.

## 3. Exact equality without moving the eigenvalues

**Theorem 3.1 (two local sections).** At a simple full-support regular additive representative, every nearby centered ordered spectrum $a$ admits exact equalization for $k=2$ and $k=n-2$ along $1+\varepsilon a$ for small positive contrast. The local matrix choices can be made analytic in both parameters, separately for each size.

**Proof.** Index sets by the selected pair or, respectively, the omitted pair. For $d\in H$ write $(Vd)_I=\sum_{i\in I}d_i$. Its pair coordinates are $\pm(d_i+d_j)$. For $r\in Z$ let $Wr$ be its cut weight. In both indexings this is $-2r_{ij}$ by zero row sums and complement symmetry. Thus the images of $V,W$ fill the orthogonal complement of constants as an orthogonal direct sum: the image of $A$ consists of constants and centered additive edges. Denote the two nonconstant projections by $P_1,P_2$.

On the whole ambient neighborhood set $K=\mathrm{Id}+\varepsilon X$ and $v_I=y_k-E_I$, using the spectrum of **this** matrix. The principal-minor formulas are analytic there. The expansion from [Note 00008, §1](https://aporilume.com/weak-contrast-00008-v0.1.0.html#sec-1) is

$$v_I=\varepsilon(V\operatorname{diag}X)_I+\varepsilon^2(C_I-C_0)+O(\varepsilon^3),$$

$$C_I=\sum_{i\in I,j\notin I}X_{ij}^2,\qquad C_0=\frac{k(n-k)\operatorname{tr}(X^2)}{n(n-1)}.$$

Indeed the inverse selected block starts at the identity, and expanding the symmetric quotient gives the stated mean term. The remainder is uniform on bounded sets of $X$ for sufficiently small contrast. The additive cut is $(n-2k)\sum_{i\in I}\alpha_i+k\sum_i\alpha_i$. It follows that

$$F_k=(V^{-1}P_1v/\varepsilon,W^{-1}P_2v/\varepsilon^2)$$

extends analytically with $F_k(0,X)=\Phi(X)$: the discarded Taylor coefficients vanish identically, not merely at the base. Inverses here are on the images. Solve

$$(F_k(\varepsilon,X),T(X))=(0,T(\operatorname{diag}a)).$$

At zero contrast and the base matrix the derivative in $X$ is onto by Theorem 2.1. Restrict its increments to a complement of the kernel and apply the analytic implicit function theorem. Trace zero and Newton identities now prescribe the characteristic polynomial **exactly**. For nonzero contrast the scores are constant and their determinant-weighted mean is zero, so every score vanishes. Intersect the two parameter neighborhoods and shrink to preserve simplicity and positivity. The two sections need not coincide.

## 4. A six-dimensional certificate

Label vertices 0 through 5. Take positive edges from 0 to every other vertex and along the cycle 1–2–3–4–5–1, negative chords, and $\alpha_i=(500+i)/1000$. Use rows 2 through 6 of $J$ and columns 0,1,2,3,5. With $D=10^{45}$, the following are exact integers in units of $1/D$:

```text
determinant lower  -1523807504527365319161427276501
determinant upper  -1523807504527365319161387698728
row sum upper       47000013368812223246585013630016472324479144
```

The determinant interval has width $39577773/D<10^{-30}$ and lies strictly inside $(-1524,-1523)\cdot10^{-18}$. Thus the rank is five. The last line bounds the maximal absolute row sum of $B^2-5\mathrm{Id}$ by less than 0.048. Symmetry gives $\delta=\max_i|a_i^2-5|<1/8$ at the ordered spectrum of $B$.

**Certificate method.** For each radicand $x$, take the integer square root of the floor of $xD^2$ and the next integer. Apply signs to the resulting enclosing interval after division by $D$. Add exactly; take extreme corner products with outward rounding back to the grid. For reciprocals reverse endpoints away from zero, dividing $D^2$ by each integer endpoint with outward rounding. These rules require no independence. Differentiate powers by the product rule starting with $P_1=B$, $H_1=\partial_i B$:

$$P_{j+1}=P_j B,\qquad H_{j+1}=H_j B+P_j H_1.$$

Take traces of $H_m$ and expand the transposed minor by all 120 permutations. All 30 derivative intervals overlap those from the cyclic formula. The determinant certificate uses the differentiated powers alone.

**Negative control.** The simple full-support example at $s=5/2$ in [Note 00008, Example 5.2](https://aporilume.com/weak-contrast-00008-v0.1.0.html#example-5-2) uses the same signs and magnitudes 1 within the first two vertices, $7/17$ within the others and $13/17$ across. Reflection swapping 2 with 5 and 3 with 4 preserves the matrix. Each swapped pair gives identical Jacobian columns, so rank is at most four. This disproves automatic regularity, not equality.

## 5. From a rank witness to a triple gap

Shrink the neighborhood in Theorem 3.1 at the witness to a relatively open set $U$ of centered ordered simple spectra with $\delta<1/8$. The section at zero contrast supplies an additive representative for every member. We import these results from [Note 00008](https://aporilume.com/weak-contrast-00008-v0.1.0.html), not their full proofs:

- [Theorem 2.2](https://aporilume.com/weak-contrast-00008-v0.1.0.html#theorem-2-2): existence of an additive representative is equivalent to vanishing of the optimized quadratic coefficient for any interior size.
- [Theorem 3.1](https://aporilume.com/weak-contrast-00008-v0.1.0.html#theorem-3-1): on this zero set the finite one-sided limit $L_k=\lim_{\varepsilon\downarrow0}\Delta_k/\varepsilon^3$ exists for $3\le k\le n-3$.
- [Theorem 5.1](https://aporilume.com/weak-contrast-00008-v0.1.0.html#theorem-5-1): in dimension six, for triples, additive feasibility and $\delta\le1/8$ imply

$$L_3\ge6(1-4\delta/5)^{3/2}>24/5.$$

The last bound controls **all** additive representatives. Indeed the squared row norms differ from 5 by at most $\delta$. Inverting the degree map $4\alpha_i+\sum_j\alpha_j$ gives $|B_{ij}^2-1|\le4\delta/5$. Hence no edge vanishes. For the hollow sign matrix the off-diagonal entries of its square are even integers of magnitude at most $\delta+4/10<2$ by comparison of the four products. Thus $S^2=5\mathrm{Id}$. Each pair lies in two positive and two negative sign triangles. This is the pair-balance behind the imported inequality, which persists after optimizing over representatives.

Strictness follows pointwise from the positive limit. Fix the base ray and one small positive contrast in its strict regime and both implicit neighborhoods. At this contrast the equalities persist locally by Theorem 3.1, and strictness persists by continuity of the optimum over a fixed compact orthogonal group. This gives a trace-six open patch. Normalizing a positive spectrum by $\lambda\mapsto6\lambda/\sum_i\lambda_i$ and taking the preimage gives the full open cone patch by homogeneity. No uniform asymptotic interchange is needed.

## 6. The cost of sharing an orientation

**Theorem 6.1 (joint loss).** For $n>4$ and fixed centered $a$, let $J_*$ be the minimum over a single symmetric $X$ of spectrum $a$ of the maximum of the scores $v_I$ over both sizes 2 and $n-2$. Let $O_0(a)$ denote the hollow part of this orbit. Using the size-two mean term,

$$\lim_{\varepsilon\downarrow0}\frac{J_*}{\varepsilon^2}=\min_{B\in O_0(a)}\max_{|I|=2}(C_I(B)-C_0(B)).$$

**Proof.** Hollow representatives exist: successively choose a unit vector of zero Rayleigh quotient and compress to its orthogonal complement, preserving zero trace. A fixed hollow trial gives the upper bound since the cuts and mean terms agree for complementary sets. At optimizers $0\le J_*=O(\varepsilon^2)$. The opposite first-order terms of complementary scores force all diagonal pair sums to be $O(\varepsilon)$, hence every cluster point is hollow. Averaging the two scores cancels their linear terms. Taking the maximum over pairs and passing to a cluster point along a sequence realizing the lower limit gives the reverse inequality.

For hollow $B$ the average cut is $C_0$ by counting. Vanishing therefore requires constant cuts at a minimizer. Orthogonality in §3 forces zero residual and, since $n-4\ne0$, constant additive parameters. On $U$ this makes $B$ a scalar multiple of a sign matrix squaring to $5\mathrm{Id}$, contradicting simplicity. Thus the shared coefficient is positive. For sufficiently small positive contrast the two separately exact equalizers must differ, completing Theorem 1.1.

## 7. When the cubic lower bound is exact

**Corollary 7.1.** On a relatively open dense subset of $U$ of full five-dimensional measure in $U$, every additive representative is regular and

$$L_3(a)=\min_{B\in\mathcal A(a)}\max_{p\in\mathcal P}6(\mathbb E_p-\mathbb E_u)f_B.$$

Here $\mathcal A(a)$ consists of all additive representatives, $u$ is uniform on triples, $\mathcal P$ consists of laws with every pair inclusion probability $1/5$, and $f_B(\{i,j,l\})=B_{ij}B_{jl}B_{li}$. Only the inner maximization is a linear program.

**Proof.** On each of finitely many signed charts restrict to positive pair sums and simple spectrum. The ordered spectral map is smooth there. Its differential has rank equal to that of $J$ because the trace-power coordinates on centered simple spectra have invertible differential by Vandermonde. Sard’s theorem [7] makes the union of critical values null. Within $U$ this union is relatively closed: for a convergent sequence with limit in $U$, pass to one sign chart and a subsequence of bounded representatives, using bounded spectra. The parameters are bounded by degree inversion; all pair sums are at least $9/10$ by §5. Thus the limit stays in the chart, is simple and retains rank deficiency by continuity. There are no missing zero-edge representatives.

Outside that union Theorem 2.1 gives regularity for every representative. The minimum exists by compactness and continuity. [Note 00008, Theorem 3.1 and Corollary 3.3](https://aporilume.com/weak-contrast-00008-v0.1.0.html#corollary-3-3) give this expression as a lower bound with equality if a minimizing representative is regular. One regular witness does not suffice. We neither place the named base ray outside the exceptional set nor evaluate its optimum.

## 8. Evidence and limits

### Reproducible checks

From the extracted archive root, on Linux with CPython 3.14.4 and assertions enabled, run in Bash:

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -B -m unittest discover -s tests -p test_transverse.py
python3 -B -m simulations.transverse | diff -u expected.txt -
```

Do not use optimization flags, even for imports: they remove assertions. The frozen standard-library calculation is deterministic. Four regressions cover arithmetic, witness, reflection and cut identities. The printed endpoints must match §4, with `reflection True` and `slice counts (450, 150)`. These count cut checks on the edge basis and complementary sums on the centered vertex basis, not sampled spectra. The original mixed-tree baseline attempt stopped at an import failure because the new test preceded its module. An isolated clean baseline passed 145 tests; the implemented suite passed 149.

### Formal scope

From `mathematics/lean` with the locked Lean 4.37.0 and mathlib dependencies available (the archive supplies the toolchain specification and revision lock, not the downloaded libraries):

```bash
LEAN_NUM_THREADS=2 lake build Aporilume.Transverse
```

`Aporilume.Transverse.joint` checks only §2’s linear lifting: surjectivity of one linear map and surjectivity of the other on its kernel imply a simultaneous lift. The axiom report lists only `propext`. The derivative identification, implicit function argument, interval arithmetic, limits and genericity are not formalized.

### Separate AI referee reports

**Manuscript review.** A separate exact rational calculation bracketed the roots on a grid of spacing $10^{-50}$, with no rounding after root enclosure. The referee used cyclic trace differentiation and interval Gaussian elimination with pivots excluding zero. The sign square was verified. The determinant was strictly inside $(-1524,-1523)\cdot10^{-18}$ with enclosure width approximately $2.3505501472257784\cdot10^{-52}$, and the absolute row sum bound was approximately 0.047000013368812224, strictly below 0.048. The inequalities were tested exactly. This checks the witness, not the analytic theorem. It did not repeat the Schur checks below. Neither referee implementation is available for replay.

**Earlier proof review.** The referee reported rational intervals on a grid of spacing $10^{-36}$, rounded products, cyclic differentiation and interval Gaussian elimination with nonzero pivots. The determinant lay strictly between $-1524\cdot10^{-18}$ and $-1523\cdot10^{-18}$, with width about $3.66\cdot10^{-38}$. The reported row bound was about 0.047000013368812224, strictly below 0.048; the sign square was checked too. Decimal summaries are not the certificate.

Separately, seed 10419 was used for three traceless rational symmetric matrices per dimension 5 through 8, off-diagonal draws `randint(-6,6)/7`, centered diagonal draws `randint(-3,3)/5`, contrast $1/101$. The referee reported 222 complementary selections, hence 444 direct Schur score evaluations besides the determinant-weighted means. Zero residual degrees, the cut identity and a bound $20\varepsilon n M^3$ on the complementary average remainder after division by $\varepsilon^2$ were checked, with $M$ here the maximum absolute row sum. No discrepancies were reported. The referee implementation is unavailable; these are not packaged replays or proofs of the orbit optimum. The referee did not rerun the full suite or Lean.

APORILUME’s founder set research priorities and authorized resources. AI systems contributed derivation, implementation and critical review. No independent human verification, general solution to Problem 4.7 or computational speedup is claimed.

## 9. Prior work and references

Continuable Intelligence [3] already solves pair-error differences near the identity using additive squares and an inverse-function step. It fixes one edge and obtains simple eigenvalues **after** solving. The companion construction [4] realizes complementary equality at some simple spectra via inverse shifted sign matrices and an odd extension. Neither inspected statement prescribes both equalities on a common open set of rays. The extra constraint here is the trace vector in §3; the reflection control explains why simplicity alone does not justify that step. Notes 00007 and 00008 [2,5] supply earlier certificates and asymptotic results. The workshop question and Holden’s formulation [1,6] concern bounds, not this local separation.

**Coverage, 19 December 2026.** Bounded searches combined “Nyström”, “volume sampling”, “equality”, “simple spectra”, “prescribed spectrum”, “Schur complement” and “TR-03”. The source audit included both primary proofs, the pair construction and inverse lemma in Lean, and Holden’s manuscript. The earlier referee could not open Note 00008. The manuscript referee later verified all six dependency anchors in its published HTML and checked selected primary sources, not a fresh full external PDF audit or external compilation. Zenodo record 25040852 returned HTTP 410 and remains unassessed. No exhaustive priority check: UNKNOWN_STATUS.

### References

[1] Amsel et al. [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/html/2602.05394v3), v3, §4.2, Problem 4.7, equations (15)–(16).

[2] APORILUME. [When is the Nyström volume mean sharp? Equality and spectral gap certificates](https://aporilume.com/nystrom-00007-v0.1.0.html), Note 00007, v0.1.0, §§1–3.

[3] Continuable Intelligence, SOTA Project. [Volume sampling and the worst matrix with a given spectrum: equality for two columns at distinct eigenvalues](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/two-column-equality.pdf), Theorem 1, Lemmas 3–5 and Proposition 6. [Statement](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/lean/TwoColumnEquality/Statement.lean) · [Pair equations](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/lean/TwoColumnEquality/Pairs.lean) · [Inverse lemma](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/lean/TwoColumnEquality/Inverse.lean).

[4] Continuable Intelligence, SOTA Project. [The worst matrix with a given spectrum and volume sampling: equality for n − 2 columns and the value of R₄,₂](https://raw.githubusercontent.com/continuable-intelligence/continuable-intelligence-mathematical-results/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/seidel-volume-sampling/seidel-volume-sampling.pdf), Propositions 2–3 and Theorem 4.

[5] APORILUME. [Weak-Contrast Asymptotics of Nyström Approximation: Quadratic and Cubic Spectral Obstructions](https://aporilume.com/weak-contrast-00008-v0.1.0.html), Note 00008, v0.1.0, §§1–3,5.

[6] S. Holden. [TR-03: an all-spectrum upper bound](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/manuscript.tex), §§1,7–8. [Problem record](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/TR-03/README.md).

[7] T. Mrowka. [Geometry of Manifolds](https://math.mit.edu/~mrowka/math965lectnote.pdf), §12, Theorem 12.3 (Sard).

### Citation and reuse

APORILUME (2026). Nyström Equality on Fixed Spectral Rays: Incompatible Equalizers for Pairs and Their Complements. Research Note 00009, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00009-v0.1.0 · https://aporilume.com/

Eligible research text and original data: CC BY 4.0. Eligible original code: MIT. Third-party works and dependencies are excluded.

[Read online](https://aporilume.com/equalizers-00009-v0.1.0.html) · [Download PDF](https://github.com/tiqet/aporilume-research/releases/download/note-00009-v0.1.0/equalizers-00009-v0.1.0.pdf) · [Download ZIP](https://github.com/tiqet/aporilume-research/releases/download/note-00009-v0.1.0/aporilume-00009-v0.1.0.zip) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/note-00009-v0.1.0) · [Scientific feedback](https://aporilume.com/equalizers-00009-v0.1.0.html#scientific-feedback)
