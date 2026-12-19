# When is the Nyström volume mean sharp? Equality and spectral gap certificates

APORILUME · Open Research Intelligence · Research Note 00007 · v0.1.0 · 19 December 2026 · Unreviewed research note

[Read online](https://aporilume.com/nystrom-00007-v0.1.0.html) · [PDF](https://aporilume.com/nystrom-00007-v0.1.0.pdf) · [Standalone archive](https://github.com/tiqet/aporilume-research/releases/download/note-00007-v0.1.0/aporilume-00007-v0.1.0.zip) · [Citation and scientific feedback](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/edition.md)

Volume sampling bounds the optimal subset error from above. When can an orientation of a prescribed spectrum attain that bound? For two spectral levels, equality at one contrast forces a hierarchy of constant projection minors. For two positive spikes above a common background, we identify the cutoff for equality and classify all equalizers at interior subset sizes in dimensions at least five. For two equal spikes and two selected columns, a three-line frame gives the exact optimum when the dimension is divisible by three. More generally, a fixed trace can force too many negative directions even when individual diagonal signs are uncertain. These results do not settle the general minimax ratio or establish a practical speedup.

**Reading order and dependencies.** §1 below supplies the common identities. [§§2–3: classification and exact cases](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/equality.md) use the projector and two-column reductions separately. [§4: signed certificates](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/certificates.md) uses §1, not the classifications; the uniform, trace and rank-one tests branch from the same pair matrix. [Appendix: higher-order polarization](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/polarization.md) uses §1 and the first marginal of §4, not the inertia conclusions. [Matched prior work](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/comparison.md) and [formal coverage](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/formal.md) delimit the claims. [Reproduction and evidence](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/reproduction.md) accompanies the standalone checker.

## 1. Fixed spectrum, adversarial orientation, optimal subset

Amsel et al., [Simons Problem 4.7, §4.2, equations (15)–(16)](https://arxiv.org/html/2602.05394v3#S4.SS2) (scribe: Mark Fornace), ask for tightness bounds between the following two quantities. Let $\lambda\in(0,\infty)^n$, $K=V^T\operatorname{diag}(\lambda)V$ for a real orthogonal $V$, and $I\subset[n]$ with $|I|=k$. Write $D_I=\det K_{II}$ and

$$E_I=\operatorname{tr}(K-K_{:I}K_{II}^{-1}K_{I:}),\qquad x_k(\lambda)=\max_{V\in O(n)}\min_{|I|=k}E_I.$$

With $e_j$ the elementary symmetric polynomial, the second quantity is

$$y_k(\lambda)=\mathbb E_{I\sim k\text{-DPP}(K)} E_I=(k+1)e_{k+1}(\lambda)/e_k(\lambda).$$

The orientation is chosen **before** the subset. We consider $1\le k<n$ (selecting everything gives zero for both). For the nontrivial range $n\ge3$, $1\le k\le n-2$, the sharp joint ratio $R_{n,k}=\sup_{\lambda>0} y_k(\lambda)/x_k(\lambda)$ is a different target from classifying equality at fixed $\lambda$. Neither a sufficient lower bound on $y_k-x_k$ nor an exact value on one family determines this supremum. The general ratio and general equality classification remain unresolved here.

**Mean and equality.** The residual is supported on the complement, where it is the Schur complement. Its diagonal gives $D_I E_I=\sum_{j\notin I}D_{I\cup\{j\}}$. Summing counts each extension $k+1$ times. The coefficient of $z^k$ in $\det(\mathrm{Id}+zK)$ is $e=e_k(\lambda)=\sum D_I$, so the probabilities $D_I/e$ give the stated mean at every orientation. Positive definiteness gives full support and continuity; compactness gives attainment. Thus $x_k\le y_k$, with equality exactly when some orientation equalizes all errors. For $k=1$ the equality requirement is zero diagonal for $K^2-(\operatorname{tr}K-y_1)K$, which is traceless. A real traceless symmetric form has a unit isotropic vector by its extreme eigenvalues; compress to its orthogonal complement and repeat. For $k=n-1$ the errors are reciprocals of the diagonal entries of $K^{-1}$, so apply the same construction to its traceless part. Scalar spectra are immediate.

**Defects.** Set $Z_I=D_I(y_k-E_I)$ and $\varepsilon=e(y_k-\min_I E_I)$ at a given orientation. Positive and negative masses balance, each at most $\varepsilon$. Thus $|\sum b_I Z_I|\le(\max b_I-\min b_I)\varepsilon$. Apply any orientation-independent lower bound on $\varepsilon$ at a maximizing orientation and divide by $e$. Scaling all eigenvalues by $s>0$ scales errors and gaps by $s$.

**Common expansion.** After division by a background eigenvalue write $K=\mathrm{Id}+U\operatorname{diag}(t)U^T$, where $U^TU=\mathrm{Id}_r$, $r<n$ and the nonzero deviations $t_a>-1$ may have either sign. Let $\partial=\sum_a t_a(1+t_a)\partial_{t_a}$. Since $\partial K=K^2-K$, the log determinant derivative equals $\operatorname{tr}(K_{II}^{-1}(K^2)_{II})-k$. By cyclicity,

$$E_I=n-k+\sum_a t_a-\partial\log D_I.$$

Put $p=\min(k,r)$, $N_j=\binom{n-j}{k-j}$ (zero beyond $k$). Sum over $J\subseteq[r]$, $j=|J|\le p$, including the empty set, with $t_J=\prod_{a\in J}t_a$, $s_J=\sum_{a\in J}(1+t_a)$. Expanding $\det(\mathrm{Id}+\operatorname{diag}(t)U_I^TU_I)$ by principal minors then Cauchy–Binet gives

$$D_I=\sum_J t_J\sum_{S\subseteq I,\ |S|=j}\det(U_{S,J})^2,\qquad e=\sum_J N_j t_J.$$

Indeed each minor occurs in $N_j$ sets and the squared minors sum to one per $J$ by orthonormality. Set $H=\partial\log e=\sum_J N_j t_J s_J/e$, $c_J=t_J(s_J-H)$. Averaging yields $y_k=n-k+\sum t_a-H$. Replacing $t_J$ by $c_J$ in the expansion of $D_I$ gives $Z_I$ exactly. No square roots of signed deviations or probability law on signed coefficients are used. Symbols local to a specialization are redefined there.

**Scope.** We work over the reals with positive definite matrices. Neither complex frames nor singular input matrices are covered.

## 2. Two spectral levels: recovery at one contrast

Normalize the lower level to one and write $K=\mathrm{Id}+tP$, where $P$ is a real orthogonal projector of rank $r$, $a=1+t>1$, and $1\le r,k<n$. Put

$$
m=\min(r,n-r,k,n-k),\qquad p_J=\det P_{JJ},\qquad p_\varnothing=1.
$$

**Theorem 2.1 (recovery).** Assume $n,r,k,t$ are known, including the normalizer $e$ determined by these parameters. With $P$ held fixed, the derivatives in $t$ of the inclusion probabilities through order $m$ under the law $\pi_I=D_I/e$ at **one** positive $t$ determine all $p_J$ through order $m$, not the matrix itself. The following are equivalent:

1. All $E_I$ at this contrast and size $k$ coincide.
2. All $\pi_I$ are stationary at this contrast.
3. For each $j\le m$, all $p_J$ of order $j$ equal $\binom rj/\binom nj$.
4. The size-$k$ law is uniform at every positive contrast.

This recovers minors, not the matrix. The law is the fixed-size determinantal process of Kulesza and Taskar; the point here is inversion from its derivatives rather than evaluation of its marginals.

### 2.1. The triangular system and its pivot

A prime denotes differentiation with $P$ fixed. Since $\partial=at\,d/dt$ along this family, §1 gives

$$
Z_I=at(D'_I-D_I e'/e)=at e\,\pi'_I.
$$

This proves the first equivalence. For $|L|=\ell\le m$ we claim

$$
\sum_{I\supseteq L,\ |I|=k}D_I=\sum_{J\subseteq L}p_J f_{\ell,|J|},\qquad
f_{\ell j}=t^j[z^{k-\ell}](1+z)^{n-r-\ell}(1+az)^{r-j}.
$$

Indeed, in $\det(\mathrm{Id}+K\operatorname{diag}(z+x_i))$ take the coefficient of $\prod_{i\in L}x_i$ with the other $x_i$ zero. Expansion in columns gives the inclusion sum after extracting $z^{k-\ell}$. Factoring out $\mathrm{Id}+zK$ instead gives $(1+z)^{n-r}(1+az)^r$ times the $L$-minor of

$$
K(\mathrm{Id}+zK)^{-1}=\frac{1}{1+z}\left(\mathrm{Id}+\frac{t}{1+az}P\right).
$$

Expanding this minor proves the claim. Applying $at(d/dt-e'/e)$ replaces $D_I$ by $Z_I$ and $f_{\ell j}$ by $c_{\ell j}=at(f'_{\ell j}-f_{\ell j}e'/e)$.

For $1\le\ell\le m$ the pivot satisfies $c_{\ell\ell}\ge\ell f_{\ell\ell}>0$. To see this, draw a $k$-subset of $r$ high and $n-r$ low indices with weight $a^h$ for high count $h$. Its normalizer is $e$. Let $M_0$ be the expected count and $M_1$ the analogous expectation for $k-\ell$ draws after deleting $\ell$ highs and $\ell$ lows. The smaller normalizer is $f_{\ell\ell}/t^\ell>0$ since $0\le k-\ell\le n-2\ell$. Logarithmic differentiation gives

$$
\frac{c_{\ell\ell}}{f_{\ell\ell}}=a\ell+t(M_1-M_0).
$$

Condition the original draw to include the designated highs and exclude the designated lows. Given $h$, this event has probability

$$
g(h)=\frac{(h)_\ell(n-r-k+h)_\ell}{(r)_\ell(n-r)_\ell},
$$

where falling factorials vanish for insufficient counts. This is nondecreasing on the support. For an independent copy $h'$ we have $2\operatorname{Cov}(h,g(h))=\mathbb E[(h-h')(g(h)-g(h'))]\ge0$. Thus the conditional mean $\ell+M_1$ is at least $M_0$, proving the pivot bound.

Multiply the derivative of each inclusion probability by $at e$, subtract the proper-subset terms and divide by $c_{\ell\ell}$. Starting at $p_\varnothing=1$ gives the asserted recovery. If every derivative vanishes, induction makes the minors constant within each order; their sum is $\binom rj$ by $\det(\mathrm{Id}+zP)=(1+z)^r$.

Conversely, if $m=k$ or $m=r$, expand $D_I=\sum_{J\subseteq I}t^{|J|}p_J$ and use rank. If $m=n-r$, expand $K=a\mathrm{Id}-t(\mathrm{Id}-P)$ instead: the complementary projector has rank $m$ and its $J$-minor is $\sum_{B\subseteq J}(-1)^{|B|}p_B$. If $m=n-k$, Jacobi's complementary minor identity gives $D_I=\det K\,\det(K^{-1})_{I^c I^c}$, where $K^{-1}=\mathrm{Id}-(t/a)P$. In each case $D_I$ is independent of $I$ for every $t>0$. Uniformity implies stationarity, completing the proof.

### 2.2. Classification and a strict deficit

**Corollary 2.2.** If $m=1$, then $x_k=y_k$. If $m=2$, equality holds exactly when there exists a real equal-norm equiangular Parseval frame of $n$ vectors in dimension $r$. If $m\ge3$, then $x_k<y_k$. The frame criterion does not decide general frame existence. A single spectral level ($t=0$ or trivial projector) gives equality directly, without recovery.

**Proof.** Write $d=r/n$ and $q=d(1-d)/(n-1)$. A flat diagonal $d$ is attainable by Schur–Horn: the constant vector is majorized by the eigenvalues. Directly, a symmetric operator has a unit vector of Rayleigh quotient equal to its mean eigenvalue by interpolation between extremes; compression to the orthogonal complement preserves the mean, so induction gives the basis. With this diagonal, constant pair minors mean constant $P_{ij}^2=q$ for $i\ne j$, since $P^2=P$. Factoring $P=UU^\top$ identifies exactly the stated frames: the row outer products sum to the identity and the absolute inner products are constant off the diagonal. Complementing $P$ preserves the condition.

For triples use R. C. Thompson's switching argument (*Principal Submatrices V*, Theorem 13, Case 1; see also Bodmann–Paulsen on frames). Constant triple determinants force $P_{ij}P_{jh}P_{hi}$ to have common sign because the other terms are fixed and $q>0$. Conjugate by diagonal signs to make all edges incident to index one positive. Every other edge now has the common triple sign; if negative, switch index one again. The resulting constant off-diagonal matrix acts by a scalar on the orthogonal complement of the all-ones vector. A nontrivial projector of this form has rank or corank one, impossible for $m\ge3$. Theorem 2.1 and attainment on the compact orbit give the conclusion.

For an explicit bound set $C_0=0$ and

$$
C_\ell=\frac{e+\sum_{1\le j<\ell}\binom\ell j |c_{\ell j}|C_j}{c_{\ell\ell}},\qquad
B=2C_1+C_2,\qquad \mu=\frac{(1-2d)q}{n-2}.
$$

For $m\ge3$ one has

$$
y_k-x_k\ \ge\ \frac{q^3-\mu^2}{6C_1+6B+C_3}>0.
$$

Indeed, write $\delta=\varepsilon/e$. Each inclusion sum of $Z$ is bounded in magnitude by $e\delta$ and has mean zero over $L$ of fixed size. Subtract the averaged triangular equation: each $j$-minor occurs equally often in that average. Induction gives $|p_L-\binom r\ell/\binom n\ell|\le C_\ell\delta$. The pair determinant then gives $|P_{ij}^2-q|\le B\delta$. In the triple determinant the diagonal product differs from $d^3$ by at most $3C_1\delta$ and the three diagonal-times-square terms from $3dq$ in sum by at most $3(C_1+B)\delta$, by telescoping products of factors bounded by one. The mean triple minor is $\binom r3/\binom n3=d^3-3dq+2\mu$. Thus for $s=P_{ij}P_{jh}P_{hi}$,

$$
|s^2-\mu^2|\le2|s-\mu|\le(C_3+6C_1+3B)\delta,\qquad |s^2-q^3|\le3B\delta.
$$

Combine these at a maximizing orientation and use $(n-2)^2q-(1-2d)^2=(r-1)(n-r-1)/(n-1)>0$. The bound need not be sharp.

## 3. Two positive spikes

### 3.1. A sharp bound for equal spikes and its reciprocal case

**Theorem 3.1.** Let $n\ge3$, $a=1+t>1$ and $\rho=(1+3t/n)^{-1}+(1+t/n)^{-1}$. With the other $n-2$ eigenvalues equal to one,

$$
\begin{aligned}
(a,a):&\qquad x_2\le n-4+a\rho,\\
(a^{-1},a^{-1}):&\qquad x_{n-2}\le\rho.
\end{aligned}
$$

Each bound is attained exactly when $3\mid n$. In that case the two-dimensional exceptional eigenspace has, at every maximizer, a matrix of orthonormal columns whose rows have squared norm $2/n$ and occupy three equally frequent lines at angles $0,\pi/3,2\pi/3$ up to an orthogonal change of basis. These are equality statements for the displayed bounds, **not** for the volume mean. For $3\nmid n$ the bounds are strict and do not determine the optimum.

**Proof.** Let $U$ contain the exceptional eigenvectors. For a pair $I$, put $G=U_I^\top U_I$, $b=1/t$ and $R_I=\operatorname{tr}(G+b\mathrm{Id}_2)^{-1}$. In the first case select $I$: the derivative formula with $D_I=\det(\mathrm{Id}_2+tG)$ gives $E_I=n-4+abR_I$ since $\operatorname{tr}(G(G+b\mathrm{Id}_2)^{-1})=2-bR_I$. In the second case leave $I$ unselected: the Schur complement is the inverse of the precision block $\mathrm{Id}_2+tU_IU_I^\top$, so $E_{I^c}=bR_I$ by equality of the two Gram spectra.

Write row $i$ as $\sqrt{w_i}(\cos\theta_i,\sin\theta_i)$, allowing arbitrary angles for zero rows. Set $z_i=\exp(2\mathrm i\theta_i)$, $s_{ij}=\sin^2(\theta_i-\theta_j)$, $S=\sum_{i<j}s_{ij}$ and $c=\max_I 1/R_I$. Parseval gives $\sum w_i=2$ and $\sum w_i z_i=0$. The two-by-two inverse formula gives

$$
w_iw_js_{ij}\le(c-b)(w_i+w_j)+2bc-b^2.
$$

Multiply by $s_{ij}$ and sum over unordered pairs. Indeed $s_{ij}=(1-\operatorname{Re}(z_i\bar z_j))/2$ and $8s_{ij}^2=3-4\operatorname{Re}(z_i\bar z_j)+\operatorname{Re}(z_i^2\bar z_j^2)$, so

$$
\sum_j w_js_{ij}=1,\qquad 4S=n^2-\left|\sum_i z_i\right|^2,\qquad
\sum_{i<j} w_iw_js_{ij}^2=\frac34+\frac1{16}\left|\sum_i w_i z_i^2\right|^2.
$$

Consequently

$$
c\ge\frac{3/4+bn+b^2S}{n+2bS}\ge c_*:=\frac{(b+1/n)(b+3/n)}{2b+4/n}.
$$

The derivative numerator in $S$ is $-3b/2-nb^2<0$, so the second inequality uses $S\le n^2/4$. Now $b/c_*=\rho$.

Equality requires $\sum z_i=\sum w_i z_i^2=0$ and tightness for every pair with $s_{ij}>0$. The same expansions give $\sum_j s_{ij}=n/2$ and $\sum_j w_j s_{ij}^2=3/4$. Summing the multiplied equalities at fixed $i$ gives

$$
\left(\frac34-(c_*-b)\frac n2\right)w_i=c_*-b+(2bc_*-b^2)\frac n2.
$$

Since $c_*-b=(3/n^2-b^2)/(2b+4/n)\le3/(4n)$, all weights equal $2/n$. Tightness now makes every nonzero $s_{ij}$ the same, necessarily $3/4$ by the two weighted row sums. Taking one line at angle zero leaves only $\pi/3,2\pi/3$ modulo $\pi$; the vanishing sum of doubled directions forces all three multiplicities equal. Conversely these rows are Parseval, and mixed pairs have Gram eigenvalues $1/n,3/n$ while coincident lines give $0,4/n$. The latter have larger inverse trace by strict convexity of $x\mapsto1/(b+x)$. This proves attainment, including $n=3$, and compactness gives strictness otherwise. At $a=1$ both problems reduce to the identity and the divisibility restriction disappears.

### 3.2. The interior threshold

**Theorem 3.2.** Let $n\ge5$, $2\le k\le n-2$ and $K=\mathrm{Id}+U\operatorname{diag}(t,u)U^\top$ with $t\ge u>0$ and $U^\top U=\mathrm{Id}_2$. In the rest of §3 put $m=n-1$ and $F=1/m$. Then

$$
x_k=y_k\quad\Longleftrightarrow\quad u\le u_*:=\frac{m t(1+t)}{(m+kt)(m+(k-1)t)}.
$$

Below the cutoff every equalizing frame consists of $m$ copies of $\sqrt F q$ and one orthogonal unit row $p$, up to row signs, permutations and eigenvector signs, with the unit direction $q$ specified below. At the cutoff one copy and $p$ may additionally be mixed by any real orthogonal two-by-two matrix. There are no other equalizers. The five-row argument does not classify $n=4$; the inclusion argument does not cover $k=1,n-1$. The case $u=0$ belongs to §2.

**Reduction to pairs.** Write $v_i=(x_i,z_i)$ for row $i$, $X_i=v_i^\top v_i$, $w_i=\operatorname{tr}X_i$ and $d_{ij}=(x_i z_j-x_j z_i)^2$. Expanding and using $\sum X_i=\mathrm{Id}_2$ gives $\sum_j d_{ij}=w_i$ and $\sum_{i<j}d_{ij}=1$. For a $k$-set let $P_I,Q_I$ sum $x_i^2,z_i^2$ respectively and $S_I$ sum $d_{ij}$ over its unordered pairs. The determinant lemma and Cauchy–Binet give

$$
D_I=1+tP_I+uQ_I+tuS_I,\qquad e=A+B(t+u)+a_2tu,
$$

where $A=\binom nk$, $B=\binom{n-1}{k-1}$, $a_2=\binom{n-2}{k-2}$. Define

$$
\begin{aligned}
T&=t(1+t),& V&=u(1+u),\\
H&=\partial\log e=\frac{B(T+V)+a_2tu(2+t+u)}{e},& C&=tu(2+t+u-H),\\
M&=T-tH,& L&=V-uH.
\end{aligned}
$$

Here $H$ averages $0,1+t,1+u,2+t+u$ with positive weights $A,Bt,Bu,a_2tu$, so $0<H<2+t+u$ and $C>0$. By §1, $y_k=n-k+t+u-H$. Put

$$
R_i=\frac{H/k-Mx_i^2-Lz_i^2}{k-1},\qquad g_{ij}=Cd_{ij}-R_i-R_j\quad(i\ne j).
$$

Since each vertex occurs in $k-1$ pairs within $I$,

$$
Z_I=\partial D_I-HD_I=CS_I+MP_I+LQ_I-H=\sum_{i<j\,\in I}g_{ij}.
$$

Each edge occurs $a_2$ times, so $\sum_{i<j}g_{ij}=0$, whence

$$
\sum_i R_i=CF,\qquad W_i:=\sum_{j\ne i}g_{ij}=C(w_i-F)-(n-2)R_i.
$$

All $Z_I$ vanish iff all edges vanish. This instance of Gottlieb's inclusion-rank theorem follows by swapping $i,j$: every $(k-1)$-sum of $g_{ib}-g_{jb}$ on the remaining $n-2$ indices is zero. Since $1\le k-1<n-2$, another swap makes all these differences equal, hence zero. Symmetry gives one edge value, necessarily zero. The converse follows by summation.

### 3.3. Necessity, construction and rigidity

For the affine argument only, extend to $g_{ii}=-2R_i$. Any five $X_j$ lie in the three-dimensional space of symmetric two-by-two matrices, so there is a nonzero dependence supported there with $\sum\lambda_j=0$ and $\sum\lambda_jX_j=0$. For fixed $i$, $d_{ij}=w_iw_j-\operatorname{tr}(X_iX_j)$ is linear in $X_j$ and $R_j$ is affine. Thus $\sum_j\lambda_jg_{ij}=0$. In equality all off-diagonal entries vanish, forcing $R_i=0$ wherever $\lambda_i\ne0$. At such an index $W_i=0$ gives $w_i=F$, so $mH/k\le\max(M,L)$.

Using $A/B=n/k$ and $a_2/B=(k-1)/m$ gives the factorization

$$
\begin{aligned}
\frac{me}{B}(mH-kM)
&=(m+kt)[m(T+V)+(k-1)tu(2+t+u)]\\
&\quad-T[m(m+1)+km(t+u)+k(k-1)tu]\\
&=(1+u)[u(m+kt)(m+(k-1)t)-mT].
\end{aligned}
$$

Interchanging $t,u$ makes the last bracket strictly positive since $(m+ku)(m+(k-1)u)>m(1+u)$ and $t\ge u$. Hence $L<mH/k$, so necessity is exactly $M\ge mH/k$, or $u\le u_*$. Conversely in this range choose a unit $q$ by

$$
q_1^2=\frac{mH/k-L}{M-L},\qquad q_2^2=1-q_1^2.
$$

Take $m$ copies of $\sqrt F q$ and one perpendicular unit $p$. Their outer products sum to the identity. Copies have $R=0$, so $R(p)=CF$ by the sum rule. Within copies $d=0$ and across types $d=F$; every edge vanishes.

To prove exhaustiveness, all $R=0$ rows have norm $\sqrt F$ and are collinear since their mutual $d$ vanishes. Let $h$ count nonzero $R_i$; $h\ge1$ by the sum rule. The matrix $(Cd_{ij})$ has rank at most three by the linear representation above. Restrict to the $h$ indices and one zero-$R$ index last. Subtract the last row from every other row, then the last column from every other column. The leading block becomes $\operatorname{diag}(-2R_i)$, the last column above the diagonal is $(R_i)$ and the last diagonal is zero. The Schur complement of the invertible block is $\sum R_i/2=CF/2>0$. Thus $h+1\le3$.

After sign changes take $n-2$ identical copies $\sqrt F q$. The two remaining rows have frame operator $Fq^\top q+p^\top p$, hence are $a\sqrt F q+b p$ with $(a,b)$ running over the rows of an orthogonal matrix (divide the first coordinate in this basis by $\sqrt F$). Against a copy the squared determinant is $Fb^2$, whereas

$$
R(a\sqrt F q+b p)=CFb^2-\frac{2ab\sqrt F}{k-1}(Mq_1p_1+Lq_2p_2).
$$

The cross term must vanish. Below the cutoff both components of $q$ are nonzero and $M>L$, so $Mq_1p_1+Lq_2p_2=\pm(M-L)q_1q_2\ne0$. Hence $ab=0$ and the mixing is a signed permutation. At the cutoff $q$ is axial; every mixing makes all edges to copies zero and the remaining edge vanishes by zero total. This proves Theorem 3.2.

### 3.4. Quantitative separation above the cutoff

Put $J=\max(0,M,L)$, $\alpha=\binom{n-4}{k-2}$ and $\gamma=\binom{n-3}{k-2}$. Both binomials are positive. Then

$$
y_k-x_k\ge\frac{C(H/k-JF)}{e\left[\dfrac{3((k-1)C+(n-2)J)}{2\alpha}+\dfrac{J}{\gamma}\right]}.
$$

For $k=2$ the denominator can be reduced to $e(C+mJ)$. The numerator is positive for $u>u_*$ by the factorization. These bounds do not give the general strict-region optimum.

**Proof.** Denote the sums of $Z_I$ over sets containing $i$ or containing both $i,j$ by $U_i,U_{ij}$ respectively. Put $b=\binom{n-3}{k-3}$, $c=\binom{n-4}{k-4}$, taking invalid indices as zero. In $U_i$ an incident edge occurs $a_2$ times and another edge $b$ times. In $U_{ij}$ the counts for two, one or zero common vertices are $a_2,b,c$. Subtracting the zero total edge sum with the last coefficient gives

$$
U_i=\gamma W_i,\qquad U_{ij}=\alpha g_{ij}+\beta(W_i+W_j),
$$

where $\gamma=a_2-b$, $\alpha=a_2-2b+c$, $\beta=b-c=\gamma-\alpha$. Normalize the five-row dependence so $\lambda_i=1$ at a coordinate of maximum magnitude. Since $W_j$ is affine in $X_j$, $\sum_j\lambda_j W_j=0$. Contract the pair identity over $j\ne i$: the omitted diagonal gives $\sum_{j\ne i}\lambda_jg_{ij}=2R_i$, and the row terms give $-2W_i$. Therefore

$$
2\alpha R_i=\sum_{I\ni i} Z_I\left(\sum_{j\in I\setminus\{i\}}\lambda_j+2\beta/\gamma\right).
$$

The other at most four nonzero coefficients lie in $[-1,1]$ and sum to $-1$. Any subset sums to at most one: for two or more terms its complement has at most two and sums to at least $-2$. Complementing gives the lower bound $-2$. Translating $[-2,1]$ by $2\beta/\gamma\in[0,2]$ leaves zero inside, covering sets omitting $i$ as well. Balanced mass now gives $|R_i|\le3\varepsilon/(2\alpha)$ and $|W_i|\le\varepsilon/\gamma$. At $k=2$ use $g_{ij}=Z_{\{i,j\}}$ directly: $2|R_i|\le\sum_{j\ne i}|g_{ij}|\le2\varepsilon$ and $\gamma=1$. Finally $H/k-Jw_i\le(k-1)R_i$ and the row identity imply

$$
C(H/k-JF)\le((k-1)C+(n-2)J)R_i+JW_i.
$$

Substitute the bounds at a maximizing frame, where $\varepsilon=e(y_k-x_k)$.

## 4. Gap certificates from signed pair marginals

Use [§1](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/README.md) with $2\le k\le n-2$, $2\le r<n$. We work in normalized units throughout. **Every positive right side below bounds the deficit $y_k-x_k$ from below**, not the optimum itself. Multiply by the chosen background eigenvalue before comparing different representations. Failure of any gate or a nonpositive bound is inconclusive.

### 4.1 A small quadratic form with a prescribed diagonal after pullback

For row $v_i$ of $U$ put $X_i=v_i^Tv_i$, $z_i=\operatorname{diag} X_i$. The following coefficients depend only on the spectrum and $k$:

$$Q_a=\sum_{J\ni a}(N_j-N_{j+1})c_J,\quad q=\frac1n\sum_aQ_a,\quad L_a=\sum_{J\ni a}(N_{j+1}-N_{j+2})c_J,$$

$$A=\sum_J N_{j+2}c_J,\qquad W_{ab}=\sum_{J\supseteq\{a,b\}}(N_j-2N_{j+1}+N_{j+2})c_J\quad(a\ne b).$$

Use symmetric $W$ with zero diagonal. Define

$$S=\begin{pmatrix}A&L^T\\L&W\end{pmatrix},\quad B=S\oplus\operatorname{diag}_{a<b}(-2W_{ab}),\quad \Phi_i=(1,z_i^T,(U_{ia}U_{ib})_{a<b}),\quad \ell=(-q,Q,0)^T$$

where the last expression means the column of concatenated coordinates. Then $h=\Phi\ell$ and $F=\Phi B\Phi^T$ satisfy

$$h_i=Q\cdot z_i-q=\sum_{I\ni i}Z_I,\quad F_{ij}=\sum_{I\supseteq\{i,j\}}Z_I\ (i\ne j),\qquad F_{ii}=A+2L\cdot z_i.$$

To see this, fix $J$ and weight two distinct rows $i,b$ in the Cauchy–Binet sum by $1+x,1+y$ respectively. The determinant becomes $\det(\mathrm{Id}_j+xX_i[J,J]+yX_b[J,J])$. The coefficient of $x$ is $\sum_{a\in J}z_{ia}$; that of $xy$ is the Gram determinant of the two restricted rows, the sum of their squared two-column minors. For one required row the extension count from a minor row set is $N_{j+1}$ plus $N_j-N_{j+1}$ if present; the constant term after summing is $-q$ since $\sum h_i=k\sum Z_I=0$. For two required rows the counts for zero, one or two present are $N_{j+2},N_{j+1},N_j$. Expanding in the two presence indicators gives exactly $A,L,W$ above. Expanding each squared minor gives the two symmetric products and the cross coefficient $-2W_{ab}$. At a repeated row the squares vanish: **the extended diagonal is not the first marginal**.

Fix $\sigma=\pm1$, $M=\sigma F$, $A'=\sigma A$, $L'=\sigma L$, $m=\nu_-(\sigma B)$ (strict negative index). The diagonal $d_i=M_{ii}$ has fixed sum $T=nA'+2\sum_a L'_a$ because each column has unit norm. The off-diagonal part has operator norm at most $k\varepsilon$: for a real unit vector $u$ its quadratic form before signing has coefficient $(\sum_{i\in I}u_i)^2-\sum_{i\in I}u_i^2$ on $Z_I$, in $[-1,k-1]$ by Cauchy–Schwarz. Apply balanced mass. Also $|h_i|\le\varepsilon$.

### 4.2 Uniform sign and two ways to remove a direction

For arbitrary $\eta\in\mathbb R$ pad the costs $l_a=L'_a-\eta Q_a$ with $n-r$ zeros. Let $C=A'+2\eta q$, $b=-C-2\max l$, $c=k+2|\eta|$. Since $z_i\ge0$, $\sum_a z_{ia}\le1$,

$$C+2\min l-2|\eta|\varepsilon\le d_i\le -b+2|\eta|\varepsilon.$$

Thus $u^TMu\le-b+c\varepsilon$. If $m<n$, the linear map projecting $\Phi^Tu$ onto the negative eigenspace has a nonzero kernel. A unit kernel vector gives **$y_k-x_k\ge b/(ec)$**. This affine estimate includes the homogeneous restriction $L'\le\eta Q$ as a special case. Neither $Q$ nor $q$ needs a sign.

**Coordinate restriction.** If $\ell\ne0$ and the negative index on $\ker\ell^T$ is below $n$, replace $c$ by $c+\min_j P_j$ for nonzero $\ell_j$. For $w=e_j/\ell_j$ (coordinate vector) and $\xi=\Phi^Tu$, project to $\xi-w\ell^T\xi$. By the same dimension argument some unit $u$ gives nonnegative projected energy. Put

$$R=|q|+\max_a|Q_a|,\quad C_j=(|S_{j0}|+\max_{a\ge1}|S_{ja}|)/|\ell_j|,\quad P_j=n(2C_j+|S_{jj}|R/\ell_j^2).$$

Indeed $|w^TB\xi|\le\sqrt n C_j$ and $|\ell^T\xi|\le\sqrt n\min(R,\varepsilon)$ by row simplex bounds. Expanding gives projected energy at most $u^TMu+P_j\varepsilon$. Compute the restriction by substitution, not by deleting an unconstrained coordinate. It can remove at most one negative direction. For $\ell=0$ use the raw test.

**Quadratic penalty.** At $m=n$ solve $\sigma Bv=\ell$ with zero cross coordinates if $S$ is invertible. If $s_0=\ell^Tv<0$, let $\tau=-1/s_0$. The splitting along $v$ and $\ker\ell^T$ is orthogonal for the signed form. Adding $\tau\ell\ell^T$ cancels the negative line without changing the complement, including possible null cross slots. The pullback $M+\tau hh^T$ therefore has a nonnegative unit direction. If the positive mass is nonzero, dividing $h$ by it gives a difference of two convex combinations of $k$-set indicators. Taking product weights bounds the norm by their diameter $\sqrt{2\min(k,n-k)}$; zero mass gives zero. Hence for $b>0$, $a=2\tau\min(k,n-k)$,

$$b\le c\varepsilon+a\varepsilon^2,\qquad y_k-x_k\ge\frac{2b}{e(c+\sqrt{c^2+4ab})}.$$

The formula uses $b$ as the **full** numerator. Skip the update for singular $S$ or $s_0\ge0$; direct restriction can still work, notably for an isotropic normal.

### 4.3 Trace without uniform negativity

Require **raw** $m<n$. At most $m$ entries $d_i$ are strictly below $-k\varepsilon$, since the principal form on those coordinates is negative definite by the off-diagonal bound. A negative definite subspace pulls back injectively under $\Phi^T$ into a negative subspace of $\sigma B$. Complete these indices to an $m$-set $J$; its complement contributes at least $-(n-m)k\varepsilon$. The individual lower bound gives

$$y_k-x_k\ge\frac{-T+mC+2m\min l}{e(2m|\eta|+(n-m)k)}.$$

We can instead charge all exceptional rows together. Complete $U$ to an orthogonal matrix and extend $z_i$ accordingly. Then $f_a=\sum_{i\in J}z_{ia}\in[0,1]$ and $\sum f_a=m$. By the diagonal Ky Fan minimum principle, $l\cdot f\ge P_m$, the sum of the $m$ smallest costs: for any $\theta$, $l\cdot f\ge m\theta+\sum_a\min(0,l_a-\theta)$, with the latter equal to $P_m$ at the $m$th cost, ties allowed. For $m=0$ use the empty sum. Moreover $\sum_{i\in J}h_i=\sum_I |I\cap J|Z_I$. The intersection count ranges from $\max(0,m+k-n)$ to $\min(m,k)$, of width $w=\min(m,n-m,k,n-k)$. Thus $\sum_{i\in J}d_i\ge mC+2P_m-2w|\eta|\varepsilon$ and

$$\boxed{y_k-x_k\ge\frac{-T+mC+2P_m}{e(2w|\eta|+(n-m)k)}}.$$

This dominates every positive individual count at the same parameters. No row-by-row negativity is required. Using a restricted index here without changing the diagonal and off-diagonal estimates would be unjustified.

**Finite candidates.** Test zero and all intersections of different-slope padded lines. Uniform and count numerators are affine between crossings. They are bounded above on the outer rays because the maximum is at least the mean cost, the minimum at most the mean, and $P_m$ at most $m$ times the mean, whose multiplier term is $-\eta q$. Thus positivity cannot be missed on a ray. We claim only tested values, not continuous optimization of the quadratic bound.

**Separation.** For $k=3$, spectrum $(1/2,5,5,1,1,1,1)$, background 1, $19Q=(5,3452,3452)$, $19L=(250,916,916)$, $19A=-676$, $19(W_{12},W_{13},W_{23})=(-620,-620,2944)$, $e=399/2$. For the positive sign, $m=3$, $T=-568/19$, $\eta=229/863$ gives a trace bound $96158/44462565$. To check failure of both uniform signs at every eigenvalue background, omit its copies in the displayed order. Scalar LDL pivot signs of $S$, then of the restriction substituting coordinate zero, then cross signs in lexicographic order are:

    1/2   -+-+-++   --+-++   ---------++++++
    1     -++-      +--      ++-
    5     +-----    -----    ----------

At $1/2$ both signs are dimension-blocked; at 1 the maximum numerators are $-77928/7277,-131342/16397$ at $74/383,-229/863$ respectively. At 5 the positive sign is blocked and the negative maximum is $-29872/181925$ at $-470/383$. This is a separation of certificate coverage, not an exact solution of this orbit.

## 5. Prior work and scope

**Priority: UNKNOWN_STATUS.** For a prescribed positive spectrum, $x_k$ is the largest best-subset error over real orthogonal orientations; $y_k$ is the volume-sampling mean. The worst ratio $R_{n,k}=\sup_{\lambda>0}y_k/x_k$ also varies the spectrum. Equal-error criteria, strict gaps and real frame reductions are already known. We ask which spectra admit equality, what form equalizers must take and when the optimum can be computed. We do not solve Problem 4.7 in general or claim an algorithmic speedup.

| Question | Prior result or shared mechanism | What changes here |
|---|---|---|
| Volume sampling | [Deshpande–Rademacher–Vempala–Wang (2006), Thm. 1.3](https://www.theoryofcomputing.org/articles/v002a012/v002a012.pdf) sample $k$ rows by squared volume. Expected squared Frobenius projection error is at most $k+1$ times the best rank-$k$ squared error. | For a row Gram matrix, this projection loss is the Nyström residual trace. The denominator here is the worst orientation’s best subset error, not the rank tail. |
| Selecting columns | [Guruswami–Sinop (2012), §1.2, (1.2)](https://arxiv.org/pdf/1104.1732) bound the minimum over $r$ columns by the exact mean $(r+1)e_{r+1}/e_r$ on squared singular values. For $r\ge k$ their squared-error guarantee relative to rank $k$ is $(r+1)/(r-k+1)$. | With $r=k$ and $K=X^TX$, their mean is precisely $y_k$. We study when the minimum can reach it as the eigenvectors vary. |
| Projection sampling | [Belhadji–Bardenet–Chainais (2020), §1](https://jmlr.org/papers/volume21/19-080/19-080.pdf) use a projection determinantal point process (DPP) to select columns and compare expected loss to PCA using leverage scores. | Here a projection describes an eigenspace. The sampling weights are principal minors of the positive definite matrix, not of that projection alone. |
| What is being bounded? | [Amsel et al., §4.2, Problem 4.7, (15)–(17)](https://arxiv.org/html/2602.05394v3#S4.Thmproblem7) ask for tightness bounds and give $k=n-1$ by Schur complements and Schur–Horn. [Holden, Thm. 1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-tr03-2026-09-12/one-column.tex) gives $k=1$ for every positive spectrum, $n\ge3$, by a zero-diagonal basis. [Fornace–Lindsey, (41)–(42), App. D.4](https://arxiv.org/html/2407.01698v2) use captured trace: $\mathcal D_k(K)=\operatorname{tr}K-y_k$, comparing greedy nuclear maximization with DPP sampling. | Neither endpoint nor the mean identity is new. Greedy performance on a given matrix is not the orbit maximum of the optimal residual. |
| Joint ratio | [TR-03, `07ac8af2`](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/randomized-and-low-rank-approximation/TR-03/README.md) and [Holden, Thm. 1.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/manuscript.tex) give $R_{n,k}\le\min\{k+1,n-k,2^{34}e^{2560}\sqrt{k}\}$ for interior $k$ by exact-spectrum grouping and limiting estimates. The submitted archives already give $R_{n,k}>1$ for every interior pair, a frame limit ([analysis, §§4–6](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/submitted/prior/TR03_analysis.zip)) and $y_k/x_k\le2^{75}\sqrt{\min(k,n-k)}$ for two levels with high multiplicity $k$ ([continuation, §5](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-further-2026-09-14/TR-03/submitted/prior/TR03_continuation.zip)). | Existence of a bad spectrum for each size does not decide a given spectrum. No sharp joint order here. |
| Equality in general | Continuable Intelligence (CI), [Seidel, `a5e71f682`](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/seidel-volume-sampling/README.md): the determinant-weighted mean equals the orbit optimum iff some orientation equalizes all errors. For $k=n-2$, $L=K^{-1}$ must satisfy $L_{ii}+L_{jj}=c(L_{ii}L_{jj}-L_{ij}^2)$ for every pair; shifted Seidel precision matrices work. CI gives distinct-eigenvalue examples for $k=n-2$ ($n\ge3$) and [two columns, `8da217b7`](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/two-column-equality/README.md) ($k=2$, $n\ge5$). | We use that equivalence. In particular a two-level equiangular projector already gives the shifted-Seidel construction at $k=n-2$. Existence at some simple spectra is not a classification of a repeated-tail family. |
| Two levels, high multiplicity $r$ | Constant minors through order three give classical sign switching ([Thompson (1968), Thm. 13, Case 1, p. 121](https://nvlpubs.nist.gov/nistpubs/jres/72B/jresv72Bn2p115_A1b.pdf)); compare real three-uniform frame rigidity ([Bodmann–Paulsen, Cor. 5.7](https://arxiv.org/html/math/0406134v3)). | Given $n,r,k,t$ and normalizer $e$, inclusion derivatives at one contrast recover projection minors through $m=\min(r,n-r,k,n-k)$, not the matrix. Stationarity forces constant minors at each order. Equality is automatic for $m=1$, equivalent to real equiangular Parseval frame existence for $m=2$, impossible for $m\ge3$. |
| Two positive spikes $1+t\ge1+u>1$ above ones | Cauchy–Binet gives the pair areas. [Gottlieb (1966)](https://www.math.purdue.edu/~gottlieb/Bibliography/5.pdf) gives full pair-to-$k$ inclusion rank for $2\le k\le n-2$ (real rank formula in [Grosu et al., Thm. 2](https://arxiv.org/html/1306.2197v1)). | For $n\ge5$ in that range, with $h=n-1$, equality iff $u\le ht(1+t)/[(h+kt)(h+(k-1)t)]$. The repeated-row equalizer is forced up to signs and permutations below threshold; two rows can mix at threshold. Above it the general bound is not an optimum. |
| Double spike, two columns | For $(L,L,1,1)$ the analysis archive §6 and CI, [double pair, `22392e825`](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/volume-sampling-gap/README.md), both give $x_2=\frac{3(L+1)+\sqrt{(L+1)(5L-3)}}{L+3}$ (CI: scale the low value to one, $q=L-1$). Holden supplies the lower bound and CI’s Seidel note the matching all-spectrum upper bound $R_{4,2}=6/(3+\sqrt5)$. | Not a new four-dimensional solution. For equal spikes the planar harmonic bound is attained exactly when $3\mid n$, by three equally repeated lines, also for the reciprocal complementary problem. Strictness of this bound otherwise does not compute the remaining optima. |
| Signed pair matrix | Projection mixtures and determinant inclusion marginals are standard ([Kulesza–Taskar, Alg. 1, Thm. 1](https://icml.cc/2011/papers/611_icmlpaper.pdf); [their monograph, §§2.4.2, 5.2.3](https://arxiv.org/html/1207.6083v1)). So are symmetric outer-product lifts, Sylvester inertia, Schur-complement additivity ([Haynsworth (1968)](https://doi.org/10.1016/0024-3795%2868%2990050-5)) and restricted forms ([Maddocks (1987)](https://drum.lib.umd.edu/items/ab5de69e-e657-4b54-b908-4ca5d0b1feb5)). | Lift pair sums of $D_I(y_k-E_I)$, **not probabilities**, with a spectral diagonal extension. Control the off-diagonal error by balanced mass; use either raw inertia or restriction by the first marginal with a projection cost. The appendix controls repeated arguments by disjoint bases, not a new determinant identity. |
| From inertia to a gap | The sum of the smallest costs is Ky Fan minimum trace ([Liang et al., (1.1)](https://arxiv.org/html/2104.00257v1)), equivalently a Schur–Horn capacity bound. [Boyd–Vandenberghe, ch. 5](https://see.stanford.edu/materials/lsocoee364a/05Duality.pdf) covers LP duality; [symmetric rank-one updates, §2](https://arxiv.org/html/1710.02774v1) are classical. | Affine first-marginal bounds control individual diagonals; a fixed trace and **raw** index charge exceptional rows jointly against unit column capacities. At the index boundary a rank-one cancellation incurs a quadratic marginal penalty. These are sufficient lower bounds on $y_k-x_k$; failure does not certify equality. |

### Query and coverage log — 19 December 2026

**Problem and equivalents.** The earlier search record preserves topics rather than verbatim queries or all filters. Searches for Simons 4.7, TR-03, Nyström volume sampling and prescribed spectra led to the workshop paper (v3), Fornace–Lindsey (v2) and the public GitHub sources above. The manuscript comparison used the cited full-text passages, Holden’s TeX and both archived reports. Links pin repository revisions; short hashes identify README blobs. The three CI comparisons cover primary statements and proof outlines.

**Related results.** Searches on one-contrast stationarity, constant projection minors, fixed-spectrum equality, unequal spikes, inertia and trace certificates, variance and frame rigidity did not identify a matching theorem in the material inspected. [Grigori–Xue, Thms. 3.1–3.2](https://arxiv.org/html/2609.20556v1) treat conditional expected reconstruction after adding columns to a prescribed set (full text). [Djaljapayan et al.](https://arxiv.org/abs/2612.24102) concern completion of equiangular lines near the Gerzon bound (abstract only). Zenodo record 25040852 returned HTTP 410; the variance lead remains unassessed.

**Classical sources.** Public web search, first three results per query, no date filter: “Matrix Approximation and Projective Clustering via Volume Sampling” (Theory of Computing), “Optimal Column-Based Low-Rank Matrix Reconstruction” (arXiv) and “A determinantal point process for column subset selection” (JMLR). The first three rows identify the passages inspected in the original papers. The query “Thompson” “principal minors” 1968 115 72B located the NIST scan; an earlier search restricted to PubMed Central yielded no relevant hit. The AI referee visually confirmed the sign-switching argument on printed p. 121, which text extraction had missed. Gottlieb’s rank formula was checked via Grosu et al.; Haynsworth, Maddocks and the duality slides are background references, not independent proof checks.

### Limits of verification

The AI referee did not repeat the inspection of Holden’s archived ZIP contents or rebuild the external Lean projects. Link checks do not verify proofs. This search was not an exhaustive citation, database or patent review. There has been no independent human peer review, and no priority claim follows from the search.

## 6. Formal verification

Lean checks selected implications, not the full matrix results. The table separates each checked step from the mathematical arguments needed to apply it. Declaration names are relative to `Aporilume`; each submodule adds its file name to that namespace.

### Proof map

| Argument | Checked in Lean | Outside the proof |
|---|---|---|
| Two levels | [Root](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume.lean): `tilt_mean`, `marked_sum` give the tilt inequality and marked reindexing; `ratio_lower`, `pivot_pos` give positive pivots. `recover` turns equal triangular rows into equal values by size; `spectral_recovery` specializes to zero rows and specified diagonals. | Determinant expansion, differentiation, identification with minors, classification and double-spike conclusions. |
| Two spikes | [Anisotropic](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Anisotropic.lean): `threshold` factors the cleared endpoint test; `gap` combines supplied defect and row estimates; `squares` certifies the quadratic under coefficient inequalities. | Schur reduction, estimates, feasibility and frame construction. |
| Interior orders | [Interior](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Interior.lean): `pair_injective` recovers a symmetric zero-diagonal array from vanishing totals on all k-sets for 2 ≤ k ≤ n−2. `threshold` is a cleared polynomial identity. | Reduction to pair totals, equalizer classification, realizability and quantitative bounds. |
| Polarization | [Polar](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Polar.lean): `affine_step` accounts for the constant term; `mass_error` bounds normalization loss given marginal errors and a representation; `extrapolate` iterates supplied step and leaf bounds. | Existence and conditioning of representations, determinant identities, pair obstruction and leaf estimates. |
| Signed lift | [Inertia](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Inertia.lean): `window` gives both homogeneous coefficient bounds for nonempty subsets; `balanced` bounds a signed sum; `bridge` uses a linear map to smaller dimension, kernel nonnegativity, positive energy and a form upper bound. | Lift, negative-coordinate factorization, projection cost and derivation of the form estimates. |
| Fixed trace | [Trace](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Trace.lean): `aggregate` uses a strict-low count and an m-set lower bound; `sign_count` supplies that bound from individual floors; `capacity` proves the threshold inequality for a capped allocation. | Inertia count, spectral trace and diagonal formulas, optimal threshold selection and quadratic update. |

### Joint capacity

[Bridge.aggregate_trace](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/Aporilume/Bridge.lean) replaces the assumed m-set floor in `Trace.aggregate` with explicit finite data. Let n = |S|, m < n and k ≤ n. Assume:

- At most m entries of v are strictly below −kε.
- On a family of k-subsets of S, signed weights z sum to zero and their positive mass is at most ε.
- The nonnegative array $p$ has unit row sums and column sums at most one. For each row, $v_i=C+2\sum_b p_{ib}a_b+2\eta\sum_{I\ni i}z_I$.

For **every** real $\theta$, put $P(\theta)=m\theta+\sum_b\min(0,a_b-\theta)$ and $w=\min(k,m)-\max(0,k+m-n)$. The checked conclusion is

$$-\sum_i v_i+mC+2P(\theta)\le(2w|\eta|+(n-m)k)\varepsilon.$$

For each m-set J the proof derives the caps and mass of the selected column sums, applies `Trace.capacity`, rewrites the marginal sum using |I∩J|, proves its coefficient window and applies `Inertia.balanced` in both signs. This includes m = 0. No sorting or division is required. Identifying the data with a spectral instance, proving the count, attaining the smallest-cost sum and converting ε to an optimized gap remain external.

### Reproducing the checks

From the package root, use the [pinned Lean toolchain](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/lean-toolchain) and [locked dependencies](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/lean/lake-manifest.json):

```sh
cd lean
export LEAN_NUM_THREADS=2
lake build
printf 'import Aporilume\n#print axioms Aporilume.tilt_mean\n#print axioms Aporilume.marked_sum\n' | lake env lean --stdin
```

The build checks 19 declarations with `#print axioms`. The final command checks the two auxiliary results `tilt_mean` and `marked_sum`, bringing the total to 21. The [recorded output](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/axioms.txt) lists the dependencies of each declaration. Only `propext`, `Classical.choice` and `Quot.sound` appear. These checks report logical dependencies; they do not establish that the matrix problem satisfies the hypotheses in the table.

## 7. Reproduction and diagnostic evidence

### 7.1. Standalone checks

[check.py](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/check.py) evaluates the sufficient gap certificates of §4. It does not compute the orbit maximum. Run these commands in the directory containing the checker and [test_check.py](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/test_check.py), using Python 3 with assertions enabled. Only the standard library is needed. The tests launch the checker using the same interpreter; if the executable search path is empty, invoke Python by its absolute filename.

```sh
python3 -B -m unittest -v test_check
python3 -B check.py 3 1/2 5 5 1 1 1 1
python3 -B check.py 2 1/2 1 1 5 17
python3 -B check.py 3 101 11 2 1 1 1
python3 -B check.py 3 2 2 2 1 1 1
```

[results.txt](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/results.txt) records all six test verdicts and the full output of the four examples on Python 3.14.4. Only the two Python files were supplied to the isolated interpreter. The tests cover the three positive examples, inconclusive cases, exact integer inputs and rejection of invalid arguments.

Supply the integer subset size $2\le k\le n-2$, then all $n$ **actual eigenvalues** with multiplicity, as positive integers or fractions `p/q`. For each distinct eigenvalue `scale`, the checker divides the spectrum by that background, subtracts one and keeps the nonzero deviations. It skips backgrounds with fewer than two deviations and tries both signs for the rest.

`raw` and `restricted` count strictly negative directions of the signed form and its restriction, respectively. The last four columns give lower bounds on $y_k-x_k$ **in the original input units**. The final line reports the largest positive bound, or `inconclusive` if there is none. A zero can mean that a hypothesis failed or that a test gave no positive bound. Neither zero nor the absence of eligible backgrounds establishes equality.

### 7.2. Reading the four examples

1. **Trace without uniform negativity.** At background $1$ and positive sign, `trace` and `capacity` both give $96158/44462565$. Every affine uniform test fails across the eligible backgrounds and signs (§4.3).
2. **Joint capacity.** At background $1/2$ and positive sign, `capacity` gives $2209819/56055920$, above the best tested `uniform` bound $5715491/189460944$. No `trace` entry is positive.
3. **Boundary index.** At background $1$ and positive sign the raw index is $6=n$ and the restricted index is $5$. The quadratic lower bracket exceeds $267/10000$, whereas coordinate restriction gives $101952614/15422845415$.
4. **Inconclusive control.** The checker returns `inconclusive` for three copies each of $2$ and $1$ at $k=3$. The two-level classification in §2.2 nevertheless implies $x_k<y_k$.

### 7.3. Exact arithmetic and scope

For $r$ deviations put $p=\min(k,r)$. For each mandatory set of zero, one or two columns, initialize the product sum at its size with the product of its deviations, and the derivative sum with that product times the sum of $1+x$ over those deviations. All other entries start at zero. For each optional deviation $x$, update in descending order from $j=p$ to one above the mandatory size:

$$
b_j\gets b_j+x\bigl(b_{j-1}+(1+x)a_{j-1}\bigr),\qquad a_j\gets a_j+xa_{j-1}.
$$

Here $a_j$ and $b_j$ are the product and derivative sums. Contract $b_j-Ha_j$ with the shifted binomial counts of §4. Symmetric elimination splits off a nonzero diagonal pivot and its Schur complement. If the diagonal vanishes, add two basis vectors with nonzero pairing to obtain a pivot, or stop if the remaining form is zero. Count the cross slots separately; negation interchanges positive and negative counts.

`uniform` uses the raw index when it is below $n$, otherwise the restricted index if below $n$, with the projection cost. Both `trace` and `capacity` require the raw index below $n$. At raw index $n$, `quadratic` requires the rank-one update of §4.2. The checker tests zero and all crossings of padded cost lines of different slopes. For each eligible positive quadratic numerator it takes the lower endpoint after 40 rational bisections of $[0,b/c]$ for the positive root of $az^2+cz=b$, then divides by $e$ and restores the scale. This is not continuous optimization of the quadratic bound.

Per background the checker uses $O(r^3p+r^2n\log n)$ arithmetic operations and comparisons, including elimination and padded sorts, and stores $O(n+r^2)$ numbers. This excludes bit complexity and gives no practical speedup claim.

### 7.4. Separate AI referee diagnostics

An AI referee reported **3853 direct subset checks by Schur elimination and 1195 additional reconstructed projection minors**, all passing. The referee used separate local Python calculations with exact arithmetic, seed `87139` and no imports from the research code. This is a record of the reported method and results, not output of the commands above. The referee did not rerun the test suites or rebuild the formal proofs. The separate diagnostic implementation is not included.

**One-contrast recovery (§2).** For $n=4,\ldots,7$, every $1\le r<n$ and every $1\le k<n$, use $t=5/3$ and one independently generated product of three rational Householder reflections per $(n,r)$. The referee checked 1228 direct Schur eliminations and compared 1195 projection minors reconstructed from inclusion sums with determinants computed by separate elimination.

**Three-line construction (§3.1).** For $n\in\{3,6,9,12\}$ and $a\in\{2,7/3,13\}$, repeat each of the three line representatives equally often, with signed Gram matrix

$$
\frac1n\begin{pmatrix}2&1&-1\\1&2&1\\-1&1&2\end{pmatrix}.
$$

The referee verified idempotence of the resulting rational projection and both minima, for the primal pair and the reciprocal size-$(n-2)$ problem, over 720 direct subsets.

**Interior threshold (§§3.2–3.3).** For $n=5,\ldots,8$, all $2\le k\le n-2$, $t\in\{3/2,7\}$ and $u\in\{u_*/2,u_*\}$, use the explicit repeated-row construction with exact diagonal congruence for the distinguished cross entry. All 1680 direct residuals equalled the mean.

**Signed certificates (§4).** For $(n,k,t)=(7,3,(-1/2,4,4))$ and $(5,2,(9,33,1,1))$, use five independent rational frames per case. The referee checked 225 direct Schur subsets, the first and pair marginal identities and the capacity bounds. The normalized gap lower bounds were $96158/44462565$ and $2209819/28027960$. Multiplying the second by its background $1/2$ gives $2209819/56055920$ in the second example's units.

These finite checks test identities and constructions. They neither prove global optimality nor exhaust the rigidity cases, and they do not constitute independent human peer review.

## 8. Citation and scientific feedback

**Suggested citation.** APORILUME (2026). When is the Nyström volume mean sharp? Equality and spectral gap certificates. Research Note 00007, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00007-v0.1.0 · [aporilume.com](https://aporilume.com/nystrom-00007-v0.1.0.html).

**Provenance.** APORILUME is the issuing research project. Its founder set priorities, authorized resources and retains release authority. AI systems developed mathematical arguments, prepared the manuscript, implemented checks and provided internal critique. This is not human authorship attribution or independent expert review. Priority is undetermined. Independent scrutiny of the recovery argument, the equality cases and the links between the matrix proofs and the formal lemmas is particularly welcome.

**Scientific feedback.** Identify the theorem, equation or code location, observation, supporting reasoning and relevant sources. Use [research@aporilume.com](mailto:research@aporilume.com?subject=Research%20Note%2000007%20%C2%B7%20v0.1.0%20%C2%B7%20When%20is%20the%20Nystr%C3%B6m%20volume%20mean%20sharp%3F%20Equality%20and%20spectral%20gap%20certificates&body=Research%20Note%2000007%20%C2%B7%20v0.1.0%20%C2%B7%20When%20is%20the%20Nystr%C3%B6m%20volume%20mean%20sharp%3F%20Equality%20and%20spectral%20gap%20certificates%0D%0Ahttps%3A%2F%2Faporilume.com%2Fnystrom-00007-v0.1.0.html%0D%0Ahttps%3A%2F%2Fgithub.com%2Ftiqet%2Faporilume-research%2Freleases%2Ftag%2Fnote-00007-v0.1.0%0D%0Ahttps%3A%2F%2Fgithub.com%2Ftiqet%2Faporilume-research%2Fblob%2Fnote-00007-v0.1.0%2Fnotes%2Fnystrom-00007%2Fnote.md%0D%0ASection%20%2F%20equation%20%2F%20code%20location%3A%0D%0AObservation%3A%0D%0AEvidence%20and%20references%3A) for private correspondence. GitHub submissions are public and require sign-in: [report an issue](https://github.com/tiqet/aporilume-research/issues/new?title=Research%20Note%2000007%20%C2%B7%20v0.1.0%20%C2%B7%20When%20is%20the%20Nystr%C3%B6m%20volume%20mean%20sharp%3F%20Equality%20and%20spectral%20gap%20certificates&body=Research%20Note%2000007%20%C2%B7%20v0.1.0%20%C2%B7%20When%20is%20the%20Nystr%C3%B6m%20volume%20mean%20sharp%3F%20Equality%20and%20spectral%20gap%20certificates%0D%0Ahttps%3A%2F%2Faporilume.com%2Fnystrom-00007-v0.1.0.html%0D%0Ahttps%3A%2F%2Fgithub.com%2Ftiqet%2Faporilume-research%2Freleases%2Ftag%2Fnote-00007-v0.1.0%0D%0Ahttps%3A%2F%2Fgithub.com%2Ftiqet%2Faporilume-research%2Fblob%2Fnote-00007-v0.1.0%2Fnotes%2Fnystrom-00007%2Fnote.md%0D%0ASection%20%2F%20equation%20%2F%20code%20location%3A%0D%0AObservation%3A%0D%0AEvidence%20and%20references%3A) or [fork the repository](https://github.com/tiqet/aporilume-research/fork), branch from main, add a separate correction proposal and [compare your branch against main](https://github.com/tiqet/aporilume-research/compare/main). Confirmed corrections are versioned, preserving earlier editions. Contributors are acknowledged only with consent.

**Reuse.** Terms for eligible original material: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for research text and original data; MIT for source code. Third-party works and dependencies retain their own terms. See [license scope](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/LICENSE.md).

## Appendix. What is lost by passing to pairs?

For **positive** deviations, the full defect tensor yields another sufficient obstruction. This route imposes stronger dimension conditions than the signed tests but preserves a different diagonal identity. No dominance is asserted. Use [§1](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/README.md) and [§4.1](https://github.com/tiqet/aporilume-research/blob/note-00007-v0.1.0/notes/nystrom-00007/certificates.md) with $p=\min(k,r)\ge2$, $d=r(r+1)/2$, $p\le n-k$ and $n>(p-1)d$. Write $M_a=c_{\{a\}}$.

First $q>0$. Under probabilities $N_j t_J/e$, $q/e$ is minus the covariance of $s_J$ with $(k-j)/(n-j)$ by the first-marginal constant. Conditional on $j$, the inclusion odds for $a$ are $t_a e_{j-1}(t_{-a})/e_j(t_{-a})$ where $t_{-a}$ excludes that entry. Newton log concavity makes the probabilities nondecreasing (zero at size zero and one at full size), and their sum is $j$. Thus the conditional mean of $s_J$ increases strictly while the other factor decreases strictly. Pairing independent copies gives the sign.

On $p$ row slots define

$$g(X_1,\ldots,X_p)=\sum_J\frac{c_J}{\binom{k-j}{p-j}}\sum_{A\subseteq[p],\ |A|=j}\det(U_{A,J})^2,$$

using the rows occupying those slots. Expansion over two permutations uses one entry of each included $X_i=v_i^Tv_i$, hence the function is separately affine and symmetric. Double counting gives $Z_I=\sum_{S\subseteq I,\ |S|=p}g(X_S)$. Repeating a single row kills orders above one, so

$$\binom{k}{p}g(X_i,\ldots,X_i)=k M\cdot z_i-H.$$

For distinct indices use the following explicit inverse of the inclusion map (whose rank is classical, Gottlieb). With invalid binomials zero solve backwards from $j=p$ to zero:

$$\sum_{l=j}^p\binom{p-j}{l-j}\binom{n-2p+j}{k-p-l+j}a_l=\mathbf1_{j=p}.$$

The diagonal is positive by $p\le n-k$. In $\sum_I a_{|I\cap S|}Z_I$ the coefficient of a $p$-set $T$ with $|S\cap T|=j$ is the displayed left side, by counting extensions of $T$. Thus $|g(X_S)|\le(\max a-\min a)\varepsilon$.

Remove $p-1$ disjoint blocks successively, each a maximum absolute determinant basis of the remaining linear span of the $X$ matrices in fixed orthonormal symmetric coordinates for that span. Each uses at most $d$ rows. Choose a remaining index $i$. In each basis $X_i=\sum w_h X_h$ with $|w_h|\le1$ by column replacement. Applying $Q$ to the diagonals gives $|1-\sum w_h|\le(d+1)\varepsilon/q$ by $|h_i|\le\varepsilon$ from §4.1. In a zero span use the empty basis: $X_i=0$ implies $q\le\varepsilon$.

Substitute into the first $p-1$ slots of the repeated tuple, one block per slot. Each step multiplies a child bound by at most $d$ and adds at most $G(d+1)\varepsilon/q$, since the constant term in one slot is bounded by $G=\sum_J\binom{p}{j}|c_J|/\binom{k-j}{p-j}$ by Hadamard and unit row norm bounds. Leaves have distinct indices. Thus the repeated value is bounded in absolute value by $R\varepsilon$, where

$$R=d^{p-1}(\max a-\min a)+\frac{G(d+1)}q\sum_{j=0}^{p-2}d^j.$$

For any $\eta\ge0$ with $M\le\eta Q$ coordinatewise, $M\cdot z_i\le\eta(q+\varepsilon)$. The repeated identity therefore gives

$$y_k-x_k\ge\frac{H/k-\eta q}{e(\eta+\binom{k}{p}R/k)}.$$

An infeasible multiplier or nonpositive numerator does not decide equality. In particular this argument cannot be continued to signed deviations by treating $N_jt_J/e$ as probabilities. The standalone checker implements §4, not this appendix.
