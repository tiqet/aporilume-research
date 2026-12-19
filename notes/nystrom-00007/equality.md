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
