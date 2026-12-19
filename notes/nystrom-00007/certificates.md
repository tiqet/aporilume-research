## 4. Gap certificates from signed pair marginals

Use [§1](README.md) with $2\le k\le n-2$, $2\le r<n$. We work in normalized units throughout. **Every positive right side below bounds the deficit $y_k-x_k$ from below**, not the optimum itself. Multiply by the chosen background eigenvalue before comparing different representations. Failure of any gate or a nonpositive bound is inconclusive.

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