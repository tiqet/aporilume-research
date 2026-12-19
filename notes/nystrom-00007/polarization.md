## Appendix. What is lost by passing to pairs?

For **positive** deviations, the full defect tensor yields another sufficient obstruction. This route imposes stronger dimension conditions than the signed tests but preserves a different diagonal identity. No dominance is asserted. Use [§1](README.md) and [§4.1](certificates.md) with $p=\min(k,r)\ge2$, $d=r(r+1)/2$, $p\le n-k$ and $n>(p-1)d$. Write $M_a=c_{\{a\}}$.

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