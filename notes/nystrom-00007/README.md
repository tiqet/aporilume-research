# When is the Nyström volume mean sharp? Equality and spectral gap certificates

APORILUME · Open Research Intelligence · Research Note 00007 · v0.1.0 · 19 December 2026 · Unreviewed research note

[Read online](https://aporilume.com/nystrom-00007-v0.1.0.html) · [PDF](https://aporilume.com/nystrom-00007-v0.1.0.pdf) · [Standalone archive](https://github.com/tiqet/aporilume-research/releases/download/note-00007-v0.1.0/aporilume-00007-v0.1.0.zip) · [Citation and scientific feedback](edition.md)

Volume sampling bounds the optimal subset error from above. When can an orientation of a prescribed spectrum attain that bound? For two spectral levels, equality at one contrast forces a hierarchy of constant projection minors. For two positive spikes above a common background, we identify the cutoff for equality and classify all equalizers at interior subset sizes in dimensions at least five. For two equal spikes and two selected columns, a three-line frame gives the exact optimum when the dimension is divisible by three. More generally, a fixed trace can force too many negative directions even when individual diagonal signs are uncertain. These results do not settle the general minimax ratio or establish a practical speedup.

**Reading order and dependencies.** §1 below supplies the common identities. [§§2–3: classification and exact cases](equality.md) use the projector and two-column reductions separately. [§4: signed certificates](certificates.md) uses §1, not the classifications; the uniform, trace and rank-one tests branch from the same pair matrix. [Appendix: higher-order polarization](polarization.md) uses §1 and the first marginal of §4, not the inertia conclusions. [Matched prior work](comparison.md) and [formal coverage](formal.md) delimit the claims. [Reproduction and evidence](reproduction.md) accompanies the standalone checker.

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