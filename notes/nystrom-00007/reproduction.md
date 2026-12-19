## 7. Reproduction and diagnostic evidence

### 7.1. Standalone checks

[check.py](check.py) evaluates the sufficient gap certificates of §4. It does not compute the orbit maximum. Run these commands in the directory containing the checker and [test_check.py](test_check.py), using Python 3 with assertions enabled. Only the standard library is needed. The tests launch the checker using the same interpreter; if the executable search path is empty, invoke Python by its absolute filename.

```sh
python3 -B -m unittest -v test_check
python3 -B check.py 3 1/2 5 5 1 1 1 1
python3 -B check.py 2 1/2 1 1 5 17
python3 -B check.py 3 101 11 2 1 1 1
python3 -B check.py 3 2 2 2 1 1 1
```

[results.txt](results.txt) records all six test verdicts and the full output of the four examples on Python 3.14.4. Only the two Python files were supplied to the isolated interpreter. The tests cover the three positive examples, inconclusive cases, exact integer inputs and rejection of invalid arguments.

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
