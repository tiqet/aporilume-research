# Why a fixed hit cap falls short in forward sequential PAV

A voter records a hit when an approved candidate wins. In forward sequential proportional approval voting, multiply the last winning score by the number of winners and divide by total voter weight. We prove that every fixed hit cap $r\ge1$ on positive-weight voters keeps this ratio uniformly below its unrestricted supremum, however many winners there are. In particular no finite election attains the supremum. We remove voter weight at several cuts, then add a single group that restores the winning order and raises the last score. This gives a finite improvement by a factor of at least $1+e^{-2r}/(128r^2)$ for positive inputs. A separate upper bound on the supremum improves the guaranteed gap from $r=4$ onward and strengthens the necessary growth rate of the maximum hit count. Neither bound determines the true gap.

## 1. The last winner

<a id="def-cap"></a>
**[Definition 1.1](#def-cap) (Rule and caps).** In a finite election each voter has a set of approved candidates and a nonnegative real weight. The total weight is $V>0$. Forward sequential proportional approval voting (sequential PAV) starts with no winners. Each approved winner counts as one hit for that voter. After $s$ hits, a voter of weight $w$ contributes $w/(1+s)$ to each remaining approved candidate. Elect any candidate of maximum total contribution. All seats have equal cost and there are no other constraints.

For any legal first $h$ choices, with $1\le h$ at most the number of candidates, let $m_h$ be the score of the last choice when elected. Write $C_*$ for the supremum of $h m_h/V$ over all these elections, lengths and tie choices. For an integer $r\ge1$, let $C_r$ be the same supremum when each positive-weight voter approves at most $r$ of those $h$ winners. Approvals outside the prefix do not count. Put $H_0=0$ and $H_n=\sum_{j=1}^n1/j$.

Write $q=h m_h/V$ for the input ratio. All logarithms are natural.

<a id="thm-gap"></a>
**[Theorem 1.2](#thm-gap) (Uniform improvement).** For every integer $r\ge1$, put $k=\lceil e^r\rceil$, $m=4rk$ and $\gamma_r=e^{-2r}/(128r^2)$. Every legal prefix of positive ratio $q$ under cap $r$ gives a finite election with a legal prefix under cap $m$ of ratio at least $(1+\gamma_r)q$. Consequently

$$
C_m\ge (1+\gamma_r)C_r,\qquad C_*-C_r\ge C_m-C_r\ge\gamma_r.
$$

<a id="cor-finite"></a>
**[Corollary 1.3](#cor-finite) (Nonattainment and approximation).** No finite legal prefix attains $C_*$. If its largest hit count on a positive-weight ballot is $r\ge1$ and $C_*-q\le\eta$ with $\eta>0$, then

$$
r+\log r\ge\tfrac12\log\frac{1}{128\eta}.
$$

Indeed, a prefix of length $h$ has ratio at most $C_h<C_*$. For the stated $r$, take logarithms of $\eta\ge C_*-C_r\ge\gamma_r$. With no hits the ratio is zero. Since $C_*\ge1$ and $\log r\le r$, approaching $C_*$ requires the maximum count to tend to infinity at least logarithmically in $1/\eta$. This is a necessary condition only; it says nothing about the share of voters with many hits.

Every finite prefix has some cap, so $C_r$ increases weakly to $C_*$. That observation alone allows an eventual plateau. The theorem rules out an eventual plateau but does not prove strict growth between every two adjacent caps. The improvement may require many more winners. Its size is a lower bound, not an estimate of the actual gap. Section 6 strengthens the estimate for the suprema without changing the finite parameters of Theorem 1.2.

**What was already known.** Winning scores never increase. In a prefix under cap $r$, let voter $v$ of weight $w_v$ have $k_v$ hits. Counting gains by voter as in [2, (7.49)] gives

$$
h m_h\le\sum_{s=1}^h m_s=\sum_v w_v H_{k_v}\le V H_r.
$$

Thus $C_r\le H_r$. A single voter electing one approved candidate gives $C_1=1$. The public bounds [5, Theorem 1.2 and Example 3.4] are

$$
1.3713<\frac{1612858955}{1176125832}\le C_*\le2.
$$

They already give $C_*-C_1>0.37$. For $r=2$, the counting bound $C_2\le3/2$ exceeds the displayed lower bound on $C_*$, so this comparison alone no longer settles strictness.

**Prior work.** For a fixed number of winners, Sánchez-Fernández et al. [1] and Skowron [3] optimize the final score under all comparisons that prescribe the order. Forbidding larger subsets in the ordered programs enforces a hit cap, but comparing finitely many program values does not separate the suprema over all lengths. Papasotiropoulos [6, Theorems 9–10] studies a different question: for reverse elimination with at most $b$ approvals per voter, total PAV welfare is at least $1/b$ of optimal, with asymptotically tight examples. Neither the direction nor the objective is ours.

**What the threshold limit tells us.** Let $\alpha_h$ be the least mass on $h$ names permitting a legal order with last score at least one. Janson [2, §7.4, footnote 15 and Theorem 7.13] and [5, §3] give the reciprocal formulation and the subadditive limit. Indeed, restriction to the winners and scaling show that the supremum at length $h$ is $h/\alpha_h$. Conversely a minimum exists: fix the order by relabeling, impose the weak linear comparisons on nonnegative weights of nonempty subsets and bound total mass by $h$ using unit singletons. The feasible set is compact and a minimum has last score one by scaling. Interleaving two disjoint orders by the larger next score gives subadditivity. Writing $n=bh+j$, $0\le j<h$, gives $\alpha_n\le b\alpha_h+\alpha_j$ with $\alpha_0=0$. Hence

$$
\ell=\lim_{n\to\infty}\frac{\alpha_n}{n}=\inf_{h\ge1}\frac{\alpha_h}{h}=\frac1{C_*}.
$$

The earlier positive bound on $\ell$ [4, 5] already rules out the zero limit in [2, Problem 7.16]. The leading constant in Problem 7.15 remains undetermined here. Since a prefix of length $h$ has cap $h$, Theorem 1.2 gives $h/\alpha_h\le C_h<C_*$, so every finite $\alpha_h/h$ is strictly above $\ell$. But even strictness at every finite length would allow bounded-hit elections to approach $C_*$ as the length grows. Our result excludes this by a single positive deficit for each fixed cap, valid at **all** lengths.

**Ingredients and comparison.** Disjoint unions occur in [2], marker replacement in [4, 5] and uniform subsets inside blocks in [5, Example 3.4]. Section 3 saves weight using the cumulative score $K_i$ through each cut. Section 4 relaxes this to the individual width $D_i$; §5 retains the cumulative term. Variable widths already give a single exponential with one suffix hit. The improved construction combines quadratic cuts, a suffix width measured per hit and a gain in the last score. Section 6 separates these effects and uses the appendix to improve the rate further.

Our 30–31 December 2026 comparison covered selected primary texts, project records and limited searches under sequential PAV, Thiele addition and reweighted approval voting. It was not an exhaustive citation, multilingual or general inequality search. We make no priority claim.

## 2. A finite conversion

Fix integers $r,k,t\ge1$, put $m=k+t>r$ and fix $C_r\le U\le2$. One may always take $U=2$. We first define the quantities that determine the gain, then prove that a single election realizes the guarantee.

**Normalize and copy.** Keep only the winners of a legal prefix with $q>0$, in their chosen order. This changes neither their scores nor any comparison between them. Delete zero-weight voters and ballots now empty. Positive mass remains, and the ratio can only increase. Rescale to make the last score one.

Take any positive integer $J$ and form $J$ disjoint copies of voters and candidates. Choose all copies of the first winner, then all copies of the second, and so on. During each group the waiting copies have the same maximum, while the remaining scores in advanced copies can only have fallen. Hence this order is legal, even at ties. Length and mass both multiply by $J$; the last score stays one.

From here on $h,V$ denote the **current** length and mass. Number the winners in order. With $[s]=\{1,\ldots,s\}$, $[0]=\varnothing$, let $\mu(T)$ be the weight of each nonempty ballot $T\subseteq[h]$, $|T|\le r$. Write

$$
p(s,u)=\sum_{T\ni u}\frac{\mu(T)}{1+|T\cap[s-1]|}\quad(s\le u),\qquad
P(s)=p(s,s),\qquad K=\sum_{s=1}^h P(s).
$$

Legality gives $p(s,u)\le P(s)$. Every ballot contributes at least its weight to $K$, and the first $J$ scores equal $P(1)$. Thus

$$
q\le h/V\le C_r\le U,\qquad V\le K,\qquad 1=P(h)\le P(s)\le P(1)\le K/J.
$$

**Cuts.** Partition the order into $k$ consecutive nonempty head bands $I_1,\ldots,I_k$ and a suffix $I_{k+1}$ of $n\ge t$ names. Write $n_i$ for the last position in $I_i$. Define the widths by

$$
D_i=\sum_{s\in I_i}P(s)\quad(i\le k),\qquad R=\sum_{s\in I_{k+1}}P(s),\qquad D_{k+1}=R/t.
$$

Assume only $0<D_1\le\cdots\le D_{k+1}$. Each new ballot will hit once in each head band but $t$ times in the suffix, so the last width is the score sum **per hit**. Put $K_i=\sum_{j=1}^i D_j$ for $i\le k$, $\kappa=D_1$ and

$$
M=\frac{K_k+tD_{k+1}}{\kappa}=\frac K\kappa,\qquad
L=\sum_{i=1}^k\frac{K_i}{i}\left(\frac1{D_i}-\frac1{D_{i+1}}\right).
$$

<a id="finite"></a>
**[Theorem 2.1](#finite) (Realized cuts).** Let $r,k,t,J$ be positive integers, $m=k+t>r$ and $C_r\le U\le2$. Start from any legal prefix of positive ratio $q$ under cap $r$. After restriction, normalization and $J$ copies as above, take any partition into $k$ consecutive nonempty head bands and a suffix of $n\ge t$ names with $0<D_1\le\cdots\le D_{k+1}$, where $D_{k+1}=R/t$. There is a finite legal output under cap $m$ with ratio at least $q(1+G)$, where

$$
G=\frac{L/r+t/(mU)-1}{M+1-L/r}.
$$

The denominator is positive. We can always keep the original input when $G\le0$. To prove the theorem we will save at least $\kappa L/r$ in weight, spend $\kappa$ to restore the order and raise the final score by $\kappa t/(mn)$. A saving greater than the cost is not required. For instance, equal widths make $L=0$: no weight is removed, yet the repair still adds $\kappa$.

## 3. Removing weight and restoring the order

<a id="lem-marker"></a>
**[Lemma 3.1](#lem-marker) (Marker replacement [5, Lemma 5.2]).** At a cut, replace the $d$ names of a nonempty ballot $T$ up to and including the cut by distinct markers. Permute these markers and the remaining names $F$ uniformly. Keep the set $S$ of names before the first marker, taking $S=F$ when $d=0$. For any $u\in F$ and $Q\subseteq F\setminus\{u\}$,

$$
\mathbb E\frac{\mathbf1_{u\in S}}{1+|S\cap Q|}=\frac1{1+d+|Q|},\qquad
\Pr(S=\varnothing)=\frac d{|T|}.
$$

**Proof.** Given $S$, its names occur in uniform order. The fraction is the conditional probability that $u$ is kept and precedes every kept member of $Q$. This event means exactly that $u$ precedes all markers and all members of $Q$: anyone before a kept $u$ is also kept. Symmetry gives the first identity. The first object is a marker exactly when $S$ is empty, proving the second identity even if $F$ is empty. The permutations describe a finite split of weight, not random tie choices.

**Removal.** At cut $n_i$ use the fraction

$$
\theta_i=\frac{\kappa}{i}\left(\frac1{D_i}-\frac1{D_{i+1}}\right),\qquad
\Theta_j=\sum_{i=j}^k\theta_i\quad(\Theta_{k+1}=0).
$$

The fractions are nonnegative, and dropping $1/i$ gives $\Theta_1\le1-\kappa/D_{k+1}<1$. Use disjoint portions of every original ballot, leaving the remainder alone. On portion $i$ apply Lemma 3.1 and discard empty outcomes. With $d_i(T)=|T\cap[n_i]|$, the saving at this cut is

$$
S_i=\theta_i\sum_T\mu(T)\frac{d_i(T)}{|T|}
\ge\frac{\theta_i}{r}\sum_T\mu(T)H_{d_i(T)}
=\frac{\theta_i K_i}{r}.
$$

Here $d\ge H_d$ and the equality counts all original gains up to the cut. In particular $\sum_i S_i\ge\kappa L/r$. Replacing $K_i$ by just $D_i$ would lose the contribution of earlier bands.

For $s\in I_i$, $u\in I_j$, $s\le u$, the residual scores along the prescribed order satisfy

$$
p'(s,s)=(1-\Theta_i)P(s),\qquad p'(s,u)\le(1-\Theta_j)p(s,u).
$$

A cut at or beyond $u$ erases its support on that portion. At an earlier cut $n_l<u$, take $Q=F\cap[s-1]$. In the marker denominator we count all original hits through $\max(n_l,s-1)$, at least as many as through $s-1$, and add one. For $u=s$ these counts agree. We have not assumed that the residual order is legal.

**Repair.** Add mass $\kappa$. Independently choose one name $x_i$ per head band with probability $P(x_i)/D_i$ and a uniform $t$-subset $A$ of the suffix. More explicitly, give the ballot $\{x_1,\ldots,x_k\}\cup A$ weight

$$
\frac{\kappa}{\binom nt}\prod_{i=1}^k\frac{P(x_i)}{D_i}.
$$

The weights sum to $\kappa$ and each ballot has exactly $m$ hits. Let $g(s,u)$ be the score added at step $s$ to name $u$. If $i\le k$, each added ballot has at least $i-1$ previous hits, with equality for supporters of $s$. For $j\le k$ the inclusion probability of $u$ is $P(u)/D_j\le P(s)/D_j$. For $j=k+1$ it is $t/n\le P(s)/D_{k+1}$ since $R/n\le P(s)$. Thus the **current** denominator $i$ gives

$$
g(s,s)=\frac{\kappa P(s)}{iD_i},\qquad g(s,u)\le\frac{\kappa P(s)}{iD_j}.
$$

Subtracting, then using $1/i\ge1/l$ for $i\le l<j$, gives

$$
g(s,s)-g(s,u)\ge\frac{\kappa P(s)}{i}\left(\frac1{D_i}-\frac1{D_j}\right)
\ge P(s)(\Theta_i-\Theta_j).
$$

This covers $i=j$ by an empty sum and pays for the entire possible deficit: $p'(s,u)-p'(s,s)\le P(s)(\Theta_i-\Theta_j)$. Inside the suffix, swapping two remaining names fixes the past and preserves the repair law. Their added scores therefore agree at every step. Before repair the residual diagonal there was unchanged and no competitor had gained. All comparisons hold. Among the added ballots, each supporter of the last name has exactly $m-1$ previous hits, so the final score is $1+\kappa t/(mn)$.

**Why symmetry matters.** Start with five unit singletons, one head name and four suffix names, $t=2$. The widths are 1 and 2. The head keeps half its weight. Suppose the repair always includes the head but chooses only two disjoint suffix pairs, each with probability $1/2$. Every suffix name has the right inclusion probability. After the head and one suffix name win, its partner scores $1+1/6$ while either member of the other pair scores $1+1/4$. The prescribed partner cannot win next. Even with the uniform law, using $R$ instead of $R/t$ in the removal would leave only $1/4$ at the head, giving $5/4$ against $3/2$ at the first step.

**Proof of Theorem 2.1.** Residual ballots have at most $r<m$ hits. The final mass satisfies $0<\kappa\le V'\le V+(1-L/r)\kappa$. In particular $\kappa L/r\le V\le K$, so $M+1-L/r\ge1$. Write $a=t/(mU)$, $b=1-L/r$ and $x=\kappa/V\ge1/M$. Since $n\le h\le UV$, the repaired ratio is at least

$$
\frac hV\,\frac{1+ax}{1+bx}.
$$

Here $1+bx\ge V'/V>0$. When $G>0$ we have $a>b$ and the fraction increases with $x$, whatever the sign of $b$. At $1/M$ it is $1+G$. Now use $h/V\ge q$. For $G\le0$ the original prefix already suffices. This proves the theorem.

## 4. Geometric cuts and fixed caps

For one suffix hit ($t=1$, $k=m-1$) we can ignore the final increment. The mass saving alone proves separation.

<a id="geom"></a>
**[Proposition 4.1](#geom) (Geometric improvement).** For integers $r\ge1$, $m\ge2$ write $H=H_{m-1}$.

- If $H\ge4r$, every positive input ratio $q$ under cap $r$ gives a finite output under cap $m$ of ratio at least $q/(1-3/4^m)$. Hence

$$
C_m\ge\frac{C_r}{1-3/4^m}>C_r,\qquad C_*-C_r\ge\frac{3}{4^m-3}.
$$

- If $H>r$, choose any integer $B>3$ with $B-2>H/(H-r)$, independently of the election. Put

$$
\varepsilon=\frac{H(B-3)}{r(B-2)}-1,\qquad
\delta=\varepsilon\frac{B-1}{B^m}.
$$

Then $0<\delta<1$. Every such input gives a finite output under cap $m$ of ratio at least $q/(1-\delta)$, and $C_m\ge C_r/(1-\delta)>C_r$.

**Proof.** Prove the second statement first. We have $m-1\ge H>r$ and the strict base test gives $H-H/(B-2)>r$. Thus $0<\varepsilon<H/r\le m-1$. Since $B^m\ge1+m(B-1)$, this gives $0<\delta<1$.

Take $J=B^m$ copies as in §2. For $1\le i\le m$ take the longest prefix with cumulative score at most $u_i=B^{i-m}K$. Its endpoint is $n_i$. Denote the shortfall by $e_i$. At the final cut $n_m=h$ it is zero; otherwise the next score would overshoot. Hence $0\le e_i\le P(1)\le K/B^m=u_1/B$. With $n_0=0$ the successive widths satisfy

$$
D_1\ge(B-1)K/B^m,\qquad
D_{i+1}=(B-1)u_i+e_i-e_{i+1}\ge(B-2)u_i\ge(B-2)D_i.
$$

Thus the bands are nonempty and admissible. Using just $K_i\ge D_i$ in §3 gives

$$
\sum_{i<m}S_i\ge\frac{\kappa}{r}\sum_{i<m}\frac1i\left(1-\frac{D_i}{D_{i+1}}\right)
\ge(1+\varepsilon)\kappa.
$$

The repair costs $\kappa$ and leaves the last score at least one. Hence $V'\le V-\varepsilon\kappa\le(1-\delta)V$, as $K\ge V$. This yields the finite bound. Equivalently for this argument, one may choose the single suffix hit proportionally to its score, just like a head hit. The head comparisons are unchanged as inequalities, and the same diagonal comparison with $i=j=m$ proves legality in that band. This alternative need not have the same last increment.

If $H\ge4r$, then $B=4$ is admissible and $\varepsilon\ge1$. Using only 1 gives the first factor, whose denominator is positive since $4^m>3$. Each factor holds uniformly over positive inputs; zero ratios satisfy the corresponding bound trivially. Taking suprema and using $C_*\ge C_m$ and $C_r\ge1$ gives both claims. As a derived comparison, the stronger hypothesis $H\ge4rH_r$ implies the first by $H_r\ge1$. Since harmonic sums diverge, this alone proves strict separation for every fixed cap and hence nonattainment.

**Numerical scope.** The least $m$ satisfying each sufficient test is shown below. Sum the harmonic series through $m-2$ and $m-1$ to bracket the threshold. Neither test is a necessary condition for actual strictness. For instance, in Janson’s example [2, Example 7.11] the ballots $\{1,2\},\{1,3\},\{2\},\{3\}$ have weight $2/3$ each. Initially all three scores equal $4/3$. After choosing 1, each remaining name scores one and keeps that score until chosen. Thus $C_2\ge3/(8/3)=9/8>C_1$, although $H_1=1$ passes neither test for $r=1,m=2$.

| $r$ | $H_{m-1}\ge4r$ | $H_{m-1}>r$ |
|---:|---:|---:|
| 1 | 32 | 3 |
| 2 | 1675 | 5 |
| 3 | 91381 | 12 |

For $r=1,m=32$ the fixed-base gap guarantee is $3/(4^{32}-3)\approx1.63\times10^{-19}$; for $r=2,m=1675$ it is about $1.06\times10^{-1008}$. These small numbers limit what this estimate certifies, not how large the gap can be.

For $r=2$, $m=5$ we have $H_4=25/12$. At $B=27$ the base test has equality and $\varepsilon=\delta=0$. At $B=28$ it gives $\varepsilon=1/624$ and $\delta=9/3579756544$. Thus $C_5>C_2$. This illustrates the uniform factor, not the strongest known comparison. The geometric proof can require a smaller output cap than Theorem 1.2: here $5$ instead of $4\cdot2\lceil e^2\rceil=64$. The geometric factors have formal proofs (§7); the next section instead proves an exponential guarantee on paper.

<a id="ex-small"></a>
**[Example 4.2](#ex-small) (One finite conversion).** Give each of 21 candidates one unit voter approving only that candidate. All winning scores are 1. Choose bands of sizes 1, 4 and 16 directly, without copying. Then $\kappa=1$ and the fractions are $3/4$ and $3/32$. The cuts at 1 and 5 save $3/4+5(3/32)=39/32$. Add weight 1 spread equally over the 64 triples with one name in each band.

At the first step the three bands have scores per name $37/32,37/32,34/32$. At entry to the second band the remaining scores per name are $33/32,33/32$. During each band its remaining names keep their scores while later scores cannot rise. Thus the order is legal. The new mass is $21-39/32+1=665/32$. Each last-band winner keeps its unit voter and gains $1/(16\cdot3)$, so the ratio rises from 1 to $21(49/48)/(665/32)=98/95$.

## 5. An exponential bound from quadratic cuts

<a id="debit"></a>
For $1\le i\le k$ put $z_i=K_i/D_{i+1}$. With $z_0=0$ we have $K_i/D_i=1+z_{i-1}$ for $i\le k$. Substitution gives the identity [(1)](#debit)

$$
L=H_k-\sum_{i=1}^{k-1}\frac{z_i}{i(i+1)}-\frac{z_k}{k}. \tag{1}
$$

If the cumulative scores grow quadratically, the next width is about twice the average width so far. The following cuts ensure $z_i\le i/2$ even after rounding. This retains half the harmonic sum without geometric growth.

**Proof of Theorem 1.2.** Take $U=2$, $k=\lceil e^r\rceil$, $m=4rk$, $t=m-k$ and $J=2(8r-1)k^2$ copies. Put $\lambda=2K/J$, so $K=(k^2+2kt)\lambda$. For $1\le i\le k$, end band $i$ at the longest prefix with score sum at most $i^2\lambda$. Its shortfall lies in $[0,P(1)]\subseteq[0,\lambda/2]$. Subtracting two such errors costs at most $\lambda/2$, not $\lambda$. Including the initial zero error gives

$$
i^2\lambda-\lambda/2\le K_i\le i^2\lambda,\qquad
(2i-3/2)\lambda\le D_i\le(2i-1/2)\lambda.
$$

Thus the cuts strictly advance and the widths increase. The remaining score $R\ge2kt\lambda$ gives $D_{k+1}\ge2k\lambda$ and, since each score is at most $\lambda/2$, $n\ge4kt\ge t$. For $i<k$, $D_{i+1}\ge(2i+1/2)\lambda$, so $z_i\le i/2$. The suffix bound gives $z_k\le k/2$ as well. In (1) the total subtracted is at most $(H_k-1)/2+1/2$. Therefore $L\ge H_k/2$, and $M\le J$ since $\kappa\ge\lambda/2$.

The trapezoidal bound for the convex function $1/x$ on each unit interval from 1 to $k$ gives $H_k\ge\log k+1/2+1/(2k)$. To account for the ceiling, set $u=k/e^r$. We have $1\le u\le1+1/e<\sqrt2$, and $1+4\log u-u^2$ increases from zero there. Using $t/(2m)=1/2-1/(8r)$, the numerator of $G$ is at least $(1+4\log u)/(8r)>0$. Its positive denominator is at most $J+1\le16rk^2$. Thus

$$
G\ge\frac{1+4\log u}{8r(J+1)}\ge\frac{u^2}{128r^2 k^2}=\gamma_r.
$$

Theorem 2.1 gives the claimed finite witness with the prescribed copy count for every positive input. Taking suprema, including zero ratios, gives $C_m\ge(1+\gamma_r)C_r$. Since $C_r\ge1$, this proves the gap bound.

## 6. How much can the formula certify?

Fix an integer $r\ge1$ and $C_r\le U\le2$. As before, $k,t$ are positive integers and $m=k+t>r$. Now let $D_1,\ldots,D_{k+1}$ be **abstract** positive nondecreasing real widths. Define $K_i,\kappa,M,L,G$ by the formulas in §2, with total $K=K_k+tD_{k+1}$. They give the same $M,L,G$ under common rescaling. By (1), $0\le L<H_k\le k$ (nonnegativity follows from the widths), and $M\ge k+t$, so the denominator stays positive.

<a id="transfer"></a>
**[Proposition 6.1](#transfer) (Transfer and positivity).** For fixed positive integers $k,t$ with $m=k+t>r$, a shape with $G>0$ yields a finite conversion of factor $1+g$ for each $0<g<G$, using one copy count for all positive inputs. Thus $C_m\ge(1+G)C_r$. Some shape has $G>0$ exactly when

$$
H_k/r+t/(mU)>1.
$$

**Proof.** Normalize the total to 1. For a chosen $g$, perturb ties by adding a small positive multiple of $i-1$ to each width $D_i$ and renormalizing. By continuity we can keep the gain above $g$. Call the resulting strictly increasing widths $d_i$.

In the copied election cut at the longest prefixes whose score sums divided by the election total $K$ do not exceed $\sum_{j\le i}d_j$, for $1\le i\le k$. The normalized shortfalls $e_i$ lie in $[0,1/J]$; take $e_0=0$. The realized normalized widths are $d_i+e_{i-1}-e_i$ in the head and $d_{k+1}+e_k/t$ in the suffix. Choose $1/J$ below $d_1$ and half every adjacent difference, and small enough by continuity to keep the gain above $g$. This choice is independent of the election. All bands are nonempty and ordered in width, and $n\ge Jt d_{k+1}\ge t$. Apply Theorem 2.1, take the supremum over inputs, then let $g$ increase to $G$. No exact realization of the target widths or limiting election is needed.

Finally $L<H_k$ proves necessity for positivity of this formula. For $D_i=B^{i-1}$, $B>1$, every $z_i\le1/(B-1)$. By (1), $L$ tends to $H_k$ as $B$ tends to infinity, giving sufficiency under the strict test. This is not a criterion for actual separation.

<a id="order"></a>
**[Theorem 6.2](#order) (Order of the guarantee).** Let $\mathcal G(r,U)$ be the supremum of $G$ over integers $k,t\ge1$, $m=k+t>r$ and all the abstract widths above. For $A=r(1-1/U)$,

$$
\frac{e^{-4A}}{512r^2}\le\mathcal G(r,U)\le\frac{Ue^2 e^{-4A}}{12r^2}.
$$

At $U=2$ the lower constant improves to $1/128$ by the actual shapes in §5, and the upper constant is $e^2/6$. These estimates concern the specific lower guarantee $G$. They give no upper bound on the actual gain, the election gap or the performance of other constructions.

**Upper bound.** For $i<k$, $1+1/z_i=K_{i+1}/K_i$. The terminal ratio is $K/K_k=1+t/z_k$. Thus we have the product below, and for $1\le i<k$, $0\le v\le1$, the accompanying inequality:

$$
M=(1+t/z_k)\prod_{i=1}^{k-1}(1+1/z_i),\qquad
\frac1{4(z_i+v)}\ge\frac{i-z_i}{(i+v)^2}.
$$

Clearing the denominator in the second inequality leaves $(i-2z_i-v)^2\ge0$. Integrate from 0 to 1 to obtain

$$
\frac14\log(1+1/z_i)\ge\frac1{i+1}-\frac{z_i}{i(i+1)}.
$$

Sum using (1). The remaining term is $1-z_k/k$. Since $(1+t/z_k)e^{4z_k/k}\ge(1+t/z_k)(1+z_k/k)\ge m/k$,

$$
L\le1+\tfrac14\log(Mk/m).
$$

This covers $k=1$ by the empty product. Set $y=k/m$ and $s=L-A-ry/U$. The numerator of $G$ is $s/r$, so only $s>0$ needs consideration. Then $M\ge e^{4s+4A+4ry/U-4}/y$. The denominator $M+1-L/r$ is at least $3M/4$ since $r\ge1$, $L\ge0$ and $\log M\le M$. Therefore

$$
G\le\frac{4e^4}{3r}e^{-4A}(s e^{-4s})(y e^{-4ry/U})
\le\frac{Ue^2}{12r^2}e^{-4A},
$$

where we bound the two factors separately by $\max_{x\ge0}xe^{-cx}=1/(ce)$ for $c>0$.

**Lower bound.** Choose $k=\lceil e^{2A}\rceil$, $m=\lceil 8rk/U\rceil$, $t=m-k$ and $D_i=i$ including the suffix. Then $4rk\le m\le8rk$ since $1\le U\le2$ and $8rk$ is integral. Thus $m>r$, $t\ge1$, $z_i=i/2$, $L=H_k/2\ge A+1/4$ and $ry/U\le1/8$. Thus $s\ge1/8$. Also $M=(k+1)(m-k/2)$ and $M+1\le16rk^2$ using $m\le8rk$. Hence $G\ge1/(128r^2k^2)$, which suffices since $k\le2e^{2A}$. Proposition 6.1 is needed only to pass from abstract gains to elections. The bounds hold pointwise if the valid input $U$ varies with $r$.

**Comparison with a single suffix hit.** Restrict the same formula to $t=1$. Taking $k=\lceil e^{2r}\rceil$ and $D_i=i$ gives $L=H_k/2\ge r+1/4$ and $M=(k+1)(1+k/2)\le k^2$. Even ignoring the suffix bonus gives $G\ge1/(4rk^2)\ge e^{-4r}/(16r)$. Conversely, the preceding $s=L-A-ry/U$ specializes at $t=1$ to $s=L-r+r/(mU)$, with $r/(mU)\le1$. For $s>0$ the logarithmic bound above gives $M\ge e^{4s+4r-8}$. Hence $G\le4s e^{8-4s-4r}/(3r)\le e^{7-4r}/(3r)$. Variable widths alone thus reach order $e^{-4r}/r$ in this comparison. With $U=2$, spreading several hits uniformly over the suffix and counting the last increment improves the order to $e^{-2r}/r^2$.

<a id="rate"></a>
**[Corollary 6.3](#rate) (Gap and necessary hit count).** For every integer $r\ge1$ and every $C_r\le U\le2$,

$$
C_*-C_r\ge\frac{\exp[-4r(1-1/U)]}{512r^2}.
$$

Indeed, for the explicit shape in the lower-bound proof, Proposition 6.1 supplies finite witnesses for each strictly smaller positive gain. At the suprema this gives $C_*-C_r\ge C_m-C_r\ge G C_r\ge G$. This use of the endpoint does not assert a finite conversion at the exact abstract gain.

By [Proposition A.1](#upper) we may take $U=11651e/19200$. Put $\alpha=4(1-1/U)\approx1.575046$. Combining with Theorem 1.2 gives

$$
C_*-C_r\ge\max\left\{\frac{e^{-2r}}{128r^2},\frac{e^{-\alpha r}}{512r^2}\right\}.
$$

The first estimate is larger for $r=1,2,3$ and the second from $r=4$: their crossover is at $\log4/(2-\alpha)$, between 3 and 4 (use $1.57<\alpha<1.58$ and $1.38<\log 4<1.39$). We use the exact exponent, not its decimal approximation. The second construction uses the $k,m,t$ of the lower-bound proof and a copy count depending on the requested gain. It does not improve the finite factor at the prescribed $m,J$ of Theorem 1.2.

Under the hypotheses of Corollary 1.3 we obtain, in addition,

$$
\alpha r+2\log r\ge\log\frac1{512\eta}.
$$

In particular the necessary leading coefficient of $\log(1/\eta)$ in our lower estimate rises from $1/2$ to $1/\alpha\approx0.63490$. For the asymptotic statement as $\eta\downarrow0$, take $0<\eta<1$ and put $Z=\log(1/\eta)>0$. Either $r\ge Z/\alpha$ or substituting $\log r\le\log(Z/\alpha)$ gives $r\ge(Z-2\log Z+2\log\alpha-\log512)/\alpha$. Neither estimate is a sufficient condition for approximation.

## Appendix. An upper bound from one extra comparison

<a id="upper"></a>
**[Proposition A.1](#upper).** Every legal prefix satisfies $h m_h/V\le11651e/19200$.

**Proof.** A zero last score needs no proof. Otherwise scale weights so the last score is one and call the rescaled total $W$, including blank ballots. The ratio is now $h/W$. Number the chosen names in order. Their winning scores $y_j$ are nonincreasing because every remaining score can only fall or stay fixed. Write

$$
y_j=x(\sigma_j),\qquad x(s)=e^{s-1}/s\quad(0<s\le1).
$$

The function decreases strictly from infinity to 1, since $x'(s)/x(s)=1-1/s$. Thus the parameters $\sigma_j$ are nondecreasing. Outsiders never enter the history.

**Integrating the comparisons.** Skowron [3, Appendix D (e2)] compares the winner with the average over the suffix. We use the individual comparisons with a score-dependent weight. Fix a winner $j$ and $0<s<\sigma_j$. Just before the first winning score strictly below $x(s)$, the elected names are exactly those with $\sigma_i\le s$. This convention includes the entire equality block; if the scores jump across the level the same comparison holds. Name $j$ is still available. If $N_v(s)$ counts voter $v$'s hits so far and $w_v$ is the rescaled weight, legality gives

$$
\sum_{v\text{ approving }j}\frac{w_v}{1+N_v(s)}<x(s).
$$

Multiply by $es$ and integrate from 0 to $\sigma_j$. The right side integrates to $e^{\sigma_j}-1=e\sigma_j y_j-1$; the integrand is bounded at zero. On each ballot write $l$ for its number of hits and $u_1,\ldots,u_l$ for their parameters in order, with $u_0=0$. If $j$ is hit number $i$, the ballot contributes $w_v/i$ to $y_j$ and contributes $ew_v\sum_{a=1}^i(u_a^2-u_{a-1}^2)/(2a)$ to the integrated left side. Endpoints do not affect these integrals.

Move the integrated contributions to the right and sum over winners. The increment at $a$ occurs $l-a+1$ times. The coefficient of $u_i^2$ in the subtracted sum is $[(l-i+1)/i-(l-i)/(i+1)]/2=(l+1)/(2i(i+1))$. Completing the squares gives

$$
\begin{aligned}
\frac h e&\le\sum_v w_v\sum_{i=1}^{l}\left(\frac{u_i}{i}-\frac{(l+1)u_i^2}{2i(i+1)}\right)
=\frac{73}{120}W-\sum_v w_v d_v,\\
d_v&=D(l)+\sum_{i=1}^l\frac{l+1}{2i(i+1)}\left(u_i-\frac{i+1}{l+1}\right)^2,\qquad
D(l)=\frac{73}{120}-\frac{l+H_l}{2(l+1)}.
\end{aligned}
$$

Here $l$ and the $u_i$ depend on $v$. A blank ballot has zero charge and deficit $73/120$. The successive differences of $(l+H_l)/(l+1)$ are $(2-H_l)/((l+1)(l+2))$. Since $H_3<2<H_4$, the maximum occurs at four hits. In particular $D(4)=0$, $D(5)=1/720$ and, for all other lengths, $D(l)\ge\min(D(3),D(6))=1/240$.

**One cutoff.** At the four-hit maximum the last two parameters are $4/5$ and $1$. A single comparison limits how much weight can behave this way. Take $a=7/10$ and $X=53/50$. The alternating expansion for $e^{-3/10}$ through degree four gives $x(a)\le59267/56000<X$. Observe just before the first score strictly below $x(a)$; this step exists since $y_h=1$. Sum over all winners still to come. Each has score below $X$ now and at least one when elected. Thus $X$ times the sum of their winning scores is at least their total score now. On each ballot put $n=N_v(a)$, including hits at equality. The comparison reads

$$
\sum_v w_v c_v\ge0,\qquad c_v=\sum_{i=n+1}^l\left(\frac X i-\frac1{n+1}\right).
$$

We show that $d_v-c_v/32\ge29/19200$ on every ballot.

- If $l\notin\{4,5\}$, only the first $n+1$ terms of $c_v$ can be positive since $X<2$. Each is at most $(X-1)/(n+1)$. Thus $d_v-c_v/32\ge1/240-3/1600=11/4800$.
- If $l=4$ or $5$ with at most one hit left, $c_v\le3/200$. The penultimate hit has $u_{l-1}\le7/10$. Its square in the deficit costs at least $1/480$ for four hits or $1/375$ for five. Hence $d_v-c_v/32\ge31/19200$.
- Otherwise $l=4$ or $5$ with at least two hits left. The first two terms of $c_v$ sum to $[2(X-1)-X/(n+2)]/(n+1)$; later terms are negative since $n\le3$. For four hits $n\le2$, so $c_v\le-29/600$. For five hits $n\le3$, giving $c_v\le-23/1000$. With $D(4)=0$ and $D(5)=1/720$ both cases give the claim.

Summing with voter weights gives $\sum_v w_v d_v\ge29W/19200$ because the weighted sum of the subtracted terms is nonnegative. Substitution yields $h/W\le e(73/120-29/19200)=11651e/19200$. The argument uses no bound on ballot length or restriction on legal ties.

## 7. What the formal proofs cover

The arguments above stand on their own. The following formal checks cover specific statements, not this text. They used Lean 4.37.0 and mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The explicit targets under `Aporilume.SeqPAV` are `Cap`, `Variable`, `Q1` and `Two`. The standalone archive includes the sources, pinned dependencies in the manifest, expected transcripts and replay instructions in `REPRODUCE.md`. The toolchain and dependency packages are obtained separately.

- In `Cap`, `conversionS` and `theoremS` cover the fixed-base part of Proposition 4.1. `theoremR` uses the stronger hypothesis by implication. `star` uses the union of capped ratio sets; `length_cap` and `transport` justify this representation. `cap_limit`, `separation`, `nonattainment` and `eventual` cover convergence of the capped suprema, strict separation, finite nonattainment and eventual violation of each fixed cap. Separate checks `Verify.allRatios_eq` and `Verify.sequenceClaim` identify the unrestricted set and the maximum-count limit.
- In `Cap.Variable`, `chooseBase`, `bounds`, `conversion`, `uniform` and `strict` cover the variable-base result. These geometric proofs use proportional sampling in the last band. `boundary`, `at28`, `conversion28` and `twoFive` check the base boundary and the positive example at caps two and five. Separately, `Verify.two_1675` checks the fixed-base test at 1675 and its failure at 1674 for $r=2$, and the failure of the stronger $4rH_r$ test at 1675.
- In `Cap.Q1`, `Cuts.repair`, `Cuts.removal`, `Cuts.combine`, `Cuts.guarantee` and `conversion` cover Theorem 2.1 for actual admissible cuts. `Cap.marker` supplies the ordered split, not Lemma 3.1 for arbitrary subsets. Separate checks include `QOne.law_eq`, `QOne.guarantee` and the five-name controls in `QOne.controls`. In `Two`, `uniform_two` proves the earlier bound 2 [5], not Proposition A.1. `QOne.twoValid` checks the input 2 for the capped suprema.

The `Verify` and `QOne` checks are separate from the four targets. See `checks/Verify/` and `checks/QOne/`, respectively, in the archive. The variable-base checks are in `checks/Remark42/`. The recorded transitive audits report no axioms outside `propext`, `Classical.choice` and `Quot.sound`.

The counting deduction and $C_1=1$, the numerical and literature comparisons in §1, Example 4.2 and the full threshold table are not asserted as formal results here. The quadratic cuts and exponential estimate in Theorem 1.2, the quantitative part of Corollary 1.3, the abstract transfer and positivity criterion, the order estimates and stronger corollary in §6, and the entire appendix are paper arguments. We do not determine the sharp value or claim priority or practical efficacy.

## 8. References

[1] L. Sánchez-Fernández et al. (2017). [Proportional Justified Representation](https://martin.lackner.xyz/publications/pjr.pdf#page=3). AAAI, proof of Theorem 1, linear program before Lemma 1.

[2] S. Janson (2018). [Thresholds quantifying proportionality criteria for election methods](https://arxiv.org/pdf/1810.06377v1#page=35). Section 7.4, (7.32), footnote 15, Example 7.11, Theorem 7.13, (7.49) and Problems 7.15–7.16.

[3] P. Skowron (2021). [Proportionality Degree of Multiwinner Rules](https://comsoc-community.org/assets/proceedings/comsoc-2023/PiotrSkowron.pdf#page=8). EC, doi:10.1145/3465456.3467641. Section 4, Figure 1 and Appendix D (e2) in the linked copy.

[4] APORILUME (2026). [How fast must winning scores fall in sequential PAV?](https://github.com/tiqet/aporilume-research/releases/tag/note-00013-v0.1.1) Research Note 00013, v0.1.1, Theorem 1.2, Lemmas 2.1 and 5.2. Unreviewed research note.

[5] APORILUME (2026). [How fast must winning scores fall in sequential PAV?](https://github.com/tiqet/aporilume-research/releases/tag/note-00013-v0.2.0) Research Note 00013, v0.2.0, Theorem 1.2, Example 3.4 and Lemma 5.2. Unreviewed research note.

[6] G. Papasotiropoulos (2026). [Reverse Sequential Proportional Approval Voting Rule: Proportionality and Approximation Guarantees](https://arxiv.org/pdf/2609.35331v1). Version 1, Theorems 9–10.

## 9. Provenance, reuse and scientific feedback

The founder directed this AI-led research.

CC BY 4.0 covers eligible original research text and results. MIT covers eligible original software. Third-party material retains its own terms. See the edition license and notices.

Report errors, related results or improvements with the exact location and supporting reasoning. For private feedback use [email](mailto:research@aporilume.com). GitHub submissions are public: [open an issue](https://github.com/tiqet/aporilume-research/issues/new) or propose a correction by [pull request](https://github.com/tiqet/aporilume-research/compare/main).

APORILUME (2026). Why a fixed hit cap falls short in forward sequential PAV. Research Note 00014, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00014-v0.1.0
