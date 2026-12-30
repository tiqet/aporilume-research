# How fast must winning scores fall in sequential PAV?

How large can the last winning score be after $h$ choices? For forward sequential proportional approval voting with total voter weight $V$, we prove $h m_h\le 2V$ for every legal tie order. A potential combines greedy comparisons across all suffixes of the winning order. Our earlier uniform bound [11] was $13V/3$. An exact election with 150 candidates shows that the factor cannot fall below $1612858955/1176125832$, about 1.37133. In Janson’s threshold problem the limiting mass per candidate is therefore at least 0.5 and below 0.730. Its exact value remains open here.

## 1. The last winner

**Definition 1.1 (Sequential PAV).** Consider finitely many candidates and voters. Voter $i$ has a set of approved candidates and weight $w_i\ge 0$. The total weight is $V>0$. At each step, a voter who approves a remaining candidate contributes $w_i/(1+s_i)$ to that candidate, where $s_i$ counts the voter's previously chosen approvals. Choose a remaining candidate of maximum total contribution. Write $m_j$ for that maximum just before choice $j$. All seats have equal cost. There are no additional feasibility constraints. Start with no chosen candidates. We call an approved choice a hit on that voter’s ballot.

**Theorem 1.2 (Uniform marginal bound).** For every feasible positive prefix length $h$ and every way of resolving ties,

$$
h m_h \le 2 V.
$$

If all voters approve all candidates, $m_h=V/h$. This fixes the order of decay but leaves a factor of two. A direct sum gives only $h m_h\le V H_h$, where $H_h=\sum_{j=1}^h 1/j$ and $H_0=0$. Indeed, winning scores cannot increase and each voter contributes at most their weight times $H_h$ in total.

**What changes in this edition.** The previous proof [11] split the winning order once and applied induction. Here we use all suffixes together. A single formula supplies the multipliers at every length. If a group with at least $2/(h+2)$ of the total weight agrees on a candidate, at least one group member approves a winner among the first $h$. Section 3 gives the proof and an example of a smaller group left out. Sections 4–6 update the consequences for voter coverage and rankings with past choices.

**Starting point.** Skowron [2, Appendix D, Figure 3 (e2)] compares the current winner with the average current score of the remaining winners. This comparison also underlies the finite calculations in [11, Section 7]. At the start of a suffix, every candidate who will win in it is available. We can make the comparison even if other candidates never win. No favorable choice among ties is needed.

## 2. A bound for every length

**One comparison.** Fix the first $h$ winners. Just before a choice, let $b$ count winners still to be selected in this prefix, including the current winner. On one ballot write $i$ for one plus the number of earlier hits, $r$ for the number of hits among these $b$ winners, and $a$ for the current hit indicator. The ballot’s contribution per unit weight to $b$ times the winning score minus the sum of the $b$ current scores is

$$
g=\frac{ba-r}{i}.
$$

The weighted sum of $g$ over voters is nonnegative by the greedy rule. A single ballot can have $g<0$. We will multiply each comparison by a nonnegative number common to all voters.

**The potential.** For $v\ge1$ put $T(v)=v-2$ if $v\ge4$ and $T(v)=2(\sqrt v-1)^2$ otherwise. We use $v=h/b$, which starts at one and rises as the suffix shortens. For one unit of voter weight define a reserve

$$
R(b,i,r)=\frac{2r}{i+r-1}+T(h/b)\frac{r}{i}.
$$

Set $R=0$ when $r=0$, including an empty ballot. The denominator $i+r-1$ is the total number of hits in the prefix. The first term allocates two units equally among the hits and counts only the shares still unspent. The second accounts for the change in the remaining candidates’ scores as the voter gains representation.

**Lemma 2.1 (Adjacent suffixes).** Let $b=n+1$ with $1\le n<h$. Put $A=T(h/n)$, $B=T(h/(n+1))$ and $z=A-B$. Then $z\ge0$ and there is a $t$ in $[0,1]$ such that

$$
2t^2\le A,\qquad (n+1)z-A\le 2t.
$$

**Proof.** Write $f(v,s)=2vs/(1+s)-2s$. For each $v\ge1$ the maximum over $0\le s\le1$ is $T(v)$. To see this, if $v\ge4$ the difference $T(v)-f(v,s)$ equals $(1-s)(v-2-2s)/(1+s)$ and vanishes at $s=1$. If $1\le v\le4$ the difference is $2(\sqrt v-1-s)^2/(1+s)$ and vanishes at $s=\sqrt v-1$. The two choices agree at four.

Each $f(v,s)$ is nondecreasing in $v$, so $A\ge B$. Choose $t$ maximizing $f(h/n,t)$. In both cases $A\ge2t^2$. Put $u=2ht/(1+t)$. Then $nA=u-2nt$. Using the same $t$ in the maximum defining $B$ gives $(n+1)B\ge u-2(n+1)t$. Subtraction gives

$$
nA-(n+1)B\le 2t.
$$

The left side is $(n+1)z-A$. This argument includes a step crossing the join at four.

**Lemma 2.2 (One step).** For the same $b,n,z$ and every ballot,

$$
R(n,i+a,r-a)+zg\le R(n+1,i,r).
$$

**Proof.** A miss leaves $i$ and $r$ unchanged. The reserve increases by $zr/i$, which cancels $zg$. For a hit let $d=r-1$ be the number of later hits. Multiply the left side minus the right side by $i$. Substituting the reserve and collecting terms gives

$$
(n+1)z-A-\frac{dA}{i+1}-\frac{2i}{i+d}.
$$

By Lemma 2.1 this is nonpositive if

$$
t-\frac{d t^2}{i+1}\le\frac{i}{i+d}.
$$

For $0\le d\le i$, multiply the right side minus the left by $(i+d)(i+1)$. The result is

$$
(i+1)(1-t)(i-dt)+d(d-1)t^2.
$$

Both terms are nonnegative because $d$ is an integer and $0\le t\le1$. For $d>i$, completing the square bounds the left side of the required inequality by $(i+1)/(4d)\le i/(2d)<i/(i+d)$. This proves the lemma.

**Proof of Theorem 1.2.** Sum Lemma 2.2 with voter weights. Since $z\ge0$ and the weighted sum of $g$ is nonnegative, the total reserve cannot increase. Initially $T(1)=0$, so each voter contributes at most twice their weight to the reserve. At $b=1$ the only voters contributing to the last winning score have $r=1$. Their reserve per unit weight is $(2+T(h))/i\ge h/i$, since $T(h)\ge f(h,1)=h-2$. Thus the initial reserve is at most $2V$ and the final reserve is at least $h m_h$. This also covers $h=1$ and a zero last score.

**Strictness at fixed size.** For $h\ge2$ the first comparison has $n=h-1$ and $B=T(1)=0$. Its maximizing $t=\sqrt{h/(h-1)}-1$ is positive. Since $f(1,t)<0$, the second inequality in Lemma 2.1 has slack $\delta_h=-(n+1)f(1,t)>0$. Each voter approving the first winner has $i=1$ and saves at least this much per unit weight in Lemma 2.2. These voters have total weight $m_1\ge m_h$. Consequently

$$
(h+\delta_h)m_h\le2V.
$$

For $h=1$ use $m_1\le V$. The strict improvement holds uniformly over profiles at a given size. Since $\delta_h=2h t^2/(1+t)$ and $t\le1/(2(h-1))$, the slack tends to zero. This argument leaves open whether a single smaller factor works over all sizes.

## 3. Janson’s threshold and a lower example

**Definition 3.1 (Threshold mass).** Write $\alpha_h$ for the least weight of an election on exactly $h$ candidates admitting a legal order in which every winning score is at least one [1]. Let $\Delta(h)$ be the supremum of $m_h/V$ over ordinary unweighted profiles and their legal orders [2].

The reciprocal identity below is known. Sánchez-Fernández et al. [8, proof preceding Lemma 1] optimize normalized last gain on the ordered winners for reweighted approval voting, the same sequential rule. Janson [1, footnote 15 to (7.32)] explicitly identifies the reciprocal. We include the passage to ordinary voters to make the treatment of ties and weights clear.

**Corollary 3.2 (Threshold ratio).** At every fixed positive size,

$$
\Delta(h)=1/\alpha_h,\qquad \alpha_h/h>1/2.
$$

**Proof.** In any threshold election every winning score is at least one, so $h\le h m_h\le2V$. This gives the weak bound for the infimum directly. Section 2 gives the strict improvement at each fixed $h$.

For the reciprocal identity, start with any unweighted election. A zero last score contributes zero to the supremum. Given a positive last score, delete candidates outside the prefix. This preserves the chosen order and its scores. Discard empty ballots and divide all remaining weights by $m_h$. This gives a feasible threshold election of weight at most $V/m_h$.

Conversely, fix the order by relabeling candidates. Put a variable on each nonempty approval set. Greedy comparisons and score thresholds are weak linear inequalities with rational coefficients, since the order fixes each denominator. A separate unit ballot per candidate is feasible, so total weight can be capped at $h$. The compact rational polytope has an optimal rational vertex. The last score is the smallest, so if it exceeded one, uniform rescaling would lower the mass and retain feasibility. Thus the last score is one. Clearing denominators scales scores and mass together and preserves ties. This realizes $1/\alpha_h$ with ordinary voters and proves equality.

By subadditivity [1, Theorem 7.13] the limit $L$ of $\alpha_h/h$ exists and equals its infimum. Thus $L\ge1/2$, improving the bound $3/13$ in [11], which already ruled out the zero limit proposed in Problem 7.16. The least universal factor $C_*$ that can replace 2 in Theorem 1.2 is the supremum of $h\Delta(h)$ and equals $1/L$. Indeed, the same restriction and scaling bound every weighted profile by the unweighted supremum. The exact value of $L$ would give the leading term requested in Problem 7.15.

**Corollary 3.3 (Proportionality degree).** For unit weights and integers $1\le\ell\le h$, the proportionality degree of sequential PAV in [2, Definitions 1–2] satisfies

$$
d(\ell,h)>\ell/2-1.
$$

For a group of share at least $\ell/h$ with $c$ common approvals, its average number of approved winners is at least $\min\{c,\max\{0,\ell/2-1\}\}$. The displayed degree inequality is strict. At $\ell=2$ it already gives positive degree at each fixed size, although the truncated formula for the group average gives only zero. The expression $\ell/2-1$ itself is positive from $\ell=3$.

**Proof.** Apply $d(\ell,h)\ge\ell/(h\Delta(h))-1$ from [2, Lemma 1] and use Corollary 3.2. The group statement follows by truncation. One can also see it directly. Unless all common names won, an unchosen common name has final score at least the group size divided by one plus its mean number of approved winners, by convexity. This score is at most $m_h$. Rearranging gives the stated guarantee.

**Comparison.** With empty history, [5, Theorem 17] gives $\ell/\sqrt{2h}-1$. Its coefficient exceeds $1/2$ at $h=1$, equals it at $h=2$ and is smaller thereafter. This compares only the two formulas. For sequential Phragmén, [5, Theorem 14] gives at least $(\ell-1)/2$ in the same setting. This expression exceeds $\ell/2-1$ by one half for every $\ell$, before truncation. These formulas alone do not order the rules’ actual degrees.

Skowron [2, Section 4.1 and Appendix E] asks for accurate analytical estimates across all sizes. Kraiczy and Elkind [10, Section 1.2] discuss the gap at larger sizes. Finite programs can give much stronger bounds where available. Table 1 of [2] reports coefficients 0.7825 at $h=10$ and 0.7503 at $h=20$. Section 4.1 of [2] reports 0.694 at $h=200$, also quoted in [5, after Theorem 17]. Section 6 discusses a labeling conflict in [2]. The separate exact check in Section 7 gives $1/(50\Delta(50))>0.70$.

**What the finite bounds already give.** The exact certificate at 50 implies $\alpha_h/h>1/2$ through size 70 without Theorem 1.2. If the reported 0.694 is a valid lower bound for $\alpha_{200}/200$, then $\alpha_{200}\ge138.8>138.5$ and the same argument reaches 277. This second comparison is conditional. Neither calculation identifies the first size at which every earlier method falls short.

Here is the calculation. Take $N=50$ or $200$. For $h\ge N$ use monotonicity [1, Theorem 7.13] and $\alpha_{50}\ge55440000/1578391>35$ or the stated hypothesis at 200. For $h<N$ write $N=ah+r$ with $0\le r<h$. Subadditivity and the three-name example [1, Example 7.11] give $\alpha_N\le a\alpha_h+8r/9+2/9$ by grouping the remainder in triples and singletons. Since $r<h$ and $N\ge h+r$, we have $r<N/2$.

The assumption $\alpha_h\le h/2$ would give $\alpha_N\le N/2+7r/18+2/9$. For $N=50$ use $r\le24$. For $N=200$ use $r\le98$ or, when $r=99$, omit the $2/9$ because all remaining names form triples. The resulting upper bounds are less than 35 and at most 138.5, respectively. Both contradict the corresponding inputs.

**Example 3.4 (A realizable lower bound).** The following election and Theorem 1.2 give

$$
\frac{1612858955}{1176125832}\le C_*\le2.
$$

Equivalently,

$$
\frac{1}{2}\le L\le\frac{1176125832}{1612858955}.
$$

There are nine blocks of 12 candidates followed by one block of 42. A voter type specifies ten counts, one per block. Its weight is spread evenly over all ballots selecting those counts, independently and uniformly within blocks. For instance, the row with code 1110012101 has total weight 42602. Each ballot of this type selects one candidate in each of blocks 1, 2, 3, 6, 8 and 10, and two in block 7. The file profile150.json specifies the complete rational election. Its 84 rows give the counts and five times the type weight. No ballot has more than eight approvals.

Choose the blocks in order. Within a block the remaining names always tie by symmetry. For a type approving $k$ names in the current block of size $N$, after $m$ choices from this block let $s$ count its hits there so far. The conditional fraction approving the next name is $(k-s)/(N-m)$. The corresponding fraction for a later block is still its approval count divided by its size. Multiply each fraction by the mass at $s$ and divide by one plus the number of hits in earlier blocks plus $s$. Sum over states and types to obtain each score. To advance one step, move the approving fraction of the mass from $s$ to $s+1$ and leave the rest at $s$.

The exact calculation in audit150.py compares the winner at each step with one name in every later block. All 540 differences are positive. The smallest is $407/3024$. The last score is $322571791/35280$ and the total mass is $1000107$. Hence

$$
\frac{150 m_{150}}{V}=\frac{1612858955}{1176125832}.
$$

Clearing denominators gives an ordinary election. The ratio is about 1.37133, compared with about 1.3328 from the reciprocal of the reported size-20 coefficient in [2, Table 1]. The latter is a rounded comparison. The explicit profile proves attainability of its own ratio. We have no certificate that it maximizes the ratio, even for this block layout.

**Corollary 3.5 (A group with one common name).** Suppose every voter in a group approves the same candidate. If the group has at least $2/(h+2)$ of the total weight, some member approves at least one of the first $h$ winners. The winner need not be the common name.

**Proof.** This follows from Janson’s threshold $1/(1+\alpha_h)$ [1, Theorem 7.8] and Corollary 3.2. Directly, if the whole group of weight $g>0$ were left out, its common candidate would remain available with score at least $g$. Every winner would score at least $g$ from outsiders alone. Restricting to the winners, deleting the group and dividing all remaining weights by $g$ preserves the greedy comparisons among those winners. Thus $(V-g)/g\ge\alpha_h>h/2$, or $g/V<2/(h+2)$.

With ordinary voters, justified representation asks for the same conclusion at share $1/h$. Sequential PAV can fail it for every $h\ge6$ [8, Theorem 1]. For example, add to Example 3.4 a group of weight $m_{150}$ approving only one fresh candidate. This candidate ties the last winner and never beats an earlier winner. The old order can therefore leave out a share $m_{150}/(V+m_{150})$, about 0.906%, between $1/150$ and $2/152$. Clearing denominators preserves the example.

## 4. How many voters are represented?

**Definition 4.1 (Coverage).** A voter is represented if at least one chosen name is approved. For unweighted profiles let $\rho(h)$ be the infimum, over profiles and attainable tie outcomes, of the number represented by sequential PAV divided by the best number represented by any $h$ candidates. Require a positive optimum [3].

**Corollary 4.2.** For every $h\ge1$,

$$
\frac{1}{3}<\frac{\alpha_h}{h+\alpha_h}\le\rho(h)\le\frac{\alpha_h}{h}.
$$

**Proof.** Let $s$ be actual coverage and $t$ optimal coverage. At least $t-s$ voters covered by an optimal committee have no chosen approval. Assign each such voter to one approved name in the optimal committee. Every assigned name is unchosen and has final score at most $m_h$. Each assigned voter contributes a full unit to that name. Summing over at most $h$ such names gives $t-s\le h m_h$, the uncovered-voter comparison of [3]. A zero last score gives $s=t$. Otherwise the deletion argument in Section 3 leaves exactly $s$ voters before rescaling, hence $\alpha_h m_h\le s$. This proves the lower bounds.

For the upper bound take the rational threshold election of Section 3. Add $h$ rival names, each supported by its own new unit ballot approving only that name. The original order remains attainable because ties can favor the original names. It covers exactly $\alpha_h$ in weight since the original ballots are nonempty. The rivals alone cover $h$, so the optimum is at least $h$ and may exceed it. Clearing denominators preserves the ratio.

**Comparison.** The proof of [3, Theorem 4] already gives $1/(1+H_h)$ before replacing the harmonic number by a logarithmic bound. Keep the larger lower bound. The constant $1/3$ improves this harmonic comparison from $h=4$, since $H_3=11/6<2<25/12=H_4$.

For the same coverage criterion, sequential Phragmén guarantees at least $1/2$ [3, Theorem 6]. This exceeds the uniform $1/3$ guarantee derived here. It does not show that the actual worst-case ratios differ.

The survey [4] attributes $1/2+\Theta(1/h)$ also to sequential PAV. Immediately before Theorem 4, the cited article [3] identifies the gap between its bounds for sequential PAV as an open problem. It proves the weaker lower bound and gives $1/2+1/(4h-2)$ as an upper bound. We have found no proof of the stronger attribution. Its truth remains unsettled here. If true, the survey formula would imply $L\ge1/2$ by the upper bound in Corollary 4.2, hence $C_*\le2$. Our lower bound on coverage does not give the survey formula.

## 5. Carrying previous choices into a ranking

**Electorate for Sections 5 and 6.** In these sections the original election has $N\ge1$ voters of unit weight. Shares count voters and means are arithmetic averages over the indicated voters. Fractional weights in the proof of Lemma 5.2 are only a way to split one voter into static ballots.

**Definition 5.1 (Dynamic sequential PAV).** In the model of Israel and Brill [5], a decision maker has implemented a sequence $X$ of distinct candidates. Compute one ranking of the remaining names. Voter $i$ has $x_i$ approvals in $X$ and starts the ranking with denominator $1+x_i$. Its subsequent updates follow Definition 1.1. The history need not have been greedy.

We transfer the entire static score comparison to this model, including estimates proved only at a particular size.

**Lemma 5.2 (One mixture for every prefix).** Each voter can be replaced by static ballots of total weight one that reproduce all their unit-weight marginal contributions on the remaining candidates simultaneously. Over all histories and profiles, the supremum of the last score per voter is $\Delta(h)$.

**Proof.** Permute the voter’s remaining approved names together with $x_i$ distinct markers. Give equal mass to every permutation. Retain as a ballot exactly the names before the first marker, taking all names if there are no markers. The markers never enter the election.

Fix any prefix set and an approved available name $a$. Conditional on a retained set containing $a$ and $s$ approved prefix names, the chance that $a$ precedes those $s$ names is $1/(1+s)$ by symmetry. This is precisely the static contribution. If the set omits $a$, count zero. Averaging gives the probability that $a$ precedes all markers and all $r$ original approved prefix names. Indeed, once $a$ precedes the markers, every earlier name is retained. The probability is $1/(1+x_i+r)$, as required. Unapproved names receive zero.

The construction is fixed before the prefix is specified. It preserves all comparisons and ties. Clear denominators of the finite rational mixture. If empty ballots are forbidden, discarding them only increases the normalized score. If all are empty, the score is zero. This proves the upper inequality for the supremum. Empty history gives equality.

Uniform permutation averaging is classical, as in the Shapley value [7]. We make no priority claim for the representation. Splitting can change ballot sizes, coverage, common approvals and group averages. With two approved names and one marker, both names survive with probability one third and neither survives with probability one third. The next comparison uses the original voters throughout.

**Theorem 5.3 (Representative prefixes).** Let a group $G$ of the original voters have share $g\ge q>0$. Let $x$ be their mean number of approvals in $X$, $c$ the number of remaining names they all approve and $z_h$ their mean number of approvals in the first $h$ positions. For feasible positive $h$,

$$
z_h\ge\min\{c,\max\{0,q/\Delta(h)-1-x\}\}.
$$

In particular, for an integer $1\le\lambda\le c$, put $B=(1+x+\lambda)/q$. A sufficient depth for $z_h\ge\lambda$ is $\lceil 2B\rceil$, or the entire remaining list if shorter.

**Proof.** If $z_h<c$, a common name remains after the prefix. Convexity of the reciprocal gives a final score at least $gN/(1+x+z_h)$ for this name. It was available at step $h$, so its final score is at most $m_h$. Use Lemma 5.2 to bound $m_h$ by $N\Delta(h)$ and rearrange. Corollary 3.2 gives $q/\Delta(h)>qh/2$. A full list contains every common name.

**Comparison.** Theorem 16 of [5] gives $\lceil 2B^2\rceil$. One can already improve this order using [3] and [5]. If the target fails, every winning score through $h$ exceeds $gN/(1+x+\lambda)$. Total gain is at most $NH_h$. A second bound charges outsiders at most $H_h$ each and members of $G$ at most $H_\lambda$ on average, by concavity of the linear interpolation of harmonic numbers. Failure thus requires both

$$
h<BH_h,
$$

$$
h<(1+x+\lambda)((1-q)H_h/q+H_\lambda).
$$

The first test alone gives sufficient depth of order $B\log(2B)$. The uniform bound removes the logarithmic factor. At a fixed depth one should use any stronger certified static estimate from [2]. The guarantee concerns a group average in one ranking. It says nothing about which names a decision maker will implement.

## 6. A family that needs linear depth

**Example 6.1 (Two disjoint lists).** Take a rational share $0<q<1$, integers $x\ge0$ and $\lambda\ge1$, and enough voters to realize the shares. One bloc approves the $x$ past names and only $\lambda$ remaining names. Everyone else approves only a disjoint list of $D$ remaining names, where

$$
D=\lfloor(1-q)(x+\lambda)/q\rfloor.
$$

Normalized scores merge two decreasing lists of quotients, $q/(x+j)$ and $(1-q)/j$, with $j$ starting at one on each list. Every opposing quotient is at least the last group quotient. Giving opponents priority on ties puts the last group name at position $\lambda+D$. Only then does the mean reach $\lambda$. Unapproved names may follow. This uses the D’Hondt calculation [6]. Both versions of [5, journal footnote 5 and preprint footnote 4] give $\lceil\lambda/q\rceil$ as a natural benchmark. For $x=0$ the position in this construction is exactly $\lfloor\lambda/q\rfloor$. For instance, at $q=2/5$ and $\lambda=1$ the position is 2 and the benchmark is 3. Example 3 of [5] exhibits the delay for equal blocs with three past approvals. The quotient calculation here includes the effect of $x$ past approvals on the delay.

For $q\le1/2$ this position is at least $(x+\lambda)/(2q)$ since $\lambda\ge1$, and hence at least $B/4$. Thus the linear order is necessary on this family. No optimal constant follows.

**Comparing sufficient depths.** For $q=1/2,x=0,\lambda=1$, five positions suffice. By Theorem 5.3 it is enough to have $\Delta(h)\le1/4$. The coefficient 0.8307 reported at size 5 in [2, Table 2] already points to this conclusion since $5(0.8307)>4$. Section 7 verifies $\Delta(5)\le1447/6000<1/4$ exactly. The split harmonic test gives 8 positions, the plain harmonic test 13 and the uniform bound 8.

For $q=1/10,x=\lambda=1$ the opposing list has 18 names. Its last quotient ties the group quotient, so the first group approval can occur at position 19. The uniform bound gives 60, the split harmonic test 155, the plain harmonic test 172 and the published quadratic bound 1,800. These are guarantees over eligible profiles. On the 19-name example every sufficient depth is capped at 19. Adding unapproved names makes the list longer without changing the first 19 positions.

**Finite bounds with history.** At $q=1/10$ and $x=\lambda=1$, Theorem 5.3 gives the target whenever $\Delta(h)\le1/30$. Section 7 verifies this at both $h=43$ and $h=50$. Thus 43 positions suffice even with dispersed past approvals. The example delays the target to 19, so the minimum universally sufficient depth for these parameters lies between 19 and 43. We do not know that minimum.

Sections 4.1 and 4.4 of [2] associate the pair 0.7085 and 0.694 with sizes 50 and 200 in one passage and with two programs at size 20 in the other. Tables 1 and 2 instead give 0.7503 and 0.7348 at size 20. The finite certificates in Section 7 use no tabulated decimals.

For $q=1/100,x=0,\lambda=1$ the uniform bound gives 400, compared with 1,574 for the split test and 1,590 for the plain test. Here Theorem 5.3 would need $\alpha_h\ge200$ to certify the target. For $h<200$ singleton ballots give $\alpha_h\le h$. At 200, subadditivity and the three-name example in [1, Theorem 7.13 and Example 7.11] give $\alpha_{200}\le66(8/3)+2=178$. Even exact values through 200 would therefore be insufficient for this particular test.

**Other rules with empty history.** For $p>1$ the geometric rule has sufficient depth $\lceil p^{\lambda+1}/(q(p-1))\rceil$ [9, Theorem 5]. Apply the result at the actual group share and enlarge the prefix if necessary since $g\ge q$. With $p=(\lambda+1)/\lambda$, Corollary 1 gives the looser $\lceil e(\lambda+1)/q\rceil$, where $e$ is the base of natural logarithms. For $\lambda=1$, using $p=2$ directly gives $\lceil4/q\rceil$, as does sequential Phragmén [5, after Theorem 13]. At half share both give 8 positions, matching the uniform sequential PAV estimate. Its finite check gives 5. At one percent both give 400, again matching the uniform sequential PAV estimate.

**Other rules with history.** Dynamic Phragmén also has a guarantee for arbitrary histories [5, Theorem 13]. Let $u$ count past names approved by at least one group member and let $s$ be the sum of squared deviations of members’ initial debts from their group mean. Its sufficient depth is

$$
\lceil(2(\lambda+u+1)+s|G|)/q\rceil.
$$

In the one-tenth example the sole past name is shared. Its unit cost is divided equally among its supporters starting from zero debt [5, Algorithm 4], so $u=1$ and $s=0$. The bound gives 60 positions. With the same mean $x=1$ spread over at least five distinct past names it gives at least 140. In both cases the finite sequential PAV check gives 43 and its uniform estimate gives 60. The 19-name list caps all these guarantees at 19. Comparisons before that cap concern sufficient depths for longer lists with those parameters. They do not rank actual outcomes.

## 7. Verification and limits

To reproduce the comparisons, start at $H_0=0$ and add $1/j$ at step $j$ using rational arithmetic. For each triple in Section 6, take the first positive integer at which the corresponding strict inequality in Section 5 fails. For the split test in the middle example this is the first $h$ with $h\ge27H_h+3$. At 154 the test fails to certify the target and at 155 it succeeds. The successive differences of $h-27H_h-3$ increase and its initial value is negative. The example at depth 19 follows from the quotient lists alone. No simulation, fitted parameter or empirical decision data enter the result.

**Checking the finite bounds.** Run the standalone Python checker audit50.py with assertions enabled. It uses only the standard library. For a fixed length $h$, encode one ballot by bits $v_j$ in winning order. At step $j$ let $a$ be one plus the number of earlier hits, $b=h-j+1$ and $r$ the number of hits in the suffix including step $j$. For $j<h$ add $y_j(bv_j-r)/a$, where the $y_j$ are the supplied nonnegative integers divided by the listed scale. At step $h$ add $v_h/a$.

For a static unit profile, the mean of each earlier term is nonnegative. At entry the winner scores at least the average of all $b$ suffix winners. This is [2, Figure 3 (e2)] and follows directly from greedy choice, independently of the rest of the linear program. The final term averages to $m_h/V$. Thus the largest ballot total bounds $\Delta(h)$ from above.

For each possible total number of hits, keep the largest partial total for each count of earlier hits. Test both next bits whenever the remaining hits fit in the remaining positions. The step and these counts determine all future increments. A backward calculation starts with the last bit and maximizes over feasible next bits at each state. The blank ballot contributes zero. Internally the checker multiplies the entire ballot total by $h$. It uses $hb y_j$ as the multiplier of $(v_j-r/b)/a$ and divides the maximum by $h$ to recover the stated bound.

Both calculations give $1447/6000$ at size 5, $1673191631/51051000000$ at size 43 and $1578391/55440000$ at size 50 after normalization. These are exact maxima for the supplied multipliers. They need not equal $\Delta(h)$. The checker also retains a separate, looser certificate of $50\Delta(50)\le5/3$. Neither optimality nor the uniform bound is required.

**Checking Example 3.4.** Run audit150.py with profile150.json in the same directory. The search produced a preliminary integer profile that fails the greedy test. Its total mass was 999999 and the smallest comparison was $-1/6$. For each block index $1\le j\le9$ we added weight $(10-j)/5$ on each of its 12 singletons. This raises each comparison against a later block by at least $1/5$ and leaves the last score unchanged. The extra mass is 108. One new type already occurred among the original 76, leaving 84 after combining equal types. The data include this correction. The checker uses only rational arithmetic and requires no search software.

**Formal scope.** In Lean 4.37.0 with [mathlib at revision b19a33db3379](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), the module Aporilume.SeqPAV.Two proves Theorem 1.2 (uniform_two), the corresponding inequality for every feasible threshold vector (threshold_two) and $\alpha_h/h\ge1/2$ for the infimum (alpha_half). The suffix function named tail implements $T$. Build both Aporilume.SeqPAV and Aporilume.SeqPAV.Two explicitly. Two clean project builds on separate hosts reused compiled dependencies. The second also replayed the imported proof closure in the kernel. The audited declarations use only subsets of propext, Classical.choice and Quot.sound. A separate formal comparison checked the statements against another formulation and bounded any limit assuming it exists.

Formal checking does not by itself establish the adequacy of the model. The strict improvement at fixed size, attainment, reciprocal and supremum identities, convergence, Example 3.4, Corollaries 3.3 and 3.5, Sections 4–6 and the finite computations lie outside these formal results.

**Originality and search limits.** The specific contribution relative to [11] is a single explicit potential giving a factor of two for every size, together with a realizable lower example. The comparison with a suffix average, the finite optimization approach, the reciprocal interpretation and subadditivity have precedents [1, 2, 8]. The later work [12, Proposition 3] bounds how many voters in a cohesive group can be left out when the committee already satisfies justified representation. Its Proposition 5 concerns failure of proportional justified representation. Neither gives Corollary 3.5 for arbitrary sequential PAV outcomes.

In searches through 30 December 2026 we found no earlier proof of this factor or a stronger uniform estimate for forward sequential PAV under arbitrary maximizing ties. Section 4 explains why the survey attribution matters.

We checked terminology including reweighted approval voting and Thiele addition, work on proportionality degree and coverage, and citations of key papers. We used web search, arXiv and OpenAlex and examined selected full texts. We checked the revised preprint [12] and the relevant passages in its journal edition. We found no proof of the uniform factor in either version. Some other records were available only as extracts. Coverage of recent work, theses and non-English sources was incomplete. We make no claim of priority. The optimal constant and the truth of the survey assertion remain unresolved here. We have no evidence of improved decisions in practice.

## 8. References

[1] S. Janson (2018). [Thresholds quantifying proportionality criteria for election methods](https://arxiv.org/pdf/1810.06377#page=35). Section 7.4, equations (7.25)–(7.33), footnote 15, Example 7.11, Theorems 7.8 and 7.13, and Problems 7.15 and 7.16.

[2] P. Skowron (2021). [Proportionality Degree of Multiwinner Rules](https://comsoc-community.org/assets/proceedings/comsoc-2023/PiotrSkowron.pdf#page=8). Definitions 1–2, Sections 4.1–4.4, Tables 1 and 2, Lemma 1 and Appendix D, Figure 3 (e2). [EC publication](https://doi.org/10.1145/3465456.3467641).

[3] M. Lackner and P. Skowron (2020). [Utilitarian welfare and representation guarantees of approval-based multiwinner rules](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=9). Artificial Intelligence 288, 103366, Theorems 4 and 6, including the proof of Theorem 4 on p. 21. See also [2018 preprint, Proposition 7](https://arxiv.org/pdf/1801.01527v1#page=14).

[4] M. Lackner and P. Skowron. [Multi-Winner Voting with Approval Preferences](https://arxiv.org/pdf/2007.01795v5#page=77). Version 5 (2022), Section 4.5.2 and reference 44. See also the [first version](https://arxiv.org/pdf/2007.01795v1#page=50) and [Springer chapter](https://doi.org/10.1007/978-3-031-09016-5_4) ([book, p. 69](https://duch.mimuw.edu.pl/~ps219737/wp-content/uploads/2023/03/multiwinner-book.pdf#page=76), reference 43).

[5] J. Israel and M. Brill (2025). [Dynamic proportional rankings](https://doi.org/10.1007/s00355-023-01498-8). Social Choice and Welfare 64, 221–261. Section 5.1, Definitions 11–12, footnote 5, Theorems 13, 14, 16 and 17, Example 3 and Algorithm 4. [Preprint](https://arxiv.org/pdf/2105.08043#page=8), footnote 4 and Figure 3.

[6] M. Brill, J.-F. Laslier and P. Skowron. [Multiwinner Approval Rules as Apportionment Methods](https://arxiv.org/pdf/1611.08691#page=12). Version 2, Sections 3.1–3.2, Proposition 1 and Corollary 2.

[7] O. Ben-Porat and M. Tennenholtz (2017). [Shapley Facility Location Games](https://arxiv.org/pdf/1709.10278#page=11). Definition 2, equation (7), for the permutation convention.

[8] L. Sánchez-Fernández et al. (2017). [Proportional Justified Representation](https://ojs.aaai.org/index.php/AAAI/article/download/10611/10470#page=4). AAAI, Theorem 1 and the linear program preceding Lemma 1. See also the [Oxford copy](https://ora.ox.ac.uk/objects/uuid%3A9710c73f-9354-4644-b184-b1fde2886cdd/files/m9426e6e45697fef0d61fd1d6fff94a32).

[9] P. Skowron, M. Lackner, M. Brill, D. Peters and E. Elkind (2017). [Proportional Rankings](https://arxiv.org/pdf/1612.01434v1#page=12). Theorem 5 and Corollary 1 follow the numbering in the December 2016 preprint.

[10] S. Kraiczy and E. Elkind (2024). [A Lower Bound for Local Search Proportional Approval Voting](https://arxiv.org/pdf/2408.02300#page=5). Section 1.2, discussion of sequential PAV.

[11] APORILUME (2026). [How fast must winning scores fall in sequential PAV?](https://aporilume.com/seqpav-00013-v0.1.1.html) Research Note 00013, v0.1.1. Unreviewed research note.

[12] L. Sánchez-Fernández et al. [Proportional Justified Representation](https://arxiv.org/pdf/1611.09928#page=7). Revised preprint, version 2 (9 December 2025), pp. 7–8, Propositions 3 and 5. [Journal edition](https://doi.org/10.1016/j.artint.2026.104503), Artificial Intelligence 353 (2026), 104503, Propositions 3 and 5 on pp. 10–11. [Open copy](https://calderon.cud.uvigo.es/bitstreams/5b615175-f5d4-4262-81f5-5d8cc7914e00/download#page=10).

## 9. Provenance

The project founder directed this AI-led research.

The search limits above apply to this edition. Priority is unverified. No practical improvement is demonstrated.

APORILUME (2026). How fast must winning scores fall in sequential PAV? Research Note 00013, v0.2.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00013-v0.2.0
