# How fast must winning scores fall in sequential PAV?

How slowly can the winning score fall when voters approve overlapping sets of candidates? In sequential proportional approval voting (sequential PAV), the last score per unit of voter weight is at most 13 divided by three times the prefix length, for every tie order. A bound on the gains from one ballot turns a known comparison of scores into an induction valid at every length. This rules out the zero limit in Janson’s Problem 7.16. For equal weights it implies at least 3/16 of optimal voter coverage and a linear sufficient ranking depth for group representation after arbitrary past choices. These consequences need not give the strongest guarantees at a given size.

## 1. The last winner

**Definition 1.1 (Sequential PAV).** Consider finitely many candidates and voters. Voter $i$ has a set of approved candidates and weight $w_i\ge 0$. The total weight is $V>0$. At each step, a voter who approves a remaining candidate contributes $w_i/(1+s_i)$ to that candidate, where $s_i$ counts the voter's previously chosen approvals. Choose a remaining candidate of maximum total contribution. Write $m_j$ for that maximum just before choice $j$. All seats have equal cost. There are no additional feasibility constraints.

**Theorem 1.2 (Uniform marginal bound).** For every feasible positive prefix length $h$ and every way of resolving ties,

$$
h m_h \le \frac{13}{3} V.
$$

With identical ballots approving every name, $m_h=V/h$. The order of decay is therefore best possible. The constant in Theorem 1.2 may be loose. Charging each voter for at most $h$ approved winners gives only $h m_h\le V H_h$, where $H_h=\sum_{j=1}^{h}1/j$ and $H_0=0$.

Skowron [2] studies the largest possible last gain per voter and gives finite-size bounds by linear programming. His constraint (e2) in Appendix D compares the current maximum with the average entry score of all winners in the suffix, including the current winner. We may restrict the election to the first $h$ winners. Deleting the other candidates changes no retained score or chosen comparison. The missing step for a uniform estimate is to relate the scores at entry to the gains actually collected as the voters’ denominators grow.

## 2. Induction on the prefix length

**Lemma 2.1 (One ballot).** For integers $a\ge 1$ and $r\ge 0$,

$$
\sum_{d=0}^{r-1}\frac{1}{a+d}\le\frac{13}{12}+\frac{r}{4a}.
$$

**Proof.** Subtract $1/(4a)$ from each summand. In the first $a$ positions the excess is at most $3/(4a)$ per position. In the next $a$ it is at most $1/(4a)$, and in the following $a$ at most $1/(12a)$. Every later excess is nonpositive. Partial ranges can use the full allowances. They sum to $13/12$, and the empty sum is zero. Equality holds for $a=1$ and $r=3$.

**Proof of Theorem 1.2.** A remaining candidate’s score can only decrease or stay fixed. Removing the winner therefore leaves a weakly decreasing sequence of winning scores.

Fix $1\le j\le h$ and write $b=h-j+1$. The last $b$ winners are all available just before choice $j$. For voter $i$ let $a_i=1+s_i$ at that instant and let $r_i$ count approved winners in this suffix. Summing the entry scores of these winners gives

$$
\sum_i w_i r_i/a_i\le b m_j.
$$

The voter contributes to successive approved winners with denominators starting at $a_i$ and increasing by one at each hit. Unapproved choices leave this denominator unchanged. Each winning score in the suffix is at least $m_h$. Summing Lemma 2.1 over voters and applying the entry comparison gives

$$
b m_h\le\sum_{t=j}^h m_t\le\frac{13V}{12}+\frac{b m_j}{4}.
$$

Now use strong induction on $h$. For $h=1,2$ use $m_h\le V$. For $h\ge3$ choose $j=\lfloor h/2\rfloor+1$. Then $j<h$, $h\le2b$ and $b\le j$. The first $j$ choices are a legal prefix of the same election. Applying the induction hypothesis to that prefix gives

$$
h m_h\le 2b m_h\le\frac{13V}{6}+\frac{j m_j}{2}\le\frac{13V}{3}.
$$

The argument includes a zero final score and works unchanged when each voter starts with any positive integer denominator.

## 3. Janson’s question

**Definition 3.1 (Threshold mass).** Write $\alpha_h$ for the least weight of an election on exactly $h$ candidates admitting a legal order in which every winning score is at least one [1]. Let $\Delta(h)$ be the supremum of $m_h/V$ over ordinary unweighted profiles and their legal orders [2].

The reciprocal identity below is known. Sánchez-Fernández et al. [8, proof preceding Lemma 1] optimize normalized last gain on the ordered winners for reweighted approval voting, the same sequential rule. Janson [1, footnote 15 to (7.32)] explicitly identifies the reciprocal. We include the passage to ordinary voters to make the treatment of ties and weights clear.

**Corollary 3.2.** For every $h\ge1$,

$$
\Delta(h)=1/\alpha_h,\qquad \alpha_h/h\ge 3/13.
$$

In particular the ratio in Janson’s Problem 7.16 cannot tend to zero. Section 4 discusses an earlier coverage assertion that would also imply this conclusion if proved.

**Proof.** In any threshold election the last score is at least one, so Theorem 1.2 gives $h\le h m_h\le13V/3$. Thus the lower bound holds even for the infimum of feasible masses. A ballot of weight $h$ approving every name witnesses feasibility. The direct answer to the limit question needs neither attainment nor the reciprocal identity.

For the reciprocal identity, start with any unweighted election. A zero last score contributes zero to the supremum. Given a positive last score, delete candidates outside the prefix. This preserves the chosen order and its scores. Discard empty ballots and divide all remaining weights by $m_h$. This gives a feasible threshold election of weight at most $V/m_h$.

Conversely, fix the order by relabeling candidates. Put a variable on each nonempty approval set. Greedy comparisons and score thresholds are weak linear inequalities with rational coefficients, since the order fixes each denominator. A separate unit ballot per candidate is feasible, so total weight can be capped at $h$. The compact rational polytope has an optimal rational vertex. The last score is the smallest, so if it exceeded one, uniform rescaling would lower the mass and retain feasibility. Thus the last score is one. Clearing denominators scales scores and mass together and preserves ties. This realizes $1/\alpha_h$ with ordinary voters and proves equality.

**Corollary 3.3 (Proportionality degree).** For unit weights and integers $1\le\ell\le h$, the proportionality degree of sequential PAV in [2, Definitions 1–2] satisfies

$$
d(\ell,h)\ge 3\ell/13-1.
$$

For a group of share at least $\ell/h$ with $c$ common approvals, its average number of approved winners is at least $\min\{c,\max\{0,3\ell/13-1\}\}$. The expression $3\ell/13-1$ is positive from $\ell=5$. This is an average over the group.

**Proof.** Substitute $h\Delta(h)\le13/3$ into the bound $d(\ell,h)\ge\ell/(h\Delta(h))-1$ of [2, Lemma 1]. The same lemma gives the converse test $d(\ell)\le\ell/(h\Delta(h))$ for the global degree. A positive global degree at any fixed demand would therefore already rule out a zero limit. Finite tables alone cannot supply that premise. Skowron [2, Section 4.1 and Appendix E] asks for accurate analytical estimates across all sizes. Kraiczy and Elkind [10, Section 1.2] describe the gap at larger sizes. The uniform estimate here leaves the best coefficient open.

**Comparison.** With empty history, [5, Theorem 17] gives sequential PAV the lower bound $\ell/\sqrt{2h}-1$. Its coefficient exceeds $3/13$ through $h=9$ and is smaller from $h=10$. This crossover concerns only these two formulas. For sequential Phragmén, [5, Theorem 14] gives at least $(\ell-1)/2$ in the same setting.

For sequential PAV every coefficient of $\ell$ in [2, Tables 1 and 2] exceeds $3/13$. Table 1 reports 0.7825 at $h=10$ and 0.7503 at $h=20$. Section 4.1 of [2] reports 0.694 at $h=200$, also quoted in [5, after Theorem 17]. Section 6 discusses a labeling conflict in [2]. Our separate exact check at $h=50$ gives $1/(50\Delta(50))>0.70$ by Section 7. These finite bounds are much stronger where available. Corollary 3.3 gives one coefficient valid at every size.

## 4. How many voters are represented?

**Definition 4.1 (Coverage).** A voter is represented if at least one chosen name is approved. For unweighted profiles let $\rho(h)$ be the infimum, over profiles and attainable tie outcomes, of the number represented by sequential PAV divided by the best number represented by any $h$ candidates. Require a positive optimum [3].

**Corollary 4.2.** For every $h\ge1$,

$$
\frac{3}{16}\le\frac{\alpha_h}{h+\alpha_h}\le\rho(h)\le\frac{\alpha_h}{h}.
$$

**Proof.** Let $s$ be actual coverage and $t$ optimal coverage. At least $t-s$ voters covered by an optimal committee have no chosen approval. Assign each such voter to one approved name in the optimal committee. Every assigned name is unchosen and has final score at most $m_h$. Each assigned voter contributes a full unit to that name. Summing over at most $h$ such names gives $t-s\le h m_h$, the uncovered-voter comparison of [3]. A zero last score gives $s=t$. Otherwise the deletion argument in Section 3 leaves exactly $s$ voters before rescaling, hence $\alpha_h m_h\le s$. This proves the lower bounds.

For the upper bound take the rational threshold election of Section 3. Add $h$ rival names, each supported by its own new unit ballot approving only that name. The original order remains attainable because ties can favor the original names. It covers exactly $\alpha_h$ in weight since the original ballots are nonempty. The rivals alone cover $h$, so the optimum is at least $h$ and may exceed it. Clearing denominators preserves the ratio.

**Comparison.** The proof of [3, Theorem 4] already gives $1/(1+H_h)$ before replacing the harmonic number by a logarithmic bound. Keep the larger lower bound. The constant $3/16$ improves this harmonic comparison from $h=43$, since $H_{42}<13/3<H_{43}$. The survey [4] attributes $1/2+\Theta(1/h)$ also to sequential PAV. Immediately before Theorem 4, the cited article [3] identifies the gap between its bounds for sequential PAV as an open problem. It proves the weaker lower bound and gives $1/2+1/(4h-2)$ as an upper bound. We have found no proof of the stronger attribution. Its truth remains unsettled here. Even an eventual positive constant lower bound for $\rho(h)$ would preclude the zero limit by the rival construction.

## 5. Carrying previous choices into a ranking

**Electorate for Sections 5 and 6.** From here on, the original election has $N\ge1$ voters of unit weight. Shares count voters and means are arithmetic averages over the indicated voters. Fractional weights in the proof of Lemma 5.2 are only a way to split one voter into static ballots.

**Definition 5.1 (Dynamic sequential PAV).** In the model of Israel and Brill [5], a decision maker has implemented a sequence $X$ of distinct candidates. Compute one ranking of the remaining names. Voter $i$ has $x_i$ approvals in $X$ and starts the ranking with denominator $1+x_i$. Its subsequent updates follow Definition 1.1. The history need not have been greedy.

The argument in Section 2 already proves the uniform upper bound for these scores. The following reduction also carries over estimates obtained for a particular static size.

**Lemma 5.2 (One mixture for every prefix).** Each voter can be replaced by static ballots of total weight one that reproduce all their unit-weight marginal contributions on the remaining candidates simultaneously. Over all histories and profiles, the supremum of the last score per voter is $\Delta(h)$.

**Proof.** Permute the voter’s remaining approved names together with $x_i$ distinct markers. Give equal mass to every permutation. Retain as a ballot exactly the names before the first marker, taking all names if there are no markers. The markers never enter the election.

Fix any prefix set and an approved available name $a$. Conditional on a retained set containing $a$ and $s$ approved prefix names, the chance that $a$ precedes those $s$ names is $1/(1+s)$ by symmetry. This is precisely the static contribution. If the set omits $a$, count zero. Averaging gives the probability that $a$ precedes all markers and all $r$ original approved prefix names. Indeed, once $a$ precedes the markers, every earlier name is retained. The probability is $1/(1+x_i+r)$, as required. Unapproved names receive zero.

The construction is fixed before the prefix is specified. It preserves all comparisons and ties. Clear denominators of the finite rational mixture. If empty ballots are forbidden, discarding them only increases the normalized score. If all are empty, the score is zero. This proves the upper inequality for the supremum. Empty history gives equality.

Uniform permutation averaging is classical, as in the Shapley value [7]. We make no priority claim for the representation. Splitting can change ballot sizes, coverage, common approvals and group averages. With two approved names and one marker, both names survive with probability one third and neither survives with probability one third. The next comparison uses the original voters throughout.

**Theorem 5.3 (Representative prefixes).** Let a group $G$ of the original voters have share $g\ge q>0$. Let $x$ be their mean number of approvals in $X$, $c$ the number of remaining names they all approve and $z_h$ their mean number of approvals in the first $h$ positions. For feasible positive $h$,

$$
z_h\ge\min\{c,\max\{0,q/\Delta(h)-1-x\}\}.
$$

In particular, for an integer $1\le\lambda\le c$, put $B=(1+x+\lambda)/q$. A sufficient depth for $z_h\ge\lambda$ is $\lceil 13B/3\rceil$, or the entire remaining list if shorter.

**Proof.** If $z_h<c$, a common name remains after the prefix. Convexity of the reciprocal gives a final score at least $gN/(1+x+z_h)$ for this name. It was available at step $h$, so its final score is at most $m_h$. Use Lemma 5.2 to bound $m_h$ by $N\Delta(h)$ and rearrange. Corollary 3.2 gives $q/\Delta(h)\ge 3qh/13$. A full list contains every common name.

**Comparison.** Theorem 16 of [5] gives $\lceil 2B^2\rceil$. One can already improve this order using [3] and [5]. If the target fails, every winning score through $h$ exceeds $gN/(1+x+\lambda)$. Total gain is at most $NH_h$. A second bound charges outsiders at most $H_h$ each and members of $G$ at most $H_\lambda$ on average, by concavity of the linear interpolation of harmonic numbers. Failure thus requires both

$$
h<BH_h,
$$

$$
h<(1+x+\lambda)((1-q)H_h/q+H_\lambda).
$$

The first test alone gives sufficient depth of order $B\log(2B)$. The uniform bound removes the logarithmic factor. At a fixed depth one should use any stronger certified static estimate from [2]. The guarantee concerns a group average in one ranking. It says nothing about which names a decision maker will implement.

## 6. A family that needs linear depth

**Example 6.1 (Two disjoint lists).** Take a rational share $0<q<1$, integers $x\ge0$ and $\lambda\ge1$, and enough voters to realize the shares. One bloc approves the $x$ past names and only $\lambda$ remaining names. Everyone else approves only a disjoint list of $L$ remaining names, where

$$
L=\lfloor(1-q)(x+\lambda)/q\rfloor.
$$

Normalized scores merge two decreasing lists of quotients, $q/(x+j)$ and $(1-q)/j$, with $j$ starting at one on each list. Every opposing quotient is at least the last group quotient. Giving opponents priority on ties puts the last group name at position $\lambda+L$. Only then does the mean reach $\lambda$. Unapproved names may follow. This uses the D’Hondt calculation [6]. Both versions of [5, journal footnote 5 and preprint footnote 4] give $\lceil\lambda/q\rceil$ as a natural benchmark. For $x=0$ the position in this construction is exactly $\lfloor\lambda/q\rfloor$. For instance, at $q=2/5$ and $\lambda=1$ the position is 2 and the benchmark is 3. Example 3 of [5] exhibits the delay for equal blocs with three past approvals. The quotient calculation here includes the effect of $x$ past approvals on the delay.

For $q\le1/2$ this position is at least $(x+\lambda)/(2q)$ since $\lambda\ge1$, and hence at least $B/4$. Thus the linear order is necessary on this family. No optimal constant follows.

**Comparing sufficient depths.** For $q=1/2,x=0,\lambda=1$, five positions suffice. By Theorem 5.3 it is enough to have $\Delta(h)\le1/4$. The coefficient 0.8307 reported at size 5 in [2, Table 2] already points to this conclusion since $5(0.8307)>4$. Section 7 verifies $\Delta(5)\le1447/6000<1/4$ exactly. The split harmonic test gives 8 positions, the plain harmonic test 13 and the uniform bound 18.

For $q=1/10,x=\lambda=1$ the opposing list has 18 names. Its last quotient ties the group quotient, so the first group approval can occur at position 19. The uniform bound gives 130, the split harmonic test 155, the plain harmonic test 172 and the published quadratic bound 1,800. These are guarantees over eligible profiles. On the 19-name example every sufficient depth is capped at 19. Adding unapproved names makes the list longer without changing the first 19 positions.

**Finite bounds with history.** At $q=1/10$ and $x=\lambda=1$, Theorem 5.3 gives the target whenever $\Delta(h)\le1/30$. Section 7 verifies this at both $h=43$ and $h=50$. Thus 43 positions suffice even with dispersed past approvals. The example delays the target to 19, so the minimum universally sufficient depth for these parameters lies between 19 and 43. We do not know that minimum.

Sections 4.1 and 4.4 of [2] associate the pair 0.7085 and 0.694 with sizes 50 and 200 in one passage and with two programs at size 20 in the other. Tables 1 and 2 instead give 0.7503 and 0.7348 at size 20. The finite certificates in Section 7 use no tabulated decimals.

For $q=1/100,x=0,\lambda=1$ the uniform bound gives 867, compared with 1,574 for the split test and 1,590 for the plain test. Here Theorem 5.3 would need $\alpha_h\ge200$ to certify the target. For $h<200$ singleton ballots give $\alpha_h\le h$. At 200, subadditivity and the three-name example in [1, Theorem 7.13 and Example 7.11] give $\alpha_{200}\le66(8/3)+2=178$. Even exact values through 200 would therefore be insufficient for this particular test.

**Other rules with empty history.** For $p>1$ the geometric rule has sufficient depth $\lceil p^{\lambda+1}/(q(p-1))\rceil$ [9, Theorem 5]. Apply the result at the actual group share and enlarge the prefix if necessary since $g\ge q$. With $p=(\lambda+1)/\lambda$, Corollary 1 gives the looser $\lceil e(\lambda+1)/q\rceil$, where $e$ is the base of natural logarithms. For $\lambda=1$, using $p=2$ directly gives $\lceil4/q\rceil$, as does sequential Phragmén [5, after Theorem 13]. At half share both give 8 positions, compared with 5 from the finite sequential PAV check and 18 from its uniform estimate. At one percent both give 400, compared with 867 from the uniform sequential PAV estimate.

**Other rules with history.** Dynamic Phragmén also has a guarantee for arbitrary histories [5, Theorem 13]. Let $u$ count past names approved by at least one group member and let $s$ be the sum of squared deviations of members’ initial debts from their group mean. Its sufficient depth is

$$
\lceil(2(\lambda+u+1)+s|G|)/q\rceil.
$$

In the one-tenth example the sole past name is shared. Its unit cost is divided equally among its supporters starting from zero debt [5, Algorithm 4], so $u=1$ and $s=0$. The bound gives 60 positions. With the same mean $x=1$ spread over at least five distinct past names it gives at least 140. In both cases the finite sequential PAV check gives 43 and its uniform estimate gives 130. The 19-name list caps all these guarantees at 19. Comparisons before that cap concern sufficient depths for longer lists with those parameters. They do not rank actual outcomes.

## 7. Verification and limits

To reproduce the comparisons, start at $H_0=0$ and add $1/j$ at step $j$ using rational arithmetic. For each triple in Section 6, take the first positive integer at which the corresponding strict inequality in Section 5 fails. For the split test in the middle example this is the first $h$ with $h\ge27H_h+3$. At 154 the test fails to certify the target and at 155 it succeeds. The successive differences of $h-27H_h-3$ increase and its initial value is negative. The example at depth 19 follows from the quotient lists alone. No simulation, fitted parameter or empirical decision data enter the result.

**Checking the finite bounds.** Run the standalone Python checker audit50.py with assertions enabled. It uses only the standard library. For a fixed length $h$, encode one ballot by bits $v_j$ in winning order. At step $j$ let $a$ be one plus the number of earlier hits, $b=h-j+1$ and $r$ the number of hits in the suffix including step $j$. For $j<h$ add $y_j(bv_j-r)/a$, where the $y_j$ are the supplied nonnegative integers divided by the listed scale. At step $h$ add $v_h/a$.

For a static unit profile, the mean of each earlier term is nonnegative. At entry the winner scores at least the average of all $b$ suffix winners. This is [2, Figure 3 (e2)] and follows directly from greedy choice, independently of the rest of the linear program. The final term averages to $m_h/V$. Thus the largest ballot total bounds $\Delta(h)$ from above.

For each possible total number of hits, keep the largest partial total for each count of earlier hits. Test both next bits whenever the remaining hits fit in the remaining positions. The step and these counts determine all future increments. A backward calculation starts with the last bit and maximizes over feasible next bits at each state. The blank ballot contributes zero. Internally the checker multiplies the entire ballot total by $h$. It uses $hb y_j$ as the multiplier of $(v_j-r/b)/a$ and divides the maximum by $h$ to recover the stated bound.

Both calculations give $1447/6000$ at size 5, $1673191631/51051000000$ at size 43 and $1578391/55440000$ at size 50 after normalization. These are exact maxima for the supplied multipliers. They need not equal $\Delta(h)$. The checker also retains a separate, looser certificate of $50\Delta(50)\le5/3$. Neither optimality nor the uniform bound is required.

**Formal scope.** In Lean 4.37.0 with [mathlib at revision b19a33db3379](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), the module Aporilume.SeqPAV checks the weighted static estimate (uniform), the threshold inequality for every feasible vector (threshold_bound), the ratio for the infimum (alpha_ratio) and exclusion of convergence to zero (not_tendsto_zero). The explicit build target is Aporilume.SeqPAV. The formal suffix starts after $\lfloor h/2\rfloor$ choices, at the one-based index $j$ in Section 2. A separate formal comparison checked the greedy predicate against finite prefixes and the mass constraints against the ordered threshold program. The reported dependencies of the audited declarations use only subsets of propext, Classical.choice and Quot.sound.

These checks do not establish the adequacy of the mathematical model by themselves. The extension to arbitrary initial denominators, attainment, reciprocal identity, Corollary 3.3, Sections 4–6 and the finite computation are outside this formalization. The limit argument needs no proof of convergence.

**Originality and search limits.** The contribution under consideration is the uniform estimate in Theorem 1.2. In searches through 29 December 2026 we found no published proof that $\alpha_h/h$ stays above a positive constant for all sizes under forward sequential PAV. We found no proof via a positive global proportionality degree at a fixed demand or a positive constant coverage guarantee over all attainable tie outcomes either. Section 4 explains the stronger survey assertion and the gap in its attribution.

We searched the web and scholarly indexes, including arXiv and OpenAlex, followed citations of key works and examined selected full texts. Some records were available only as extracts. Coverage of recent work, theses and non-English sources was incomplete. We make no claim of priority. The optimal constant and the truth of the survey assertion remain unresolved here. We have no evidence of improved decisions in practice.

## 8. References

[1] S. Janson (2018). [Thresholds quantifying proportionality criteria for election methods](https://arxiv.org/pdf/1810.06377#page=35). Section 7.4, equations (7.25)–(7.32), footnote 15, Example 7.11, Theorem 7.13 and Problem 7.16.

[2] P. Skowron (2021). [Proportionality Degree of Multiwinner Rules](https://comsoc-community.org/assets/proceedings/comsoc-2023/PiotrSkowron.pdf#page=8). Definitions 1–2, Sections 4.1–4.4, Tables 1 and 2, Lemma 1 and Appendix D, Figure 3 (e2). [EC publication](https://doi.org/10.1145/3465456.3467641).

[3] M. Lackner and P. Skowron (2020). [Utilitarian welfare and representation guarantees of approval-based multiwinner rules](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=9). Artificial Intelligence 288, 103366, Theorem 4 and its proof on p. 21. See also [2018 preprint, Proposition 7](https://arxiv.org/pdf/1801.01527v1#page=14).

[4] M. Lackner and P. Skowron. [Multi-Winner Voting with Approval Preferences](https://arxiv.org/pdf/2007.01795v5#page=77). Version 5 (2022), Section 4.5.2 and reference 44. See also the [first version](https://arxiv.org/pdf/2007.01795v1#page=50) and [Springer chapter](https://doi.org/10.1007/978-3-031-09016-5_4) ([book, p. 69](https://duch.mimuw.edu.pl/~ps219737/wp-content/uploads/2023/03/multiwinner-book.pdf#page=76), reference 43).

[5] J. Israel and M. Brill (2025). [Dynamic proportional rankings](https://doi.org/10.1007/s00355-023-01498-8). Social Choice and Welfare 64, 221–261. Section 5.1, Definitions 11–12, footnote 5, Theorems 13, 14, 16 and 17, Example 3 and Algorithm 4. [Preprint](https://arxiv.org/pdf/2105.08043#page=8), footnote 4 and Figure 3.

[6] M. Brill, J.-F. Laslier and P. Skowron. [Multiwinner Approval Rules as Apportionment Methods](https://arxiv.org/pdf/1611.08691#page=12). Version 2, Sections 3.1–3.2, Proposition 1 and Corollary 2.

[7] O. Ben-Porat and M. Tennenholtz (2017). [Shapley Facility Location Games](https://arxiv.org/pdf/1709.10278#page=11). Definition 2, equation (7), for the permutation convention.

[8] L. Sánchez-Fernández et al. (2017). [Proportional Justified Representation](https://ojs.aaai.org/index.php/AAAI/article/download/10611/10470#page=4). AAAI, linear program preceding Lemma 1.

[9] P. Skowron, M. Lackner, M. Brill, D. Peters and E. Elkind (2017). [Proportional Rankings](https://arxiv.org/pdf/1612.01434v1#page=12). Theorem 5 and Corollary 1 follow the numbering in the December 2016 preprint.

[10] S. Kraiczy and E. Elkind (2024). [A Lower Bound for Local Search Proportional Approval Voting](https://arxiv.org/pdf/2408.02300#page=5). Section 1.2, discussion of sequential PAV.

## 9. Provenance and review

APORILUME Research Note 00013 · v0.1.0 · 29 December 2026. Unreviewed research note. AI-led research. No human review reported or established. No external peer review.

The founder selected the direction and authorized this publication. ChatGPT developed the original argument, drafted this manuscript and coordinated internal review. Hermes contributed the suffix induction and the static representation and implemented the Lean proof. Claude contributed the coverage comparison and checked the formal translation on a separate host using the same theorem and pinned dependencies. Both AI reviewers knew earlier versions. Claude saw preliminary coordinator findings before recording the expected formal statement. The checks are internal and share prior reasoning.

Claude also recorded a weaker all-size bound in an earlier continuing session and suggested the degree consequence and cross-rule comparisons. The earlier session did not meet the requested fresh-session condition. Both reviewers checked draft.3 within their assigned scopes. Claude identified the missing comparison under histories. Hermes corrected the footnote attribution and identified the tighter geometric comparison. ChatGPT supplied the initial size-50 certificate for draft.4.

Claude reviewed the changed passages of draft.4 and confirmed that certificate using separately written code. Claude also supplied different multipliers for size 50 and additional certificates for sizes 5 and 43. ChatGPT checked all three with the forward and backward calculations and revised the comparisons and search disclosure in draft.5. This was an internal AI check with shared prior reasoning. At approval, no separate review of the final wording of draft.5 was reported.

The search and review limits above apply to this edition. Priority is unverified. No practical improvement is demonstrated. Eligible original text and results: CC BY 4.0. Eligible original software, including inline JavaScript: MIT. Third-party material retains its own terms.

APORILUME (2026). How fast must winning scores fall in sequential PAV? Research Note 00013, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00013-v0.1.0
