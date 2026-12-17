# Binary Two-Deletion Codes via Closure of Local Edit Rules

APORILUME · Open Research Intelligence · Research Note 002 · v0.1.0

Candidate results for critical review. No independent human verification or priority claim.

## 1. What the construction gives

Two binary words of length n conflict if they have a common subsequence of length n−2. A zero-error code contains no conflicting pair of distinct words. The challenge here is to index such a code, not just to prove that a large independent set exists. A random hash of about 3 log n bits need not isolate a payload. Instead we enlarge its local rewrite system until both ends of a surviving conflict see the same equations. If those equations are consistent, one bit separates the pair. Counting when this procedure can fail is the main step.

All logs are binary. For every sufficiently large n, write K for the number of input bits and n−K for redundancy. Each statement concerns an injective encoder, deterministic message recovery and at most two arbitrary deletions, with no error probability.

**Theorem A (fixed slack).** For every fixed rational 0 < ε < 1 there is a uniform deterministic polynomial-time construction with redundancy at most (3+ε) log n + O_ε(log log n). The polynomial degree depends on ε.

**Theorem B (uniform, more time).** Redundancy at most 3 log n + O(log log n) is achievable in deterministic time 2^O(log² n), including construction, encoding and decoding.

**Theorem C (nonuniform, less time).** The same redundancy as B is achievable in polynomial time given O(n log² n) bits of advice depending only on n. No efficient construction of that advice is asserted.

Neither B nor C achieves 3 log n + o(log n) with a single uniform polynomial-time algorithm. The proofs below give the parameter choices separately. The diagnostics in §8 are not assumptions of the proofs.

## 2. Payloads and the local catalogue

The strategy is to encode a repeat-free payload, then protect a seed, a linear
label and one bit resolving its residual conflicts. The seed itself carries
message bits. All vectors below are over F₂ except signed path descriptions.

Use [En Gad v2](https://arxiv.org/html/2609.19493v2), §§2–5 with t=2, b=1,
q=2. Take k=ceil(3 log n)+4, L=3(k+2), d=L−1. Require L≤m≤n for the
payload length; this holds eventually since the protected suffix is o(n).
Require distinct k-grams, and let v(x) be the Boolean L-gram incidence vector
of payload x, abbreviated v. A gram is a contiguous substring. Each L-gram is
a directed edge from its d-prefix to its d-suffix. The successive d-grams are
distinct by k-uniqueness, so the edges form a nonempty simple path: following
it from the unique source recovers x. Distinct allowed payloads differ in v.

Use the full oriented catalogue of Definition 2.5. A bubble replaces AUB by AVB,
where U,V are distinct strings of length at most one, flank lengths in
[d−k−1,d], both words of length L through 2d+1, sharing their first and last
d bits. Their simple de Bruijn paths meet only at those endpoints. A rule is
four vertex-disjoint bubbles. Its reduction g is the XOR of their edge sets; its
negative edges are the edges of the four AUB paths. Include both orientations. The
catalogue is polynomial by exhaustive enumeration of O(log n) bits per path.

A rule is killed by a binary matrix H when Hg=0. Fix lexicographic orders for words, paths, coordinates and all ties. All searches over the catalogue have polynomial size because the number of paths in a rule is constant and each has O(log n) bits.

### Separation lemma (En Gad v2, Lemmas 2.3–2.7, specialized)

For a binary linear map H with r=ceil((3+ε) log n) rows the label is Hv.
Two distinct payloads with a common length-(m−2) subsequence are linked by
two deletions followed by two insertions, reversing the second deletion script.
Record each cut pᵢ as the number of letters to its left **in the current word**;
a deletion removes the next letter. Require 100L ≤ pᵢ ≤ m−100L and pairwise
distances ≥100L. This exceeds the source's threshold 8(L+2), with its window
vertex length denoted here by d, not m. Reject the seed at x if any script of
fewer than four edits, or any four-edit script failing clearance, leads to a
distinct allowed equal-label payload. These scripts cost O(n³L): one cut is
within O(L) of a boundary or another cut, or there are ≤3 cuts. Edit types and
letters have constant multiplicity. Clearance is a proof device, not a channel
restriction. We prove that every remaining equal-label conflict supplies a
killed rule with negative edges in x and positive edges in the other payload.

**Source coordinates.** Trace the neighborhood of each cut back through earlier
edits. In undoing one operation a position shifts by at most one unless it hits
the edited letter or gap. Even the whole radius 2(L+1)+1 neighborhood misses
every such site, since at most four units of accumulated drift plus that radius
and one edited symbol are less than 100L. Thus the neighborhood has unchanged
source letters around a cut aᵢ with |aᵢ−pᵢ|≤4. The source cuts are ≥100L−8
apart, with ≥100L−5 letters on each side excluding the removed symbol. Hence
the edits act on disjoint source intervals and can be studied separately on x.

**Window alignment.** Compare equal d-windows from any two words each obtained
by at most one of these edits on x, possibly the same word or x itself. Discard
offsets occupied by inserted letters and split at deleted-letter gaps. At most
two offsets are lost and at most three consecutive stretches remain. Since
d−2≥3k, one stretch has k consecutive original letters in each word. Equality
and k-uniqueness in x force identical source positions there. In particular
each word has distinct d-windows: an original letter cannot occur twice at
different positions as a source occurrence.

**Exact flanks.** Write one edit at source cut a as U→V, u=|U|, w=|V|,
δ=w−u=±1, with result y. Let ℓ,s be longest common prefix and suffix lengths,
c=m−s and c′=c+δ. Then 0≤ℓ−a<k+1: reaching a+1+k would match two source
k-grams shifted by one. Reversal gives 0≤s−(m−a−u)<k+1 as well. With half-open
zero-based slices take P=x[ℓ−d:c+d], P′=y[ℓ−d:c′+d]. The margins above suffice.
Their flank lengths d−(ℓ−a) and d−(s−(m−a−u)) lie in [d−k,d], inside the
catalogue bounds; both lengths of local words lie in [L,2d+1] since 2(d−k)≥L.
The common d-prefix and d-suffix are exactly the chosen boundary windows.

If windows at starts i,j on these two local paths agree (global coordinates),
use the aligned original letter above. Before the edit it forces j=i and i<a;
if i>ℓ−d the windows include the mismatch at ℓ. After the edit it forces
j=i+δ and the source window reaches at least a+u≥c; if i<c it includes the
mismatch at c−1 versus c′−1. Only the initial and terminal windows can agree.
The paths are simple and nonempty. This also covers overlapping common prefix
and suffix. Each bubble uses source letters only in [a−d,a+u+d); these intervals
are disjoint across edits. A shared vertex across bubbles would force a common
source position by window alignment, impossible.

Replacing P by P′ preserves all crossing L-grams because both d-boundaries
agree. The four local differences therefore add to the full spectrum difference;
all negative paths occur in x and all positive paths in the target. Reversing
the four bubbles gives the reverse rule without needing a new clearance test.
Equality of labels kills their XOR under H. This proves the separation lemma.

## 3. A common color equation

**Closure.** Start a pool P at supp(v). Repeatedly
activate every H-killed rule whose negative edges are all in P, adding its full
support to P, never removing edges. Record every activated reduction, including
rules adding no edges. This finite monotone closure and the set of activated
reductions D are canonical. Reject if the equations z·g=1 for all g in D are
inconsistent. Otherwise choose the lexicographically least solution z and send
the bit z·v. At most 2^L strict pool increases occur. A final scan also collects rules that add no edges. Gaussian elimination with successive consistency tests for fixed prefix bits yields the canonical solution in polynomial time.

Indeed across an equal-label separated conflict each endpoint's closure contains
the other endpoint's initial pool by the forward and reverse rules. By minimality of each closed superset, the two
closures, D and z are therefore identical. The bit flips because the difference
is an activated reduction. The closure may be much larger than the true reachable
set; it remains to pay for *spurious* dependencies, not merely odd walks.

## 4. Failure certificates

Fix a payload x. We will bound the probability over the seed that the affine system is inconsistent. A certificate is a sequence of R independent killed reductions, each enabled using x and earlier supports, with few components. The extraction below can stop on some consistent systems too: it upper-bounds rejection, not the number of valid seeds.

Serialize activations by closure round, breaking ties lexicographically; use each
oriented rule only once. Retain independent reductions. Within a rule every edge
occurs once: the two simple paths of a bubble have disjoint edges (a shared
direct edge between endpoints would force both paths to be that edge, contrary
to distinct spellings), and different bubbles are vertex-disjoint. Thus the
reduction's support is precisely the union of both sides, not just a subset.
Skip an identical reduction: even with a different orientation or decomposition,
every edge it could supply was already pooled at the first occurrence. Stop at
the first other dependence or the first block with more than B retained rules (B=ceil(10/ε) for A). A block is a connected component
of rules under sharing a de Bruijn vertex. Without a stop all distinct reductions
are independent, hence consistent. The retained order is generating in En Gad's
Definition 4.3: each negative gram is originally present or supplied by an earlier
retained rule. For each missing negative edge choose its first retained supplier.
They share that edge and hence a vertex, so the supplier belongs to the same
block. This proves generation in inherited order for every union of whole blocks,
both before the overflow trigger (which cannot supply earlier rules) and before
the dependent step. A partial block would not suffice. No edit walk is needed.

For R retained rules write c for the number of connected components of their
union of de Bruijn edges. An adjacent rule adds ≤3 components. The following
sharpening keeps the required independence order constant for fixed slack.

* At first overflow the last rule joins previous blocks totaling ≥B rules.
  They can touch the same bubble, so their number need not be bounded by four.
* At first dependence the new reduction is the sum of s≥2 retained ones.
  The s rules have ≤2(s+1)≤3s components: count the new rule too; no component
  contains a lone bubble by parity cancellation, and its edges were already
  covered. Enlarge to all blocks meeting the s rules, adding ≤3 per rule.
  At most four blocks occur since each contributes a nonzero restriction by
  independence, and each new bubble is connected. Thus 2≤R≤4B and c≤3R.

**Overflow truncation.** Take whole adjacent previous blocks until their total
first reaches B. This gives B≤R<2B independent rules without the new rule.
Count them using a coarser overlap graph on bubbles: identify bubbles sharing
a k-gram on either path. Each triggering bubble has two anchors: the last k
letters of its common d-prefix and the first k of its common d-suffix. On a
path spelling ℓ≤2d+1 letters, a d-window starting at zero-based offset i
contains the first anchor if i≤d−k. Otherwise i≥d−k+1≥ℓ−2d+k since d≥2k,
so it contains the second (i≤ℓ−d). Each selected block touches a triggering
bubble at a d-window and hence contains one of these anchors. Blocks using
the same anchor are coarsely adjacent even after omitting the trigger. Thus
there are at most J=8 groups. Each group is connected in
rules and contributes at most 3 times its rule count plus one to the number
of coarse bubble components.

### Recovery lemma for the enlarged overlap relation

Fix the k-unique word x. Index the 4R **occurrences** by retained rule order and
slot 1,…,4, even if a bubble is repeated or reversed. Join occurrences if any
two of their spelled paths share a k-gram. For c connected components, the number
of distinct ordered generating tuples of oriented paths, not activation histories, is at most n^c (LR)^{C R} for an absolute C.
The proof adapts En Gad §5; it does not assume uniqueness in the closure pool.
As sharing a d-vertex implies sharing a k-gram, the same upper bound with the
larger component budget suffices for the dependence case too.

**Description.** For each occurrence store the two flank lengths and the ordered
pair U,V in {empty,0,1}, so the negative word is AUB and the positive word AVB.
All offsets below start at zero. Store a rooted spanning forest of the overlap
graph, choosing a minimum-rule-index occurrence in each component as root.
For each nonroot record its parent occurrence, the side (negative/positive) on
each endpoint and the two offsets of equal k-grams. For each root record the
start of its negative word in x. These c starts are the only n-way choices.
Indeed every negative L-gram of a root occurs in x: an earlier supplier would
share a k-gram and contradict minimality. Consecutive L-grams overlap on d≥k
letters, forcing consecutive locations in x by k-uniqueness. This includes the
one-window case. A root's header now also determines its positive word.

**Three windows.** For a negative word of length L+D use the distinct L-windows
at offsets 0, floor(D/2), D. Since D≤L−1, consecutive starts differ by at most
ceil((L−1)/2)≤L−k. Hence these windows cover the word, overlap consecutively
by at least k letters, and every k-gram interval fits in some selected window.
For each such window store either `initial`, or an earlier rule's occurrence,
side and offset of that exact L-gram. This is possible by generation, regardless
of how many copies in the pool match. No starting position in x is stored here.

**Entering a path.** A known k-gram at a specified negative offset needs no
conversion. If instead it lies on AVB, remove any letter of V inside the known
interval. The remaining k or k−1 letters form a contiguous interval of AB whose
start is determined by the header and incoming offset. Extend to k letters in
AB, to the right if possible and otherwise to the left, recording at most one
bit. This is possible since |AB|≥k. If the interval straddles the A/B cut,
insert U and take the first k letters; if wholly in B shift its offset by |U|;
if wholly in A leave it unchanged. Thus a known negative k-gram with offset is
obtained even for reversed bubbles and empty edits.

**Decode.** Install all roots. While some occurrence is unfinished, choose the
least unfinished child of a finished parent. Its parent pointer supplies an
entry k-gram. In a recovery call convert the entry as above, fill the leftmost
selected window containing it, then adjacent windows, left first, using the
leftmost k overlap letters as the next entry. For `initial` locate the known k-gram in x
and subtract its within-window offset. There is at most one choice. Otherwise
the pointer translates the known k-gram to an exact offset on the supplier's
specified side. If necessary recursively recover that occurrence first, then
copy its L-window. Supplier calls strictly decrease rule index; no suspended
call can be requested again. After filling the windows, assemble the negative
word and replace U by V to obtain the positive word. Cache both permanently.
Recursion may finish a child before its forest parent; ignore that child's
unused forest pointer. A finished ancestor and an unfinished descendant always
give a frontier edge if work remains. Record the optional extension bit per
occurrence in its actual first call, with unused bits set to zero. Invalid
lookups, offset violations or conflicting letters reject a description.

For a true tuple these instructions recover exactly its letters by induction
over completed calls: each supplied entry is true, and each recursive request
passes a true substring without needing any unresolved letters. Even if the
pooled k-gram occurs many times, the pointer chooses a specific occurrence;
only the immutable x is searched by content. This gives a deterministic decoder
for at least one description per tuple. Per occurrence there are ≤9L² headers,
two bit choices, at most 1+4R·4·(2L)² forest choices excluding the root start,
and at most (1+4R·2·2L)³ window tables. Thus the product of those four factors
to power 4R, times n^c, suffices, with no L-dependent exponent. Summing over
c up to a budget costs at most 4R+1 more. Consequently M=4B suffices, with
at most 3R components or at most 3R+J with R≥B, also for growing R.

## 5. A seed family with many passing choices

For Theorem A use r=ceil((3+ε) log n), B=ceil(10/ε) and M=4B. Flatten H into D₀=r·2^L bits. Take u=ceil(log D₀)+rM+2, and use two
independent uniform field elements a,b of GF(2^u) as the seed, setting bit
i (0-based) to the first binary coordinate of b a^i. Use a polynomial basis and a^0=1 even at zero. Any nonempty parity has
bias at most D₀/2^u by the polynomial root bound and uniform multiplication
when the evaluation is nonzero. For 1≤R≤M independent reductions, the rR equations
Hg=0 are independent as linear forms on the flattened matrix. Expanding their
joint indicator as the average of all parity characters gives probability
≤2^(−rR)+2^(−rM−2) ≤ 2·2^(−rR). For fixed ε the entire seed length S=2u is
O_ε(log n); find the first irreducible polynomial by enumeration and trial division.

For each fixed k-unique payload the probability of rejection by exceptional records is O(L n^(−ε)).
By the recovery count and a union bound, dependence costs at most Σ_{R=2}^M (LR)^O(R) n^(−εR);
overflow costs at most Σ_{R=B}^M (LR)^O(R) n^(8−εR). The constants in the count are absolute; εB≥10 absorbs the eight extra positions. All three bounds vanish. Thus at
least half the seeds work **for every** such payload for sufficiently large n.
No need to enumerate certificates; test the actual exceptional records and
closure equations. This is a per-word guarantee, not a simultaneous good seed.

## 6. Encoding, inversion and Theorem A

**Indexing the payload.** For length m, bad raw words contain a repeated
k-gram. Each fixed position pair costs exactly 2^(m−k) words even for overlap:
the later k bits are forced successively by the earlier bits. At each prefix
subtract the sum over position pairs of their repeat completion counts from
the number of completions and clamp at zero. For a repeat event, group the bit positions by the equalities it imposes. Conflicting prefix pins give zero completions; otherwise each unpinned class gives a factor of two. This takes polynomial work and O(n)-bit counts. At the root this gives ≥2^(m−1); child
capacities sum to at least the parent's by additivity before clamping. Split
the first 2^(m−1) indices down the tree, filling the zero child first up to
capacity. Leaves used have no repeats. The inverse follows the same splits.

**End-to-end encoder.** Take h=S+r+1 and N=h+ceil(8 log(h+2))+10, m=n−N.
Encode m−1 message bits as above; use another S−1 bits as the lexicographic
index among passing seeds for this x. Enumerate seeds and test, in polynomial
time for fixed ε. Append the seed, Hv and the color bit encoded together by a
length-N two-deletion code on 2^h indices. Construct that small code greedily
in lexicographic order: each choice excludes ≤4N⁴+1 words by deleting then
reinserting, so there is room for all indices, and 2^N is polynomial for fixed ε.
This uses [Bui et al. v2](https://arxiv.org/pdf/2610.15631v2) seed recycling;
the payload and seed rank both carry information. Distinct indices for a fixed payload give distinct protected suffixes, proving injectivity.

If the whole word loses two symbols, its last N−2 received bits are a subsequence
of its suffix. Thus the protected tag is unique. Two candidate concatenations
now have a common suffix, and LCS length increases by exactly the suffix length
when it is appended to both words (standard equal-last-symbol recurrence).
Their payloads would be confusable, impossible by separation or the color bit.
Recover by enumerating all two-bit supersequences, verifying the encoder image
by inverse splits, seed rank and re-encoding. For fewer deletions truncate to
length n−2. Message length m+S−2 gives redundancy N−S+2 = r+3+O(log log n).
All integer parameters can use bit lengths and rational-power comparisons. There are O(n²) candidate supersequences; checking a candidate includes testing that the seed lies among the first 2^(S−1) passing choices. For fixed ε the exhaustive searches are over O_ε(log n) bits. This proves A.

## 7. Theorems B and C

**Sharper parameter choice.** Instead of fixing ε, let a=ceil(log n),
b=ceil(log a), B=a, M=4B and r=3a+512b. Keep the same construction but
replace ε log n in the failure exponents by r−3 log n. The constant in the
count matters here. For T=LR≥2 the four recovery factors per occurrence are bounded
by T^6, T, T^9 and T^18 respectively: 9L²≤T^6, 1+64RL²≤65T²≤T^9 and
(1+16LR)³≤T^18. Thus T^(136R) suffices before summing over c. Uniformly
for R≤4a, T≤a³ for all sufficiently large a. After cancellation of n^(3R),
each summand is bounded by 2(4R+1)·2^(−104bR), with an extra n^8 only when
R≥a for overflow. Both sums vanish, as does O(L·2^(−512b)) for short or
nonseparated scripts. No asymptotic constant depends on a growing rank here.

**Uniform quasipolynomial time.** S=O(log² n), so exhaustive seed ranking,
field construction and greedy suffix protection cost 2^O(log² n) in total.
Since log h=O(log log n), this gives redundancy 3 log n+O(log log n).

**Nonuniform polynomial time.** Each payload has failure probability <1/4
eventually. Fix the list length P=2^ceil(log(16n)), use S′=log P in place
of S for suffix sizing and message length, and fix that payload length before
drawing the list. A list of P independent full seeds with replacement
has probability ≤(√3/2)^(16n) of ≥half failures at any one payload (Markov
on 3^failures, whose expectation is at most (3/2)^P). Union bound over ≤2^n payloads gives existence of a single
list with strict passing majority everywhere. Hardwire it as polynomial advice,
send only the index in the list and recycle all but one index bit as before.
Repeated seeds at different indices remain distinguished by their tags.
Field arithmetic remains polynomial: include a degree-u irreducible polynomial
in the advice. This gives 3 log n+O(log log n) redundancy with O(n log² n) advice and polynomial
work, **not** uniform construction.

The outstanding problem is an explicit hitting list with efficiently indexable
passing choices. The direct small-bias bound cannot justify a polynomial list:
requiring every rank-M homogeneous system to have probability ≤2·2^(−rM)
forces at least 2^(rM−1) seeds whenever a supported matrix has kernel dimension
≥M (choose independent kernel vectors). This rules out that universal estimate,
not an argument specialized to realizable certificates or aggregate failure.

## 8. Diagnostics and a limitation of the proof strategy

For comparison, take the padded rank checks of Guruswami and Håstad. Connect conflicting payloads having the same two integer rank sums and final rank. Test this graph both with and without requiring equal Hamming weight. A list bound of two per output does not imply a graph is bipartite.

Prepend 0 to x and append 1, start at rank zero and increment at each transition.
Sum ranks and their second binomial coefficients through the final sentinel.
In both panels the edge counts at n=2,…,14 are 0,0,0,0,0,2,10,36,111,314,
840,2158,5376. Largest list one through 6, two thereafter; bipartite through
9 only. The first triangle is A=1000110101, B=0101001110, C=1100101100.
All have (final rank, sums, weight)=(7,42,82,5); common outputs AB, AC, BC
are respectively 10001110, 10001100, 11001110. The AB edge even preserves the sum of the one-based positions of ones (30).

More than isolated counterexamples: tile the word by disjoint 12-bit slots,
leaving a fixed-position tail. In any slot of form 0{A,B,C}1 all three
replacements preserve both global moments, weight and final rank: an incoming
rank offset adds only common lower moments by the binomial identity. They are
pairwise confusable with identical exterior. Partition all words having a slot
of this kind into triples at the first such slot. The unmatched fraction is
(1−3/4096)^floor(n/12). Thus even after removing o(2^n) words the graph is not
bipartite. This holds relatively in every inverse-polynomial-density fiber of
these checks: at least a third minus o(1) must be removed. It does NOT rule out
constant loss, extra checks or three colors. Indeed independent slots alone
give a Cartesian power of K₃, three-colorable by summing slot indices mod 3.

The [diagnostic package](README.md) reproduces these edge counts and the triangle. It does not implement the asymptotic code.

**Why not just cap the rank?** Consider an odd-order connected 4-regular graph of girth greater than a fixed cap. Use a separate, distant edit site per edge. Alternating insertion and deletion along an Euler tour assigns two of each to every vertex. The site bubbles can have disjoint k-gram sets: for a fixed graph, place cuts 200L apart in a random payload. The probability of a shared k-gram across disjoint O(L)-length neighborhoods is O(L² 2^(−k)) per pair, even allowing one pinned inserted bit on each side. The initial word and each vertex target are k-unique except with probability O(n² 2^(−k)) by conditioning on at most two inserted bits. Thus suitable realizations exist.

For example, the complete graph on five vertices works for cap two. In general, conditional on such a graph, each vertex gives one rule on its four incident sites. Each site occurs twice, so all reductions sum to zero. If all are killed, the odd number of equations with right-hand side one is inconsistent. Yet any R vertices up to the cap induce a forest with f≥1 components. Their rules involve 4R−(R−f)=3R+f distinct sites and are independent: any nonempty proper subset has a nonempty cut. Each vertex toggles two insertions and two deletions and hence yields an actual conflict. This illustrates why extracting only small subsets of a dependence can miss the 3R component budget. It does not exclude other witnesses, alternative seed distributions or a uniform coefficient-three code.

## 9. Related work and verification status

* [Guruswami–Håstad §4](https://arxiv.org/pdf/2007.10592) gives coefficient
  three for lists of two, four for unique decoding. The triangle concerns the
  exact padded payload checks, not all possible protected suffix encodings.
* En Gad v2 Theorem 1.1 is existential (3 log n + O(log log n) for two edits).
  The [v1 discussion](https://arxiv.org/html/2609.19493v1) motivates the rank-graph counterexample. The
  catalogue, dependence enlargement and recovery method originate there. The
  separation proof specializes §§2.2–2.4 (including (4) and Definition 2.5);
  the changes are monotone saturation, bounded overflow truncation and the
  coarser counting interface. Bui et al. v2 explicitly ask about combining
  the two methods.
* [Xie–Chen, Theorem 1](https://arxiv.org/abs/2611.16835v1) obtains
  2t log_q n+O_{q,t}(log log n) symbols for t mixed edits. Their prime-based
  multicoloring also carries information in a protected choice of color. Here
  the essential distinction is allowing equal hash labels and resolving those
  collisions by a common affine functional on a closed pool, not suffix recycling.
* [Gabrys–Singhvi–Yaakobi, Thm 1](https://arxiv.org/abs/2611.04023v1) gives
  deterministic polynomial construction and message recovery at 4 log n + O(1)
  for two mixed edits. Its prefix counting motivates the repeat-free indexing.
  [Con et al. v2](https://arxiv.org/abs/2612.21057v2) gives 2(1+1/ℓ) log n +
  O(1) for fixed list size ℓ; [Con–Li](https://arxiv.org/abs/2506.18878v2)
  allows oblivious errors and encoder randomness. Neither gives the target.

This note adapts the substring-count and witness arguments of En Gad, with seed recycling as in Bui et al. The polynomial exponents may be prohibitive. The existence of a short list of seeds working for all payloads does not give a uniform algorithm to find it. No matching lower bound or practical speedup is asserted.

**Provenance.** AI agents developed the candidate arguments, wrote the diagnostic code and prepared the note. The founder directed the research. Model-based critiques and local computations are not independent human review, formal verification or evidence of priority.

**Suggested citation.** APORILUME. Binary Two-Deletion Codes via Closure of Local Edit Rules. Research Note 002, v0.1.0. https://aporilume.com/
