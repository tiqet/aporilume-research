# Deterministic Algebraic Multigrid for Graphs with Sublinear Planar Edge Defects

APORILUME · Research Note 001 · v0.1.0

Candidate theorem · Not independently human-reviewed · Novelty undetermined

A planar network can contain a dense nonplanar core after relatively few edges are added. Can one build a linear-work approximate inverse without first locating those edges? We propose a deterministic construction. It counts distinct boundary vertices rather than cut edges, groups small components that share hubs, and stops coarsening while the remaining problem is still sparse. This leaves enough work for repeated calls to a more expensive general solver.

## 1. Result and assumptions

Fix c ≥ 0 and 0 < δ ≤ 1. Let A be a real symmetric weakly chained diagonally dominant M-matrix (SWCDDM) of order N: off-diagonal entries are nonpositive, Aᵢᵢ ≥ Σ_{j≠i} |Aᵢⱼ|, and every weak row has a path of nonzero off-diagonals to a strict row. Require |Aᵢⱼ| ≤ N^c and integral N^c |Aᵢⱼ| for all entries. Deleting at most p ≤ N^(1−δ) edges from the off-diagonal support must leave a planar graph. “Sublinear” here requires this fixed power saving, not merely p = o(N).

**Candidate theorem.** In exact real arithmetic, including square roots and the arithmetic model of the imported solver, deterministic O(N log(2N)) setup yields a fixed symmetric linear map Z with O(N) work per application and the following quadratic-form bounds:

(1/2) A⁻¹ ≼ Z ≼ (3/2) A⁻¹.

Equivalently, for every load the approximate inverse quadratic form is between one half and three halves of the exact one. We give three constructions: **A**, with a supplied deletion set; **B**, without the set or its size, at fixed bounded off-ground degree Δ; and **C**, without either restriction on information or degree. The first two proofs do not depend on the partition lemma for C. Constants may depend on fixed parameters, including the patch size r chosen below. Graph indexing, arithmetic and comparisons have unit cost; this is not a bit-complexity statement.

Following the setting of [1], give each off-diagonal edge conductance −Aᵢⱼ and connect each positive row sum to a common ground g with that conductance. These last edges are shunts. Pinning g recovers A. Chaining gives a connected full graph, so the pinned matrix is positive definite. The ground need not preserve planarity. Write n for the current number of unknowns and p for the original defect budget. All graph counts include shunts unless specified. Resolve ties by fixed vertex and edge order.

The proof first constructs a spectrally comparable graph B with few edges beyond a forest. Suppressing degree-one and degree-two vertices then gives a smaller problem. A polynomial restores constant accuracy at every level. The challenge is to shrink fast enough to pay for every repeated recursive call. Koutis and Miller [2] already use local planar sparsification and accelerated recursion; the question here is how to handle a hidden nonplanar remainder.

AIM 040 [8] reports a randomized construction combining the sparsified Cholesky framework of Lee, Peng and Spielman [6] with the sparsification method of Jambulapati, Reis and Tian [7]. For each fixed input, the reported symmetric non-Galerkin cycle achieves near-linear setup and linear application with high probability. This secondary assessment is not an accepted resolution of Problem 2.3. Our candidate instead seeks a deterministic guarantee on a restricted graph class.

## 2. Local compression

Choose a sufficiently large fixed power of 16, r, and put h = r^(3/4) log₂⁴ r and K = 3h. Consider a patch with s ≤ 2r nonground vertices and at most βs edges for fixed β. It may be disconnected. Let T be a spanning forest minimizing total stretch, with resistances as lengths; use the same symbol for its Laplacian. Enumerating forests takes constant work for fixed r. The weighted tree result of Elkin et al. [3] gives a spanning tree on each connected v-vertex component with average over edges of tree distance divided by edge length O(log² v log log v), with a constant bound at small sizes. Summing gives total stretch O_β(s log² r log log r).

Let R be the remaining Laplacian and H = hT + R. Work on its range, where H is invertible. Whiten each remaining edge matrix wₑ bₑ bₑᵀ by H^(−1/2) on both sides, obtaining Xₑ; bₑ is the signed incidence vector. Put S = Σ Xₑ and τ = tr S. Since H ≽ hT, each trace is at most wₑ times its tree path resistance divided by h. Indeed a unit flow between the endpoints on a tree traverses exactly that path. Thus τ ≤ total stretch/h.

If τ ≤ 1/2, drop R in H: the whitened loss S is at most (1/2)I. Otherwise take k = ceil(4τ²). If k is at least the number of residual edges, keep H. In the remaining case set D = 0 and repeat k times, allowing repetition:

Yₑ = τ Xₑ / tr Xₑ. Choose e minimizing ‖D + Yₑ − S‖²_F. Set D ← D + Yₑ − S.

With probabilities tr Xₑ/τ the mean increment is zero. Each Yₑ is rank one with Frobenius norm τ, so the mean squared increment is τ² − ‖S‖²_F. The minimizing choice therefore increases ‖D‖²_F by at most τ². The selected mean differs from S by D/k, whose operator norm is at most τ/√k ≤ 1/2. Replace S by this mean, keep the forest term, and undo whitening. These choices can use trace products computed by pinned linear solves; no random draw is needed.

In every case double the resulting graph. Its Laplacian is between H and 3H, with the original nullspace. It therefore dominates the patch and is at most K times the patch. Only reweighted original edges occur. For τ > 1/2, k ≤ 8τ², so the number of extra edges beyond the forest is bounded by

O_β(s² log⁴ r (log log r)² / h²) = O_β((s/√r)(s/r)(log log r)²/log⁴ r) = O_β(s/√r).

The small-τ rule prevents a rounding cost of one edge per tiny patch. The hidden constant is independent of r. Summing patch inequalities and leaving any reserved edges intact gives A ≼ B ≼ K A.

## 3. A · A supplied deletion set

Mark the supplied edges. Apply Lipton–Tarjan [4] recursively to the unmarked off-ground graph, including isolated vertices. In linear time an s-vertex planar graph splits into two nonadjacent sides of size at most 2s/3 and a separator of size at most 2√(2s). Include the separator in both children, assigning each edge to just one eligible child. Stop at ≤ r vertices. For s > r large enough the child sizes are between s/4 and 3s/4 and sum to s + O(√s).

Start with mass n at the root and divide each parent's mass in proportion to child sizes. Mass per occurrence decreases by a factor at most 1 + O(1/√s) at each step. Along any branch the product is 1 + O(1/√r) by geometric growth of sizes backwards. Hence leaf sizes sum to n + O(n/√r), and all levels cost O(n log(2n)) together. For n ≤ r one leaf suffices. Assign each unmarked shunt to one containing leaf. Reserve all marks, even those later incident to ground.

Compress each leaf. Planarity and at most one shunt per vertex ensure bounded density. A forest uses at most s edges even with g present. Adding the extra-edge bounds and restoring the reserved edges gives at most n + O(n/√r) + p edges.

**Suppression invariant for all variants.** Eliminate nonground vertices of degree one or two by exact Schur complements. A leaf disappears; a two-edge path with conductances a,b becomes one edge of conductance ab/(a+b). Sum parallel conductances. Propagate marks by logical OR along the path and on merging. Each new mark consumes at least one previous mark. Unmarked off-ground replacements arise only from unmarked paths, so the unmarked support remains planar. The same proof works with hidden marks, since compression only takes subgraphs. No arbitrary higher-degree fill is used.

If the graph has n+x edges before suppression, edges minus unknowns never increases. At exhaustion q remaining unknowns have degree at least three, so 3q ≤ 2(q+x), giving q ≤ 2x. Thus A can shrink to at most ρn unknowns for n > max(r,√r p), with ρ = C/√r for a sufficiently large absolute constant C. Use a queue and balanced adjacency dictionaries for O(n log(2n)) setup on sparse levels. Each recorded pivot has at most two later neighbors, hence linear replay.

## 4. B · Unknown defects at bounded degree

Suppose off-ground degree is bounded by fixed Δ. Carry the marks only in the proof:
taking any subgraph preserves a hidden deletion witness and degree-two suppression
propagates it as above, never increasing off-ground degree. Partition the **observed**
off-ground support, without knowing the witness. Repeatedly peel any connected set
of ≤ r vertices with at most D times its size divided by √r edges to the current
remainder, for sufficiently large D depending only on Δ. Keep those crossing edges
unchanged. Compress each peeled induced piece with its shunts. Leave the final
unpeelable core untouched, including shunts.

Why is the core small? For u remaining vertices remove the hidden ≤ p edges and
apply the planar partition above. Assign each duplicated vertex to just one leaf;
at most O(Δ u/√r) unmarked edges cross because each such edge touches a duplicated
vertex. Restore hidden edges and split each part into observed connected components.
Total boundary counted on both sides is ≤ D u/(2√r) + 2p for suitable D, also for
u ≤ r (one part). If no set qualifies then u < 4p√r/D or u = 0. Hence total
edges after compression are ≤ n + O(n/√r + Δ p√r). Enumerate all
connected sets of size ≤ r by bounded-depth exploration at each vertex; cache a
qualifying set per root, refreshing only roots within distance r of deleted vertices
in the pre-deletion graph. Every changed candidate or boundary is covered. This is
linear work for fixed r, Δ, albeit impractically large.

Here a crossing edge is retained only once, when its first endpoint is peeled. All such edges cost at most Dn/√r. Suppression cannot increase off-ground degree. For n larger than a fixed multiple of rp, the excess is O_Δ(n/√r), so the same shrinkage follows with an adjusted constant. We give the observable stopping rule below.

## 5. C · Unknown defects at arbitrary degree

On a star, counting outgoing edges can prevent even one leaf from being peeled. Instead count distinct outside vertices. Many leaves can then share a single boundary copy of the center.

**Partition lemma.** Fix a sufficiently large absolute D. Given a simple observed graph on n unknowns with
e ≤ 6n edges including shunts and a hidden ≤ p edge deletion to off-ground planarity,
for every sufficiently large fixed power of 16 r, a deterministic O_r(n log(2n))
procedure, without p, partitions edges into patches and a residual. Counting vertices
other than ground, patches have ≤ 2r vertices each and ≤ n + Dn/√r occurrences
in total. Residual edges plus edges of patches violating the density guard number
O(n/√r + p√r), with absolute constants. Thus after the small-τ local rule the edge
count is ≤ n + O(n/√r + p√r). This lemma uses no weights or terminal solver.

Freeze as hubs all vertices of initial off-ground degree > r **at this level**.
There are H₀ ≤ 12n/r hubs by the input density test. Do not peel hubs. Seek nonempty
sets U of ≤ r nonhubs connected in the **square of the current nonhub graph** or
eligible by the batch rule below, with at most D |U|/√r distinct external neighbors (including
hubs, excluding ground) in the remaining graph. A patch takes **all** remaining edges
incident to U including shunts, using those external neighbors as copies; then remove U.

One must not require that the graph induced by the patch is planar. Use a density guard: if the patch has more than 8 times its vertex count in
edges, keep it unchanged. Such patches together have O(p) edges: on deleting the
hidden marks each has ≤ 4 times its size including shunts, and patch edges are
disjoint. Shunts, even if marked, are assigned at their own endpoint's removal
or stay in the residual; they never connect interiors. The total copy charge is
Σ |boundary(U)| ≤ D Σ |U|/√r ≤ Dn/√r since interiors are disjoint. Each edge goes
to its first removed endpoint's patch, or the residual, without copying. All
patches have size ≤ 2r for r ≥ D² and all except the dense ones have linear edge count. The forests of the low-density patches cost at most one edge per peeled vertex plus one per boundary copy. As before the
total extras cost O(n/√r). Enumeration never walks **through** a hub: only inspect
its identity at the boundary. All nonhubs have degree ≤ r, and a deletion changes
only candidates containing or adjacent to a deleted nonhub (including loss of a
two-hop connector). Hubs are not reclassified until the next level.

Also peel batches of whole connected components of the remaining nonhub graph
having the **same** set of at most two hub neighbors. Take up to r vertices subject
to the same boundary test. Implement with a dictionary keyed by sorted hub IDs:
cache only components of size < 2√r/D (larger ones of size ≤ r qualify alone).
If the cached total for a key reaches 2√r/D, a prefix has size < 4√r/D ≤ r and
qualifies. Detect small components by bounded exploration after deletions, refreshing
all affected entries once per batch. These vertices have no other nonhub neighbors,
so updates still never traverse a hub.

**Enumeration and updates.** In fixed ID order store one eligible square-connected
set per root if any, and one small-component entry at its least ID if eligible
for caching. Maintain ordered ready roots and ready keys, component lists in ID
order and total mass per key. A root query enumerates all subsets containing it
of size ≤ r in its radius 2r nonhub ball, checking square connectivity via common
nonhub neighbors and actual boundary via adjacency lists. The same ball detects
whole components below the cache cutoff: reject a truncated exploration as soon
as the cutoff is reached. All scans cost O_r(1) regardless of hub degree because only nonhub lists are scanned. Initialize at every nonhub.
Pick the least ready root first, else the least ready key and its shortest qualifying mass
prefix. Before deleting U collect all roots within nonhub distance 2r+2 of U;
erase their old records and rebuild surviving ones after the entire deletion.
No other query can change: paths only disappear and any lost path or changed
adjacency inspected by a query was within this pre-deletion radius. Update key
totals and readiness on each erase/insert, not by scanning a key. At most O_r(|U|)
roots change per batch. With balanced trees and Σ|U| ≤ n this proves the time
bound, including failed queries and components split by deleting a bridge.

**Residual bound.** Suppose u nonhubs remain. Divide the hidden planar
graph on u + H₀ vertices into leaves as before (one if small). Temporarily set
aside hubs, all vertices appearing in multiple leaves, and both endpoints of every
remaining marked off-ground edge. Their total **leaf occurrences** are
O(H₀ + p + (u+H₀)/√r), since excess occurrences bound the number of duplicated
vertices. Each leaf's other vertices have all external neighbors in this set within
that leaf. They need not be connected; splitting them into components might count a
shared hub many times.

For the count, take components induced by the non-set-aside vertices in each leaf.
Group components sharing any **nonhub** boundary vertex inside that leaf,
taking transitive closure. Each group has size ≤ r and is connected in the square:
a shared nonhub boundary vertex gives a two-hop edge. Thus from any member all
others are within 2(r−1) nonhub hops and the root search includes it. Their total
nonhub boundary count is at most the set-aside leaf occurrences. For the hub count,
groups with at least one nonhub boundary but many hub neighbors require a separate
argument: if two groups used the same nonhub boundary vertex, their components
would be joined in the defining transitive closure. Interior and boundary are
disjoint by construction; different leaves use separate copies.
Contract each group **with its connecting nonhub boundary vertices in that leaf**
in the planar leaf graph. This is possible since every edge from an interior to
its boundary belongs to that leaf and is unmarked: an interior appears once and
cannot be an endpoint of a hidden edge. Delete all connector-to-hub edges first, retaining only actual interior-to-hub witnesses. Simplify parallel incidences.
Restrict to the bipartite incidence graph of a groups of hub degree ≥ 3 and b hub
copies. Planarity gives 3a ≤ edges ≤ 2(a+b), so edges ≤ 6b, even for empty sides.
Groups with ≤ 2 hub neighbors and nonempty nonhub boundary
charge those two to their own nonhub boundary.
The only groups left are whole
nonhub components touching ≤ 2 hubs: without a nonhub boundary no connector joined
two components and no observed edge can leave to another nonhub, even across
leaves. Thus these are actual whole components, not fragments with artificial keys.
Among these clean components there are O(1+H₀)
distinct keys globally: suppress the degree-two component nodes in the planar
incidence graph (contract the disjoint clean components in the global unmarked
graph, not the separate leaves) and simplify to bound the number of distinct pairs. Singletons and
the empty key add at most H₀+1. The batch rule bounds their total size by
O((1+H₀)√r/D); an empty key actually qualifies alone.

Thus at a stall, summing the failed boundary tests and adding back the excluded
nonhubs gives, with absolute constants,

    u ≤ O(p + (u+H₀)/√r) + O(√r/D) (H₀ + p + (u+H₀)/√r).

Choose D large, then r large. Absorb the u terms to obtain u = O(n/√r + p√r).
Keep the residual graph unchanged: by hidden planarity it has O(u+H₀+p) edges.
This gives precisely the edge budget needed above for n > constant times r p.
When u+H₀ ≤ r one leaf suffices with zero excess; if u=0 only hubs remain. Empty
keys cannot stall, so no additive √r term is needed even when H₀=0. This proves the lemma. For n above a sufficiently large multiple of rp, the excess is O(n/√r). The suppression invariant now gives the required shrinkage.

## 6. Stopping without a witness

Choose ρ = C/√r with C large enough for the applicable excess bound and independent of r. In A with p = 0 stop at n ≤ r and solve exactly, allowing elimination to exhaustion. In A with p > 0 stop at n ≤ max(r,√r p,√N); on active levels interrupt suppression at floor(ρn). The parent exceeds the threshold, so for large N the child retains at least a ρ/2 fraction. Thus the terminal size m is Θ_r(max(p,√N)) and the terminal graph has O_r(m) edges by planarity after deleting the marks.

In B and C there is no need to know p: **before every attempt**, including in the unbounded-degree
extension, count all edges e including ground. Stop on the current graph if e > 6n.
Otherwise attempt a level above max(r, √N); if suppression cannot reach
floor(ρ n), discard that level and use the terminal routine on the current input.
Failure certifies n = O(r p), which is precisely the scale at which the terminal
work is affordable. Otherwise interrupt suppression at the prescribed size. For
B/C the last accepted parent exceeds √N, so flooring gives m ≥ ρ√N/2 for large
N (immediate stop gives m=N). A size stop gives m ≤ max(r,√N), a failure gives
m = O_r(p), and a density stop gives m < p/2. Hence Ω_r(√N) ≤ m ≤ O_r(√N+p);
there is no assumed lower bound proportional to p.

**Why count edges?** In C, give every vertex a unit shunt, put a unit clique
on floor(N^(9/20)) vertices and leave the rest isolated off-ground. This satisfies
c = 1 and δ = 1/10 by marking all clique edges. For large N the clique consists
entirely of hubs under the hub rule. Isolates allow suppression down to Θ(√N)
unknowns while Θ(N^(9/10)) edges survive. Thus a vertex-only stop cannot justify sparse replay or terminal cost. Writing α = log t/log(1/ρ) for the repetition count t defined below, with fixed floor shrink, L levels to
that scale give t^L = Θ(N^(α/2)); even the last active level's repeated explicit
edge scans are superlinear for α > 1/5.

The density stop uses no advice: e ≤ 4n + p by hidden planarity, so e > 6n implies
n < p/2. Initially e ≤ 5N. Every accepted level starts with ≤ 6n edges and neither
subgraph selection nor suppression increases their count. At the next input of
size m = floor(ρ n) ≥ ρ n/2 there are therefore ≤ (12/ρ)m edges, even at the
first crossing. This fixes both costs: active replay is linear per call and every
terminal input has O_r(m) edges with Ω_r(√N) ≤ m ≤ O_r(√N + p). Check density
once in setup, not on each application. The same bound covers a discarded attempt.

## 7. A symmetric polynomial cycle

For eliminated F and survivors C₀ use the embedded fine relaxation J = diag(B_FF⁻¹,0),
interpolation P = [−B_FF⁻¹ B_{F,C₀}; I], restriction Pᵀ and coarse matrix A' = Pᵀ B P.
Store triangular sweeps, not dense P. Block factorization gives B⁻¹ = J + P A'⁻¹ Pᵀ.
With a recursively reset inverse Z', the additive correction W = J + P Z' Pᵀ lies
between ½ B⁻¹ and (3/2) B⁻¹. Thus A^(1/2) W A^(1/2) has spectrum in [a,b] =
[1/(2K),3/2]. For Chebyshev T_t set

    E(x) = T_t((b+a−2x)/(b−a)) / T_t((b+a)/(b−a)),    f(x) = (1−E(x))/x.
    Z = f(WA) W.

Choose the first t with denominator ≥ 2. Since acosh((b+a)/(b−a)) ≥ 2√(a/b),
t = O(√K). Congruence by A^(1/2) gives I − E(A^(1/2) W A^(1/2)), proving symmetry
and the reset bounds without commuting W and A. This takes t calls to W and t−1 calls to A by polynomial evaluation.

Since E(0) = 1, f is a polynomial of degree t−1. On [a,b] the numerator is at most one in absolute value. Thus the displayed congruence has eigenvalues in [1/2,3/2], giving the claimed bounds by induction from the terminal solve below. P is harmonic for B, not necessarily for A: this is an additive non-Galerkin cycle. The fine solve and both transfers use the recorded elimination sweeps. If no survivors remain, omit the coarse term.

Fix r so tρ < 1 (product O(r^(−1/8) log² r)). Nonterminal setup
is O(N log N); application sums O(tN) times the geometric series with ratio tρ.

**Terminal slack lemma (A/B/C).** For m positive survivors after L accepted levels,
m ≤ ρ^L N even with floors, hence t^L ≤ (N/m)^α, α = log t/log(1/ρ) < 1.
For η = min(δ,1/2), the stopping rules above give m = O_r(N^(1−η)). Thus

    t^L m^(1+o(1)) ≤ N^α m^(1−α+o(1)) ≤ O_r(N^(1−η(1−α)+o(1))).

For fixed r and δ the last o(1) eventually costs less than η(1−α)/2 in the
exponent. Build one chain; this even pays for repeating terminal preprocessing.
Bounded m needs only constant work per call. No uniformity as δ tends to zero.

## 8. The terminal operator

For a terminal input with m = Ω_r(√N) unknowns, O_r(m) edges and the spectral
bounds below, preprocessing and each forward or transposed call cost m^(1+o(1))
for fixed c and r. The output is a fixed symmetric map satisfying the reset bounds.

The initial pinned minimum eigenvalue is ≥ N^(−c−2) because each coordinate squared is at most N^(c+1) times the energy along its path to ground. The maximum is ≤ 2N^c by row dominance. Schur minimization preserves the lower
bound and the maximum increases by at most K per level (zero extension). There are O(log N) levels, so all
terminal conductances are polynomially bounded above, though some may be tiny.

Round every positive conductance **up** to a multiple of N^(−ceil(c)−6)/100;
write d for that step. Even the complete simple graph including ground has at most
m(m+1)/2 edges. Each incidence norm squared is ≤ 2, so the PSD perturbation has
norm ≤ m(m+1)d ≤ N^(−c−2)/50. Binary search uses O(log N)
comparisons per edge. Scale to integers. Both the ratio and the inverse normalized
gap are polynomial in m: subtract the value at ground from a degree-centered vector;
its weighted squared norm cannot decrease, then use the pinned lower bound divided
by maximum weighted degree. Supply min(1/(m+1), N^(−ceil(c)−2)/Dmax), with Dmax
measured after rounding but before scaling; normalized eigenvalues ignore scaling.

**Imported guarantee.** [Kyng, Meierhans & Probst Gutenberg, v1 §7](https://arxiv.org/html/2208.10959v1#S7),
Theorem 7.1 [5]: specialized to a connected bidirected graph with equal opposite weights (hence Eulerian) on v vertices with M arcs,
polynomially bounded weights, Laplacian L, degree matrix D, ε in (0,1), and a
supplied lower bound ≥ 1/poly(v) on the smallest positive eigenvalue of D^(−1/2)L D^(−1/2), for b in im L
Algorithm 9 deterministically returns x with ‖x−L⁺b‖_U ≤ ε ‖L⁺b‖_U in
M^(1+o(1)) log(1/ε) time, U = (L+Lᵀ)/2. Here use two opposite equal arcs per
rounded edge, v=m+1, M=O_r(m), U=L and ε=1/4.

The following circuit consequence
uses the algorithm, not just this per-load theorem: Lemmas 6.6 and 7.7 construct
the chain and normalized 1/10 approximate pseudoinverse; Lemma 7.2 gives a fixed linear map for fixed Richardson count with error raised to that count.

The initial steps of Algorithm 9 build the chain, recursive operator and fixed Richardson
schedule from graph, gap and tolerance alone. The final return applies degree scalings and
the implicit operator to the load. Freeze all choices. Lemma 7.8 bounds the entire
schedule, including preprocessing; the rounding pass costs O_r(m log m). Record
the linear arithmetic trace once, including all recursive calls: scalar times wire,
addition, copies and fixed projections. No convergence test reads a load. Reverse
the gates, initializing adjoints at zero and accumulating each output adjoint
times its fixed coefficient into each input. This transposes even shared wires,
using constant work per gate and linear storage in trace length. No basis solves.

Let R append the negative load sum at g. For the scaled full Laplacian L and its
approximate solve Q, use V = Rᵀ Q R / d: the integer graph is scaled by 1/d,
and Rᵀ takes differences to g. For every b the exact rounded inverse quadratic
form is (Rb)ᵀ L⁺ Rb / d. Cauchy in L-energy bounds the absolute quadratic error
by ‖L⁺Rb‖_L ‖(Q−L⁺)Rb‖_L / d, at most one quarter of that form. The average of
V and its transpose has the same quadratic form, so the symmetrized map
is between 3/4 and 5/4 times the rounded inverse. Since rounding costs ≤ 11/10,
this suffices for the reset invariant. This invokes an existing almost-linear, not
near-linear, theorem only at polynomially sublinear size. No finite precision claim.

This closes the induction for A, B and C. The imported bound is used only after a polynomial reduction in problem size. The fixed-circuit conclusion relies on the stated algorithm, not on treating an arbitrary accurate solver as linear.

## 9. Evidence and limitations

The accompanying Python diagnostics test a single level on paths, grids, weak cuts, irregular meshes and grids with two additional links. Each family has 9 and 36 unknowns. For each input we compare the original graph with a boosted forest and selected residual edges. All 20 diagnostic rows passed. The smaller cases use rational arithmetic; the larger cases check symmetric parts in binary64, not certified intervals.

The diagnostics use a maximum-weight forest, boost 16, one patch, a nine-step polynomial and a direct coarse inverse. They retain the greedy step for positive small τ instead of invoking the optional omission bound. They do not implement the full hierarchy, boundary partition or general terminal solver. On the 36-unknown weak cut the survivor count fell from 33 to 14, but dense terminal entries per application rose from 33² = 1,089 to 9 × 14² = 1,764. These are operation proxies, not timings.

The claim concerns an exact-arithmetic operator on a restricted class. It does not settle general Problem 2.3 [1], prove a single V-cycle bound, establish stability in floating point or demonstrate practical speed. Fixed-size enumeration can have prohibitive constants. The partition argument and the interface to the imported solver warrant expert scrutiny. No priority claim is made.

**Provenance.** AI agents developed the proposed argument, wrote the diagnostic code and prepared this note. Model-based critiques informed revisions. The reported computations are executions of that code, not a proof of the theorem. The human founder set the research direction and publication requirements. APORILUME is the project attribution; no independent human mathematical verification, peer review or formal proof is claimed.

## 10. References

[1] N. Amsel et al. [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/abs/2602.05394v3). §2.2, Problem 2.3.

[2] I. Koutis and G. L. Miller. [A linear work, O(n¹⁄⁶) time, parallel algorithm for solving planar Laplacians](https://www.cs.cmu.edu/~jkoutis/papers/planar.pdf). §§4–6.

[3] M. Elkin, Y. Emek, D. A. Spielman and S.-H. Teng. [Lower-Stretch Spanning Trees](https://doi.org/10.1137/050641661). SIAM Journal on Computing 38(2) (2008), 608–628.

[4] R. J. Lipton and R. E. Tarjan. [A Separator Theorem for Planar Graphs](https://doi.org/10.1137/0136016). SIAM Journal on Applied Mathematics 36 (1979), 177–189.

[5] R. Kyng, S. Meierhans and M. Probst Gutenberg. [Derandomizing Directed Random Walks in Almost-Linear Time](https://arxiv.org/abs/2208.10959v1). §7, Theorem 7.1, Algorithm 9 and Lemmas 7.2, 7.7–7.8.

[6] Y. T. Lee, R. Peng and D. A. Spielman. [Sparsified Cholesky Solvers for SDD linear systems](https://arxiv.org/abs/1506.08204).

[7] A. Jambulapati, V. Reis and K. Tian. [Linear-Sized Sparsifiers via Near-Linear Time Discrepancy Theory](https://arxiv.org/abs/2305.08434).

[8] AIM 040. [Uniformly effective algebraic multigrid for diagonally dominant systems](https://github.com/MColbrook/AIM/blob/main/problems/040-universal-algebraic-multigrid.md). Status review, 15 October 2026. Secondary source.

## 11. Recommended citation

APORILUME. Deterministic Algebraic Multigrid for Graphs with Sublinear Planar Edge Defects. Research Note 001, v0.1.0. https://aporilume.com/

[Versioned release and reproducibility files](https://github.com/tiqet/aporilume-research/releases/tag/v0.1.0) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for eligible text and original data · MIT for eligible code.
