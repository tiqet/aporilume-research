# Local packet forwarding on a directed line with a constant competitive ratio

APORILUME · Research Note 00006 · v0.1.0 · Unreviewed research note

Can each router keep the worst packet delay within a constant factor of an offline optimum without extra capacity or information from other routers? We give a deterministic local rule with maximum flow time strictly below ten times the optimum. The router uses only its own queue, a synchronized tick, its position, and each packet’s release time and destination. The algorithm does not know the optimum. The proof chooses a single time scale after the run and shows that the local decisions protected the right packets at that scale.

## 1. Model and contribution

A finite directed line has edges j from vertex j to j+1. A packet released at integral tick r at i must reach d>i. It is available immediately, moves at most one hop per tick, and reaches the next vertex one tick after transmission. Buffers are unbounded. Both schedules can send one packet per edge per tick. The objective is the maximum over packets of arrival time at destination minus release time. OPT denotes its offline minimum. At edge j write u=t−j for the row of tick t. Equal rows on consecutive edges give legal consecutive hops. The input is nonempty and finite.

Antoniadis et al. ask whether a constant is possible without extra speed.[1][3] Their §3 Theorem 1 supplies the stream/gap recursion and growth rates for earliest release; §§4–5 give guarantees with speed augmentation, including FTG cumulative dominance in Lemma 8. Section 8 also reports negative results for periodic EA/FTG, OPT-based and local/global age thresholds. These time- or state-dependent examples and our type-order theorem do not subsume each other.[1] Awerbuch, Azar and Fiat §4 already batch by a known delay bound to get three times the delay with double load, and discuss doubling.[4] The contribution here is to protect two successive release groups locally at an unknown analysis scale, including packets already forwarded early. Neither batching nor farthest-destination priority alone gives this argument.

Boyar et al. analyze a router-local rule, Greedy, which maximizes age plus remaining distance. They prove an exact ratio for one or two hops, conjecture a constant for arbitrary lengths, and give a general randomized lower bound of 4/3.[2] Section 3 adapts the earlier triangular construction: the initial simultaneous releases in the earliest-release example do not force Greedy to serve shorts first, whereas a diagonal offset and strict release lag do. Section 4 adds a stream alternative and oblivious repetition. Section 5 permits global release information, unlike the no-state-sharing model in the MFCS introduction.[2]

## 2. A local rule without advice

At each edge j with a nonempty queue at integer tick t, choose a waiting packet maximizing the tuple below. Only consecutive edge coordinates, synchronized time, original release r and terminal vertex d are used. No origin, workload estimate, advice, mutable packet state, history, router-state exchange, horizon or extra capacity. This is the information model claimed: the MFCS introduction rules out knowledge of other routers’ states, and its priority in §2 already uses age and remaining distance.[2] With local age and remaining distance, the stamp below is equivalently u minus their sum. We assume a common time and position convention, not anonymous unsynchronized routers.

    u = t − j,   a = r − d
    w = largest power of two ≥ 1 with floor(u/w) − floor(a/w) ≥ 3,
        or 0 if none
    priority = (w, −floor(a/w), d) if w>0, else (0, 0, d)

Use lexicographic maximum; ties arbitrary. True floor matters on negative rows. Passing to twice the width replaces both frame indices by their floored halves, so the gap cannot grow and eventually is at most one. Recompute at every tick; this is **not** a precommitted order. A qualifying width requires u−a≥2w+1, so a single packet’s scale takes O(log(2+u−a)) doubling steps. This does not bound the cost of maintaining the whole queue.

**Claim.** On every nonempty finite directed-line input in the unit-speed model, maximum flow is at most 5B−1 for every dyadic integer B≥F, where F is the offline optimum. In particular it is <10F. The result is a worst-case upper bound, not an optimal constant.

### 2.1 Why the analysis can pick a scale after the run

Rows are u=t−j, so one tick of travel is zero change of row. For this section only, cohort c is defined by c=floor(a/B) using **destination**, not origin. For a route from s to d its release row is a+(d−s), and flow is last transmission row minus a. The length is ≤F≤B. Thus all sources in c are ready strictly before frame c+2 (a frame n is rows [nB,(n+1)B)). Offline, every traversal occurs in frame c or c+1: its row is at least a and at most a+F. In particular every path has an offline prefix and a remaining suffix. The stamp intentionally precedes physical availability; it is not permission to transmit early.

Consider actual frame c+3. If all cohorts earlier than c−1 have finished, **every** available c−1 packet precedes **every** c packet, and both precede all later cohorts. Within c the farthest destination wins. Indeed their B-gaps are 4 and 3. At width 2B both gaps are at most 2, even across row zero, so both classes have largest qualifying width exactly B. Later cohorts have gap ≤2 at B and cannot qualify there or above. Thus each protected class has the desired order throughout this frame, regardless of earlier service at other widths. The choice of gap three isolates both classes: for gap two the older class can instead qualify one scale higher (u=4,a=1,B=1).

### 2.2 A prefix of the priority order cannot lose capacity

On one edge in this frame, consider the old class c−1 alone, or all old plus new c with destination ≥h. Local members have all been released before frame start. After the first row at most one member arrives per row, from the left. If every row sends a member there are B such sends; otherwise at the first nonmember or idle row no member is waiting, and every later member is transmitted upon arrival. Hence service during the frame equals min(B, members waiting at the start including first-row arrivals plus subsequent arrivals). This statement concerns the priority prefix, not individual destinations. A same-row arrival is usable because edge j acts one physical tick after j−1 in that row.

### 2.3 Simultaneous induction, including early service

Fix one optimal schedule. Induct over c from the first nonempty cohort, including intervening empty cohorts. At the start of frame c+3 assume all earlier than c−1 have finished and the number O of c−1 hops still due on **each** edge is no more than its offline c−1 suffix count O∗ there. Initially both are zero. Since O≤O∗≤B, the old class clears in this frame: induct from left to right, as every old packet still needing the edge is waiting or will arrive by the last row from its predecessor. Apply §2.2 to old alone. This reasoning does not require the router to know O.

Now sweep the same frame analytically from left to right. For every h>j, let N be the number of cohort-c packets with destination ≥h whose route contains j and that either start at j or crossed j−1 **by the end** of this frame (upstream origins only in the second term). Let E of them have already crossed j **before** the frame. All other N−E are available there at some point in the frame, including those waiting at the start. Applying §2.2 to the combined prefix and subtracting the O old transmissions gives exactly

    new threshold crossings through frame end
      = E + min(B, O + N − E) − O
      = E + min(B − O, N − E) ≥ min(B − O, N).

This inequality, not equality with a centralized plan, is essential. For each h the analogous offline candidate count N∗ through frame c is ≤N by the preceding edge's threshold inequality, since starts are identical and every upstream crossing counted at threshold h must continue. The comparator transmits at most min(B−O∗,N∗) such new packets through frame c. This proves threshold dominance on j, including the first edge where there is no upstream contribution. Taking h=j+1 and subtracting from total cohort demand on j proves the required residual inequality at the next frame. The old clearance establishes the other induction hypothesis.

Consequently cohort c clears by the end of frame c+4. Its last row is ≤(c+5)B−1 and a≥cB. Choosing B the least power of two at least F proves the bound. The algorithm never computes F or B.

### 2.4 Advised specialization and limits

For comparison, a fixed-width rule suffices with advice: with common integer B≥F and original source s, cohort by floor((r−s)/B), serve in frame c+1 only old c−1 then new c by farthest destination, deferring younger packets. All sources are ready and the same induction holds with E=0 and the service frame shifted two frames earlier and release-row stamps in place of destination stamps. Last row ≤(c+3)B−1; adding path length to row delay gives ≤4B−1. This advised version may idle. The scale-free rule does not idle and does not rely on that specialization.

## 3. A counterexample for Greedy

Let m≥1 be an integer. Put s_p=p(p+1)/2 for 0≤p≤m+2. Layer p=0,…,m consists of routers s_p+q, q=0,…,p. Include m+1 extra forwarding routers at the end so the last wave has the same route convention. Each origin i=s_p+q releases H one-hop packets at physical time i+iH and H long packets at i+iH+D. All long packets of that layer go to **vertex** s_{p+2}−1, i.e. through all the next layer except its last router. Maximum length D=2m+2; take integer H>2D. No terminal sends.

The offline schedule sends the long block from i along its entire route in diagonal rows [iH+D,(i+1)H+D), one packet per row. Send the one-hop block at i in rows [(i+1)H+D,(i+2)H+D). All intervals are half-open. No later origin uses that edge and every earlier long block finishes before its own long block starts. Thus maximum flow is ≤2H+D. If non-idling is required, advance a waiting packet’s later transmission to an idle tick, leaving all other hops fixed. This is feasible and cannot delay completion. Repeat until non-idling; the sum of transmission times strictly decreases.

### Proof of the Greedy lower bound

Use the MFCS model, §§1–3 [2]: unbounded buffers, simultaneous unit-capacity forwarding, arrival one tick later, maximum completion minus release, no speed advantage. There are k = s_{m+2}−1 active routers, numbered 0 through k−1. For **every** tie rule,

    Greedy / OPT ≥ (m+1)H / (2H+D).

Indeed at edge j and time j+u the score of a packet from i is
`j+u−r + (i+l−j) = u−((r−i)−l)`. Short keys are iH−1 and long keys lie in [iH,iH+D). Earlier origins win strictly, and locally shorts precede longs. Ties within a block do not affect its transmission times.

Induct on p. Write S = Hs_p. The last router of layer p forwards a consecutive wave of (p+1)H longs starting at S+(p+1)H. For p=0 it sends H shorts then H longs. For p>0 the previous wave occupies rows [S,S+pH) at the first router, and passes straight through all q<p by priority, **ending at** the vertex q=p without using its outgoing edge. Older waves have already terminated.

All q<p have their shorts ready by S+pH. From left to right each sends exactly H shorts in [S+pH,S+(p+1)H): no current-layer long can reach it earlier, since its predecessor is itself sending shorts or forwarding the previous wave. At q=p the shorts become available exactly at S+pH and the same interval applies. Now all local longs are ready. Induct again from left to right: router q forwards qH current-layer upstream longs without delay, then its own H. This proves the wave claim. At the first origin in layer m the last short therefore has flow (m+1)H. The offline certificate above gives the denominator (long flow at most H−1+D).

Taking H=3D gives a ratio Ω(√k), also Ω(D), Ω(OPT) and Ω(n^(1/3)) on this family since n=2Hs_{m+1} and D≤OPT≤7D. For any proposed constant choose m large then increase H to absorb any fixed additive allowance. The proved MFCS ratio 2−2^(1−k) for lengths at most two is unaffected.

## 4. A barrier for precommitted orders

At each router fix a strict total order of packet types (origin, destination, absolute release time), always serving the highest available type when nonempty. Identical copies are interchangeable. Allow arbitrary joint randomization of the orders **before** the input, depending on k. For every such policy there are fixed finite inputs with expected maximum flow divided by OPT at least Ω(√k) along the same sequence of k. This does not assume time-translation invariance or consistent orders across routers. The class does not include packet-specific random ranks, advance knowledge of input size or horizon, or rankings that react to the observed workload, local arrival history, current time or fresh random choices between distinct types; it does not exclude constant competitiveness for general online algorithms.

**Dichotomy at any absolute start τ.** Fix the orders. Set K=(m+2)(k+1), H=4K and t_i=τ+i+iH. Keep the routes and multiplicities of Section 3 but choose one integer release per block. Short releases are in [t_i,t_i+K) for q<p and fixed at t_i for q=p. Long releases are in [t_i+K,t_i+2K). All rows below are relative to τ.

For each variable block at i, ask for a release ranking it below **all** earlier-origin long types crossing edge i at every allowed release of those types. For a long block also require it below every allowed own short type. These are separate tests against fixed finite sets, not simultaneous constraints on the other choices.

* Wave case: if every test succeeds, pick the successful releases. At q<p the previous wave beats locals; shorts are ready by S+pH since q≤p−1. The last router has its fixed short release and sees no upstream current long before the end of the short interval. All longs are ready then, and upstream longs beat local longs. Thus the same induction works, including p=0. Maximum flow is at least (m+1)H−K. In the comparator replace D in the row offsets by 2K; this respects every release and gives flow at most 2H+2K since D≤H.
* Stream case: if a window [b,b+K) fails, let x be the **lowest** ranked required predecessor type at i. The set is nonempty and types are distinct, so every candidate in the failed window beats x. Inject just one x at its specified source and time. It reaches i unopposed at time a≤b: an earlier origin j arrives by τ+i+jH+2K−1, and an own short precedes the long window. Inject one local packet with the failed block's destination each tick in [a,b+K), including the prefix before b. Just before the injection at b exactly one packet remains at i, ranked no higher than x: at each prefix tick the worse of two stays. All K subsequent arrivals beat this survivor, so its flow is at least K. Offline send x immediately and every local one tick late, continuing without waits. They never collide downstream and flow is at most k+1.

**Oblivious input.** An order-dependent witness alone would not prove the randomized claim. Make two finite menus: all allowed wave choices, and all streams indexed by a variable block and any of its required predecessor types, whether or not its test fails. Both menus are independent of rankings and translate with τ. Let M be the larger cardinality. Reserve M trials at predetermined times spaced by more than both (i) maximum relative last release plus maximum total hop count over both menus and (ii) maximum relative completion time of the displayed comparators. Every work-conserving execution clears between trials (at least one hop per busy tick), as do the comparators.

Choose **one** fair mode for the entire input, then independently draw uniformly from that menu at each trial. For any fixed realization of the orders at least M/2 trials have a witness in the same mode. With probability at least (1−exp(−1/2))/2 we choose that mode and hit a witness, since each such draw succeeds with probability at least 1/M. OPT is bounded by the corresponding single-mode upper bound throughout, not a sum or a mixture of the two scales. Hence the expected ratio is at least

    (1−exp(−1/2))/2 · min{((m+1)H−K)/(2H+2K), K/(k+1)}.

The same lower bound holds with the mode upper bound in place of OPT. Average over orders, then fix an input attaining at least this mean over policy randomness. Since both mode upper bounds grow with m, even a fixed additive allowance divided by either upper bound vanishes. The menu may be enormous; no packet-count rate is asserted here.

## 5. Centralized online scheduling with no advice

Finite nonempty input, integral ticks, unbounded buffers, one packet per edge per tick, one tick per hop, arbitrary simultaneous releases on a directed line. Allow idling. The controller sees the release history of the whole line at each tick, including the current releases, and no future information. No speed augmentation. Write F for the offline optimum maximum completion minus release. With F supplied the bound improves to <4F. Neither number is claimed tight.

**Geometry.** We now switch from the destination stamp to the source-based release row. Edge j goes from j to j+1. A packet released at r from s to d>s has length l=d−s and release row a=r−s. Row u on edge j means physical tick j+u. Hop rows must be nondecreasing, the first at least a; a last row v gives flow v−a+l. Equal rows on a path mean one hop per tick, not simultaneous hops.

**Two-frame relaxation.** For a fixed integer B≥1, use frames [fB,(f+1)B) of rows, including negative f. Reject lengths exceeding B. Cohort f consists of releases with a in frame f. If F≤B, every hop has row in [a,a+B−l], hence each path splits into a prefix in f and a suffix in f+1, either possibly empty. Each edge has capacity B in a frame. Forget within-frame timing. Crucially, a prefix need not reach the destination.

**Planner.** At frame f, reserve every remaining suffix of f−1 on its entire remaining path. Reject if this exceeds B anywhere. Sweep edges left to right. At j take the cohort-f packets starting here and those selected at j−1 still needing j. Select as many as fit in unreserved capacity, farthest destination first, with stable input index ties. Cut every unselected candidate just before j: its entire residual path is due next frame. Process empty frames when needed to drain. This is not a priority rule on the router's physical queue.

**Dominance lemma.** Against any feasible split of the same input, on every edge and for every cohort the planner leaves at most the comparator's number of residual hops there. Induct on frames starting with no old work. Old reservations therefore fit and leave at least the comparator's capacity on every edge. Within this frame induct on edges: for each integer h>j count selected new packets on j with destination ≥h. Before selection this count among candidates dominates its comparator counterpart: take the same threshold on j−1 (all such packets continue), then add identical local starts. After selection the count is exactly the minimum of the candidate count and free capacity; the comparator cannot exceed either of its corresponding quantities. This proves all thresholds simultaneously. At h=j+1 subtract from the fixed cohort demand on j to obtain the residual inequality for the next frame. Packet identities need not agree. Thus rejection implies F>B, including on any subinput of a larger instance with optimum F.

**Physical cutoff.** For a phase with latest release R, also reject if any occupied edge-frame has unshifted physical start j+fB ≥ R+B. This too implies F>B. In a schedule of flow ≤B no such hop is possible (last transmission by R+B−1). A new hop there is impossible even in the relaxation since j+fB≤j+a=r+j−s≤R+B−1. For an old hop, dominance against that schedule gives zero remaining demand there. This check is needed only for the restart proof.

**Realization and causality.** In each frame the selected pieces are intervals of edges of depth at most B. Sweep from the left retaining colors of continuing intervals, assigning unused colors 0,…,B−1 to starts in a stable order determined from the left (old first by cut position and rejection order, new in selection order). No right endpoint of a *planned cut* is needed in advance. With shift z≥1, transmit color c at tick

    j + (f+z)B + c.

Colors prevent collisions. A piece has constant row; switching frames strictly increases the row. The shift respects releases. Flow is at most (z+2)B−1+l ≤ (z+3)B−1.

At j in f the decisions and colors depend only on cohorts g≤f from origins i≤j: induct first on frames then on edges, since suffix starts are already determined on their left and continuing colors are never changed. Every such release has physical time < i+(f+1)B ≤ j+(f+1)B. Thus recomputing on any accepted extension of a physical prefix cannot change a hop already executed, even when later arrivals belong to earlier diagonal frames downstream. Rejection tests are separate from choices and never change the last accepted plan. With B=F and z=1 this proves the advised claim. Even unit-hop rightward dissemination of all release records would suffice here, **if** an unbounded independent control channel were allowed, since r+j−i<j+(f+1)B.

**No advice.** Use z=3, B initially 1. Before transmitting at each release tick, try adding that entire tick to the current phase and recompute including the cutoff. On rejection freeze the previous accepted plan, including all its future transmissions. Double B and retry the new tick alone, doubling again as needed. Keep the new phase on the same absolute row grid. Every rejected subinput certifies B<F by restricting a global optimum, so every used width is <2F. Computation can use just the revealed jobs, visiting occupied frames and path edges, polynomial in the explicitly expanded routes and input bit lengths. A plan executes between arrivals without a horizon or end signal.

To see why restarts are safe, compare **any** earlier accepted phase of width B and last release R to a later one of width W≥2B starting at physical tick T>R. Fix j and let A=W floor((T−j)/W). Any later packet using j has a≥T−j, so its shifted transmission is at least j+A+3W. Any earlier occupied unshifted frame on j starts at

    j+fB < R+B < j+A+W+B.

Since A and W are multiples of B, fB≤A+W. Its shifted transmissions end strictly before j+A+W+4B ≤ j+A+3W. Thus even overlapping phases cannot double-book an edge. Combining causality and the per-phase bound gives flow ≤6B−1 <12F for every packet at its own scale.

## 6. Verification and limits

The theorem assumes unit hops, a single incoming link per nonsource vertex, unbounded buffers and a common convention for time and consecutive router coordinates. It does not cover anonymous or asynchronous routers, general topologies, average flow or network throughput. The constant is not claimed tight.

AI systems developed the mathematical arguments, performed internal checks and prepared this note. The founder set the research direction. APORILUME is the issuing project, not a human author. There is no independent human verification, peer review or formal certification. Priority remains unresolved. The upper bound does not establish a tight ratio or guarantee practical performance. Phase plans are provisional: irrevocability applies to executed hops only.

Reproduction with Python 3.14.4, standard library, assertions enabled, from the directory containing the diagnostic scripts:

    python3 -B -m unittest -v test_local_frames test_line test_reservation

The local rule passed 4,675 signed frame comparisons and 2,025 small service-count cases with negative controls. With one short packet and a two-hop packet injected at edge zero each tick from 0 to 31, the local rule sent the short at tick 2 versus tick 32 for pure farthest-to-go. Maximum flow was 3 for the local rule. On the triangular input m=6, H=42, maximum flow was 210 against a feasible offline upper bound of 98, not a certified optimum. Both tie directions gave these results. These examples do not measure sharpness.

The physical Greedy check covers m=1 through 12 at H=2D+1, 3D and 5D in two tie orders (72 runs), including all offline hop conflicts and last-router waves. For m=12 and H=78 the last short at the first final-layer router has flow 1014 against feasible 182. This is not an optimum computation. The static-order theorem is analytical; its large random menu is not simulated.

The reservation check compares both versions with exhaustive non-idling offline decisions on all 7,314 nonempty multisets of up to four packets on three edges at ticks 0–2. That grid alone never tests an already executed unadvised hop before a new arrival; a separate in-flight test checks replanning and restart. Without the physical cutoff, five packets (r,s,d)=(8,0,4) followed by (9,3,8) caused an edge-3 collision at tick 27 despite passing the grid. The corrected planner separates those transmissions. Neither finite check establishes the universal theorem.

## 7. References

[1] Antoniadis et al. Packet Forwarding Algorithms in a Line Network. LATIN 2014, §§2–5, 8. https://people.cs.pitt.edu/~mnugent/papers/latin14.pdf

[2] Boyar et al. Forwarding Packets Greedily on the Line. MFCS 2026, §§1–3 and conclusion. DOI: 10.4230/LIPIcs.MFCS.2026.42. https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.42/LIPIcs.MFCS.2026.42.html

[3] Nugent. Open Problems for Packet Forwarding Algorithms in a Line Network. Fields Institute slides. https://www.fields.utoronto.ca/programs/scientific/13-14/netdesign/presentations/rump-mon/nugent.pdf

[4] Awerbuch, Azar and Fiat. Packet Routing via Min-Cost Circuit Routing, §4. https://www.math.tau.ac.il/~azar/packet.pdf

## Citation and reuse

APORILUME (2026). Local packet forwarding on a directed line with a constant competitive ratio. Research Note 00006, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.1.0

https://aporilume.com/ · CC BY 4.0 for eligible text and original data; MIT for eligible code.
