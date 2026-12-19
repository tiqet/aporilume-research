# Local packet forwarding on a directed line: competitive guarantees and limits of local information

APORILUME · Research Note 00006 · v0.2.0 · Unreviewed research note · December 2026

For unit packets, a router can keep the worst delay below eight times the offline optimum without extra capacity or messages from other routers. The same information is not enough when one packet can occupy a link for several consecutive ticks. For atomic packets of sizes 1, P and P+1, every arrival-local policy has a worst-case expected ratio to optimum at least proportional to line length k. Some fixed input forces this even with deliberate waiting, shared random bits and knowledge of the optimum. P grows with k; this is not a fixed-MTU result. The proof charges either time lost to incompatible transmission phases or work left behind by idle ticks.

**What changed.** Sections 1–6 retain the results of “Local packet forwarding on a directed line with a constant competitive ratio” (v0.1.0, https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.1.0). Section 7 improves the local bound by changing the protection threshold; §8 shows why requiring no loss against Greedy on every input is too strong. Sections 9–10 separate unit forwarding from atomic transmission. Section 11 evaluates queue representations, not deployment readiness. All scientific claims are candidates for critical review.

## 1. Model and contribution

A finite directed line has edges j from vertex j to j+1. A packet released at integral tick r at i must reach d>i. It is available immediately, moves at most one hop per tick, and reaches the next vertex one tick after transmission. Buffers are unbounded. Both schedules can send one packet per edge per tick. The objective is the maximum over packets of arrival time at destination minus release time. OPT denotes its offline minimum. At edge j write u=t−j for the row of tick t. Equal rows on consecutive edges give legal consecutive hops. The input is nonempty and finite.

Antoniadis et al. ask whether a constant is possible without extra speed.[1][5] Their §3 Theorem 1 supplies the stream/gap recursion and growth rates for earliest release; §§4–5 give guarantees with speed augmentation (Theorem 7: FTG at speed 1+ε is 3/ε-competitive for ε>0), including FTG cumulative dominance in Lemma 8. Section 8 also reports negative results for periodic EA/FTG, OPT-based and local/global age thresholds. These time- or state-dependent examples and our type-order theorem do not subsume each other.[1] Awerbuch, Azar and Fiat §4 already batch by a known delay bound to get three times the delay with double load, and discuss doubling.[6] The contribution here is to protect two successive release groups locally at an unknown analysis scale, including packets already forwarded early. Neither batching nor farthest-destination priority alone gives this argument.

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

## 6. Verification and limits of the original results

The theorem assumes unit hops, a single incoming link per nonsource vertex, unbounded buffers and a common convention for time and consecutive router coordinates. It does not cover anonymous or asynchronous routers, general topologies, average flow or network throughput. The constant is not claimed tight.

The upper bound does not establish a tight ratio or guarantee practical performance. Phase plans are provisional: irrevocability applies to executed hops only.

Reproduction with Python 3.14.4, standard library, assertions enabled, from the directory containing the diagnostic scripts:

    python3 -B -m unittest -v test_local_frames test_line test_reservation

The local rule passed 4,675 signed frame comparisons and 2,025 small service-count cases with negative controls. With one short packet and a two-hop packet injected at edge zero each tick from 0 to 31, the local rule sent the short at tick 2 versus tick 32 for pure farthest-to-go. Maximum flow was 3 for the local rule. On the triangular input m=6, H=42, maximum flow was 210 against a feasible offline upper bound of 98, not a certified optimum. Both tie directions gave these results. These examples do not measure sharpness.

The physical Greedy check covers m=1 through 12 at H=2D+1, 3D and 5D in two tie orders (72 runs), including all offline hop conflicts and last-router waves. For m=12 and H=78 the last short at the first final-layer router has flow 1014 against feasible 182. This is not an optimum computation. The static-order theorem is analytical; its large random menu is not simulated.

The reservation check compares both versions with exhaustive non-idling offline decisions on all 7,314 nonempty multisets of up to four packets on three edges at ticks 0–2. That grid alone never tests an already executed unadvised hop before a new arrival; a separate in-flight test checks replanning and restart. Without the physical cutoff, five packets (r,s,d)=(8,0,4) followed by (9,3,8) caused an edge-3 collision at tick 27 despite passing the grid. The corrected planner separates those transmissions. Neither finite check establishes the universal theorem.

## 7. Threshold-two Guard: a local bound below eight

Return to the synchronized unit-hop model and the destination stamp a=r−d of §2. At edge j and tick t the row is u=t−j. Greedy maximizes age plus remaining distance, u−a, so it minimizes a. Guard changes this choice only at a particular frame separation. Unlike the rule in §2, it allows the older of two protected cohorts to qualify at a coarser scale.

**Rule.** At every nonempty dispatch let g be a Greedy winner, m its stamp, and define the gap at each dyadic width w=1,2,4,… by

    Δ(w) = floor(u/w) − floor(m/w).

Let W be the largest such width with Δ(W)≥2. If there is none, or if Δ(W)>2, send g. Only when Δ(W)=2, send a packet of greatest destination among those with floor(a/W)=floor(m/W), breaking ties by Greedy and then by the same tie order used for g. Recompute at every dispatch. The base rule needs no history beyond the queue. Use mathematical floors even for negative indices: doubling w replaces both indices by their floored halves, so a nonnegative gap cannot increase and eventually is at most one.

**Theorem.** Let F=OPT and let B be the least power of two at least F. Guard, with or without the certificates below, has maximum flow at most 4B−1<8F. The routers need neither F nor B.

**Proof.** Hop rows are nondecreasing. A packet from s to d has length l=d−s≤F, first possible row r−s=a+l and flow v−a if its last transmission has row v. Fix an optimal schedule. Every hop in it lies in [a+l,a+F]. For cohort c=floor(a/B), all offline hops therefore lie in frames c and c+1, where frame n comprises rows [nB,(n+1)B). Every local release of cohort c is ready strictly before frame c+2 because a+l≤(c+2)B−1.

Consider frame f=c+2. Call cohort c−1 old and cohort c new. Suppose all cohorts before the old one have finished by the start of this frame in row order. Whenever an old packet is waiting, the minimum stamp has B-gap three. For odd f the gap at 2B is one, so W=B and Greedy sends old. For even f the gap at 2B is two and at 4B is one: the indices at 2B differ by exactly two, which halves to one. Thus W=2B, but the winning coarse cohort contains only B-cohorts f−4 and f−3. The former has finished and the latter is precisely the old cohort. Even the farthest choice sends old. If no old packet is waiting but a new one is, the B-gap is two and the 2B-gap one. Now W=B and a farthest new packet wins. This argument applies afresh in every row, including after a late old arrival.

On edge j consider either the old packets alone or all old packets together with the new packets of destination at least h, for any integer h>j. Each set has priority whenever a member waits. All its local releases precede the frame, and at most one member can arrive from the left per row. If any row fails to serve the set, its queue is empty at that decision, and every subsequent arrival in the set is served immediately. Otherwise all B rows serve it. Thus the number served is the minimum of B and the number waiting at frame start plus arrivals through frame end, counting first-row arrivals once. An upstream transmission in the last row is usable in that same row because the next edge acts one physical tick later.

Induct over c from the first occupied cohort, including empty cohorts through the drain. Besides the clearance assumption above, maintain on each edge that the number O of old hops still due at frame start is at most O∗, the number of old hops there in offline frame c. Both counts are initially zero. Since O≤O∗≤B, all old hops clear in frame f: sweep from left to right, using the preceding edge's clearance to ensure that every outstanding old packet needing this edge is waiting or reaches it by the last row. Apply the service count to old alone.

For the new cohort compare cumulative crossings through actual frame f with those through offline frame c. Sweep edges from left to right, proving the comparison for every destination threshold h>j. Let N count new packets of destination at least h starting at j or coming from upstream across j−1 by the end of f. Let E of these have crossed j before f. Exactly N−E are waiting or arrive for service on j in f. Applying the combined service count and removing the O old transmissions gives the cumulative new count at threshold h:

    E + min(B, O + N − E) − O
      = E + min(B − O, N − E) ≥ min(B − O, N).

The analogous offline candidate count N∗ through c is at most N: local starts are identical, and the preceding edge's cumulative inequality at the same h counts only packets that continue across j. At the first edge there is no upstream term. Offline, no new hop precedes c and O∗ slots in c serve old, so at most min(B−O∗,N∗) new packets at this threshold have crossed. This proves the comparison without identifying the packets chosen by the two schedules. It uses the farthest-destination cumulative comparison of [1] with explicit credit for early crossings as in §2.

At h=j+1, subtract the cumulative counts from the common total number of new hops required on j. The actual residual is at most the offline suffix in c+1, exactly the next induction hypothesis. Old clearance supplies the other hypothesis. Thus cohort c clears as old by the end of frame c+3. Its last row is at most (c+4)B−1 and its stamp at least cB, proving the bound since B<2F.

**Optional local certificate.** Any locally certified integer 1≤L≤F gives a safe shortcut. Let B₀ be the least power of two at least L. If Δ(B₀)<2, send g without searching for an override. Indeed B₀≤B, so Δ(B)<2 and neither protected case above is possible. At all other decisions apply the rule unchanged. The shortcut may change unprotected decisions; the proof did not prescribe them.

One implementation starts L at one on each edge and retains the historical maximum of L, observed remaining lengths d−j and counts of distinct packets with an identical stamp on that edge. The length bound follows from d−j≤l. Each packet using j needs a distinct offline row there, at least r−j=a+(d−j)≥a+1 and at most a+F. Thus at most F packets can share one stamp on that edge, even if observed in disjoint busy periods.

For any positive number M of slots, index by a modulo M and store the full signed stamp and count. On the first enqueue of a packet at this edge, increment a matching count; on an empty slot or mismatch replace the entry by (a,1). Eviction can lose evidence but never combines different stamps or lowers the historical maximum. This requires exactly one notification per packet per visited edge, not one per inspection or retry. Distinct packets with identical metadata count separately. Tags must not alias and counters must not wrap. One slot suffices for soundness, and retaining only the maximum remaining length also suffices. None of this state is required by the base theorem.

**On-demand Hall certificate.** During a proposed override at width W, take any nonempty subset S of distinct packets waiting on j. With a_i=r_i−d_i define

    H(S) = |S| − 1 + min_{i∈S}(r_i−j) − max_{i∈S} a_i.

Their distinct offline rows all lie between the displayed minimum and max_{i∈S} a_i + F inclusive, so H(S)≤F. Use original releases, not actual queue arrival times, which an offline schedule need not respect. If H(S)>W, return g immediately: W<F≤B, whereas every protected choice has W=B or W=2B. The subset may depend on the scan. A running count, minimum and maximum over distinct visited packets suffice. Do not accumulate packet counts across scans; a waiting packet could recur. One may retain the maximum of the resulting valid bounds.

For a fixed nonempty queue the maximum of H(S) over its nonempty subsets is exactly the least integer trial bound Y admitting distinct rows on this edge alone in the intervals [r_i−j,a_i+Y]. Necessity follows by the same count. Conversely, if all H(S)≤Y, singleton inequalities make every interval nonempty. For any subfamily partition its union into maximal runs of consecutive integers. Each interval lies in one run. For the set S of packets in a run its cardinality in rows is

    max_{i∈S} a_i + Y − min_{i∈S}(r_i−j) + 1 ≥ |S|.

Summing over runs gives at least as many available rows as packets in every subfamily. Hall's theorem [3] supplies distinct representatives. This relaxation omits other edges and hop precedence; it does not compute the line optimum. The veto need not maximize H or solve a matching problem.

## 8. Why local policies cannot always match Greedy

Write G(I) for Greedy's maximum flow on input I and A(I) for a competing policy's maximum flow, infinite if a packet never completes. Weak pointwise dominance means E[A(I)]≤G(I) on every fixed input, with expectation over the policy's randomness. This does not require strict improvement anywhere.

**Information condition.** A policy is source-cut invariant if deleting all packets originating strictly to the right of any edge j leaves unchanged the joint distribution of the departure transcript on all edges through j, including packet identities and transmission times. Keep the same line, coordinates and surviving packet identifiers. Causal local policies with unbounded buffers and no downstream signals, backpressure or advice about deleted traffic have this property. Couple their random tapes, including shared coins, and induct on physical ticks: local releases and preceding upstream transmissions agree throughout the retained prefix, so its decisions agree. The condition even permits access to the entire upstream release history. It need not hold for a controller observing releases everywhere.

**Theorem.** For any source-cut invariant policy satisfying weak pointwise dominance, and integers m≥1 and H≥D=2m+2, there is a fixed input on k=s_{m+2}−1 edges, where s_p=p(p+1)/2, with

    E[A] / OPT ≥ (m+1)H / (3H+D).

This is Ω(√k) along the family. Unlike §4, the theorem allows adaptive choices and deliberate idling but imposes a comparison with Greedy. It is not an unconditional lower bound on local competitiveness or a centralized impossibility. All Greedy costs used below hold for every tie resolution.

**Construction.** Use the triangular geometry of §3, adapted from [1], but change the seed and release rows. At edge zero release H seed packets to vertex 2 at tick zero. For p=1,…,m, layer p has origins j=s_p+q for q=0,…,p. Set

    S_p = (s_p−1)H,    L_p = (p+1)H,    T_p = S_p+L_p = S_{p+1}.

Within this layer abbreviate S=S_p, T=T_p and put b=S+qH=(j−1)H. At j release H one-hop shorts in row b and H longs to vertex d=s_{p+2}−1 in row b+H−1+l, where l=d−j≤D. A release in row u means tick j+u. Short and long stamps are respectively b−1 and b+H−1. There are no other sources. The cut at (p,q) retains origins through j, not just paths ending there. The full input and every cut are fixed independently of the coins.

**Offline bound.** For n=0,…,H−1 assign copy n of each block a constant row on its entire route: n for seeds, b+H+D+n for regular longs and b+2H+D+n for shorts. These rows respect release because l≤D. Seed rows precede all regular long blocks, whose starting rows increase by H per successive origin. At a short's edge only long blocks from that origin or earlier can interfere, and they have all ended before the short block begins. The maximum flows of seeds, regular longs and shorts are H+1, H+D and 3H+D respectively, by subtracting stamps from last rows. Restriction gives OPT≤3H+D on every cut as well as on the full input, not a claim of optimality.

**Greedy cut lemma.** On the cut at (p,q), G=L_p, including q=p. To prove this, process complete layers and then the retained part of the last layer. Seeds leave edge zero in [0,H). At the first edge of layer p the preceding layer supplies pH longs in [S,S+pH), in origin order, with seeds playing this role for p=1. These packets use the first p edges of the layer and terminate at vertex s_p+p, not on its outgoing edge. Older traffic has ended.

At each retained position q<p the previous wave and local shorts together fill [S,T). At q=0 the first (p−1)H previous packets have stamps strictly below S−1 and pass immediately. The last H have stamp S−1, except that seeds have stamp −2 and strict priority. In the tied case the last block and the H ready shorts may interleave arbitrarily: the shorts alone cover the H incoming rows if needed, and the remaining work fills the next H rows. Local longs have lower priority.

Induct to the right for 0<q<p. The first (p−1)H previous packets still pass immediately. The remaining H reach this edge in the final 2H rows of [S,T), at most one per row, and now strictly precede the local shorts. All H shorts are ready by S+(p−1)H, so each row without such an arrival serves a short. No current-layer long arrives from the left before T, by the same induction, and local longs lose to this entire set. At q=p, if retained, the previous wave has terminated and only the shorts use [T−H,T); nothing uses this edge earlier.

Starting at T, position q sends qH upstream current-layer longs immediately in origin order, then its own H. Indeed the upstream blocks have strictly earlier stamps, and the local release b+H−1+l is at most T+qH since l−1≤pH. This proves the claim from left to right, beginning at q=0. The final edge of a complete layer therefore supplies the asserted next wave. Beyond the cut, there are no further sources: the output stream proceeds without waiting since each edge has only one incoming link.

The last copy sent from its own long block at q uses row T+(q+1)H−1 there, giving flow L_p if it proceeds without waiting, as it does at the cut. In a subsequent retained layer the first (p−1)H previous longs do not wait there, and the last previous block, unless it is the seed, has stamp S−1 and leaves the retained part by T−1. Seeds finish by row H−1. Local shorts finish by T−1 with stamp at least S−1. Thus any added waiting in a layer respects its L_p bound, earlier layers have smaller bounds, and the cut's last own long attains L_p. This proves the lemma.

**Capacity at a cut.** Fix p and q<p. In one execution on that cut write A_q for the cost. Let e_p count previous-layer longs crossing edge s_p−1 before row S, and x_q count own longs from j crossing j before T. In particular e₁=0. Assume finite cost; the lower bounds on cost are automatic otherwise.

At j consider the pH previous longs, qH earlier current-layer longs and H local shorts. Each needs j and has stamp at most b−1. At most e_p of these transmissions can precede S: previous longs must first cross s_p−1 and hop rows cannot decrease, while current-layer releases start no earlier than S. At least (p+q+1)H−e_p transmissions must therefore fit in [S,b+A_q), since even the last hop of each packet has row at most b−1+A_q. This interval has qH+A_q rows, giving A_q≥L_p−e_p.

To count the x_q disjoint own-long sends as well, use the larger interval [S,b+max(A_q,L_p)). Their releases follow S and its right endpoint is at least b+L_p=T+qH. Thus it covers all x_q sends and all the preceding required transmissions at or after S. Capacity gives

    (p+q+1)H − e_p + x_q ≤ qH + max(A_q,L_p),
    x_q ≤ e_p + max(0,A_q−L_p).

Since A_q≥L_p−e_p, the negative part of A_q−L_p is at most e_p. Consequently max(0,A_q−L_p)≤A_q−L_p+e_p, and hence

    A_q ≥ L_p + x_q − 2e_p.

The stronger inequality with only one e_p subtracted is false. The deadline b+A_q can exclude own-long sends before T, while stopping at T can exclude required transmissions when q>0. For example, with m=4, H=10 and cut (4,0), the base rule of §7 gives A_q=48, e_p=x_q=10 and L_p=50 when ties favor earlier input identifiers (seed first, then origins in increasing order, shorts before longs). The one-subtraction bound would demand 50.

**Transfer to the full input.** For each cut the pair (e_p,x_q) has the same law as on the full input by joint source-cut invariance. The cost A_q need not transfer. Taking expectations in the linear inequality on the cut and using E[A_q]≤G=L_p gives, on the full input,

    E[x_q] ≤ 2 E[e_p]    for q<p.

This step does not interchange expectation and positive part. At q=p the own-long release is T−1+l>T, so x_p=0. For p<m every current-layer long counted in e_{p+1} crossed its own edge before T=S_{p+1}. Nondecreasing rows therefore give, on the full input,

    e_{p+1} ≤ sum_{q=0}^{p−1} x_q.

Starting at e₁=0 yields E[e_m]=0 by induction. At the first edge of the final layer the protected count alone gives A≥L_m−e_m on the full input, regardless of downstream traffic. Hence E[A]≥(m+1)H. Dividing by the offline upper bound proves the theorem. Since H≥D the ratio is at least (m+1)/4, and k grows quadratically in m. Even a fixed additive allowance z in E[A]≤C OPT+z cannot suffice: fix m with m+1>3C and increase H until (m+1−3C)H>CD+z.

## 9. When a packet occupies several ticks

Change the model, not the route metric. The k edges are numbered 0 through k−1. A packet of size p (a positive integer independent of its hop count) starting at integer tick t occupies the edge throughout [t,t+p) and arrives at the next vertex at t+p. Releases are integral. Both schedules have unit rate, unbounded buffers and no preemption, overlap on an edge, extra propagation or losses. The offline comparator may wait. Write A for the maximum, over original packets, of destination completion minus release. This is not a service-curve or traffic-contract guarantee.[7][8] Scheduling a job on one of several related machines does not require these successive hops; minimizing total flow is also a different objective.[9][10]

**Compulsory service.** A non-idling edge must start some available packet whenever free. For k,P≥3 release one size-one packet from vertex 0 to k at 0 and one single-hop size-P job on each edge 1≤j<k at (j−1)P. Under compulsory service each local job starts alone at (j−1)P: the probe arrives at (j−1)P+1 and leaves at jP+1, inductively from edge 1. Thus A=(k−1)P+1 even with foresight. Offline the probe takes at least k; on edge 1 big-first forces probe completion ≥P+k−1, small-first forces big completion ≥P+2. Send the probe straight, starting the first big job at 2 and the rest at release since (j−1)P≥j+1 for j≥2. Hence OPT=max(k,P+2), a gap Ω(min(k,P)) only against an idling comparator. This example alone cannot rule out waiting.

With free source fragmentation into p independent unit cells (same route and release, stable distinct IDs, immediate forwarding, destination-only reassembly), maximum packet flow equals maximum cell flow. Expand each atomic hop into consecutive cell sends; every cell is present by the next original hop start. Thus the threshold-two Guard bound (§7) yields A_cell < 8 F_cell ≤ 8 OPT_atomic where F_cell optimizes over cell schedules. Neither this corollary nor classical blocking is claimed as new. No inference for headers, propagation, asynchronous clocks, hop reassembly or real frame preemption.

## 10. A lower bound even with deliberate local waiting

**Information.** Each router sees its own injections and completed arrivals, including sizes and arbitrary packet metadata on arrival. It may keep arbitrary history, use a common clock, know its index and the topology, and deliberately idle. There is no advance observation of upstream activity or in-flight packets, backpressure, signaling, shared mutable state or observation of another router’s random-tape accesses. Joint random tapes are independent of the input. This class is narrower than source-cut invariance: upstream notifications can respect the cut but violate arrival locality.

**Theorem.** Take integers m≥1, k=2m+1, P≥4m and Q=P+1. For every arrival-local randomized policy some **fixed** input has E[A]/OPT ≥ mP/(16Q), hence Ω(k). Only sizes 1, P and Q occur. We may give every router the family, background calendar and exact optimum, but not information revealing the realized probe release downstream before arrival. IDs of local jobs are fixed across inputs.

**Construction.** Reset notation: L=PQ and B=mP, not a dyadic scale. Set H=4BL. On each edge j=1,…,2m, release a single-hop job of size p every p ticks beginning at 0 and ending strictly before H; p=P on odd edges and Q on even edges. Edge 0 has no background. A single size-one probe goes from 0 to k. Choose one of the 2B successive blocks of length 2L starting at 0 uniformly, then choose its release R uniformly among the first L ticks in that block. To make OPT identical, append two simultaneous size-Q single-hop jobs at the last edge at H+2Q. Offline, send the probe straight at z=R+j on edge j. For j≥1, put h=z mod p and start each local job released at np at np+h, adding one tick if np+h≥z. Since z<H and z is a shifted start, this opens exactly the required slot without overlaps, even for the first job. Local flows are ≤2p; background finishes by H+Q. The probe takes k≤2Q. The appended pair takes 2Q and forces OPT=2Q.

**Cost of changing phase.** Fix all random tapes. Let T=2BL. For every late R≥T, edges 1,…,2m have the same execution before T: no traffic between them except the probe. For earlier R, each such edge agrees with this reference strictly before its own probe arrival or T, whichever comes first. This uses actual arrival, not a requirement that future reservations be irrevocable.

Pair edges (1,2),…,(2m−1,2m). In each of the first B blocks mark a pair dirty if either edge has even one idle reference tick. Let J count dirty pair-blocks. Some edge idles at least J/(2m) ticks before T. Exactly T units were released there strictly before T, since both periods divide T. At least that much idle time remains as unfinished work at T, including any residual service. For every late release, clearing those jobs therefore forces A≥J/(2m). Noncompletion costs infinity.

**Cost of keeping phase.** In an early block [S,S+2L), each clean pair has continuous reference service, so job boundaries follow fixed phases a mod P and b mod Q, allowing jobs straddling block ends. For R in its first L ticks define

    x0 = R + ((a−R) mod P),    δ = (b−x0−1) mod Q,
    w = δ if δ ≤ P−m, otherwise 0.

Use nonnegative remainders. We claim A dominates the sum of w over clean pairs in this block. If A≥mP this follows immediately. Otherwise the entire probe traversal lies in this block since mP<L. Let τ be its arrival at the first edge of a clean pair and x the first reference boundary at or after τ. Nonpreemption and identical prior actions imply the actual start is at least x, **not** necessarily on phase. Thus R≤x<R+mP and x=x0+nP for 0≤n≤m. At the second edge arrival is at least x+1. Rounding up to its next reference boundary is monotone, so even if the first edge waits off phase, completion at the second edge is at least

    x + 2 + ((b−x−1) mod Q) = x + 2 + ((δ+n) mod Q).

These boundaries exist within the block because actual service finishes there. For retained δ we have δ+n≤P<Q. Elapsed time since τ is therefore at least w, and these elapsed intervals are disjoint across pairs. This also explains why using the full untruncated residue or charging only second-edge waiting would be unsafe.

For fixed R mod P, the Q possible R advance x0 by P, visiting every residue modulo Q once. Thus mean w is (P−m)(P−m+1)/(2Q) ≥ P/4 for P≥4m. This averages over **all** early offsets, without conditioning on a fast traversal. Averaging over blocks and both halves gives

    E_R[A] ≥ (m−J/B)P/8 + J/(4m) ≥ mP/8,    B=mP.

The distribution never depended on the tapes. Average over those tapes and select one R attaining at least the mean in expectation. Taking m large and then P arbitrarily large defeats even an additive allowance depending on k alone.

**Boundary.** The proof does not cover immediate upstream release broadcasts, centralized online decisions, or all source-cut-invariant rules. Indeed, if R is broadcast at release, on this family start locals immediately until R, let current service finish, then leave room for the probe starting on edge zero at R+Q and moving straight. Each downstream edge can resume queued work immediately after its probe slot; the pause costs at most Q+k ticks per edge. This gives O(Q), not a general upper bound. Equal periods can align; the construction needs growing sizes and does not settle a fixed size cap or augmented capacity. No matching upper bound follows.

## 11. Engineering appendix: exact queue selection and measured costs

Open Run reduced the CPU cost of implementing a protected policy on deep synthetic queues. It did not improve that policy’s packet choices, beat optimized Greedy on the wave workloads or establish an end-to-end benefit. Three separate tests explain the distinction: changing the policy’s certificate, changing only the queue representation and forwarding actual bytes over local sockets.

### Policies and clocks

The ordinary workload combined cyclic bursts and periodic bulk traffic on eleven links. The four regimes crossed bulk periods of 56 or 64 ticks with exact clocks or fixed local offsets from −6 to 6 ticks. Stress inputs paired an overlapping wave of short and long routes with a stream control, using either fixed or mixed packet sizes. In the queue simulations a link became free after serialization; propagation, when present, delayed arrival separately.

For destination d, let x be the original release tick plus the source clock offset minus 24d. Greedy minimizes K = (x, immutable packet ID) lexicographically. At edge j the guarded rules use stamp ⌊x/24⌋ and row ⌊local tick/24⌋ − j, with mathematical floors even for negative values. GuardP is the earlier gap-three Guard with a shortcut: if the Greedy winner reaches the greatest destination seen so far at this edge, no eligible packet can beat it. Peak uses threshold two and the historical maximum remaining hop count. C1 and C8 also maintain one or eight exact-tag slots respectively, updating once per first arrival at each edge, never on a retry. The threshold-two theorem requires none of these counters. Slot rounding, mixed serialization times and clock offsets make these implementations heuristics outside the synchronized unit model; their computed bounds need not certify the physical optimum.

### The cost of avoiding a search

In a Python replay of 16 ordinary inputs, both C8 and C1 agreed with Greedy on all 495,300 dispatches per policy. C8 skipped all 18,517 scale searches left after the fast paths; C1 skipped all but one. But every enqueue still incurred maintenance, including 345,079 and 393,934 tag replacements respectively. Pooled process CPU per hop was 557.9 ns for Greedy, 691.9 for GuardP, 829.2 for C8, 788.7 for C1 and 616.1 for Peak. These are sums of per-trace medians over three rotated passes divided by total hops. C8 and C1 cost 19.85% and 14.00% more CPU than GuardP. Peak’s median paired maximum flow time was 1.103–1.159 times Greedy’s across regimes. No candidate met the joint requirement of ordinary maximum and 99th-percentile ratios at most 1.05 in every regime, unchanged loss and no goodput reduction, at least 10% lower worst maximum in each stress pair and at least 10% lower CPU and elapsed cost than both gap-three implementations in every ordinary regime.

The stress advantage was real on those inputs. At wave parameter m = 9, taking the worse maximum flow time in ticks across wave and stream, the fixed and mixed results respectively were 15,816 and 7,276 for Greedy, 9,408 and 5,302 for GuardP, 9,024 and 5,049 for both tagged policies, and 8,376 and 4,758 for Peak. The improvements over Greedy do not imply ordinary noninferiority.

A separate exploratory replay tested the on-demand Hall veto on the same inputs. Starting with Peak, Veto accumulated the count and interval endpoints over distinct eligible packets visited in the current search, including the root, and returned Greedy as soon as H(S) > W. Memo also retained the largest bound for later scale skips, never the packet count across searches. In the unit model this is safe because H(S) ≤ F and a required override has width at least F. Exactness of the maximum over subsets concerns the single-edge relaxation only; the scan need not attain that maximum.

Veto and Memo made 45 and 23 immediate vetoes and visited 16,202 and 9,048 ordinary nonroot nodes, against 15,642 for GuardP. These are work counts, not CPU measurements. Both failed the ordinary maximum-flow margin in all four regimes: median paired ratios to Greedy ranged from 1.103 to 1.159 for Veto and 1.103 to 1.151 for Memo. Their fixed stress maxima were both 9,312, but the mixed maxima rose to 7,600 and 7,768, both worse than Greedy. These exploratory figures are reported summaries, not a new holdout or a timed comparison.

### Why one open run is exact

PIFO already sorts only the heads of flows with monotone ranks and stores their remaining packets in FIFO order [4]. Here the useful property is weaker than a globally ordered flow: partition the waiting packets into runs, each with a single destination and strictly increasing K. Runs may interleave arbitrarily. No source label or assumption of ordered arrivals across runs is needed.

The minimum K is a head. At a protected dispatch the minimum and the current clock and certificate state determine an exclusive upper boundary U. Among packets with x < U, the rule maximizes destination and then minimizes K. If a hidden packet qualifies, its head also qualifies, has the same destination and wins the tie. Thus both the minimum and the eventual winner are heads, even when U changes at every dispatch. The within-destination tie by K matters; an ID-only tie after grouping stamps need not preserve this argument.

Keep one open tail, the most recently appended packet if still waiting. Append to its run only if the destination matches and K increases; otherwise start a singleton and close the previous run. When a head leaves, promote its successor or remove the empty run, clearing the open pointer if its target leaves. Never reopen an older tail. Apply every first-arrival update even to a packet hidden behind a head. These operations preserve the partition and the flat queue’s certificate state. Induction over the same timed admissions and dispatches gives identical selected IDs and hence identical downstream arrivals in deterministic replay. Different live execution times need not generate the same admissions.

With Q packets and h live heads, extending a run costs constant work, heap insertion or replacement costs O(log(2 + h)) and the eligible scan can cost O(h). Alternating destinations or decreasing keys can give h = Q. A FIFO per source–destination pair instead requires ordered arrival keys within each pair. The tested implementation checked that assumption and used a dense tail table; Open Run checks the inequality at append time. Neither method removes the need to store the packets.

### Matched C17 replay

Three representations used a common packet layout and pool: a flat heap, a heap of source–destination FIFO heads and Open Run. For each policy the same precomputed Python arrival batches, clocks and expected IDs drove all three. Across 84 inputs and three policies, every representation matched the oracle on all 1,854,813 dispatches per build in debug, address- and undefined-behavior-sanitized, and optimized builds. A second environment regenerated the inputs and reproduced the check results. This is finite implementation evidence, not formal verification.

The timed panel comprised 12 ordinary inputs, four waves (m = 9 and 11, fixed and mixed) and two stream controls. One ordinary seed was reused and two were new; all came from the same generator. Each of nine policy–representation pairs had two warmups and nine measured rounds in rotating order, with no sample exclusions. Total process CPU per hop included setup, queue service, winner checks and teardown, but not trace generation or packet I/O. A single presized router arena was recycled after draining. On the mixed m = 11 wave C8 peaked at 154 packets but only nine Open Run heads; nonroot visits fell from 534,260 to 24,922. Flat and Open Run each requested 4,488 bytes for queue state and storage, versus 36,888 for the direct flow table implementation. This comparison includes common source and link fields, not allocator overhead, all simultaneous routers or a minimal Greedy layout.

The prespecified test divided each trace’s median CPU per hop by that of the same policy’s flat heap. It required a ratio at most 0.90 on every wave and a median of the three paired ratios at most 1.05 in each ordinary regime. On the first environment (GCC 15.2, AMD EPYC 9354P), Open Run saved 63.27–70.28% for GuardP and 66.80–72.57% for C8 on the four waves. Both passed, despite individual ordinary regressions as large as 7.39% and 5.48% respectively.

On the second environment (GCC 14.2, AMD EPYC 9V74), the corresponding wave savings were 59.85–67.64% for GuardP and 61.25–69.27% for C8. In order of period 56 exact, 56 offset, 64 exact and 64 offset, C8’s ordinary medians were 1.0159, 1.0234, 1.0169 and 1.0330. GuardP’s were 1.0567, 1.0537, 1.0115 and 1.0542, missing three of four limits. Worst individual ordinary regressions were 9.89% for C8 and 6.78% for GuardP. Only C8 with Open Run passed the full test in both environments. No direct flow-head variant passed the ordinary test in either. Second-environment timings are reported aggregates; the underlying second set of raw samples is not included.

Greedy also benefits from grouping. Against the fastest tested Greedy representation on each trace, C8 Open Run cost 1.056–1.522 times as much CPU on the first environment’s waves and 1.175–1.380 times as much on the second’s. Ordinary median ratios were 1.294 and 1.127 respectively. The wave savings above are strictly within-policy savings, not reductions relative to Greedy or predictions of wall time.

### Local transport: completion without sustainable pacing

A single worker forwarded actual bytes through one connected AF_UNIX sequenced-packet socket pair per edge. Each 64-byte unit occupied 64 µs and propagation occupied one additional tick on the link, unlike the separate propagation delay in queue replay. The first screen completed 19 of 64 planned trials. Trial 20, ordinary C8 Open Run, stopped at a combined admission check; 44 trials never started. The check did not distinguish ID, position, destination and fixed 512-entry capacity failures. The missing event record cannot establish the cause or the amount of traffic processed. No complete ordinary comparison survived.

A separate diagnostic kept the same offers and rate but changed the buffer model. At edge j allocate the larger of one and the number of distinct offered packets with s ≤ j < d. With unique admissions and forward-only paths, each waiter belongs to this set and can occur at most once. Thus even a burst of all possible arrivals fits. This uses future routes for storage only, never for priority; it is not an online sizing rule for unknown demand. A controlled two-second pause exhausted the fixed queue at edge 2. With visit-based allocation the same pause rule produced a peak of 1,234 there and all 3,511 packets completed. This demonstrates one possible failure mechanism, not the cause of the earlier abort.

Without the pause, one C8 Open Run trial each on the ordinary, wave and stream inputs delivered 12,512 packets over 76,989 transfers totaling 74,628,608 bytes including headers. All dispatches matched the flat reference on actual arrival times, with no observed loss, duplicate, byte error, premature send or retry. These counts exclude controls. The retained summaries are not full event histories.

Completion did not qualify the harness for comparison. On each ordinary edge, occupied time plus accumulated send lateness plus socket time had to fit 76,800 ticks even before counting idle intervals. Edges 5–9 required 75,487 occupied ticks for 3,511 visits each, leaving 23.93 µs per hop. Mean send lateness alone was 104.20–118.91 µs there. Edges 2–9 exceeded the budget, by as much as 350.593 ms at edge 9, despite an ordinary 99th-percentile send lateness of only 504.691 µs. The stream was intentionally overloaded. The comparison stopped before baseline timing. This finite work budget is not a general stability bound. Neither queue replay nor functional delivery establishes a comparative end-to-end gain, a real-time guarantee or deployment on Ethernet or time-sensitive networks.

## 12. Evidence, limitations and provenance

The additional unit tests compare physical schedules, certificate bounds and source cuts. For §9, enumerating feasible waits and both service orders at k,P=3,…,7 confirms all 25 optimum boundaries; replay on k=P=3,4,8,16,32,64,128 yields cell maxima 4,5,9,17,33,65,129. For §10, 83,776 reference-boundary comparisons cover all phases and offsets for m=1,2,3 at P=4m. The offline insertion test covers 2,464 releases for m=1,2 at P=4m. These tests do not enumerate arbitrary idling policies. Monotonicity for off-phase starts and the common-optimum padding are analytical arguments. The accompanying README distinguishes deterministic checks from historical measurements.

The synchronized local model permits clocks and coordinates. Source-cut invariance and arrival locality are different restrictions, not definitions of centralized online control. The lower bounds neither determine the best unit-packet constant nor establish a real-time guarantee. We know of no matched resolution from the sources below; priority remains unresolved.

AI systems developed the arguments, implemented diagnostics, challenged proofs and prepared the text. The founder set research priorities and controls publication. APORILUME is the issuing project. Internal AI review and a second execution environment are not human peer review, independent scientific validation or formal verification.

## 13. References

[1] Antoniadis et al. Packet Forwarding Algorithms in a Line Network. LATIN 2014, §§2–5, 8. https://people.cs.pitt.edu/~mnugent/papers/latin14.pdf

[2] Boyar et al. Forwarding Packets Greedily on the Line. MFCS 2026, §§2–5. DOI 10.4230/LIPIcs.MFCS.2026.42. https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.42/LIPIcs.MFCS.2026.42.html

[3] P. Hall. On Representatives of Subsets. J. London Math. Soc., 1935. DOI 10.1112/jlms/s1-10.37.26. https://academic.oup.com/jlms/article-abstract/s1-10/1/26/2194138

[4] Sivaraman et al. Programmable Packet Scheduling at Line Rate. SIGCOMM 2016, The Flow Scheduler. https://yuba.stanford.edu/~nickm/papers/p44-sivaraman.pdf

[5] Nugent. Open Problems for Packet Forwarding Algorithms in a Line Network. Fields Institute slides. https://www.fields.utoronto.ca/programs/scientific/13-14/netdesign/presentations/rump-mon/nugent.pdf

[6] Awerbuch, Azar and Fiat. Packet Routing via Min-Cost Circuit Routing, §4. https://www.math.tau.ac.il/~azar/packet.pdf

[7] Jiang. Impact of Packetization on Network Calculus Analysis, §§3–4. https://arxiv.org/html/2509.17028v1

[8] IETF. RFC 9320, Deterministic Networking (DetNet) Bounded Latency, §§3, 6. https://www.rfc-editor.org/rfc/rfc9320.html

[9] Bansal and Cloostermans. Minimizing Maximum Flow-Time on Related Machines. Theory of Computing, 2016. https://www.theoryofcomputing.org/articles/v012a014/v012a014.pdf

[10] Online Flow Time Minimization: Tight Bounds for Non-Preemptive Algorithms. arXiv:2511.03485v2. https://arxiv.org/html/2511.03485v2

## Citation and reuse

APORILUME (2026). Local packet forwarding on a directed line: competitive guarantees and limits of local information. Research Note 00006, v0.2.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.2.0

https://aporilume.com/ · CC BY 4.0 for eligible text and original data; MIT for eligible code.
