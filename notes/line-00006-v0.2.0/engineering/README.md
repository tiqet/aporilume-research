# Engineering checks · Note 00006 v0.2.0

Run from the directory **containing** `engineering/`, with assertions enabled.
Python uses only the standard library (tested on CPython 3.14.4). The C check
uses GCC, C17 and the original 64-bit Linux layout. These commands do not
benchmark or open sockets. `FAIL` in a report means a missed experimental
threshold, not a verification error; check the process exit status.

```sh
python3 -B -m unittest discover -s engineering/tests
python3 -B -m engineering.verify
# Optional: regenerate decision sequences and check all 84 C inputs in memory.
d=$(mktemp -d)
gcc -std=c17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -O3 engineering/simulations/heads46.c -o "$d/heads46"
python3 -B -m engineering.verify --replay --check-c "$d/heads46"
```

## What the tables measure

* **Guard.** `guard40-*` covers development, fresh and stress inputs. The
  short check regenerates input digests and checks saved timing medians.
  `certified44-*` compares gap-three Guard, its peak shortcut GuardP,
  Greedy and gap-two C8/C1/Peak. C8 and C1 track exact tags; Peak uses
  remaining distance alone. Counters are optional, not part of the base
  theorem. A mixed-size packet uses raw key `(r + source offset − 24d, ID)`;
  the row uses the local clock divided by 24, rounded down, minus edge index.
  This is a heuristic outside the synchronized unit model. `max` and `p99`
  are flow in simulation ticks; CPU and wall columns are medians of three
  scheduler passes in ns. Pool by summing those medians and dividing by total
  hops. `peak` is traced bytes on one selected input. No counter variant
  met the joint latency and cost screen.
* **Veto.** `--replay` checks every non-timing decision metric in the two
  certified tables and checks a Python reconstruction against `veto.csv`,
  aggregate results reported by a separate JavaScript development replay,
  not its raw samples. Scan distinct eligible nodes, root first, right child
  first in depth-first order. Return Greedy when the running Hall bound
  exceeds the width. Memo retains the largest bound across searches.
  Columns give median paired maximum and p99 ratios to Greedy (four seeds
  each), ordinary nonroot visits and immediate vetoes, then the worse
  maximum over wave and stream for each stress pair. Both variants miss
  the 1.05 ordinary margin. Visits are not CPU measurements.
* **Open Run.** `heads46/oracle.csv` holds trace and dispatch hashes;
  `--check-c` checks each ID directly, then compares 756 output rows to
  `fast.csv`. `timed.csv` retains checks and samples: case, record type,
  policy (Greedy/GuardP/C8), layout (flat/flow head/run), then for samples
  round, repetitions, CPU and wall setup/service/total ns. `report46`
  reproduces `paired.csv` using rounds 0–8, excluding warmups −2 and −1.
  Original: x86-64 Linux, GCC 15.2. `second.csv` contains only reported
  Open Run ratios from a second AI-led execution (GCC 14.2, Python 3.13.5,
  x86-64); its raw timings are not included. Compare total CPU per hop
  **against the same policy flat**: each three-trace ordinary median ≤1.05,
  each wave ≤0.90. C8 passes twice; GuardP misses in the second environment.
  Individual regressions remain. This is queue replay, not an advantage
  over optimized Greedy or a bound on memory savings.
* **Relay.** `relay48` retains completed trial summaries, preflight checks
  and an offline audit summary, not event streams. At 64 µs/unit the local
  single-worker relay occupied each link for length plus one unit. With 512
  waiting slots, 19 of 64 optimized trials completed. Trial 20 (ordinary,
  C8/run) aborted on a combined identity, position, destination and capacity
  check; the failed term is unknown. The other 44 never started. Only the
  single-packet control has all rotations. `relay50/attempts.csv` projects
  all 14 later attempts onto identifiers, exit status and input hash. Six
  malformed controls and a two-second pause with 512 slots failed as intended.
  The pause exposed capacity exhaustion, not necessarily the earlier cause.
  The repair preallocated by route visits using future routes for storage
  only. `trials.csv` records completions. The verifier regenerates offers,
  checks capacities and recomputes all 89 `edges.csv` margins as horizon ×
  64,000 ns minus work, late-send debt and socket elapsed. Ordinary edges
  2–9 went negative: functional completion, failed pacing, no comparative
  result. Event hashes cannot reconstruct live arrivals. Only offline
  generators and audit routines are included; there is no transport driver.
