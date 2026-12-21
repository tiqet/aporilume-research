# Crossings | Computational evidence

These tables summarize historical checks of the decision for at most three zeros per column. They are not new runs. The comparison asks whether **some** matrix with the given ordered margins admits a left-to-right zero path with side or corner steps. A one-cell witness selects one zero per column with consecutive row indices differing by at most one.

## What was observed

- `shapes.csv`: the AI reviewer reported exhaustive comparison on 13 shapes (12,063,687,004 grids, 10,657,431 profiles, 307,896 in the hard regime). A separate bounded replay used the same implementation on 16 edge shapes (47,923 grids, 11,647 profiles). Both recorded zero decision disagreements with unrestricted flood fill and zero crossing profiles lacking a one-cell witness. The edge replay was not an independent implementation. Grid counts here are calculated from the dimensions; profile counts are recorded values.
- `certified.csv`: four generated panels with known barriers gave 15,000 positive cases, 2,058 in the hard regime, no reported failures. These test missed positives, not false positives. Width ranges are inclusive.
- `repair.csv`: the eight individual records give **31,000 instances, 1,534 initial conflicts, 3,026 absorptions, 63 terminal transfers and zero reported failures**. This corrects an aggregation error. The first five runs were labelled minimal start (18,000); the other three used the full component span (13,000). All observed terminal transfers came from the latter. This does not prove that the branch is unreachable otherwise. An earlier implementation incorrectly combined left components; the reported runs followed its correction.

The generated panels are reviewer reports, not locally reproduced here. They are biased, may overlap and do not estimate prevalence. Events need not count distinct instances. Neither finite agreement nor a second execution proves the algorithm or its complexity. No independent human review is established. Reviewer source and raw logs are omitted because redistribution authority is unconfirmed.

## Offline arithmetic replay

From this directory, run the following with Python 3.8 or later. It checks counts only, without generating a grid or testing a decision.

```sh
python3 -B -S - <<'PY'
import csv, math
if not __debug__:
    raise SystemExit("Enable assertions for this check")

def rows(name):
    with open(name + '.csv', encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))

def totals(records, fields):
    return tuple(sum(int(r[k]) for r in records) for k in fields.split())

s = rows('shapes')
assert len(s) == len({(r['height'], r['width']) for r in s}) == 29
for r in s:
    h, w = int(r['height']), int(r['width'])
    assert sum(math.comb(h, k) for k in (1, 2, 3))**w == int(r['grids'])
for key, n, expected in [('reported', 13, (12063687004, 10657431)),
                         ('edge', 16, (47923, 11647))]:
    panel = [r for r in s if r['panel'] == key]
    assert len(panel) == n and totals(panel, 'grids profiles') == expected
c = rows('certified')
assert len(c) == 4 and totals(c, 'instances hard failures') == (15000, 2058, 0)
a = rows('repair')
assert len(a) == 8 and totals(a, 'instances initial_conflicts absorptions terminal_transfers failures') == (31000, 1534, 3026, 63, 0)
for key, n, expected in [('minimal', 5, (18000, 0)), ('full', 3, (13000, 63))]:
    group = [r for r in a if r['start'] == key]
    assert len(group) == n and totals(group, 'instances terminal_transfers') == expected
print('Summary arithmetic OK')
PY
```

## Independent reproduction protocol

1. Start with the smallest edge shapes. For each height and width, take every ordered width-tuple of row subsets of sizes 1 through min(3, height). Each subset gives exactly the zero positions in that column. Group grids by both ordered zero-count vectors, never sorting either vector. This samples only consistent margins with positive column counts.
2. Flood from all left-column zeros through zero neighbors in eight directions. Record whether any right-column cell is reached. Separately propagate reachable zero rows from left to right, allowing a row change of at most one. For each profile take the logical OR of each result over all its realizations, separately. A crossing and a one-cell witness need not use the same grid.
3. Compare the first OR to the manuscript decision (both monotone orientations and the hard case where applicable). Count mismatches and profiles with the first OR true but the second false. Compare distinct profile counts by shape. The larger panel is expensive; the arithmetic check does not replay it.
4. For a comparable positive test, construct grids with a known barrier and check acceptance of their margins. For repair tests, use a single spanning component, record the starting interval convention and check contiguous support, capacities, singleton quotas and pair violations at each transfer. Verify final one-cell adjacency. Subtract the selected zeros from both margin vectors and require full flow from rows to columns through unselected cells of unit capacity, with source and sink capacities given by the residual margins. This checks completion separately from the repair inequalities.

Family and seed identify reported runs, not a complete generator specification. A new implementation of step 4 tests the same properties but cannot reconstruct those samples from the tables alone.