"""Validate the raw C output against the trace manifest and print paired costs."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median, quantiles
import sys


POLICIES = ('Greedy', 'GuardP', 'C8')
MODES = ('flat', 'head', 'run')


def report(folder):
    with (folder / 'oracle.csv').open() as f:
        oracle = {(r['case'], POLICIES.index(r['policy'])): r for r in csv.DictReader(f)}
    checks = {}
    with (folder / 'fast.csv').open() as f:
        for case, kind, p, m, *stats in csv.reader(f):
            key = case, int(p), int(m)
            assert kind == 'check' and key not in checks
            row = oracle[key[:2]]
            assert stats[0] == row['hops'] and row['loss'] == '0'
            assert stats[9] == row['evictions']
            if m == '0':
                assert stats[5] == row['visited']
            checks[key] = stats
    assert len(oracle) == 252 and len(checks) == 3*len(oracle)
    for key in oracle:
        assert len({checks[key+(m,)][-1] for m in range(3)}) == 1
    samples = defaultdict(dict)
    with (folder / 'timed.csv').open() as f:
        for case, kind, p, m, *data in csv.reader(f):
            key = case, int(p), int(m)
            if kind == 'check':
                assert checks[key] == data
                continue
            num, reps, *times = map(int, data)
            hops = reps*int(checks[key][0])
            assert kind == 'sample' and hops >= 250000 and num not in samples[key]
            assert len(times) == 6 and all(t >= 0 for t in times)
            samples[key][num] = [t/hops for t in times]
    assert len(samples) == 18*9
    metrics = {}
    for key, series in samples.items():
        assert sorted(series) == list(range(-2, 9))
        fields = list(zip(*(series[i] for i in range(9))))
        metrics[key] = [median(field) for field in fields]
        for col in (2, 5):
            lo, _, hi = quantiles(fields[col], n=4, method='inclusive')
            metrics[key].extend((lo, hi))
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow('case policy mode setup_cpu service_cpu total_cpu setup_wall service_wall total_wall cpu_q1 cpu_q3 wall_q1 wall_q3 vs_flat_cpu vs_fastest_greedy_cpu vs_flat_wall bytes heads visits'.split())
    for (case, p, mode), vals in sorted(metrics.items()):
        base = metrics[case, p, 0]
        greedy = min(metrics[case, 0, m][2] for m in range(3))
        stats = checks[case, p, mode]
        ratios = [vals[2]/base[2], vals[2]/greedy, vals[5]/base[5]]
        writer.writerow([case, POLICIES[p], MODES[mode],
                         *(round(v, 5) for v in vals+ratios), stats[1], stats[4], stats[5]])
    for p in range(3):
        for mode in (1, 2):
            by_case = {case: vals[2]/metrics[case, p, 0][2]
                       for (case, pol, m), vals in metrics.items() if (pol, m) == (p, mode)}
            ratios = [by_case[c] for c in sorted(by_case) if c.startswith('wave')]
            groups = [[v for c, v in by_case.items() if c.startswith(s)]
                      for s in ('o56_0_', 'o56_1_', 'o64_0_', 'o64_1_')]
            assert len(ratios) == 4 and all(len(g) == 3 for g in groups)
            passed = max(ratios) <= .90 and max(map(median, groups)) <= 1.05
            print(POLICIES[p], MODES[mode], 'PASS' if passed else 'FAIL',
                  *(round(v, 4) for v in [*map(median, groups), *ratios]), file=sys.stderr)


if __name__ == '__main__':
    report(Path(sys.argv[1]))
