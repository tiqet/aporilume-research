"""Report incomplete panels without pairing absent or failed runs."""
import csv
from pathlib import Path
from statistics import median, quantiles
import sys


CASES = ('single', 'ordinary', 'wave', 'stream')
POLICIES = ('Greedy-flat', 'Greedy-run', 'C8-flat', 'C8-run')


def load(path):
    groups = {(c, p): [] for c in CASES for p in POLICIES}
    with path.open() as f:
        for row in csv.DictReader(f):
            c, p = row['case'], row['policy']+'-'+row['mode']
            assert int(row['rep']) == len(groups[c, p])
            for k in ('cpu', 'scheduler'):
                row[k+'_hop'] = float(row[k])/int(row['hops'])
            groups[c, p].append(row)
    for c in CASES:
        for key in ('offers', 'hops', 'delivered', 'payload', 'transferred', 'allocated'):
            assert len({r[key] for p in POLICIES for r in groups[c, p]}) <= 1
    return groups


def summary(groups, output):
    def values(c, p, k):
        if c == 'pair':
            if k == 'cpu_hop':
                return [(int(a['cpu'])+int(b['cpu']))/(int(a['hops'])+int(b['hops']))
                        for a, b in zip(groups['wave', p], groups['stream', p])]
            return list(map(max, values('wave', p, k), values('stream', p, k)))
        return [float(r[k]) for r in groups[c, p]]

    def compare(c, p, base, k):
        return [x/y for x, y in zip(values(c, p, k), values(c, base, k))]

    def stats(x):
        lo, mid, hi = quantiles(x, n=4, method='inclusive')
        return [round(v, 7) for v in (lo, mid, hi)]

    writer = csv.writer(output, lineterminator='\n')
    writer.writerow('case policy comparator metric q1 median q3 ratio_q1 ratio_median ratio_q3 r0 r1 r2 r3'.split())
    decision = {}
    target = 'C8-run'
    for c in (*CASES, 'pair'):
        needed = ('wave', 'stream') if c == 'pair' else (c,)
        if any(len(groups[t, p]) != 4 for t in needed for p in POLICIES):
            decision[c+'_complete'] = False
            continue
        base = min(POLICIES[:2], key=lambda p: median(values(c, p, 'cpu_hop')))
        fields = ['cpu_hop', 'offer_max']
        if c != 'pair':
            fields += ['scheduler_hop', 'offer_p99', 'offer_p999', 'offer_mean',
                       'admit_max', 'admit_p99', 'admit_p999', 'admit_mean',
                       'lag_max', 'lag_p99', 'pace_p99', 'queue_max', 'socket_p99',
                       'goodput_bps', 'peak', 'span', 'admission_span']
        for p in POLICIES:
            for other in ([base, 'C8-flat'] if p == target else [base]):
                for key in fields:
                    ratios = compare(c, p, other, key)
                    writer.writerow([c, p, other, key, *stats(values(c, p, key)),
                                     *stats(ratios), *(round(x, 7) for x in ratios)])
        if c == 'single':
            continue
        if c == 'pair':
            decision['stress'] = median(compare(c, target, base, 'offer_max')) <= .90
            continue
        decision[c+'_goodput'] = median(compare(c, target, base, 'goodput_bps')) >= 1
        decision[c+'_injection'] = median(compare(c, target, base, 'lag_max')) <= 1
        if c == 'ordinary':
            for key in ('offer_max', 'offer_p99'):
                decision[key] = median(compare(c, target, base, key)) <= 1.05
        if c in ('ordinary', 'wave'):
            limit = .90 if c == 'wave' else 1.05
            decision[c+'_cpu'] = median(compare(c, target, 'C8-flat', 'cpu_hop')) <= limit
    decision['no_loss'] = all(int(r['drops']) == 0 for rows in groups.values() for r in rows)
    decision['pacing'] = all(max(int(r['lag_p99']), int(r['pace_p99'])) <= 24*64000
                             for (c, _), rows in groups.items() if c != 'single' for r in rows)
    return decision


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    result = summary(load(Path(sys.argv[1])), sys.stdout)
    print(result, file=sys.stderr)
    print('PASS' if all(result.values()) else 'FAIL', file=sys.stderr)
