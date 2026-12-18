"""Finite visit capacities and pacing debt."""
from .relay48 import SCALE


HASHES = {
    'ordinary': '9d510a5fad8912a025616cc3065d830500ca2ce3bea28f368099c2b412c20b28',
    'wave': '904c3b5dd0305432d4357c6e5dc44a91993ea50f1fe4921885d69d5ec63cea4b',
    'stream': 'a1de7d537bbd4de28ec2c240c0d892460516e4e09352652e07a2ba8ca26e1cc2',
}


def capacities(args):
    jobs, offsets, _ = args
    return [max(1, sum(s <= j < d for _, s, d, _ in jobs)) for j in range(len(offsets)-1)]


def budgets(args, lines, horizon):
    jobs, _, prop = args
    rows = [dict(edge=j, cap=cap, hops=0, peak=0, work_ns=0, late_ns=0,
                 socket_ns=0, max_late_ns=0) for j, cap in enumerate(capacities(args))]
    depth = [0]*len(rows)
    started = {}
    for line in lines:
        event, *nums = line.split()
        j, i, t, *data = map(int, nums)
        row = rows[j]
        if event == 'A':
            depth[j] += 1
            row['peak'] = max(row['peak'], depth[j])
        elif event == 'D':
            depth[j] -= 1
            started[j] = data[0]
        else:
            work = (jobs[i][3]+prop)*SCALE
            slip = t-started.pop(j)-work
            assert slip >= 0
            row['hops'] += 1
            row['work_ns'] += work
            row['late_ns'] += slip
            row['max_late_ns'] = max(slip, row['max_late_ns'])
            row['socket_ns'] += data[0]-t
    for row in rows:
        assert row['hops'] <= row['cap'] and row['peak'] <= row['cap']
        row['margin_ns'] = horizon*SCALE-row['work_ns']-row['late_ns']-row['socket_ns']
    return rows
