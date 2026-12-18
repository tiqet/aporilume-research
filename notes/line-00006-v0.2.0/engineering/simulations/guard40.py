"""Guarded Greedy, optimized Dyadic and matched heap replays. No network I/O."""
import csv
from hashlib import sha256
from heapq import heappop, heappush
from statistics import median
import sys
from time import perf_counter_ns

from .local_frames import priority
from .virtual38 import chain, rng, simulate, stress


POLICIES = ('Greedy', 'Dyadic', 'Guard')


def scale(u, a):
    if u-a < 3:
        return 0
    b = 1 << ((u-a-1).bit_length()-2)
    return b if u//b-a//b >= 3 else b//2


def literal(policy, items, row, slot):
    """Independent scan, with the original scale loop and mathematical floors."""
    g = min(items)
    if policy == 'Greedy':
        return g
    if policy == 'Dyadic':
        return max(items, key=lambda x: (*priority(row, 0, x[0]//slot+x[2], x[2]), -x[1]))
    a = g[0]//slot
    w = priority(row, 0, a+g[2], g[2])[0]
    if not w or row//w-a//w != 3:
        return g
    return min((x for x in items if x[0]//slot//w == a//w), key=lambda x: (-x[2], x))


def select(heap, policy, row, slot, counts=None):
    """Entries: raw stamp, ID, destination. Descendants outside the prefix are pruned."""
    if len(heap) == 1 or policy == 'Greedy':
        return 0
    a = heap[0][0]//slot
    w = scale(row, a)
    guard = policy == 'Guard'
    if counts is not None:
        counts[0] += 1
    if guard and (not w or row//w-a//w != 3):
        return 0
    limit = (a//w+1)*w*slot if w else None
    if counts is not None:
        counts[1] += 1
    best = 0
    todo = [0]
    while todo:
        j = todo.pop()
        x = heap[j]
        if counts is not None:
            counts[2] += 1
        if limit is not None and x[0] >= limit:
            continue
        y = heap[best]
        if x[2] > y[2] or (x[2] == y[2] and (x < y if guard else x[1] < y[1])):
            best = j
        if 2*j+1 < len(heap):
            todo.append(2*j+1)
            if 2*j+2 < len(heap):
                todo.append(2*j+2)
    return best


def remove(heap, j):
    if not j:
        return heappop(heap)
    item = heap[j]
    x = heap.pop()
    if j == len(heap):
        return item
    while j and x < heap[(j-1)//2]:
        heap[j] = heap[(j-1)//2]
        j = (j-1)//2
    while 2*j+1 < len(heap):
        child = 2*j+1
        if child+1 < len(heap) and heap[child+1] < heap[child]:
            child += 1
        if x <= heap[child]:
            break
        heap[j] = heap[child]
        j = child
    heap[j] = x
    return item


def replay(policy, args, unit=False, bound=None, timed=False, changes=None):
    jobs, offsets, prop = args
    slot = 1 if unit else 24
    events = [[] for _ in offsets[:-1]]
    for i, (r, s, d, length) in enumerate(jobs):
        events[s].append((r, i))
    flows = {}
    counts = [0, 0, 0]
    hops = ns = changed = 0
    positions = [job[1] for job in jobs]
    for edge, arrivals in enumerate(events):
        arrivals.sort()
        heap = []
        k = free = 0
        while heap or k < len(arrivals):
            tick = free if heap else max(free, arrivals[k][0])
            while k < len(arrivals) and arrivals[k][0] <= tick:
                arrival, i = arrivals[k]
                k += 1
                assert positions[i] == edge
                start = perf_counter_ns() if timed else 0
                r, s, d, _ = jobs[i]
                heappush(heap, (r+offsets[s]-slot*d, i, d))
                if timed:
                    ns += perf_counter_ns()-start
            start = perf_counter_ns() if timed else 0
            row = (tick+offsets[edge])//slot-edge
            j = select(heap, policy, row, slot, None if timed else counts)
            if not timed:
                assert heap[j] == literal(policy, heap, row, slot)
            _, i, d = remove(heap, j)
            if timed:
                ns += perf_counter_ns()-start
            if j:
                changed += 1
                if changes is not None:
                    changes.append((edge, tick))
            r, s, _, length = jobs[i]
            assert tick >= free and tick >= r+(edge-s)*(length+prop)
            free = tick+length
            hops += 1
            positions[i] += 1
            if edge+1 == d:
                assert i not in flows
                flows[i] = free+prop-r
                if bound is not None:
                    b = 1 << (bound-1).bit_length()
                    assert (free-d)//b <= (r-d)//b+4 and flows[i] < 5*b
            else:
                events[edge+1].append((free+prop, i))
    assert len(flows) == len(jobs) and hops == sum(d-s for _, s, d, _ in jobs)
    v = sorted(flows.values())
    span = max(jobs[i][0]+flows[i] for i in flows)-min(job[0] for job in jobs)
    return dict(max=v[-1], p99=v[(99*len(v)-1)//100], hops=hops, loss=0,
                goodput=sum(job[3] for job in jobs)/span, changed=changed,
                calls=counts[0], searches=counts[1], visited=counts[2], ns=ns)


def witness(b):
    jobs = [(0, 0, 1, 1)]*(3*b)+[(1, 0, 1, 1)]+[(3, 0, 2, 1)]*b
    changes = []
    replay('Guard', (jobs, [0]*3, 0), unit=True, changes=changes)
    return [t for j, t in changes if not j]


def certificates():
    draw = rng(400001)
    for _ in range(30000):
        b = 1 << draw(8)
        f = draw(31)-15
        u = f*b+draw(b)
        heap = []
        for i in range(1+draw(24)):
            stamp = (f-4+draw(7))*b+draw(b)
            heappush(heap, (stamp, i, 1+draw(40)))
        win = heap[select(heap, 'Guard', u, 1)]
        assert win == literal('Guard', heap, u, 1)
        if heap[0][0]//b == f-4:
            assert win[0]//b == f-4
        elif heap[0][0]//b == f-3:
            assert win[0]//b == f-3 and win[2] == max(x[2] for x in heap if x[0]//b == f-3)
    total = 0
    for _ in range(200):
        k, f, n = 3+draw(18), 1+draw(24), 20+draw(65)
        used = set()
        jobs = []
        for _ in range(n):
            s = draw(k)
            length = 1+draw(min(f, k-s))
            while True:
                u = draw(180)
                slots = {(j, u+k) for j in range(s, s+length)}
                if used.isdisjoint(slots):
                    break
            used.update(slots)
            r = s+u-draw(f-length+1)+k
            assert r <= s+u+k and s+length+u+k-r <= f
            jobs.append((r, s, s+length, 1))
        total += n
        replay('Guard', (jobs, [0]*(k+1), 0), unit=True, bound=f)
    return 30000, 200, total


def fresh(period, skew, seed):
    draw = rng(seed)
    jobs = [(2048*t+draw(32), s, 10, 8) for t in range(32) for s in range(6)
            for _ in range(4)]
    for s, d in ((0, 10), (2, 9)):
        jobs.extend((t, s, d, 24) for t in range(draw(period), 32*2048, period))
    clocks = [draw(13)-6 for _ in range(11)]
    return jobs, clocks if skew else [0]*11, 1


def inputs(panel):
    if panel == 'stress':
        for m, mixed in ((8, False), (10, False), (10, True)):
            for stream in (False, True):
                args = stress(m, mixed, stream)
                if m == 8:
                    args = [(r//24, s, d, 1) for r, s, d, _ in args[0]], args[1], 0
                yield m, mixed, 'stream' if stream else 'wave', args
    elif panel in ('dev', 'fresh'):
        old = panel == 'dev'
        for period in (64, 56):
            for skew in (False, True):
                for seed in ((380001, 380017, 380033, 380049) if old else
                             (400901, 400919, 400937, 400955)):
                    yield period, skew, seed, (chain if old else fresh)(period, skew, seed)
    else:
        raise ValueError(panel)


def measure(panel):
    writer = None
    for param, skew, sample, args in inputs(panel):
        unit = panel == 'stress' and param == 8
        digest = sha256(repr(args).encode()).hexdigest()
        results: dict[str, dict] = {name: replay(name, args, unit) for name in POLICIES}
        if panel != 'dev' and not unit:
            for name in ('FIFO', 'EA', 'FTG', 'DRR'):
                other = simulate(name, *args)
                results[name] = {k: other[k] for k in ('max', 'p99', 'hops', 'loss', 'goodput')}
        times = {name: [] for name in results}
        if panel == 'fresh':
            for shift in range(3):
                for name in POLICIES[shift:]+POLICIES[:shift]:
                    sample_run = replay(name, args, timed=True)
                    for key in ('max', 'p99', 'hops', 'goodput', 'changed'):
                        assert sample_run[key] == results[name][key]
                    times[name].append(sample_run['ns'])
        for name, result in results.items():
            row = dict(param=param, offset=int(skew), sample=sample, digest=digest,
                       packets=len(args[0]), policy=name, **result)
            row['ns'] = median(times[name]) if times[name] else ''
            row['passes'] = ':'.join(map(str, times[name]))
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()


if __name__ == '__main__':
    measure(sys.argv[1])
