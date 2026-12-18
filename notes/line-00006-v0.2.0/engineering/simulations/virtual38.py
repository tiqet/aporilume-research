"""One-way chain. Topological event replay; no simulator tick rounding."""
from collections import deque
from math import ceil

from time import perf_counter_ns

from .local_frames import priority

POLICIES = ('FIFO', 'EA', 'FTG', 'Greedy', 'DRR', 'Dyadic')
SIZES = (1, 8, 24)


def rng(seed):
    def draw(n):
        nonlocal seed
        seed = (1664525*seed + 1013904223) % 2**32
        return seed*n >> 32
    return draw


def ordinary(mode, burst, load, seed):
    draw = rng(seed)
    work = [0]*12
    routes = []
    for _ in range(400):
        s = draw(12)
        d = s+1+draw(12-s)
        size = SIZES[draw(3)]
        if not mode:
            size = 24
        routes.append((s, d, size))
        for j in range(s, d):
            work[j] += size
    horizon = 24*ceil(max(work)/(load*24))
    jobs = []
    for route in routes:
        t = draw(8)*horizon//8 + draw(max(1, horizon//32)) if burst else draw(horizon)
        jobs.append((t if mode else t//24*24, *route))
    return jobs, [draw(13)-6 if mode == 2 else 0 for _ in range(13)], int(mode > 0)


def stress(m, mixed, stream):
    draw = rng((370201 if stream else 370101)+m)
    start = lambda i: i*(i+1)//2
    offsets = [draw(13)-6 if mixed else 0 for _ in range(3 if stream else start(m+2))]
    h = 3*(2*m+2)
    size = lambda n: SIZES[n%3] if mixed else 24
    jobs = []
    if stream:
        jobs.append((0, 0, 1, 8 if mixed else 24))
        t = 0
        for n in range(4*(m+1)*h):
            jobs.append((t, 0, 2, size(n)))
            t += size(n)
    else:
        for p in range(m+1):
            for i in range(start(p), start(p+1)):
                for long, dest in enumerate((i+1, start(p+2)-1)):
                    t = i*((11 if mixed else 24)*h+24) + long*24*(2*m+2)
                    for n in range(h):
                        jobs.append((t+(draw(4) if mixed else 0), i, dest, size(n)))
    return jobs, offsets, int(bool(mixed))


def chain(period, skew, seed):
    draw = rng(seed)
    jobs = [(2400*t+draw(16), s, 12, 8) for t in range(48) for s in range(8)
            for _ in range(4)]
    for s, d in ((0, 12), (3, 10)):
        jobs.extend((t, s, d, 24) for t in range(draw(period), 48*2400, period))
    clocks = [draw(13)-6 for _ in range(13)]
    return jobs, clocks if skew else [0]*13, 1


class Queue:
    def __init__(self, policy, jobs, stamps, edge, offset):
        self.policy, self.jobs, self.stamps = policy, jobs, stamps
        self.edge, self.offset = edge, offset
        self.waiting = {}
        self.flows, self.credit, self.active = {}, {}, deque()

    def add(self, i, tick):
        self.waiting[i] = tick
        if self.policy == 'DRR':
            key = self.jobs[i][1:3]
            if key not in self.flows:
                self.flows[key] = deque()
                self.credit[key] = 0
                self.active.append(key)
            self.flows[key].append(i)

    def fair(self):
        key = self.active[0]
        q = self.flows[key]
        if self.credit[key] < self.jobs[q[0]][3]:
            self.credit[key] += 24
        i = q.popleft()
        self.credit[key] -= self.jobs[i][3]
        if not q:
            self.active.popleft()
            del self.flows[key], self.credit[key]
        elif self.jobs[q[0]][3] > self.credit[key]:
            self.active.rotate(-1)
        return i

    def pop(self, tick):
        now = tick+self.offset

        def rank(i):
            dest = self.jobs[i][2]
            if self.policy == 'FIFO':
                return -self.waiting[i], -i
            if self.policy == 'EA':
                return -self.stamps[i], -i
            if self.policy == 'FTG':
                return dest, -i
            if self.policy == 'Greedy':
                return now-self.stamps[i]+24*(dest-self.edge), -i
            return (*priority(now//24, self.edge, self.stamps[i]//24, dest), -i)

        i = self.fair() if self.policy == 'DRR' else max(self.waiting, key=rank)
        return i, self.waiting.pop(i)


def simulate(policy, jobs, offsets, prop, cap=None, timed=False):
    if policy not in POLICIES or not jobs or prop < 0 or (cap is not None and cap < 1):
        raise ValueError('invalid replay')
    events = [[] for _ in offsets[:-1]]
    for i, (r, s, d, size) in enumerate(jobs):
        if not (0 <= s < d < len(offsets) and size in SIZES):
            raise ValueError('invalid route or size')
        events[s].append((r, i))
    stamps = [r+offsets[s] for r, s, _, _ in jobs]
    stop, delays = {}, {}
    hops, queued = [0]*len(jobs), [0]*len(jobs)
    peak = wait = elapsed = dispatch = accepted = load = start = 0
    for edge, arrivals in enumerate(events):
        # A downstream decision can never affect the preceding link.
        arrivals.sort()
        load = max(load, sum(jobs[i][3] for _, i in arrivals))
        queue = Queue(policy, jobs, stamps, edge, offsets[edge])
        k = free = 0
        while k < len(arrivals) or queue.waiting:
            tick = free if queue.waiting else max(free, arrivals[k][0])
            while k < len(arrivals) and arrivals[k][0] <= tick:
                a, i = arrivals[k]
                k += 1
                if cap is not None and len(queue.waiting) == cap:
                    assert i not in stop
                    stop[i] = a
                    continue
                if timed:
                    start = perf_counter_ns()
                queue.add(i, a)
                if timed:
                    elapsed += perf_counter_ns()-start
                accepted += 1
                peak = max(peak, len(queue.waiting))
            if timed:
                start = perf_counter_ns()
            i, a = queue.pop(tick)
            if timed:
                elapsed += perf_counter_ns()-start
            r, s, d, size = jobs[i]
            assert tick >= free and tick >= a >= r and s+hops[i] == edge < d
            free = tick+size
            end = free+prop
            hops[i] += 1
            dispatch += 1
            wait = max(wait, tick-a)
            queued[i] += tick > a
            if edge+1 == d:
                assert i not in stop and end-r >= (d-s)*(size+prop)
                stop[i], delays[i] = end, end-r
            else:
                events[edge+1].append((end, i))
    assert len(stop) == len(jobs) and dispatch == accepted
    assert cap or len(delays) == len(jobs)
    values = sorted(delays.values())
    n = len(values)
    span = max(stop.values())-min(j[0] for j in jobs)
    result = dict(sent=len(jobs), delivered=n, loss=len(jobs)-n, hops=dispatch,
                  max=values[-1], p99=values[(99*n-1)//100], p999=values[(999*n-1)//1000],
                  mean=sum(values)/n, peak=peak, wait=wait, multi=max(queued[i] for i in delays),
                  work=load, ticks=span, goodput=sum(jobs[i][3] for i in delays)/span,
                  ns=elapsed if timed else '')
    for size in SIZES:
        group = sorted(t for i, t in delays.items() if jobs[i][3] == size)
        result[f'n{size}'] = len(group)
        result[f'max{size}'] = group[-1] if group else ''
        result[f'p99_{size}'] = group[(99*len(group)-1)//100] if group else ''
    return result
