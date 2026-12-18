"""Certified Guard: isolated first-arrival interface and paired trace replay."""
import csv
import gc
from hashlib import sha256
from heapq import heappop, heappush
from statistics import median
import sys
from time import perf_counter_ns, process_time_ns
import tracemalloc

from .guard40 import remove, scale
from .virtual38 import rng, stress


NAMES = ('Greedy', 'Guard', 'GuardP', 'C8', 'C1', 'Peak')
SEEDS = (440401, 440423, 440447, 440471)


def width(u, a):
    if u-a < 2:
        return 0
    b = 1 << ((u-a-1).bit_length()-1)
    return b if u//b-a//b >= 2 else b//2


class Scheduler:
    """One per edge. Notify exactly once per arriving packet; never on retry."""
    def __init__(self, name, edge, slot, counts=None):
        self.edge, self.slot = edge, slot
        self.heap = []
        self.greedy = name == 'Greedy'
        self.cert = name in ('C8', 'C1', 'Peak')
        self.track = self.cert or name == 'GuardP'
        self.peak = edge
        self.lower = self.b0 = 1
        self.counts = counts
        n = {'C8': 8, 'C1': 1}.get(name, 0)
        self.tags = [None]*n
        self.freq = [0]*n

    def add(self, release, i, d):
        raw = release-self.slot*d
        heappush(self.heap, (raw, i, d))
        if not self.track:
            return
        if d > self.peak:
            self.peak = d
            if self.cert and d-self.edge > self.lower:
                self.lower = d-self.edge
                self.b0 = 1 << (self.lower-1).bit_length()
        if self.tags:
            a = raw//self.slot
            k = a % len(self.tags)
            if self.tags[k] == a:
                self.freq[k] += 1
            else:
                if self.counts is not None and self.tags[k] is not None:
                    self.counts[0] += 1
                self.tags[k] = a
                self.freq[k] = 1
            if self.freq[k] > self.lower:
                self.lower = self.freq[k]
                self.b0 = 1 << (self.lower-1).bit_length()

    def pop(self, tick):
        heap = self.heap
        if len(heap) == 1:
            return heap.pop()[1]
        if self.greedy or heap[0][2] == self.peak:
            return heappop(heap)[1]
        u = tick//self.slot-self.edge
        a = heap[0][0]//self.slot
        if self.cert and u//self.b0-a//self.b0 < 2:
            if self.counts is not None:
                self.counts[1] += 1
            return heappop(heap)[1]
        if self.counts is not None:
            self.counts[2] += 1
        w = width(u, a) if self.cert else scale(u, a)
        if not w or u//w-a//w != (2 if self.cert else 3):
            return heappop(heap)[1]
        limit = (a//w+1)*w*self.slot
        best = 0
        stack = [1]
        if len(heap) > 2:
            stack.append(2)
        while stack:
            j = stack.pop()
            x = heap[j]
            if self.counts is not None:
                self.counts[3] += 1
            if x[0] >= limit:
                continue
            y = heap[best]
            if x[2] > y[2] or (x[2] == y[2] and x < y):
                best = j
            if 2*j+1 < len(heap):
                stack.append(2*j+1)
                if 2*j+2 < len(heap):
                    stack.append(2*j+2)
        return remove(heap, best)[1]


def reference(q, tick):
    g = min(q.heap)
    if q.greedy:
        return g[1]
    u = tick//q.slot-q.edge
    a = g[0]//q.slot
    b = 1 << (q.lower-1).bit_length()
    if q.cert and u//b-a//b < 2:
        return g[1]
    threshold = 2 if q.cert else 3
    w = 1
    while u//w-a//w >= threshold:
        w *= 2
    w //= 2
    if not w or u//w-a//w != threshold:
        return g[1]
    return min((x for x in q.heap if x[0]//q.slot//w == a//w),
               key=lambda x: (-x[2], x))[1]


def replay(name, args, oracle=None, scheduler=Scheduler):
    jobs, offsets, prop = args
    slot = 1 if oracle is not None else 24
    events = [[] for _ in offsets[:-1]]
    for i, (r, s, _, _) in enumerate(jobs):
        events[s].append((r, i))
    traces, flows = [], {}
    counts = [0]*5
    hops = changed = 0
    for edge, arrivals in enumerate(events):
        arrivals.sort()
        trace = []
        traces.append(trace)
        q = scheduler(name, edge, slot, counts)
        free = k = 0
        seen = set()
        while k < len(arrivals) or q.heap:
            t = free if q.heap else max(free, arrivals[k][0])
            batch = []
            while k < len(arrivals) and arrivals[k][0] <= t:
                arrival, i = arrivals[k]
                k += 1
                r, s, d, length = jobs[i]
                assert s <= edge < d and arrival >= r+(edge-s)*(length+prop) and i not in seen
                seen.add(i)
                batch.append((r+offsets[s], i, d))
                q.add(*batch[-1])
                if oracle is not None:
                    assert q.lower <= oracle and q.b0 <= 1 << (oracle-1).bit_length()
            tick = t+offsets[edge]
            expected = reference(q, tick)
            root = q.heap[0][1]
            before = counts[4]
            i = q.pop(tick)
            if counts[4] != before:
                expected = root
            changed += expected != root
            assert i == expected and t >= free
            trace.append((batch, tick, i))
            r, s, d, length = jobs[i]
            free = t+length
            hops += 1
            if edge+1 == d:
                assert i not in flows
                flows[i] = free+prop-r
                if oracle is not None:
                    b = 1 << (oracle-1).bit_length()
                    assert (t-edge)//b <= (r-d)//b+3 and flows[i] <= 4*b-1
            else:
                events[edge+1].append((free+prop, i))
    assert len(flows) == len(jobs) and hops == sum(d-s for _, s, d, _ in jobs)
    span = max(jobs[i][0]+flows[i] for i in flows)-min(job[0] for job in jobs)
    return dict(max=max(flows.values()), p99=sorted(flows.values())[(99*len(jobs)-1)//100],
                hops=hops, loss=len(jobs)-len(flows), work=sum(x[3] for x in jobs),
                ticks=span, changed=changed, evictions=counts[0], skipped=counts[1],
                scales=counts[2], visited=counts[3], **({"vetoes": counts[4]} if scheduler is not Scheduler else {})), traces


def dense():
    draw = rng(440001)
    for _ in range(64):
        k, n = 2+draw(5), 5+draw(3)
        jobs = []
        for _ in range(n):
            r, s = draw(12), draw(k)
            jobs.append((r, s, s+1+draw(k-s), 1))
        yield jobs, [0]*(k+1), 0


def ordinary(p, skew, seed):
    draw = rng(seed)
    jobs = [(2400*t+draw(24), s, 11, 8) for t in range(32) for s in range(6)
            for _ in range(4)]
    for s, d in ((0, 11), (2, 10)):
        jobs.extend((t, s, d, 24) for t in range(draw(p), 32*2400, p))
    offsets = [draw(13)-6 for _ in range(12)]
    return jobs, offsets if skew else [0]*12, 1


def service(name, trace):
    for edge, steps in enumerate(trace):
        q = Scheduler(name, edge, 24)
        for batch, tick, expected in steps:
            for item in batch:
                q.add(*item)
            assert q.pop(tick) == expected


def measure(panel):
    writer = None
    if panel == 'ordinary':
        inputs = [(p, skew, seed, ordinary(p, skew, seed)) for p in (64, 56)
                  for skew in (0, 1) for seed in SEEDS]
    elif panel == 'stress':
        inputs = [(9, mixed, 'stream' if stream else 'wave', stress(9, mixed, stream))
                  for mixed in (0, 1) for stream in (False, True)]
    else:
        raise ValueError(panel)
    for index, (p, skew, seed, args) in enumerate(inputs):
        record = {n: replay(n, args) for n in NAMES}
        samples = {n: [] for n in NAMES}
        if panel == 'ordinary':
            for rep in range(3):
                shift = (index+2*rep) % len(NAMES)
                for name in NAMES[shift:]+NAMES[:shift]:
                    trace = record[name][1]
                    cpu, wall = process_time_ns(), perf_counter_ns()
                    service(name, trace)
                    samples[name].append((perf_counter_ns()-wall, process_time_ns()-cpu))
        for name, (metrics, trace) in record.items():
            peak = ''
            if (p, skew, seed) == (56, 1, SEEDS[0]):
                gc.collect()
                tracemalloc.start()
                service(name, trace)
                peak = tracemalloc.get_traced_memory()[1]
                tracemalloc.stop()
            row = dict(param=p, skew=skew, sample=seed, name=name, packets=len(args[0]),
                       digest=sha256(repr(args).encode()).hexdigest(), **metrics, peak=peak)
            for k, label in enumerate(('wall', 'cpu')):
                vals = [pair[k] for pair in samples[name]]
                row[label] = median(vals) if vals else ''
                row[label+'_passes'] = ':'.join(map(str, vals))
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    measure(sys.argv[1])
