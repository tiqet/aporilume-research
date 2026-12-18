"""Generate immutable offers and verify a local relay's actual admission calendars."""
from hashlib import sha256
from statistics import mean

from .certified44 import Scheduler, ordinary, reference
from .virtual38 import stress


SCALE = 64000
POLICIES = [('Greedy', 'flat'), ('Greedy', 'run'), ('C8', 'flat'), ('C8', 'run')]
FIELDS = 'cpu setup scheduler hops retries peak transferred allocated rss_kib sndbuf rcvbuf resolution'.split()


def cases(test):
    if test:
        yield 'check', ([(0, 0, 2, 1)]*12+[(0, 0, 1, 24)]*8+[(0, 1, 2, 8),
                         (192, 0, 2, 8), (384, 0, 2, 8)], [-6, 6, 0], 1)
    else:
        yield 'single', ([(0, 0, 11, 24)], [0]*12, 1)
        yield 'ordinary', ordinary(56, 1, 460007)
        yield 'wave', stress(9, True, False)
        yield 'stream', stress(9, True, True)


def encode(args):
    jobs, offsets, prop = args
    assert prop == 1
    lines = [f'{len(offsets)-1} {len(jobs)}', *map(str, offsets[:-1])]
    for i in sorted(range(len(jobs)), key=lambda p: (jobs[p][0], p)):
        lines.append(' '.join(map(str, (i, *jobs[i]))))
    return ('\n'.join(lines)+'\n').encode()


def audit(args, name, lines, capacities=None):
    jobs, offsets, prop = args
    qs = [Scheduler(name, j, 24) for j in range(len(offsets)-1)]
    position = [job[1] for job in jobs]
    busy, waiting, ready, admitted, done = {}, {}, {}, {}, {}
    queue, decision, serial, pacing, transfer, forwarding = [], [], [], [], [], []
    clock = peak = transferred = 0
    ids = sha256()
    for line in lines:
        kind, *numbers = line.split()
        j, i, t, *more = map(int, numbers)
        assert 0 <= i < len(jobs) and 0 <= j < len(qs)
        r, s, d, length = jobs[i]
        assert clock <= t and s <= j == position[i] < d and t >= r*SCALE
        clock = t
        q = qs[j]
        if kind == 'A':
            assert not more and i not in waiting
            if s == j:
                assert i not in admitted
                admitted[i] = t
            else:
                forwarding.append(t-ready.pop(i))
            q.add(r+offsets[s], i, d)
            peak = max(peak, len(q.heap))
            assert len(q.heap) <= (512 if capacities is None else capacities[j])
            waiting[i] = t
        elif kind == 'D':
            begin, = more
            assert begin >= t and j not in busy and i in waiting
            assert reference(q, t//SCALE+offsets[j]) == i
            assert q.pop(t//SCALE+offsets[j]) == i
            queue.append(t-waiting.pop(i))
            decision.append(begin-t)
            serial.append(length*SCALE)
            busy[j] = i, begin+(length+prop)*SCALE
            ids.update(f'{j}:{i};'.encode())
            clock = begin
        else:
            assert kind == 'R'
            end, size = more
            packet, target = busy.pop(j)
            assert packet == i and size == length*64 and end >= t >= target
            transferred += size
            pacing.append(t-target)
            transfer.append(end-t)
            position[i] += 1
            clock = end
            if j+1 == d:
                assert i not in done
                done[i] = end
            else:
                ready[i] = end
    assert not (busy or waiting or ready) and len(done) == len(admitted) == len(jobs)
    assert all(not q.heap for q in qs)
    hops = sum(d-s for _, s, d, _ in jobs)
    assert hops == len(queue) == len(transfer)
    assert transferred == sum((d-s)*n*64 for _, s, d, n in jobs)
    offer = [r*SCALE for r, _, _, _ in jobs]
    lag = [admitted[i]-r for i, r in enumerate(offer)]
    span = max(done.values())-min(offer)
    payload = sum(n*64-16 for _, _, _, n in jobs)
    result: dict = dict(delivered=len(done), hops=hops, transferred=transferred, peak=peak,
                  drops=len(jobs)-len(done), ids=ids.hexdigest(), payload=payload,
                  goodput_bps=payload*8000000000/span, span=span,
                  admission_span=max(admitted.values())-min(offer),
                  late=sum(x > SCALE for x in lag), slips=sum(x > SCALE for x in pacing))
    for label, seq in [('offer', [done[i]-r for i, r in enumerate(offer)]),
                       ('admit', [done[i]-admitted[i] for i in done]), ('lag', lag),
                       ('queue', queue), ('decision', decision), ('serial', serial),
                       ('pace', pacing), ('socket', transfer), ('forward', forwarding)]:
        seq = sorted(seq or [0])
        result[label+'_max'] = seq[-1]
        result[label+'_p99'] = seq[(99*len(seq)-1)//100]
        result[label+'_p999'] = seq[(999*len(seq)-1)//1000]
        result[label+'_mean'] = round(mean(seq), 2)
    return result
