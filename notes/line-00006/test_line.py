"""Physical-clock challenge for the triangular packet family."""
from collections import defaultdict, deque
import unittest


def start(p):
    return p * (p + 1) // 2


def instance(m, h):
    for p in range(m + 1):
        for i in range(start(p), start(p + 1)):
            for k in range(h):
                yield i, i + 1, i * (h + 1), k
                yield i, start(p + 2) - 1, i * (h + 1) + 2*m + 2, k


def offline(packets, h, d):
    used = set()
    worst = 0
    for i, dest, release, k in packets:
        t = i * (h + 1) + d + k + (h if dest == i + 1 else 0)
        assert t >= release
        for j in range(i, dest):
            assert (j, t) not in used
            used.add((j, t))
            t += 1
        worst = max(worst, t - release)
    return worst, len(used)


def greedy(packets, m, h, reverse):
    # No diagonal transformation: arrivals at the next router wait one tick.
    arrivals = defaultdict(list)
    for packet in packets:
        arrivals[packet[2]].append((packet[0], packet))
    active = {}
    waves = {start(p + 1) - 1: [] for p in range(m + 1)}
    done = set()
    worst = hops = short = 0
    for t in range(max(arrivals) + sum(b-a for a, b, _, _ in packets) + 1):
        for j, packet in arrivals.pop(t, ()):
            i, dest, release, k = packet
            assert i <= j < dest and t >= release + j - i
            q = active.setdefault(j, {})
            q.setdefault(packet[:3], deque()).append(packet)
        for j, q in list(active.items()):
            scores = {block: t - block[2] + block[1] - j for block in q}
            assert len(set(scores.values())) == len(scores)
            winner = max(scores, key=scores.__getitem__)
            group = q[winner]
            packet = group.pop() if reverse else group.popleft()
            if not group:
                del q[winner]
            if not q:
                del active[j]
            i, dest, release, k = packet
            hops += 1
            if j in waves and dest > j + 1:
                waves[j].append(t)
            if j + 1 == dest:
                assert packet not in done
                done.add(packet)
                worst = max(worst, t + 1 - release)
                if i == start(m) and dest == i + 1:
                    short = max(short, t + 1 - release)
            else:
                arrivals[t + 1].append((j + 1, packet))
        if not arrivals and not active:
            break
    assert done == set(packets) and len(done) == len(packets)
    return waves, worst, hops, short


class LineTests(unittest.TestCase):
    def test_wave(self):
        for m in range(1, 13):
            d = 2*m + 2
            for h in (2*d + 1, 3*d, 5*d):
                packets = list(instance(m, h))
                bound, load = offline(packets, h, d)
                self.assertEqual(bound, 2*h + d)
                for reverse in (False, True):
                    waves, worst, hops, short = greedy(packets, m, h, reverse)
                    self.assertEqual(hops, load)
                    self.assertEqual(short, (m+1)*h)
                    self.assertGreaterEqual(worst, short)
                    for p in range(m + 1):
                        j = start(p+1) - 1
                        self.assertEqual(waves[j], list(range(j + h*start(p+1),
                                                              j + h*(start(p+2)-1))))
