"""Structural falsifiers, not a ratio benchmark."""
from collections import defaultdict
from itertools import product
import unittest

from local_frames import priority
from test_line import instance, offline
from test_reservation import flow


def literal(u, a, gap):
    return max((w for w in (1, 2, 4, 8, 16, 32, 64, 128)
                if u//w - a//w >= gap), default=0)


def served(trace, initial):
    count = 0
    for incoming in trace:
        initial += incoming
        if initial:
            count += 1
            initial -= 1
    return count


def replay(jobs, sign, aging=True):
    arrivals = defaultdict(list)
    for p, (release, origin, _) in enumerate(jobs):
        arrivals[release].append((origin, p))
    queues = defaultdict(set)
    plan = {}
    for tick in range(max(arrivals) + sum(d-i for _, i, d in jobs) + 1):
        for edge, p in arrivals.pop(tick, ()):
            queues[edge].add(p)
        for j, queue in queues.items():
            if not queue:
                continue

            def key(p):
                r, _, d = jobs[p]
                return (priority(tick, j, r, d) if aging else (d,)), sign*p

            winner = max(queue, key=key)
            queue.remove(winner)
            plan[winner, j] = tick
            if jobs[winner][2] > j+1:
                arrivals[tick+1].append((j+1, winner))
        if not arrivals and not any(queues.values()):
            break
    return plan


class LocalTests(unittest.TestCase):
    def test_physical_clock(self):
        stream = [(0, 0, 1)] + [(r, 0, 2) for r in range(32)]
        self.assertEqual(replay(stream, 1, False)[0, 0], 32)
        packets = list(instance(6, 42))
        bound, _ = offline(packets, 42, 14)
        wave = [(r, i, d) for i, d, r, _ in packets]
        for jobs, upper in ((stream, 3), (wave, bound)):
            b = 1 << (upper-1).bit_length()
            for sign in (-1, 1):
                plan = replay(jobs, sign)
                self.assertLess(flow(jobs, plan), 5*b)
                for p, (r, _, d) in enumerate(jobs):
                    last_row = plan[p, d-1] - (d-1)
                    self.assertLess(last_row // b - (r-d) // b, 5)

    def test_isolation(self):
        for b in (1, 2, 4, 8):
            for f, g, x, y in product(range(-5, 6), range(5), range(b), range(b)):
                u, a = f*b+x, (f-g)*b+y
                w = priority(u, 0, a+1, 1)[0]
                self.assertEqual(w, literal(u, a, 3))
                if g >= 3:
                    self.assertEqual(w, b)
                else:
                    self.assertLess(w, b)
        self.assertGreater(literal(4, 1, 2), 1)

    def test_prefix(self):
        for trace in product((None, False, True), repeat=4):
            arrivals = tuple(int(x is True) for x in trace)
            for initial, early in product(range(5), repeat=2):
                self.assertGreaterEqual(early + served(arrivals, initial),
                                        min(4, early + initial + sum(arrivals)))
        self.assertLess(served((0, 0, 0, 2), 0), 2)
