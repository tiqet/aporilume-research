"""Independent physical optimum, certificate safety and signed frame controls."""
from itertools import combinations, combinations_with_replacement, permutations
import unittest

from engineering.simulations.certified44 import Scheduler, dense, replay, width
from test_reservation import optimum


class CertificateTests(unittest.TestCase):
    def test_projection(self):
        # Post-screen proof diagnostic, not another latency panel. Edge zero.
        def span(group):
            return len(group)-1+min(r for r, d in group)-max(r-d for r, d in group)

        def cost(order):
            t = value = 0
            for r, d in order:
                t = max(t, r)
                value = max(value, t+d-r)
                t += 1
            return value

        types = [(r, d) for r in range(3) for d in (1, 2, 3)]
        for jobs in combinations_with_replacement(types, 4):
            lower = max(span(g) for n in range(1, 5) for g in combinations(jobs, n))
            self.assertEqual(lower, min(map(cost, permutations(jobs))))

    def test_projection_veto(self):
        w = 4
        jobs = [(0, w)]*w + [(1, w)]*w + [(w-1, w-1)] + [(w, w)]*(w-1)
        q = Scheduler('C8', 0, 1)
        for t in range(2*w+1):
            for i, (r, d) in enumerate(jobs):
                if r == t:
                    q.add(r, i, d)
            if t < 2*w:
                self.assertLess(q.pop(t), 2*w)
        self.assertEqual((q.lower, q.heap[0][1]), (w, 2*w))
        self.assertEqual(width(2*w, q.heap[0][0]), w)
        lower = len(q.heap)-1+min(a+d for a, _, d in q.heap)-max(a for a, _, _ in q.heap)
        self.assertEqual(lower, 2*w-2)
        self.assertGreater(q.pop(2*w), 2*w)

    def test_bad_observations(self):
        jobs = [(0, 0, 1), (8, 0, 1)]
        f = optimum(jobs)
        q = Scheduler('C8', 0, 1)
        q.add(0, 0, 1)
        q.pop(0)
        q.add(8, 1, 1)
        self.assertEqual(q.lower, f)
        self.assertGreater(2, f)  # collision without reset
        bad = Scheduler('C8', 0, 1)
        bad.add(0, 0, 1)
        bad.add(0, 0, 1)  # invalid duplicate notification of one packet
        self.assertGreater(bad.lower, optimum(jobs[:1]))
        keep = Scheduler('C1', 0, 1)
        for i in range(3):
            keep.add(0, i, 1)
        keep.add(8, 3, 1)
        self.assertEqual(keep.lower, 3)

    def test_signed_and_parity(self):
        for u in range(-40, 41):
            for a in range(-40, 41):
                self.assertEqual(width(u, a), max((b for b in (1, 2, 4, 8, 16, 32, 64)
                                                   if u//b-a//b >= 2), default=0))
        for f in (-4, -3, 2, 3):
            b = 8
            old = (f-3)*b
            new = (f-2)*b
            self.assertEqual(width(f*b, old), b if f%2 else 2*b)
            self.assertEqual(width(f*b, new), b)
            for name in ('C1', 'C8', 'Peak'):
                q = Scheduler(name, 0, 1)
                for i, (a, d) in enumerate(((new, 1), (new+1, 2), (new+b, 7), (old, 1))):
                    q.add(a+d, i, d)
                self.assertEqual(q.pop(f*b), 3)
                self.assertEqual(q.pop(f*b+1), 1)

    def test_dense(self):
        for jobs, clocks, prop in dense():
            f = optimum([job[:3] for job in jobs])
            for order in (jobs, jobs[::-1]):
                for name in ('C8', 'C1', 'Peak'):
                    result, _ = replay(name, (order, clocks, prop), f)
                    self.assertLess(result['max'], 8*f)