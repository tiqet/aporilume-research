"""Exact small instances and signed arithmetic regression checks."""
from collections import defaultdict
from itertools import combinations_with_replacement
import unittest

from engineering.simulations.guard40 import scale, replay, witness, certificates
from engineering.simulations.virtual38 import stress
from physical import optimum


class GuardTests(unittest.TestCase):
    def test_scale(self):
        for a in range(-80, 81):
            for u in range(-80, 81):
                w = max((b for b in (1, 2, 4, 8, 16, 32, 64, 128)
                         if u//b-a//b >= 3), default=0)
                self.assertEqual(scale(u, a), w)

    def test_dense(self):
        types = [(r, s, d, 1) for r in range(3) for d in (1, 2) for s in range(d)]
        for n in range(1, 6):
            for jobs in combinations_with_replacement(types, n):
                f = optimum([(r, s, d) for r, s, d, _ in jobs])
                for order in (jobs, jobs[::-1]):
                    result = replay('Guard', (order, [0]*3, 0), unit=True, bound=f)
                    self.assertLess(result['max'], 10*f)

    def test_non_sparse(self):
        for b in (2, 4, 16, 64):
            self.assertEqual(witness(b), list(range(3*b, 4*b)))

    def test_development(self):
        self.assertEqual(certificates(), (30000, 200, 10337))

    def test_stress_clock(self):
        # Same inputs, global physical clock; neither the heap nor its rank functions.
        for mixed, expected in ((False, (10896, 72)), (True, (6125, 58))):
            for stream, worst in enumerate(expected):
                jobs, skew, propagation = stress(10, mixed, stream)
                arrivals = defaultdict(list)
                raw = []
                for i, (r, s, d, _) in enumerate(jobs):
                    arrivals[r].append((s, i))
                    raw.append(r+skew[s]-24*d)
                waiting = defaultdict(set)
                free = [0]*len(skew)
                done = {}
                t = 0
                while arrivals or waiting:
                    for j, i in arrivals.pop(t, ()):
                        waiting[j].add(i)
                    for j in list(waiting):
                        if free[j] > t:
                            continue
                        q = waiting[j]
                        p = min(q, key=lambda i: (raw[i], i))
                        row = (t+skew[j])//24-j
                        stamp = raw[p]//24
                        width = 1
                        while row//width-stamp//width >= 3:
                            width *= 2
                        width //= 2
                        if width and row//width-stamp//width == 3:
                            eligible = (i for i in q if raw[i]//(24*width) == stamp//width)
                            p = min(eligible, key=lambda i: (-jobs[i][2], raw[i], i))
                        q.remove(p)
                        if not q:
                            del waiting[j]
                        r, _, d, length = jobs[p]
                        free[j] = t+length
                        end = free[j]+propagation
                        if d == j+1:
                            done[p] = end-r
                        else:
                            arrivals[end].append((j+1, p))
                    t += 1
                self.assertEqual(len(done), len(jobs))
                self.assertEqual(max(done.values()), worst)
