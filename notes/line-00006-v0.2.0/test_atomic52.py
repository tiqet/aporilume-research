"""Finite proof challenges. No performance or random sampling."""
from itertools import product
import unittest

from atomic52 import atomic_feasible, compulsory, cells, penalty, schedule


class AtomicTests(unittest.TestCase):
    def test_exact_atomic(self):
        for k, p in product(range(3, 8), repeat=2):
            bound = max(k, p+2)
            self.assertTrue(atomic_feasible(k, p, bound))
            self.assertFalse(atomic_feasible(k, p, bound-1))
            self.assertEqual(compulsory(k, p), (k-1)*p+1)

    def test_cells(self):
        for k in (3, 4, 8, 16, 32, 64, 128):
            self.assertEqual(cells(k, k), k+1)

    def test_phase(self):
        for m in (1, 2, 3):
            p = 4*m
            q = p+1
            for a, b in product(range(p), range(q)):
                total = 0
                for r in range(p*q):
                    cost = penalty(p, m, a, b, r)
                    total += cost
                    for x in range(r, r+m*p):
                        if x % p == a:
                            y = x+1
                            while y % q != b:
                                y += 1
                            self.assertGreaterEqual(y-x-1, cost)
                self.assertEqual(2*total, p*(p-m)*(p-m+1))
                self.assertGreaterEqual(4*total, p*p*q)

    def test_controls(self):
        # Equal periods, aligned phases: the second edge never adds waiting.
        for x in range(0, 100, 8):
            self.assertEqual((1-x-1) % 8, 0)
        # With consecutive periods the next first-edge slot can wrap the delay.
        self.assertEqual((0-0-1) % 9, 8)
        self.assertEqual((0-8-1) % 9, 0)
        self.assertEqual(penalty(8, 2, 0, 0, 0), 0)

    def test_offline(self):
        for m in (1, 2):
            p = 4*m
            block = 2*p*(p+1)
            horizon = 2*m*p*block
            for base in range(0, horizon, block):
                for r in range(base, base+block//2):
                    for j in range(1, 2*m+1):
                        size = p+(j % 2 == 0)
                        previous = 0
                        probes = locals_sent = 0
                        for release, start, duration in schedule(size, horizon, r+j):
                            self.assertGreaterEqual(start, max(previous, release))
                            previous = start+duration
                            self.assertLessEqual(previous-release, 2*(p+1))
                            if duration == 1:
                                probes += 1
                                self.assertEqual(start, r+j)
                            else:
                                self.assertEqual((release, duration), (locals_sent*size, size))
                                locals_sent += 1
                        self.assertEqual((probes, locals_sent), (1, horizon//size))
                        self.assertEqual(previous, horizon+(r+j) % size+1)