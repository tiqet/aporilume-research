"""Exact falsification checks for Research Note 00003; no sampled paths."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod
import unittest


def blocks(n, k):
    size, extra = divmod(n - 1, k)
    return [size + (j < extra) for j in range(k)] + [1]


def schedule(n, k):
    sizes = blocks(n, k)
    logs = [Q(1)]
    for m in reversed(sizes[:-1]):
        logs.insert(0, logs[0] * Q(n - 1, n - 1 + m))
    step = lcm(*((x / n).denominator for x in logs))
    d = step * ((31 + step) // step)
    roots = [2 ** int(x * d / n) for x in logs]
    return [(Q(r ** n, k + 1), r, m) for r, m in zip(roots, sizes)]


def values(law, cuts):
    """Direct path oracle vs known-law and fixed-policy Bellman recursions."""
    prophet = online = Q(0)
    for path in product(law, repeat=len(cuts)):
        probability = prod(law[x] for x in path)
        prophet += probability * min(path)
        online += probability * next(x for x, t in zip(path, cuts) if x <= t)
    optimum = fixed = cuts[-1]
    for t in reversed(cuts):
        optimum = sum(p * min(x, optimum) for x, p in law.items())
        fixed = sum(p * (x if x <= t else fixed) for x, p in law.items())
    return prophet, optimum, online, fixed


class ProphetTests(unittest.TestCase):
    def test_control(self):
        # Accepting the high atom at equality costs more than waiting at 3.
        self.assertEqual(values({1: Q(1, 2), 5: Q(1, 2)}, [5, 5]), (2, 2, 3, 3))

    def test_balancing(self):
        count = 0
        for N in range(1, 13):
            for k in range(1, N + 1):
                best = prod(N + m for m in blocks(N + 1, k)[:-1])
                for breaks in combinations(range(1, N), k - 1):
                    endpoints = (0,) + breaks + (N,)
                    self.assertLessEqual(prod(N + b - a for a, b in zip(endpoints, endpoints[1:])), best)
                    count += 1
        self.assertEqual(count, 2 ** 12 - 1)

    def test_atomic_laws(self):
        count = 0
        for n in range(2, 5):
            for k in range(1, n):
                plan = schedule(n, k)
                cuts = [t for t, _, m in plan for _ in range(m)]
                target = plan[0][0] / plan[0][1]
                for atoms in combinations_with_replacement([1] + [t for t, _, _ in plan], 4):
                    law = {x: Q(atoms.count(x), 4) for x in atoms}
                    p, v, c, fixed = values(law, cuts)
                    self.assertEqual(c, fixed)
                    self.assertLessEqual(p, v)
                    self.assertLessEqual(v, c)
                    if len(law) == 1:
                        self.assertEqual(c, p)
                    bound = target
                    for t, r, m in plan:
                        avg = sum(w * min(x, t) for x, w in law.items()) / t
                        bound *= max(1, r * avg) ** m
                    self.assertLessEqual(c, bound)
                    self.assertLessEqual(bound, (17 if k == n - 1 else 21) * target * p)
                    count += 1
        self.assertEqual(count, 185)

    def test_staircase(self):
        for n in range(2, 5):
            plan = schedule(n, n - 1)
            cuts = [t for t, _, _ in plan]
            tails = [Q(1)] + [Q(1, r) for _, r, _ in plan] + [Q(0)]
            law = {x: a - b for x, a, b in zip([1] + cuts, tails, tails[1:])}
            p, v, _, _ = values(law, cuts)
            self.assertLessEqual(p, 2)
            self.assertGreaterEqual(v, cuts[0] / plan[0][1])
