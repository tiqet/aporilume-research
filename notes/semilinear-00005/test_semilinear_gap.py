"""Exact small-prior diagnostics, not a proof of the universal comparison."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import unittest


# Six equal sectors of the plane, crossed with an independent sign.
SECTORS = ((1, 1, 1), (-1, 1, 1), (-1, -1, 1),
           (-1, -1, -1), (1, -1, -1), (1, 1, -1))
PRIOR = [row + (s,) for row in SECTORS for s in (-1, 1)]


def bayes(mask, b):
    groups = defaultdict(list)
    for x in PRIOR:
        key = tuple(v for v, seen in zip(x, mask) if seen)
        groups[key].append(sum(u*v for u, v in zip(x, b)))
    return sum(sum(y*y for y in group) - Q(sum(group)**2, len(group))
               for group in groups.values()) / len(PRIOR)


def residual(mask, b):
    # Coordinates (x, y*sqrt(3)) of the planar target.
    vectors = [(1, 0), (Q(1, 2), Q(1, 2)), (-Q(1, 2), Q(1, 2))]
    x, y = (sum(w*v[j] for w, v in zip(b, vectors)) for j in (0, 1))
    observed = [v for v, flag in zip(vectors, mask) if flag]
    plane = x*x + 3*y*y
    if len(observed) == 1:
        u, v = observed[0]
        plane -= (x*u + 3*y*v)**2
    elif len(observed) >= 2:
        plane = 0
    return plane + (0 if mask[-1] else b[-1]**2)


class SemilinearTests(unittest.TestCase):
    def test_all_subsets_and_targets(self):
        count = 0
        for mask in product((False, True), repeat=4):
            for b in product((-1, 0, 1), repeat=4):
                d = residual(mask, b)
                self.assertGreaterEqual(d, 0)
                self.assertGreaterEqual(11*bayes(mask, b), 7*d)
                count += 1
        self.assertEqual(count, 16*81)

    def test_unscaled_projection_fails(self):
        mask, b = (False,)*4, (1, 1, 0, 0)
        self.assertEqual(bayes(mask, b), Q(8, 3))
        self.assertEqual(residual(mask, b), 3)

    def test_unbiased_single_draw(self):
        # Equal chance to see x1 or x2. Unbiased rules are x1+a and x2-a.
        for a in (Q(-1), Q(-1, 3), Q(0), Q(1, 2), Q(1)):
            losses = []
            for x, y in product((-1, 1), repeat=2):
                mean = Q(x+y, 2)
                self.assertEqual((x+a+y-a)/2, mean)
                losses.append(((x+a-mean)**2 + (y-a-mean)**2)/2)
            self.assertEqual(max(losses), (1+abs(a))**2)
        for eps in (Q(1, 100), Q(1, 2), Q(1)):
            # G has off-diagonal -1. G_eps has off-diagonal -1+eps.
            trace = Q(1, 2) - (-1+eps)/2
            self.assertGreaterEqual(trace, 1-eps)
            self.assertEqual(trace, 1-eps/2)
