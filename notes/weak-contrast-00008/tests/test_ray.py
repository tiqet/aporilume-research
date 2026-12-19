"""Deterministic edge cases for weak-contrast reductions."""
from fractions import Fraction as F
import unittest
from simulations import ray as ray


class RayTest(unittest.TestCase):
    def test_leading_isolates(self):
        b = ray.matrix(5, lambda i,j: int({i,j} == {2,3}))
        joined = ray.connect(b)
        self.assertEqual(len(ray.tree(joined)[0]),5)
        self.assertEqual(ray.diag(joined),[0]*5)
        self.assertEqual(ray.mean_cut(b,2),ray.mean_cut(joined,2))
        with self.assertRaises(ValueError):
            ray.connect(ray.matrix(5,lambda i,j: 0))

    def test_disconnect(self):
        b = ray.matrix(5, lambda i,j: int({i,j} == {0,1}))
        with self.assertRaises(ValueError):
            ray.tangent(b, [1,1,1,1,-4])
        c = ray.connect(b)
        self.assertEqual(ray.diag(c), [0]*5)
        self.assertEqual(ray.diag(ray.bracket(ray.tangent(c, [1,1,1,1,-4]), c)), [1,1,1,1,-4])

    def test_third_order(self):
        b = ray.conference()
        self.assertEqual(ray.mul(b,b), [[5*(i==j) for j in range(6)] for i in range(6)])
        self.assertEqual(ray.terms(b,(0,1,2)), (9, -6))
        self.assertEqual(ray.terms(b,(0,1,3)), (9, 6))

    def test_double(self):
        for n, expected in [(6,F(1,30)),(9,F(1,54)),(12,F(1,88))]:
            b = ray.triangle(n)
            self.assertEqual(ray.terms(b,(0,1))[0]-ray.mean_cut(b,2), expected)
