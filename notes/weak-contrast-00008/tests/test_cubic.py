"""Small exact witnesses; not an optimizer."""
from fractions import Fraction as F
import unittest
from simulations import cubic as c


class CubicTests(unittest.TestCase):
    def test_exact_series(self):
        self.assertEqual(c.audit(c.conference(),3,True),(20,720))

    def test_polynomial(self):
        b = c.family(F(5,2))
        p = c.newton([[17*x for x in row] for row in b])
        self.assertEqual(p,[1,0,-1935,0,1046075,0,-154846125])
        self.assertTrue(c.squarefree(p))
        self.assertFalse(c.squarefree(c.newton(c.family(F(2)))))

    def test_projection(self):
        b = c.family(F(2))
        sets = list(c.combinations(range(6),3))
        t = [c.triangles(b,I) for I in sets]
        self.assertEqual(c.project(6,sets,t),t)
        self.assertEqual(sum(x*x for x in t),20)
        self.assertEqual(c.project(6,sets,[F(1)]*20),[0]*20)

    def test_enclosure(self):
        self.assertLess(c.radius(c.family(F(2001,1000))),F(1,8))
        self.assertGreater(c.radius(c.family(F(5,2))),F(1,8))
