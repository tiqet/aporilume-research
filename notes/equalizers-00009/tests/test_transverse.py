"""Frozen interval and geometric controls."""
import unittest
from simulations import transverse as t


class Transversality(unittest.TestCase):
    def test_outward(self):
        d = t.D
        self.assertEqual(t.mul((-1,2),(-2,3)), (-1,1))
        self.assertEqual(t.inv((-2*d,-d)), (-d,-d//2))
        with self.assertRaises(ValueError):
            t.inv((-1,1))
        self.assertEqual(t.root(1000), (d,d+1))

    def test_witness(self):
        (lo,hi), row = t.certificate()
        self.assertTrue(-1524*t.D < lo*10**18 <= hi*10**18 < -1523*t.D)
        self.assertLess((hi-lo)*10**30, t.D)
        self.assertLess(1000*row,48*t.D)

    def test_reflection(self):
        self.assertTrue(t.reflection())

    def test_slices(self):
        self.assertEqual(t.slices(), (450,150))
