import unittest
from simulations import tube9 as w


class Tube(unittest.TestCase):
    def test_tail_and_rounding(self):
        a = w.Ball([w.S]+[0]*33+[w.S])
        self.assertGreaterEqual((a*a).err, w.S)
        self.assertEqual((a*a).c[-1], 2*w.S)
        self.assertGreaterEqual((w.Ball([-1])*w.Ball([1])).err, 1)

    def test_defect(self):
        a = [[w.Ball([w.S,w.S//10])]]
        self.assertLess(w.defect(a, [[w.S]])[0], w.S//2)
        self.assertGreaterEqual(w.defect(a, [[0]])[0], w.S)

    def test_trace(self):
        b = w.base()
        self.assertEqual(len(b), 6)
        self.assertTrue(all(b[i][i].norm() == 0 for i in range(6)))
        self.assertLessEqual(abs(w.targets(b)[0].c[0]-3015*w.S//100), 200)
