import unittest
from engineering.simulations.veto import VetoScheduler


class VetoTests(unittest.TestCase):
    def test_strict_veto_and_memory(self):
        for name, lower in [('Veto', 4), ('Memo', 5)]:
            q = VetoScheduler(name, 0, 1, [0]*5)
            for i, d in enumerate((3, 4, 4)):
                q.add(d, i, d)
            self.assertEqual(q.pop(8), 0)
            self.assertEqual(q.lower, lower)
            self.assertEqual(q.counts[4], 1)

    def test_equality_allows_override(self):
        q = VetoScheduler('Veto', 0, 1, [0]*5)
        q.add(3, 0, 3)
        q.add(4, 1, 4)
        self.assertEqual(q.pop(8), 1)
        self.assertEqual(q.counts[4], 0)
