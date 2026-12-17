"""Exact witnesses for the defect-budget hierarchy."""
from fractions import Fraction as Q
import unittest

from defect import compress, matrix, reduce_graph, panel, energy, reset


class DefectTests(unittest.TestCase):
    def test_cycle(self):
        for n in (3, 7, 12):
            path = {(i, i + 1): Q(1) for i in range(n)}
            ramp = list(range(1, n + 1))
            self.assertEqual(energy(matrix(n, path | {(0, n): Q(1)}), ramp),
                             (n + 1) * energy(matrix(n, path), ramp))
            self.assertEqual(reduce_graph(n, path)[0], [])

    def test_mark_survives_series_reduction(self):
        edges = {(0, 1): Q(2), (1, 2): Q(2), (0, 2): Q(1),
                 (0, 3): Q(1), (0, 4): Q(1), (2, 3): Q(1),
                 (3, 4): Q(1), (2, 4): Q(1)}
        keep, graph, marks, _ = reduce_graph(4, edges, {(1, 2)})
        self.assertEqual(keep, [2, 3, 4])
        self.assertEqual(graph[0, 2], 2)
        self.assertEqual(marks, {(0, 2)})

    def test_disconnected_forest_and_sampling(self):
        edges = {(i, i + 1): Q(1) for i in range(0, 12, 3)}
        edges.update({(i, i + j): Q(1) for i in range(1, 12, 3) for j in (1,)})
        edges.update({(i, i + 2): Q(1, 100) for i in range(0, 12, 3)})
        b = compress(11, edges)
        self.assertEqual(len(b), 9)
        self.assertEqual(sum(b.values()), 8 * 32 + Q(8, 100))

    def test_polynomial(self):
        for x in (Q(1, 48), Q(1, 2), Q(1)):
            y = reset([[Q(1)]], [[x]])[0][0]
            self.assertLessEqual(abs(y - 1), Q(1, 2))

    def test_panel(self):
        rows = list(panel(3))
        self.assertEqual(len(rows), 10)
        self.assertTrue(all(row[-1] for row in rows))
