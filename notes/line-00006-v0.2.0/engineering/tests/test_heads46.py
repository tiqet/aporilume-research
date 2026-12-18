import unittest

from engineering.simulations.heads46 import check_order, emit, cases


class HeadTests(unittest.TestCase):
    def test_inversion(self):
        with self.assertRaises(ValueError):
            check_order([(4, 7), (4, 2)])
        with self.assertRaises(ValueError):
            check_order([(2, 1), (-1, 2)])
        check_order([(-2, 2), (-2, 7), (0, 0)])

    def test_small(self):
        for name, args in cases('small'):
            data, rows = emit(args)
            self.assertEqual(len(rows), 3)
            self.assertEqual(len({r['hops'] for r in rows}), 1)
            self.assertTrue(all(r['loss'] == 0 for r in rows))
            self.assertTrue(data.endswith(b'\n'))
