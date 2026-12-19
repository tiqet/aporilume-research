"""Run from this directory: python3 -m unittest -v test_check."""
import subprocess
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path


def cli(*args):
    return subprocess.run([sys.executable, '-B', str(Path(__file__).with_name('check.py')),
                           *map(str, args)], capture_output=True, text=True)


class Certificates(unittest.TestCase):
    def rows(self, *args):
        result = cli(*args)
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines[0], 'scale sign raw restricted uniform trace capacity quadratic')
        rows = [tuple(map(F, line.split())) for line in lines[1:-1]]
        best = max((max(row[4:]) for row in rows), default=0)
        self.assertEqual(lines[-1], f'y_k - x_k >= {best} (certified lower bound, not optimum)'
                         if best else 'inconclusive')
        return rows

    def test_trace_beyond_uniform(self):
        rows = self.rows(3, '1/2', 1, 1, 1, 1, 5, 5)
        self.assertEqual([r[:2] for r in rows],
                         [(b, s) for b in (F(1, 2), 1, 5) for s in (-1, 1)])
        self.assertFalse(any(r[4] for r in rows))
        self.assertEqual(rows[3][2:], (3, 3, 0, F(96158, 44462565), F(96158, 44462565), 0))
        self.assertEqual(rows[4][2:4], (1, 0))

    def test_capacity_in_original_units(self):
        rows = self.rows(2, '1/2', 1, 1, 5, 17)
        self.assertFalse(any(r[5] for r in rows))
        self.assertEqual(rows[1], (F(1, 2), 1, 3, 3, F(5715491, 189460944),
                                   0, F(2209819, 56055920), 0))

    def test_boundary_update_and_restriction(self):
        rows = self.rows(3, 101, 11, 2, 1, 1, 1)
        self.assertEqual(rows[1], (1, 1, 6, 5, F(101952614, 15422845415), 0, 0,
                                   F(10657689847620246083, 397857284016748625920)))

    def test_inconclusive(self):
        self.assertEqual(self.rows(2, 1, 1, 1, 1), [])
        for case in [(3, 2, 2, 2, 1, 1, 1), (2, '1/2', 3, 1, 1, 1),
                     (4, '1/3', '2/3', 4, 1, 1, 1, 1), (5, '1/2', 2, 3, 4, 1, 1, 1, 1)]:
            rows = self.rows(*case)
            self.assertTrue(rows)
            self.assertFalse(any(any(r[4:]) for r in rows))

    def test_exact_integer_input(self):
        from check import certificates
        rows = list(certificates(3, [1, 2, 2, 2, 2, 10, 10]))
        self.assertEqual(rows[3][5], 2 * F(96158, 44462565))
        self.assertEqual(list(certificates(3, [3, 3, 3, 3, 1, 1, 1]))[3][4],
                         F(15768504, 1587435907))
        self.assertTrue(all(isinstance(x, F) for row in rows for x in row[4:]))

    def test_invalid(self):
        for k, x in [(1, 1), (3, 1), ('2/1', 1), (2, 0), (2, -1),
                     (2, '1/0'), (2, '0.5'), (2, 'nan')]:
            result = cli(k, 1, 1, 1, x)
            self.assertEqual(result.returncode, 2)
            self.assertIn('error:', result.stderr)
            self.assertNotIn('Traceback', result.stderr)


if __name__ == '__main__':
    unittest.main()
