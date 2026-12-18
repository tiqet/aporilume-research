"""Reject incorrect recorded decisions, serialization, or bytes before aggregation."""
import unittest
from engineering.simulations.relay48 import audit, SCALE


class RelayTests(unittest.TestCase):
    def test_log(self):
        jobs = ([(0, 0, 1, 1), (0, 0, 1, 1)], [0, 0], 1)
        log = ['A 0 0 1', 'A 0 1 2']
        for i in range(2):
            t = (3*SCALE)*i+10
            end = t+2*SCALE+1
            log += [f'D 0 {i} {t} {t+1}', f'R 0 {i} {end} {end+1} 64']
        self.assertEqual(audit(jobs, 'Greedy', log)['delivered'], 2)
        for n, value in [(2, 'D 0 1 10 11'), (3, 'R 0 0 12 13 64'),
                         (1, 'A 0 0 2'), (3, f'R 0 0 {3*SCALE} {3*SCALE+1} 63')]:
            bad = log.copy()
            bad[n] = value
            with self.assertRaises(AssertionError):
                audit(jobs, 'Greedy', bad)
        with self.assertRaises(AssertionError):
            audit(jobs, 'Greedy', log[:-1])
