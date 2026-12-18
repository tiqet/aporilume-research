import unittest
from engineering.simulations.relay48 import audit, SCALE
from engineering.simulations.relay50 import budgets, capacities


class VisitTests(unittest.TestCase):
    def test_visit_bound_and_repeated_id(self):
        jobs = [(0, 0, 1, 1)]*513
        args = jobs, [0, 0, 0], 1
        cap = capacities(args)
        self.assertEqual(cap, [513, 1])
        log = [f'A 0 {i} 0' for i in range(len(jobs))]
        for i in range(len(jobs)):
            t = i*2*SCALE
            end = t+2*SCALE
            log += [f'D 0 {i} {t} {t}', f'R 0 {i} {end} {end} 64']
        with self.assertRaises(AssertionError):
            audit(args, 'C8', log)
        self.assertEqual(audit(args, 'C8', log, cap)['peak'], 513)
        with self.assertRaises(AssertionError):
            audit(args, 'C8', log+['A 0 0 999999999'], cap)

    def test_debt(self):
        args = [(0, 0, 1, 1)], [0, 0], 1
        log = ['A 0 0 1', 'D 0 0 2 3', f'R 0 0 {2*SCALE+10} {2*SCALE+12} 64']
        row = budgets(args, log, 2)[0]
        self.assertEqual((row['late_ns'], row['socket_ns'], row['margin_ns']), (7, 2, -9))
