"""Physical-clock challenges of source-cut inequalities, not network timings."""
import unittest
from itertools import product
from math import comb

from dominance42 import family, play, start
from test_reservation import flow


class SourceCutTests(unittest.TestCase):
    def test_all_cuts(self):
        for m, factor in product((1, 2, 4, 8), (1, 2)):
            d = 2*m+2
            h = d*factor
            jobs, plan = family(m, h)
            self.assertLessEqual(flow(jobs, plan), 3*h+d)
            for policy in ('greedy', 'reverse', 'ftg', 'guard2', 'idle'):
                full = play(jobs, policy)
                full_cost = flow(jobs, full)
                for p in range(1, m+1):
                    left = start(p)
                    s = (left-1)*h
                    t = s+(p+1)*h
                    prev = sum(edge == left-1 and tick < edge+s and jobs[i][2] > left
                               for (i, edge), tick in full.items())
                    launched = 0
                    for q in range(p+1):
                        j = left+q
                        prefix = [job for job in jobs if job[1] <= j]
                        cut = play(prefix, policy)
                        cost = flow(prefix, cut)
                        self.assertEqual({k:v for k,v in full.items() if k[1] <= j},
                                         {k:v for k,v in cut.items() if k[1] <= j})
                        x = sum(edge == j and tick < j+t and jobs[i][1] == j
                                and jobs[i][2] > j+1 for (i, edge), tick in full.items())
                        launched += x
                        if q < p:
                            gap = cost-(p+1)*h
                            end = s+q*h+max(cost, (p+1)*h)
                            protected = [tick-j for (i, edge), tick in cut.items()
                                         if edge == j and jobs[i][0]-jobs[i][2] < s+q*h]
                            self.assertEqual(len(protected), (p+q+1)*h)
                            self.assertLess(max(protected), end)
                            self.assertLessEqual(sum(u >= s for u in protected)+x, end-s)
                            self.assertGreaterEqual(gap, -prev)
                            self.assertLessEqual(x, prev+max(0, gap))
                            self.assertGreaterEqual(gap, x-2*prev)
                            if (m, h, policy, p, q) == (4, 10, 'guard2', 4, 0):
                                self.assertEqual((cost, prev, x), (48, 10, 10))
                                self.assertLess(gap, x-prev)  # falsified original bound
                        else:
                            self.assertEqual(x, 0)
                            early = sum(edge == j and tick < j+t and jobs[i][2] > j+1
                                        for (i, edge), tick in full.items())
                            self.assertLessEqual(early, launched)
                        if policy in ('greedy', 'reverse'):
                            self.assertEqual(cost, (p+1)*h)
                    if p == m:
                        self.assertGreaterEqual(full_cost, (p+1)*h-prev)

    def test_tied_types(self):
        jobs, _ = family(2, 6)
        seen = set()
        for mask in range(1 << 12):
            plan = play(jobs, 'greedy', mask)
            self.assertEqual(flow(jobs, plan), 18)
            seen.add(tuple(plan[i, 3] for i, job in enumerate(jobs)
                           if job[1] == 3 and job[2] == 4))
        self.assertEqual(len(seen), comb(12, 6))