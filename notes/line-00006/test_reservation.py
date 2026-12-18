"""Physical-clock falsifiers for the two-frame theorem."""
from itertools import combinations_with_replacement, product
import unittest

from reservation import phase, online


def optimum(jobs):
    # Enumerate all zealous physical actions, keeping the best past cost per state.
    end = tuple(d for _, _, d in jobs)
    states = {tuple(i for _, i, _ in jobs): 0}
    for t in range(max(r for r, _, _ in jobs) + sum(d-i for _, i, d in jobs)):
        after = {}
        for pos, past in states.items():
            queues = {}
            for p, j in enumerate(pos):
                if j < end[p] and jobs[p][0] <= t:
                    queues.setdefault(j, []).append(p)
            for move in product(*queues.values()):
                nxt = list(pos)
                cost = past
                for p in move:
                    nxt[p] += 1
                    if nxt[p] == end[p]:
                        cost = max(cost, t + 1 - jobs[p][0])
                state = tuple(nxt)
                after[state] = min(after.get(state, cost), cost)
        states = after
    return states[end]


def flow(jobs, plan):
    used = set()
    worst = 0
    for p, (release, origin, dest) in enumerate(jobs):
        ready = release
        for edge in range(origin, dest):
            tick = plan[p, edge]
            assert tick >= ready and (tick, edge) not in used
            used.add((tick, edge))
            ready = tick + 1
        worst = max(worst, ready - release)
    assert len(used) == len(plan)
    return worst


class ReservationTests(unittest.TestCase):
    def test_chronological_input(self):
        with self.assertRaisesRegex(ValueError, 'nondecreasing'):
            online([(3, 0, 1), (0, 0, 2)])

    def test_live_prefix(self):
        # Width four. The first packet is in flight when the next batch arrives.
        jobs = [(0, 0, 4), (12, 3, 4)]
        before = online(jobs)
        jobs += [(13, 3, 5)]
        after = online(jobs)
        self.assertNotEqual(before[1, 3], after[1, 3])  # future hop is provisional
        restart = online(jobs + [(14, 0, 5)])
        for t, left, right in ((13, before, after), (14, after, restart)):
            past = {k: v for k, v in left.items() if v < t}
            self.assertIn((0, 0), past)
            self.assertNotIn((0, 3), past)
            self.assertEqual(past, {k: v for k, v in right.items() if v < t})
        flow(jobs + [(14, 0, 5)], restart)

    def test_split(self):
        jobs = [(0, 1, 2)] * 4 + [(0, 0, 2)]
        plan = phase(jobs, 2)
        assert plan is not None
        self.assertEqual(len(plan), 6)
        self.assertIn(plan[4, 0], (2, 3))
        self.assertIn(plan[4, 1], (5, 6))
        self.assertIsNone(phase([(0, 1, 2)] * 5, 2))

    def test_restarts(self):
        # Without the physical cutoff both phases use edge 3 at tick 27.
        conflict = [(8, 0, 4)] * 5 + [(9, 3, 8)]
        self.assertLess(flow(conflict, online(conflict)), 12 * optimum(conflict))
        jobs = [(t, 0, t+1) for t in (0, 1, 2, 4, 8)]
        plan = online(jobs)
        for p, (t, _, _) in enumerate(jobs):
            self.assertEqual(plan[p, 0], 3 * 2**p)  # all releases in frame zero
        self.assertLess(flow(jobs, plan), 12 * 9)

    def test_exhaustive(self):
        types = [(r, i, d) for r in range(3) for i in range(3) for d in range(i+1, 4)]
        for n in range(1, 5):
            for jobs in combinations_with_replacement(types, n):
                b = optimum(jobs)
                for planner, factor in ((lambda x: phase(x, b), 4), (online, 12)):
                    plan = planner(jobs)
                    assert plan is not None, jobs
                    self.assertLess(flow(jobs, plan), factor * b, jobs)
                    for cut in range(1, n):
                        t = jobs[cut][0]
                        if jobs[cut-1][0] < t:
                            early = planner(jobs[:cut])
                            assert early is not None, jobs
                            self.assertEqual({k:v for k,v in early.items() if v < t},
                                             {k:v for k,v in plan.items() if v < t}, jobs)
