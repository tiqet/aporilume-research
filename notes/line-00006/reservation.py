"""Reference planner for the centralized line model. Jobs: (release, origin, destination)."""
from collections import defaultdict
from itertools import count, groupby


def phase(jobs, width, shift=1, cutoff=None):
    """Return (packet index, edge) -> tick, or None on infeasible relaxation."""
    cohorts = defaultdict(list)
    for p, (release, origin, dest) in enumerate(jobs):
        if dest - origin > width:
            return None
        cohorts[(release - origin) // width].append(p)
    old = defaultdict(list)
    plan = {}
    for f in sorted(set(cohorts) | {c + 1 for c in cohorts}):
        starts = defaultdict(list)
        for p in cohorts[f]:
            starts[jobs[p][1]].append(p)
        residual = defaultdict(list)
        through = []
        colors = {}
        for edge in sorted(set(old) | {j for p in cohorts[f]
                                      for j in range(jobs[p][1], jobs[p][2])}):
            room = width - len(old[edge])
            if room < 0:
                return None
            candidates = sorted(through + starts[edge], key=lambda p: (-jobs[p][2], p))
            for p in candidates[room:]:
                for j in range(edge, jobs[p][2]):
                    residual[j].append(p)
            chosen = candidates[:room]
            selected = old[edge] + chosen
            if selected and cutoff is not None and edge + f * width >= cutoff + width:
                return None
            # Interval colors: retain continuing hops, assign starts from the left.
            colors = {p: colors[p] for p in selected if p in colors}
            busy = set(colors.values())
            free = (c for c in count() if c not in busy)
            for p in selected:
                if p not in colors:
                    colors[p] = next(free)
                plan[p, edge] = edge + (f + shift) * width + colors[p]
            through = [p for p in chosen if jobs[p][2] > edge + 1]
        old = residual
    return plan


def online(jobs):
    """Replay a sequence in nondecreasing release order, batching equal ticks."""
    width = 1
    begin = stop = 0
    closed = {}
    current = {}
    for release, batch in groupby(jobs, key=lambda job: job[0]):
        if stop and release < jobs[stop-1][0]:
            raise ValueError('release times must be nondecreasing')
        prev = stop
        stop += len(list(batch))
        trial = phase(jobs[begin:stop], width, 3, release)
        if trial is None:
            closed.update({(begin+p, j): t for (p, j), t in current.items()})
            begin = prev
            while trial is None:
                width *= 2
                trial = phase(jobs[begin:stop], width, 3, release)
        current = trial
    closed.update({(begin+p, j): t for (p, j), t in current.items()})
    return closed
