"""Source-prefix obstruction. Job = (physical release, origin, destination)."""
from collections import defaultdict


def start(p):
    return p*(p+1)//2


def family(m, h):
    d = 2*m+2
    assert m >= 1 and h >= d
    jobs = []
    plan = {}

    def block(j, end, release_row, offline_row):
        for n in range(h):
            for edge in range(j, end):
                plan[len(jobs), edge] = edge+offline_row+n
            jobs.append((j+release_row, j, end))

    block(0, 2, 0, 0)
    for p in range(1, m+1):
        end = start(p+2)-1
        for j in range(start(p), start(p+1)):
            b = (j-1)*h
            block(j, j+1, b, b+2*h+d)
            block(j, end, b+h-1+end-j, b+h+d)
    return jobs, plan


def play(jobs, policy, mask=None):
    """Replay with no downstream state. Optional bits choose between tied types."""
    arrivals = defaultdict(list)
    for i, (r, s, _) in enumerate(jobs):
        arrivals[r].append((s, i))
    a = [r-d for r, _, d in jobs]
    waiting = defaultdict(set)
    plan = {}
    t = 0
    while arrivals or waiting:
        for j, i in arrivals.pop(t, ()):
            waiting[j].add(i)
        for j in list(waiting):
            if policy == 'idle' and (t+j) % 4 == 0:
                continue
            q = waiting[j]
            g = min(q, key=lambda i: (a[i], -i if policy == 'reverse' else i))
            if policy == 'ftg':
                g = min(q, key=lambda i: (-jobs[i][2], i))
            elif policy == 'guard2':
                u = t-j
                w = 1
                while u//w-a[g]//w >= 2:
                    w *= 2
                w //= 2
                if w and u//w-a[g]//w == 2:
                    group = [i for i in q if a[i]//w == a[g]//w]
                    g = min(group, key=lambda i: (-jobs[i][2], a[i], i))
            elif mask is not None:
                tied = {jobs[i] for i in q if a[i] == a[g]}
                if len(tied) > 1:
                    assert j == 3 and len(tied) == 2
                    if mask & 1:
                        g = min(i for i in q if jobs[i] != jobs[g] and a[i] == a[g])
                    mask >>= 1
            q.remove(g)
            if not q:
                del waiting[j]
            plan[g, j] = t
            if jobs[g][2] > j+1:
                arrivals[t+1].append((j+1, g))
        t += 1
    return plan