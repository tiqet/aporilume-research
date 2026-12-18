from itertools import product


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
