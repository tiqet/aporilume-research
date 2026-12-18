"""Physical-clock diagnostics for the two atomic line constructions."""
from engineering.simulations.certified44 import replay


def atomic_feasible(k, p, bound):
    """Reachable probe completions, enumerating waits and both service orders."""
    arrivals = set(range(1, bound+1))
    for j in range(1, k):
        r = (j-1)*p
        arrivals = {t+1 for arrival in arrivals for t in range(arrival, bound)
                    for b in range(r, r+bound-p+1) if t+1 <= b or b+p <= t}
    return bool(arrivals)


def compulsory(k, p):
    arrival = 1
    for j in range(1, k):
        r = (j-1)*p
        assert r < arrival < r+p
        arrival = r+p+1
    return arrival


def cells(k, p):
    jobs = [(0, 0, k, 1)] + [((j-1)*p, j, j+1, 1)
                             for j in range(1, k) for _ in range(p)]
    stats, _ = replay('C8', (jobs, [0]*(k+1), 0), oracle=max(k, p+2))
    return stats['max']


def penalty(p, m, a, b, r):
    first = r+(a-r) % p
    delay = (b-first-1) % (p+1)
    return delay if delay <= p-m else 0


def schedule(size, horizon, z):
    """Yield (edge availability, start, duration) in offline service order."""
    phase = z % size
    for release in range(0, horizon, size):
        start = release+phase
        if start == z:
            yield z, z, 1
        yield release, start+int(start >= z), size