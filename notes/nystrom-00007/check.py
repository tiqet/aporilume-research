"""Signed spectral certificates: python3 check.py K LAMBDA [LAMBDA ...]

Supply the full SPD spectrum (positive integers or p/q, with multiplicity),
2 <= K <= n-2. For each eligible background and sign, raw and restricted
are negative indices. The last four columns are lower bounds on y_k - x_k
in input units. Zero includes blocked or nonpositive tests; it never certifies
equality. Quadratic uses 40 rational bisections at each tested multiplier.

For r deviations and p=min(k,r), per background: O(r^3 p) arithmetic for
weighted subset sums, O(r^3) elimination, O(r^2 n log n) for breakpoint
checks including padded sorts. O(n+r^2) working storage. Multiply time by
at most n backgrounds (also O(n log n) initial sort). Not bit complexity.
"""
import argparse
import re
from fractions import Fraction as F
from itertools import combinations, groupby
from math import comb, prod
from typing import NamedTuple


class Model(NamedTuple):
    n: int
    k: int
    e: F
    Q: list
    S: list


def model(n, k, t):
    """Weighted elementary sums conditional on zero, one or two columns."""
    t = tuple(map(F, t))
    r, p = len(t), min(len(t), k)
    assert 2 <= r < n and 2 <= k <= n-2 and all(x > -1 and x for x in t)
    N = [comb(n-j, k-j) if j <= k else 0 for j in range(p+3)]

    def terms(fixed):
        a, b = [F(0)]*(p+1), [F(0)]*(p+1)
        h = len(fixed)
        a[h] = prod((t[i] for i in fixed), start=F(1))
        b[h] = a[h]*sum(1+t[i] for i in fixed)
        for i, x in enumerate(t):
            if i not in fixed:
                for j in range(p, h, -1):
                    b[j] += x*(b[j-1]+(1+x)*a[j-1])
                    a[j] += x*a[j-1]
        return a, b

    def dot(v, offset) -> F:
        return sum((x*N[j+offset] for j, x in enumerate(v)), start=F(0))
    a, b = terms(())
    e = dot(a, 0)
    assert e > 0
    H = dot(b, 0)/e

    def moments(fixed):
        u, v = terms(fixed)
        c = [y-H*x for x, y in zip(u, v)]
        return [dot(c, j) for j in range(3)]
    S = [[F(0)]*(r+1) for _ in range(r+1)]
    S[0][0] = moments(())[2]
    Q = []
    for i in range(r):
        x, y, z = moments((i,))
        Q.append(x-y)
        S[0][i+1] = S[i+1][0] = y-z
    for i, j in combinations(range(r), 2):
        x, y, z = moments((i, j))
        S[i+1][j+1] = S[j+1][i+1] = x-2*y+z
    return Model(n, k, e, Q, S)


def inertia(matrix):
    """Symmetric elimination; if diagonal vanishes, combine two coordinates."""
    a = [list(map(F, row)) for row in matrix]
    pos = neg = 0
    while a:
        ids = range(len(a))
        i = next((i for i in ids if a[i][i]), None)
        if i is None:
            edge = next(((s, t) for s, t in combinations(ids, 2) if a[s][t]), None)
            if edge is None:
                break
            i, j = edge
            a[i] = [x+y for x, y in zip(a[i], a[j])]
            for row in a:
                row[i] += row[j]
        pivot = a[i][i]
        pos += pivot > 0
        neg += pivot < 0
        keep = [j for j in ids if j != i]
        a = [[a[j][l]-a[j][i]*a[i][l]/pivot for l in keep] for j in keep]
    return pos, neg, len(a)


def restriction(m):
    # Eliminate one coordinate on ker(-q, Q); minimize the certified loss.
    a = m.S
    ell = [-sum(m.Q)/m.n]+m.Q
    if not any(ell):
        return a, F(0)
    ids = range(len(a))

    def cost(i):
        return m.n*(2*(abs(a[i][0])+max(map(abs, a[i][1:])))/abs(ell[i])+
                    abs(a[i][i])*(abs(ell[0])+max(map(abs, m.Q)))/ell[i]**2)

    i = min((j for j in ids if ell[j]), key=cost)
    keep = [j for j in ids if j != i]
    w = [v/ell[i] for v in ell]
    return [[a[j][l]-w[j]*a[i][l]-w[l]*a[j][i]+w[j]*w[l]*a[i][i]
             for l in keep] for j in keep], cost(i)


def indices(m, a):
    p, n, z = inertia(a)
    # Cross slots -2W are unaffected by restriction.
    for i, j in combinations(range(1, len(m.S)), 2):
        w = m.S[i][j]
        p += w < 0
        n += w > 0
        z += w == 0
    return p, n, z


def trace(a, s):
    return s*(a.n*a.S[0][0]+2*sum(a.S[0][1:]))


def lines(a, s, eta):
    return [s*x-eta*y for x, y in zip(a.S[0][1:], a.Q)]+[F(0)]*(a.n-len(a.Q))


def count(a, s, m, eta):
    n, k = a.n, a.k
    if m >= n:
        return F(0), F(0)
    costs = sorted(lines(a, s, eta))
    base = m*(s*a.S[0][0]+2*eta*sum(a.Q)/n)-trace(a, s)
    raw = (base+2*m*costs[0])/(a.e*(2*m*abs(eta)+(n-m)*k))
    width = min(m, n-m, k, n-k)
    cap = (base+2*sum(costs[:m]))/(a.e*(2*width*abs(eta)+(n-m)*k))
    return raw, cap


def penalty(a, s):
    """Cancel one negative direction only for invertible signed S and h < 0."""
    ell = [-sum(a.Q)/a.n]+a.Q
    rows = [[s*x for x in row]+[y] for row, y in zip(a.S, ell)]
    ids = range(len(rows))
    for j in ids:
        i = next((i for i in ids if i >= j and rows[i][j]), None)
        if i is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in ids:
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    h = sum(x*row[-1] for x, row in zip(ell, rows))
    if h >= 0:
        return None
    tau = -1/h
    updated = [[s*x+tau*ell[i]*ell[j] for j, x in enumerate(row)] for i, row in enumerate(a.S)]
    assert inertia(updated)[1]+1 == inertia([[s*x for x in row] for row in a.S])[1]
    return tau


def bracket(a, c, b):
    # Strictly below the positive root of a*x²+c*x=b, for positive a, c, b.
    low, high = F(0), b/c
    for _ in range(40):
        mid = (low+high)/2
        if a*mid**2+c*mid < b:
            low = mid
        else:
            high = mid
    assert a*low**2+c*low < b <= a*high**2+c*high
    return low


def bounds(a, s, m, restricted, cost):
    # Breakpoints of the padded lines, including zero for |eta|.
    points = list(zip(a.Q, a.S[0][1:]))+[(F(0), F(0))]
    candidates = [F(0)] + [s*(x-y)/(p-q) for (p, x), (q, y) in combinations(points, 2) if p != q]
    tau = penalty(a, s) if m == a.n else None
    uniform = raw = cap = quad = F(0)
    for eta in candidates:
        c = a.k+2*abs(eta)
        numerator = -s*a.S[0][0]-2*eta*sum(a.Q)/a.n-2*max(lines(a, s, eta))
        if restricted < a.n:
            uniform = max(uniform, numerator/(a.e*(c+(cost if m >= a.n else 0))))
        r, h = count(a, s, m, eta)
        raw, cap = max(raw, r), max(cap, h)
        if tau and numerator > 0:
            quad = max(quad, bracket(2*min(a.k, a.n-a.k)*tau, c, numerator)/a.e)
    assert cap >= raw
    return uniform, raw, cap, quad


def certificates(k, spectrum):
    spectrum = tuple(map(F, spectrum))
    n = len(spectrum)
    if not 2 <= k <= n - 2 or min(spectrum) <= 0:
        raise ValueError('require positive spectrum and 2 <= k <= n-2')
    for scale, _ in groupby(sorted(spectrum)):
        deviations = [x / scale - 1 for x in spectrum if x != scale]
        if len(deviations) < 2:
            continue
        a = model(n, k, deviations)
        compressed, cost = restriction(a)
        raw, restricted = indices(a, a.S), indices(a, compressed)
        for j, sign in enumerate((-1, 1)):
            # Negative index of -B is the positive index of B.
            gaps = bounds(a, sign, raw[j], restricted[j], cost)
            yield scale, sign, raw[j], restricted[j], *(scale * x for x in gaps)


def eigenvalue(text):
    if re.fullmatch(r'[0-9]+(?:/[0-9]+)?', text):
        try:
            x = F(text)
            if x > 0:
                return x
        except ZeroDivisionError:
            pass
    raise argparse.ArgumentTypeError('expected a positive integer or fraction p/q')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('k', type=int)
    parser.add_argument('spectrum', metavar='eigenvalue', type=eigenvalue, nargs='+')
    args = parser.parse_args()
    if not 2 <= args.k <= len(args.spectrum) - 2:
        parser.error('require 2 <= k <= n-2')
    print('scale sign raw restricted uniform trace capacity quadratic')
    best = F(0)
    for row in certificates(args.k, args.spectrum):
        print(*row)
        best = max(best, *row[4:])
    print(f'y_k - x_k >= {best} (certified lower bound, not optimum)' if best else 'inconclusive')


if __name__ == '__main__':
    main()
