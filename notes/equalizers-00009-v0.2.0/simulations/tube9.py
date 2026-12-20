"""Uniform certificate by Taylor proposals and integer polynomial enclosures."""
from decimal import Decimal as D, localcontext
from itertools import combinations
from math import isqrt
from typing import cast
from simulations.witness9 import AL, r, start, step, norm

S, N = 10**75, 35
V, E = range(6), tuple(combinations(range(6), 2))


def ceil(x):
    return -(-x//S)


class Ball:
    """Integer coefficients/S, plus an absolute uniform remainder err/S on [-1,1]."""
    def __init__(self, c, err=0):
        assert len(c) <= N and err >= 0
        self.c = c+[0]*(N-len(c))
        self.err = err

    def norm(self):
        return sum(map(abs, self.c))+self.err

    def __neg__(self):
        return Ball([-x for x in self.c], self.err)

    def __add__(self, b):
        if isinstance(b, int):
            b = Ball([b*S])
        return Ball([x+y for x, y in zip(self.c, b.c)], self.err+b.err)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if isinstance(b, int):
            return Ball([b*x for x in self.c], abs(b)*self.err)
        z = [0]*N
        loss = self.norm()*b.norm()
        for i, x in enumerate(self.c):
            if x:
                for j, y in enumerate(b.c[:N-i]):
                    p = x*y
                    z[i+j] += p
                    loss -= abs(p)
        return Ball([x//S for x in z], ceil(loss)+N)

    __rmul__ = __mul__


def base():
    u = []
    for i, j in E:
        h = isqrt((AL[i]+AL[j])*S*S//10000)
        u.append(Ball([h if i == 0 or j-i in (1, 4) else -h], 1))
    return r.symmetric(u, [Ball([])]*6)


def targets(b):
    return [sum(a[i][i] for i in V) for a in r.powers(b)[1:]]


def tube(b):
    a = r.mm(b, b)
    for sign in (-1, 1):
        for n in range(1, 7):
            m = [[(a[i][j]-5*int(i == j))*sign + Ball([499999*S//10**7*int(i == j)])
                  for j in range(n)] for i in range(n)]
            det = r.det(m)
            assert isinstance(det, Ball)
            assert det.c[0] > det.err and not any(det.c[1:])


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col))//S for col in zip(*b)] for row in a]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def coef(a, b, n, first=0):
    """Proposal only; enclosures never assume coefficient solves are correct."""
    return [[sum(a[h][i][l]*b[n-h][l][j] for h in range(first, n+1)
                 for l in range(len(b[0])))//S for j in range(len(b[0][0]))] for i in range(len(a[0]))]


def fixed(a):
    return [[int(x*S) for x in row] for row in a]


def propose(y, p, k, t):
    powers = [[] for _ in V]
    blocks = []
    for I in combinations(V, k):
        O = [i for i in V if i not in I]
        a = r.matrix(y, D(t.c[0])/S)[0]
        inv = r.inverse([[int(i == j)+D(t.c[0])/S*a[i][j] for j in I] for i in I])
        blocks.append((I, O, fixed(inv), [], [], []))
    z = [[int(x*S) for x in y]]
    for n in range(N):
        if n:
            z.append([0]*20)
        for attempt in range(1+int(n > 0)):
            d = z[n][15:]+[-sum(z[n][15:])]
            prev = z[n-1][15:]+[-sum(z[n-1][15:])] if n else [0]*6
            x = r.symmetric(z[n][:15], [(t.c[0]*i+t.c[1]*j)//S for i, j in zip(d, prev)])
            powers[0][n:] = [x]
            for i in range(1, 6):
                powers[i][n:] = [coef(powers[i-1], powers[0], n)]
            q = []
            for I, O, inv, a, h, w in blocks:
                a[n:] = [[[(t.c[0]*x[i][j]+(t.c[1]*powers[0][n-1][i][j] if n else 0))//S for j in I] for i in I]]
                h[n:] = [[[x[i][j] for j in O] for i in I]]
                rhs = add(h[n], coef(a, w, n, 1), -1) if n else h[n]
                w[n:] = [mul(inv, rhs)]
                q.append(sum(d[i] for i in I)+sum(h[l][i][j]*w[n-l][i][j] for l in range(n+1)
                                                  for i in range(k) for j in range(6-k))//S)
            if n and not attempt:
                f = [x-q[-1] for x in q[:-1]]+[sum(a[n][i][i] for i in V) for a in powers[1:]]
                z[n] = [-sum(x*y for x, y in zip(row, f))//S for row in p]
    return [Ball(list(c)) for c in zip(*z)], [b[-1] for b in blocks]


def enclose(z, k, t, ws, target):
    assert len(z) == 20 and max(x.norm() for x in z)*2 < 3*S and t.norm() <= 62*S//10**11
    x, d = r.matrix(z, t)
    scores, j = [], []
    for I, raw in zip(combinations(V, k), ws, strict=True):
        O = [i for i in V if i not in I]
        a = [[t*x[i][j]+int(i == j) for j in I] for i in I]
        h = [[x[i][j] for j in O] for i in I]
        w = [[Ball([u[i][j] for u in raw]) for j in range(len(O))] for i in range(k)]
        err = max((cast(Ball, u)-v).norm() for row, col in zip(r.mm(a, w), h) for u, v in zip(row, col))
        for row in w:
            for b in row:
                b.err += 2*err  # infinity norm of the principal inverse < 2
        scores.append(sum(d[i] for i in I)+sum(r.dot(u, v) for u, v in zip(h, w)))
        grad = [[Ball([]) for _ in V] for _ in V]
        for i, u in enumerate(I):
            for l, v in enumerate(I):
                grad[u][v] = -t*r.dot(w[i], w[l])
            for l, v in enumerate(O):
                grad[u][v] = grad[v][u] = w[i][l]
        g = [t*grad[i][i]+int(i in I) for i in V]
        j.append([2*grad[a][b] for a, b in E]+[v-g[5] for v in g[:5]])
    f = [v-scores[-1] for v in scores[:-1]]
    j = [[u-v for u, v in zip(row, j[-1])] for row in j[:-1]]
    p = r.powers(x)
    for m in range(2, 7):
        f.append(sum(p[m-1][i][i] for i in V)-target[m-2])
        u = p[m-2]
        j.append([2*m*u[i][l] for i, l in E]+[m*t*(u[i][i]-u[5][5]) for i in range(5)])
    return max(a.norm() for a in f)+10**5*(S//10**50), j


def rowsum(a):
    return max(sum(map(abs, row)) for row in a)


def defect(j, p):
    """Bound ||I-JP|| by low coefficients + absolute tail, no assumed inverse."""
    m = len(j)
    assert m and len(p) == len(j[0]) and all(len(row) == m for row in p)
    assert all(len(row) == len(p) for row in j)
    a = [[[v.c[n] for v in row] for row in j] for n in range(N)]
    eye = [[S*int(i == l) for l in range(m)] for i in range(m)]
    inv = [p]
    loss = rowsum(add(eye, mul(a[0], p), -1))+m
    for n in range(1, 13):
        term = coef(a, inv, n, 1)
        nxt = mul(p, term)
        inv.append([[-x for x in row] for row in nxt])
        loss += rowsum(add(term, mul(a[0], nxt), -1))+2*m
    bound = sum(map(rowsum, inv))
    tail = sum(rowsum(x)*sum(map(rowsum, a[13-i:])) for i, x in enumerate(inv))
    rem = max(sum(x.err for x in row) for row in j)
    return loss+ceil(tail+rem*bound), bound


def direct(z, t, k, b):
    def minors(x, size):
        return {I: r.det([[int(i == l)+t*x[i][l] for l in I] for i in I]) for I in combinations(V, size)}
    y = (k+1)*sum(minors(b, k+1).values())/sum(minors(b, k).values())
    x = r.matrix(z, t)[0]
    large = minors(x, k+1)
    gap = max(abs(sum(v for J, v in large.items() if set(I) <= set(J))/u-y) for I, u in minors(x, k).items())
    print('endpoint', k, 'minor gap', gap, 'trace gap', norm([u-v for u,v in zip(r.traces(x), r.traces(b))]))
    assert gap < D('1e-40')


def certify(k, left, width, seed, b, target, depth=0):
    t = Ball([left+width//2, width//2])
    assert width%2 == 0
    try:
        y, p, _, _ = step(seed, k, D(t.c[0])/S, r.traces(b))
        pinv = fixed(p)
        z, w = propose(y, pinv, k, t)
        residual, j = enclose(z, k, t, w, target)
        assert len(j) == 19 and len(pinv) == 20
        loss, bound = defect(j, pinv)
        print(k, left*10**11//(S//8), depth, residual, loss, bound, flush=True)
        if residual > S//10**30 or 2*loss > S or bound > S*10**10:
            raise ArithmeticError('enclosure')
        if not left:
            assert max(abs(sum((-1)**i*v for i,v in enumerate(x.c))-int(a*S)) for x,a in zip(z,start(k))) < S//10**6
        end = [D(sum(v.c))/S for v in z]
        if left+width == 62*S//10**11:
            print('center', k, *(str(v) for v in end))
            direct(end, D(62)/10**11, k, b)
        return end
    except ArithmeticError as exc:
        print('reject', k, left, width, exc, flush=True)
        if depth == 3:
            raise
        part = width//2
        mid = certify(k, left, part, seed, b, target, depth+1)
        return certify(k, left+part, part, mid, b, target, depth+1)


def run():
    if not __debug__:
        raise ValueError('enable assertions')
    with localcontext() as ctx:
        ctx.prec = 85
        b = base()
        tube(b)
        target = targets(b)
        center = r.matrix(start(2), D(0))[0]
        for k in (2, 4):
            y = start(k)
            for i in range(62):
                y = certify(k, i*(S//10**11), S//10**11, y, center, target)
        print('complete')


if __name__ == '__main__':
    run()
