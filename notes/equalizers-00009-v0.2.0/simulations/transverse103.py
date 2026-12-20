"""Outward integer intervals for one fixed spectral Jacobian. No parameter search."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import isqrt

D = 10**45
V = range(6)
EDGES = tuple(combinations(V, 2))
ZERO: tuple[int, int] = (0, 0)


def sign(i, j):
    if i == j:
        return 0
    return 1 if 0 in (i, j) or abs(i-j) in (1, 4) else -1


def root(num):
    """sqrt(num/1000); endpoints in units of 1/D throughout."""
    a = isqrt(num*D*D//1000)
    assert 1000*a*a <= num*D*D < 1000*(a+1)**2
    return a, a+1


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def total(seq):
    s = ZERO
    for x in seq:
        s = add(s, x)
    return s


def mul(x, y):
    p = [a*b for a in x for b in y]
    return min(p)//D, -(-max(p)//D)


def scale(k, x):
    return (k*x[0], k*x[1]) if k >= 0 else (k*x[1], k*x[0])


def inv(x):
    if x[0] <= 0 <= x[1]:
        raise ValueError('pole')
    return D*D//x[1], -((-D*D)//x[0])


def matrix(f):
    return [[f(i, j) for j in V] for i in V]


def mm(a, b):
    return matrix(lambda i, j: total(mul(a[i][l], b[l][j]) for l in V))


def determinant(rows):
    s = ZERO
    for p in permutations(range(5)):
        t = (D, D)
        for i, j in enumerate(p):
            t = mul(t, rows[i][j])
        s = add(s, scale((-1)**sum(p[i] > p[j] for i,j in combinations(range(5), 2)), t))
    return s


def certificate():
    assert all(sum(sign(i,k)*sign(k,j) for k in V) == 5*(i == j) for i in V for j in V)
    b = matrix(lambda i,j: scale(sign(i,j), root(1000+i+j)))
    p = [matrix(lambda i,j: scale(int(i == j), (D,D))), b]
    for _ in range(4):
        p.append(mm(p[-1], b))
    row = max(sum(max(map(abs, add(p[2][i][j], scale(-5*(i == j), (D,D)))))
                  for j in V) for i in V)
    columns = []
    for h in V:
        # Differentiate B^m = B^(m-1) B without using cyclic invariance.
        db = matrix(lambda i,j: inv(scale(2, b[i][j])) if i != j and h in (i,j) else ZERO)
        dp = db
        col = []
        for m in range(2,7):
            left, right = mm(dp, b), mm(p[m-1], db)
            dp = matrix(lambda i,j: add(left[i][j], right[i][j]))
            direct = total(dp[i][i] for i in V)
            cyclic = scale(m, total(mul(p[m-1][h][j], inv(b[h][j])) for j in V if j != h))
            assert max(direct[0], cyclic[0]) <= min(direct[1], cyclic[1])
            col.append(direct)
        columns.append(col)
    return determinant([columns[h] for h in (0,1,2,3,5)]), row


def reflection():
    sigma = (0,1,5,4,3,2)
    b = matrix(lambda i,j: sign(i,j)*F((17,13,7)[(i>=2)+(j>=2)],17))
    assert all(b[i][j] == b[sigma[i]][sigma[j]] for i,j in EDGES)
    p = b
    for m in range(2,7):
        row = [m*sum(p[i][j]/b[i][j] for j in V if i != j) for i in V]
        assert row[2] == row[5] and row[3] == row[4]
        p = matrix(lambda i,j: sum(p[i][k]*b[k][j] for k in V))
    return True


def slices():
    edges = vertices = 0
    for k in (2,4):
        for I in combinations(V,k):
            for i in range(5):
                d = int(i in I)-int(5 in I)
                assert d == -sum((j == i)-(j == 5) for j in V if j not in I)
                vertices += 1
            for u,v in EDGES:
                a = [(int(i in (u,v))-F(1,5))/4 for i in V]
                r = {(i,j): int((i,j) == (u,v))-a[i]-a[j] for i,j in EDGES}
                assert all(sum(x for e,x in r.items() if h in e) == 0 for h in V)
                residual = -2*sum(r[e] for e in combinations(I,2))
                cut = (6-2*k)*sum(a[i] for i in I)+k*sum(a)+residual
                assert int((u in I) != (v in I)) == cut
                edges += 1
    return edges, vertices


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    print('scale', D, 'det and row', certificate())
    print('reflection', reflection(), 'slice counts', slices())
