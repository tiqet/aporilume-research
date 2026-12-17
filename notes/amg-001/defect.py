"""Dense proof diagnostics, not the asymptotic solver. Ground is vertex zero."""
from fractions import Fraction as Q
from math import ceil


def matrix(n, edges):
    a = [[0] * n for _ in range(n)]
    for (i, j), w in edges.items():
        for u, v in ((i, j), (j, i)):
            if u:
                a[u-1][u-1] += w
                if v:
                    a[u-1][v-1] -= w
    return a


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, x: int | float | Q = 1, y: int | float | Q = 1):
    return [[x*u + y*v for u, v in zip(r, s)] for r, s in zip(a, b)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(u*v for u, v in zip(r, c) if u and v) for c in cols] for r in a]


def energy(a, x):
    return mul(mul([x], a), [[v] for v in x])[0][0]


def inv(a):
    n = len(a)
    rows = [r + s for r, s in zip(a, eye(n))]
    for i, row in enumerate(rows):
        if row[i] <= 0:
            raise ValueError('nonpositive pivot')
        rows[i] = [v / row[i] for v in row]
        for j, r in enumerate(rows):
            if i != j and r[i]:
                rows[j] = [v - r[i]*w for v, w in zip(r, rows[i])]
    return [r[n:] for r in rows]


def compress(n, edges):
    # Kruskal is a lab heuristic, not the minimum-total-stretch proof choice.
    labels = list(range(n+1))
    tree, off = {}, {}
    for e in sorted(edges, key=lambda e: (-edges[e], e)):
        u, v = (labels[i] for i in e)
        if u == v:
            off[e] = edges[e]
        else:
            labels = [u if j == v else j for j in labels]
            tree[e] = 16*edges[e]
    b = {e: 2*w for e, w in tree.items()}
    if not off:
        return b
    h = matrix(n, tree | off)
    # Pin one vertex per component; only potential differences are used.
    for label in sorted(set(labels)):
        i = labels.index(label)
        if i:
            h[i-1][i-1] += Q(1)
    g = [[0]*(n+1)] + [[0]+row for row in inv(h)]

    def cross(e, f):
        i, j = e
        u, v = f
        return g[i][u] - g[i][v] - g[j][u] + g[j][v]

    resistance = {e: cross(e, e) for e in off}
    tau = sum(off[e]*resistance[e] for e in off)
    k = ceil(4*tau*tau)
    if k >= len(off):
        return b | {e: 2*w for e, w in off.items()}
    # Minimize the full squared norm after the next centered increment.
    score = dict.fromkeys(off, 0)
    mean = {e: sum(off[f]*cross(e, f)**2 for f in off) for e in off}
    for _ in range(k):
        f = min(off, key=lambda e: (score[e] - mean[e])/resistance[e])
        weight = tau/resistance[f]
        b[f] = b.get(f, 0) + 2*weight/k
        for e in off:
            score[e] += weight*cross(e, f)**2 - mean[e]
    return b


def reduce_graph(n, edges, marked=()):
    graph, marks = edges.copy(), set(marked)
    keep, fill = list(range(1, n+1)), 0
    for _ in range(n):
        for i in keep:
            star = [e for e in graph if i in e]
            if len(star) <= 2:
                break
        else:
            break
        keep.remove(i)
        weights = [graph.pop(e) for e in star]
        if len(star) == 2:
            f = tuple(sorted(sum(e)-i for e in star))
            fill += f not in graph
            graph[f] = graph.get(f, 0) + weights[0]*weights[1]/sum(weights)
            if marks.intersection(star):
                marks.add(f)
        marks.difference_update(star)
    return keep, graph, marks, fill


def reset(a, w):
    # Z_j A = I - T_j((145 I - 192 W A)/143) / T_j(145/143).
    unit = Q(1) if isinstance(w[0][0], Q) else 1.0
    c, d = 145*unit/143, 192*unit/143
    m = add(eye(len(a)), mul(w, a), c, -d)
    p, q = 1, c
    z, y = add(w, w, 0, 0), add(w, w, d, 0)
    for _ in range(8):
        z, y = y, add(add(mul(m, y), w, 2, 2*q*d), z, 1, -1)
        p, q = q, 2*c*q - p
    return add(y, y, 1/q, 0)


def cases(side):
    n = side**2
    one = Q(1) if side == 3 else 1.0
    for name in ('path', 'grid', 'cut', 'mesh', 'links'):
        edges = {(0, 1): one}
        marks = set()
        for i in range(1, n+1):
            if i < n and (name == 'path' or i % side):
                edges[i, i+1] = (one/10000 if name == 'cut' and i % side == 1
                                 else one*10000 if i % 2 else one)
            if name != 'path' and i+side <= n:
                edges[i, i+side] = one/10000 if i % 3 else one
                if name == 'mesh' and i % side and i % 2:
                    edges[i, i+side+1] = one*10000
        if name == 'links':
            marks = {(1, n), (side, n-side+1)}
            edges.update({e: one*10000 for e in sorted(marks)})
        yield name, edges, marks


def panel(side):
    n = side**2
    for name, edges, marks in cases(side):
        a = matrix(n, edges)
        exact = inv(a)
        for method in ('original', 'boost'):
            graph = edges
            if method == 'boost':
                graph = compress(n, {e: w for e, w in edges.items() if e not in marks})
                graph.update({e: edges[e] for e in sorted(marks)})
            keep, coarse, tags, fill = reduce_graph(n, graph, marks)
            b = matrix(n, graph)
            # Independently assemble the two-space action via dense blocks.
            f = [i for i in range(n) if i+1 not in keep]
            j = [[0]*n for _ in range(n)]
            for i, row in zip(f, inv([[b[i][k] for k in f] for i in f])):
                for k, v in zip(f, row):
                    j[i][k] = v
            w = j
            if keep:
                idx = {i: k for k, i in enumerate([0]+keep)}
                schur = matrix(len(keep), {(idx[i], idx[k]): v for (i, k), v in coarse.items()})
                p = [[r[i-1] for i in keep] for r in add(eye(n), mul(j, b), 1, -1)]
                w = add(j, mul(mul(p, inv(schur)), list(zip(*p))))
            z = reset(a, w) if method == 'boost' else w
            ok = len(tags) <= len(marks)
            bounds = [add(z, exact, 2, -1), add(exact, z, 3, -2)]
            if method == 'boost':
                # Unscaled marked links can give equality in B >= A.
                bounds += [add(a, b, 48, -1), add(b, a, 1, -1)]
            for h in bounds:
                try:
                    inv(add(h, list(zip(*h))))
                except ValueError:
                    ok = False
            if side == 3:
                ok &= w == inv(b) and z == list(map(list, zip(*z)))
            yield name, method, len(graph), len(keep), len(coarse), fill, len(tags), ok


if __name__ == '__main__':
    for size in (3, 6):
        for result in panel(size):
            print(size, *result)
