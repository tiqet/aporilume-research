"""Exploratory conditioning and branch reach. No certification by sampling."""
from decimal import Decimal as D, localcontext
from simulations import revision122 as r

AL = (5024, 5038, 4966, 5076, 5013, 5033)


def start(k, nums=AL):
    a = [D(i)/10000 for i in nums]
    u = [(a[i]+a[j]).sqrt()*(1 if i == 0 or j-i in (1, 4) else -1) for i, j in r.EDGES]
    return u+[(2*k-6)*(v-sum(a,D(0))/6) for v in a[:5]]


def norm(v):
    return max(map(abs, v))


def mv(a, v):
    return [r.dot(row, v) for row in a]


def right(j):
    jt = list(zip(*j))
    return r.mm(jt, r.inverse(r.mm(j, jt)))


def step(z, k, t, target):
    y = z
    for i in range(19):
        f, j = r.system(y, k, t, target)
        p = right(j[:-1])
        if norm(f[:-1]) < D('1e-60'):
            if norm([a-b for a, b in zip(y, z)]) > D('.03'):
                raise ValueError('jump')
            return y, p, i, norm(f[:-1])
        if i < 18:
            y = [a-b for a, b in zip(y, mv(p, f[:-1]))]
    raise ArithmeticError('iteration cap')


def pilot():
    with localcontext() as ctx:
        ctx.prec = 85
        for nums in (tuple(5000+10*i for i in range(6)), AL):
            b = r.matrix(start(2, nums), D(0))[0]
            print(nums, 'eigen', *(f'{x:.12g}' for x in r.eigen(b)), 'sv', *(f'{x:.9g}' for x in r.sv(b)))
        for k in (2, 4):
            y = start(k)
            for i in range(71):
                try:
                    y, p, it, error = step(y, k, D(i)/10**11, r.traces(b))
                except (ArithmeticError, ValueError) as exc:
                    print(k, i, 'stopped', exc)
                    break
                print(k, i, it, f'{error:.4e}', f'{max(sum(map(abs, row)) for row in p):.5e}')


if __name__ == '__main__':
    pilot()
