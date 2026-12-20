"""Check retained slab coverage and table ceilings, not the polynomial arithmetic."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path


def check():
    if not __debug__:
        raise ValueError('enable assertions')
    data = (Path(__file__).resolve().parents[2]/'experiments/witness9-run.txt').read_bytes()
    assert sha256(data).hexdigest() == '409a63b344a60ec36e4194af49db696da114ed819a6f0363e63d4662d9f671ff'
    lines = iter(data.decode().splitlines())
    for k, residual, defect, bound in [(2, 5, 3, 215), (4, 3, 2, 224)]:
        for i in range(62):
            size, start, depth, f, loss, p = map(int, next(lines).split())
            assert (size, start, depth) == (k, 8*i, 0)
            assert 0 <= f <= residual*10**32
            assert 0 <= loss <= defect*10**69 and 0 < p <= bound*10**81
        center = next(lines).split()
        assert center[:2] == ['center', str(k)] and len(center) == 22
        endpoint = next(lines).split()
        assert endpoint[:4] == ['endpoint', str(k), 'minor', 'gap']
        assert endpoint[5:7] == ['trace', 'gap']
        assert 0 <= Q(endpoint[4]) < Q(6 if k == 2 else 4, 10**65)
        assert 0 <= Q(endpoint[7]) < Q(130 if k == 2 else 81, 10**45)
    assert list(lines) == ['complete']
    assert Q(5, 10**43)+Q(10**5, 10**42) < Q(1, 10**30)
    assert 36*3**5 < 10**5 and 6*30*11**4*6**2 < 10**8
    assert Q(1, 2)+10**8*Q(3, 10**20)*10**10 == Q(53, 100)
    assert 1+3*Q(53, 100) < 3
    assert 36*Q('1.00501')**3*(1+Q('1.64')*Q('0.0072')**2)**2 < Q('6.046')**2
    print('Both sizes: 62 original intervals each, no subdivisions; table and radius arithmetic OK')


if __name__ == '__main__':
    check()
