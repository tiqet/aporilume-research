"""Check the supplied election with exact rational arithmetic. No optimizer required."""
from fractions import Fraction as Q
import json
from pathlib import Path


def profile(sizes, types):
    # Propagate the mass at each possible number of approvals already hit
    # inside the current block. No binomial coefficients or ballot enumeration.
    gains, gaps = [], []
    for i, size in enumerate(sizes):
        scores = [[Q(0)]*len(sizes) for _ in range(size)]
        for counts, weight in types:
            mass = {0: Q(weight)}
            before = sum(counts[:i])
            later = [(j, Q(counts[j], sizes[j])) for j in range(i+1, len(sizes)) if counts[j]]
            for step in range(size):
                nxt = {}
                for seen, amount in mass.items():
                    hit = amount * (counts[i]-seen) / (size-step)
                    assert 0 <= hit <= amount
                    denom = 1 + before + seen
                    scores[step][i] += hit / denom
                    for j, rate in later:
                        scores[step][j] += amount * rate / denom
                    for n, part in ((seen, amount-hit), (seen+1, hit)):
                        if part:
                            nxt[n] = nxt.get(n, Q(0)) + part
                mass = nxt
            assert mass == {counts[i]: weight}
        for row in scores:
            gaps.extend(row[i] - v for v in row[i+1:])
            gains.append(row[i])
    return gains, gaps


def verify():
    data = json.loads(Path(__file__).with_name('profile150.json').read_text(encoding='utf-8'))
    sizes = data['sizes']
    assert sizes == [12]*9 + [42] and data['denominator'] == 5
    types = []
    for code, numerator in data['types']:
        assert len(code) == len(sizes) and code.isascii() and code.isdigit()
        counts = tuple(map(int, code))
        assert all(k <= n for k, n in zip(counts, sizes)) and 1 <= sum(counts) <= 8
        assert type(numerator) is int and numerator > 0
        types.append((counts, Q(numerator, data['denominator'])))
    assert len(types) == len(dict(types)) == 84
    total = sum(w for _, w in types)
    gains, gaps = profile(sizes, types)
    assert total == 1000107 and len(gains) == 150
    assert len(gaps) == 540 and min(gaps) == Q(407, 3024)
    assert all(a >= b for a, b in zip(gains, gains[1:]))
    assert gains[-1] == Q(322571791, 35280)
    ratio = len(gains) * gains[-1] / total
    assert ratio == Q(1612858955, 1176125832)
    print("mass, min gap, last, ratio, reciprocal:", total, min(gaps), gains[-1], ratio, 1/ratio)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
