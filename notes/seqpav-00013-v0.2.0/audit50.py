"""Exact finite comparisons for Note 00013, Sections 3, 6 and 7. Python 3.11+, no packages."""
from fractions import Fraction as Q
from math import lcm
from itertools import product

GRID = 10**6


def price(weights):
    """Integer forward pass. Index the suffix by its length b, including this step."""
    h = len(weights) + 1
    common = lcm(*range(1, h + 1))**2 * GRID
    table = [None] + [[0] + [common // (b * a * GRID) for a in range(1, h + 1)]
                      for b in range(1, h + 1)]
    best = (0, 0)
    for size in range(1, h + 1):
        states = {0: (0, 0)}
        for b in range(h, 0, -1):
            nxt = {}
            y = weights[h-b] if b > 1 else 0
            for p, (val, mask) in states.items():
                left = size - p
                unit = table[b][p+1] if p < h else 0
                if left < b:
                    candidate = (val - y * left * unit, mask * 2)
                    if p not in nxt or candidate > nxt[p]:
                        nxt[p] = candidate
                if left:
                    gain = y * (b - left) if b > 1 else h * GRID
                    candidate = (val + gain * unit, mask * 2 + 1)
                    if p+1 not in nxt or candidate > nxt[p+1]:
                        nxt[p+1] = candidate
            states = nxt
        best = max(best, states[size])
    return Q(best[0], common), tuple(map(int, format(best[1], f'0{h}b')))


def direct(bits, weights):
    h = len(bits)
    result = Q(h * bits[-1], 1 + sum(bits[:-1]))
    for j, y in enumerate(weights):
        result += Q(y, GRID) * (bits[j] - Q(sum(bits[j:]), h-j)) / (1 + sum(bits[:j]))
    return result


def backward(weights):
    """Exact cost by working backward, indexed by approvals before and inside the tail."""
    h = len(weights) + 1
    tail = {(before, last): Q(h * last, 1 + before)
            for before in range(h) for last in (0, 1)}
    for j in reversed(range(h - 1)):
        new = {}
        for before in range(j + 1):
            for count in range(h - j + 1):
                unit = Q(weights[j], GRID * (before + 1))
                new[before, count] = max(
                    tail[before + bit, count - bit] + bit * unit
                    for bit in (0, 1) if 0 <= count - bit < h - j
                ) - unit * Q(count, h - j)
        tail = new
    return max(tail.values())


def check(weights):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(weights) == 49 and all(type(y) is int and y >= 0 for y in weights)
    for h in range(1, 9):
        for w in (weights[:h-1], list(reversed(weights))[:h-1], [GRID] * (h-1)):
            exhaustive = max(direct(b, w) for b in product((0, 1), repeat=h))
            value, ballot = price(w)
            assert exhaustive == value == backward(w) == direct(ballot, w)
    value, ballot = price(weights)
    assert value == backward(weights) == direct(ballot, weights)
    print("exhaustive controls 1..8 passed, exact passes agree")
    print("maximizing ballot", ''.join(map(str, ballot)))
    print("upper bound", value, float(value))
    print("margin", Q(5, 3) - value)
    print("normalized residual", value/50 - Q(1, 30))
    assert value <= Q(5, 3)


# Reviewer's multipliers. Each tuple includes a trailing zero for the last
# (identically tight) comparison. The first entry in each row is the scale.
CERTIFICATES = {
    5: (1000, (28, 65, 167, 500, 0), Q(1447, 6000)),
    43: (100000, (
        12, 17, 21, 25, 29, 33, 37, 42, 47, 52, 58, 64, 71, 79, 87, 97, 108, 120, 133, 148, 165, 185, 209, 237, 268,
        306, 352, 405, 472, 549, 641, 758, 909, 1111, 1389, 1786, 2381, 3333, 5000, 8333, 16667, 50000, 0,
    ), Q(1673191631, 51051000000)),
    50: (100000, (
        8, 11, 14, 17, 19, 22, 24, 27, 30, 33, 36, 40, 44, 48, 52, 57, 62, 68, 75, 82, 89, 98, 107, 118, 130, 144, 160,
        178, 199, 222, 250, 282, 320, 365, 417, 476, 549, 641, 758, 909, 1111, 1389, 1786, 2381, 3333, 5000, 8333,
        16667, 50000, 0,
    ), Q(1578391, 55440000)),
}


def check_depths():
    """Check all three bounds on Delta(h) with both exact recurrences."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert set(CERTIFICATES) == {5, 43, 50}
    for h, (scale, raw, expected) in CERTIFICATES.items():
        assert len(raw) == h and raw[-1] == 0 and scale > 0 and GRID % scale == 0
        assert all(type(y) is int and y >= 0 for y in raw)
        # price() uses h times the last gain and winner minus suffix average.
        # The supplied y multiplies b times that difference on the unscaled gain.
        weights = [h * (h-j) * y * (GRID // scale) for j, y in enumerate(raw[:-1])]
        value, ballot = price(weights)
        assert value == backward(weights) == direct(ballot, weights) == h * expected
        if h == 5:
            assert max(direct(b, weights) for b in product((0, 1), repeat=h)) == value
        cap = Q(1, 4 if h == 5 else 30)
        assert expected < cap
        if h == 50:
            assert 1/value > Q(7, 10)
        print("h", h, "Delta upper bound", expected, "margin", cap - expected)


if __name__ == "__main__":
    # Multipliers for (e2), in millionths, steps 1 through 49.
    check([
        338445, 401771, 415643, 442585, 532440, 519431, 420086,
        637829, 719376, 805897, 841127, 677889, 894486, 1001817,
        1116486, 1101928, 1243226, 1170783, 1217344, 1301299, 1414540,
        1569219, 1526149, 1419750, 1686052, 1552409, 1770090, 2272727,
        2380952, 2500000, 2631579, 2777778, 2941176, 3125000, 3333333,
        3571429, 3846154, 4166667, 4545455, 5000000, 5555556, 6250000,
        7142857, 8333333, 10000000, 12500000, 16666667, 25000000, 50000000,
    ])
    check_depths()
