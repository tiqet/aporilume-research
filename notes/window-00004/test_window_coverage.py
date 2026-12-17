"""Finite checks for the all-window guard, not the asymptotic rates."""
from fractions import Fraction as Q
from itertools import product
from math import log, sqrt
import unittest


CAPS = (lambda t, m: 0, lambda t, m: 1, lambda t, m: 2,
        lambda t, m: m // 2, lambda t, m: (m + t) // 4)


def admit(history, cap):
    t = len(history) + 1
    return all(sum(history[i:]) < cap(t, t - i) for i in range(t))


def guard(bits, cap):
    out = []
    for t in range(len(bits)):
        allowed = admit(out, cap)
        out.append(bits[t] if allowed else 0)
    return tuple(out)


def packing(bits, cap):
    best = [0]
    for t in range(1, len(bits) + 1):
        best.append(max([best[-1]] + [best[i] + sum(bits[i:t]) - cap(t, t-i)
                                       for i in range(t)]))
    return best[-1]


def valid(bits, cap):
    return all(sum(bits[t-m:t]) <= cap(t, m)
               for t in range(1, len(bits)+1) for m in range(1, t+1))


def expected(n, p, cap):
    # Propagate probability mass over guarded histories, merging raw paths.
    states = {(): Q(1)}
    loss = Q(0)
    for _ in range(n):
        nxt = {}
        for history, mass in states.items():
            if admit(history, cap):
                nxt[history+(1,)] = mass*p
                nxt[history+(0,)] = mass*(1-p)
            else:
                loss += mass*p
                nxt[history+(0,)] = mass
        states = nxt
    return loss


class WindowTests(unittest.TestCase):
    def test_compressed_guard(self):
        # Post-derivation binary64 stress check; not a rounding certificate.
        for p, gamma, mode in product((0.1, 0.5, 0.8), (0, 1, 4, 5), range(3)):
            v = (1-2*p)/(2*log((1-p)/p)) if p < 0.5 else p*(1-p)
            counts, buckets = [0], []
            for t in range(1, 257):
                def slack(m):
                    level = 2 + gamma + log(t/m)
                    return sqrt(v*m*(level + gamma*log(level)))

                stack = []
                for block in buckets + [(t-1, 1, counts[-1]-p*(t-1))]:
                    stack.append(block)
                    while len(stack) >= 2:
                        i, h, low = stack[-2]
                        j, w, other = stack[-1]
                        if h != w or i % (2*h) or t-(j+w-1) < 2*h*(2+gamma+log(t/(2*h))):
                            break
                        stack[-2:] = [(i, 2*h, min(low, other))]
                buckets = stack
                limit = min(low + slack(t-i-h+1) for i, h, low in buckets)
                exact = min(counts[i]-p*i+slack(t-i) for i in range(t))
                self.assertLessEqual(limit, exact + 1e-10)
                raw = (True, t % 39 < 26, (t*73 % 257) < p*257)[mode]
                counts.append(counts[-1] + int(raw and counts[-1]+1-p*t <= limit))
                self.assertLessEqual(counts[-1]-p*t, exact + 1e-10)

    def test_control(self):
        self.assertEqual(guard((1,)*9, CAPS[0]), (0,)*9)
        self.assertEqual(packing((1,)*9, CAPS[0]), 9)

    def test_exhaustive(self):
        for n in range(1, 10):
            words = list(product((0, 1), repeat=n))
            for cap in CAPS:
                feasible = {w for w in words if valid(w, cap)}
                masks = [int(''.join(map(str, w)), 2) for w in feasible]
                for mask, w in enumerate(words):
                    result = guard(w, cap)
                    self.assertIn(result, feasible)
                    optimum = min((mask ^ v).bit_count() for v in masks)
                    self.assertEqual(sum(w) - sum(result), optimum)
                    self.assertEqual(packing(w, cap), optimum)
                    prefix = result[:-1]
                    self.assertEqual(admit(prefix, cap), prefix+(1,) in feasible)
                    self.assertIn(prefix+(0,), feasible)

    def test_expectations(self):
        for n, cap, p in product(range(1, 9), CAPS, (Q(1, 10), Q(1, 2))):
            brute = sum(p**sum(w) * (1-p)**(n-sum(w)) * packing(w, cap)
                        for w in product((0, 1), repeat=n))
            self.assertEqual(expected(n, p, cap), brute)
