"""Independent checks of the rank-conflict lab."""
from itertools import product, combinations
import unittest

from deletions import outputs, rank_key, conflicts, odd_cycle


class DeletionTests(unittest.TestCase):
    def test_graph(self):
        for n in range(2, 8):
            words = [''.join(bits) for bits in product('01', repeat=n)]
            balls = {}
            for w in words:
                balls[w] = set()
                for y in product('01', repeat=n-2):
                    it = iter(w)
                    if all(b in it for b in y):
                        balls[w].add(''.join(y))
                self.assertEqual(outputs(w), balls[w])
            for weight in (False, True):
                graph, largest = conflicts(n, weight)
                self.assertLessEqual(largest, 2)
                expected = {(a, b) for a, b in combinations(words, 2)
                            if balls[a] & balls[b] and rank_key(a, weight) == rank_key(b, weight)}
                self.assertEqual(expected, {(a, b) for a in graph for b in graph[a] if a < b})

    def test_cycle(self):
        triangle = {'a': {'b', 'c'}, 'b': {'a', 'c'}, 'c': {'a', 'b'}}
        self.assertEqual(set(odd_cycle(triangle)), set(triangle))
        self.assertFalse(odd_cycle({'a': {'b'}, 'b': {'a'}}))

    def test_triangle(self):
        words = ['1000110101', '0101001110', '1100101100']
        self.assertEqual({rank_key(w) for w in words}, {(7, 42, 82, 5)})
        self.assertEqual([outputs(a) & outputs(b) for a, b in combinations(words, 2)],
                         [{'10001110'}, {'10001100'}, {'11001110'}])
        for prefix, suffix in product(('0', '10', '110'), ('1', '10', '101')):
            self.assertEqual(len({rank_key(prefix+w+suffix) for w in words}), 1)
