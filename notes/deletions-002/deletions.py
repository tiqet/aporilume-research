"""Exact rank-syndrome ambiguity graphs. No random choices."""
from collections import defaultdict, deque
from itertools import combinations


def outputs(w):
    return {w[:i] + w[i+1:j] + w[j+1:] for i, j in combinations(range(len(w)), 2)}


def rank_key(w, weight=True):
    rank = linear = quadratic = 0
    for a, b in zip('0'+w, w+'1'):
        rank += a != b
        linear += rank
        quadratic += rank*(rank-1)//2
    return rank, linear, quadratic, w.count('1') if weight else None


def conflicts(n, weight=True):
    groups = defaultdict(list)
    for i in range(1 << n):
        w = format(i, f'0{n}b')
        groups[rank_key(w, weight)].append(w)
    graph = defaultdict(set)
    largest = 1
    for group in groups.values():
        if len(group) < 2:
            continue
        buckets = defaultdict(list)
        for w in group:
            for y in outputs(w):
                for v in buckets[y]:
                    graph[w].add(v)
                    graph[v].add(w)
                buckets[y].append(w)
                largest = max(largest, len(buckets[y]))
    return graph, largest


def odd_cycle(graph):
    parent, color = {}, {}
    for start in sorted(graph):
        if start in color:
            continue
        color[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in sorted(graph[u]):
                if v not in color:
                    color[v] = 1-color[u]
                    parent[v] = u
                    queue.append(v)
                elif color[v] == color[u]:
                    left, right = [u], [v]
                    while left[-1] != right[-1]:
                        left.append(parent[left[-1]])
                        right.append(parent[right[-1]])
                    return left + right[-2::-1]
    return []


if __name__ == '__main__':
    for n in range(2, 15):
        for weight in (False, True):
            g, size = conflicts(n, weight)
            print(n, weight, size, sum(map(len, g.values()))//2, odd_cycle(g))
