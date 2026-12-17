# Research Note 002 · Reproducing the rank-graph diagnostic

[Read the candidate theorems and proofs](note.md). The code here checks only the
rank-graph example in §8. It does not construct the asymptotic codes or verify
the closure, counting, advice or high-girth arguments.

From this directory, using CPython 3.14.4 on Linux (standard library only):

```sh
sha256sum -c SHA256SUMS
python3 -B -m unittest -v test_deletions
python3 -B deletions.py | diff -u results.txt -
```

Expect three passing tests and no diff. No randomness, downloads or inputs are
required. The 26 rows in [results.txt](results.txt) give length, whether to
preserve weight, maximum number of distinct parents in one syndrome/output
bucket, unique undirected edge count and an odd cycle (empty for bipartite
graphs). The last vertex connects back to the first. Isolated words need no
adjacency list. The tests independently scan subsequences through length seven,
exercise graph traversal and verify the three distinct common outputs.

APORILUME. Binary Two-Deletion Codes via Closure of Local Edit Rules. Research Note 002, v0.1.0. https://aporilume.com/
