# Research Note 00004 · Reproducing the finite checks

[Manuscript](note.md) · [Article](https://aporilume.com/window-00004.html) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/note-00004-v0.1.0)

From this directory with CPython 3.14.4 on Linux (standard library only):

```sh
sha256sum -c SHA256SUMS
python3 -B -m unittest -v test_window_coverage
```

Expect four passes; see [results](results.txt). Inputs are deterministic, with no external data, downloads or random seeds. The exact checks compare the causal rule to disjoint packing and exhaustive search for all bit strings of lengths 1–9 under five caps, check counterfactual admission, and compare rational expectations through length 8. The control deletes all misses at zero capacity. A separate binary64 check compares the conservative and exact scan limits on three streams through 256 steps at critical c, with p in (0.1, 0.5, 0.8) and γ in (0, 1, 4, 5). The tolerance is 1e−10. These checks do not certify rounding, the bit-cost variant, asymptotic rates or prediction-set efficiency.

APORILUME. The cost of protecting every time window. Research Note 00004, v0.1.0. https://aporilume.com/
