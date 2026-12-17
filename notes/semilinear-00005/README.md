# Research Note 00005 · Reproducing the finite checks

[Manuscript](note.md) · [Article](https://aporilume.com/semilinear-00005.html) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/note-00005-v0.1.0)

From this directory with CPython 3.14.4 on Linux (standard library only):

```sh
sha256sum -c SHA256SUMS
python3 -B -m unittest -v test_semilinear_gap
```

Expect three passes; see [results](results.txt). The code generates all inputs without downloads or randomness. It checks 1,296 subset/target combinations at the weaker rational factor 7/11, a negative control for factor one, and an unbiased two-coordinate example. These are diagnostics, not a general estimator, SDP solver or proof certificate.

APORILUME (2026). The cost of restricting an estimator to sample-dependent linear weights. Research Note 00005, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00005-v0.1.0
