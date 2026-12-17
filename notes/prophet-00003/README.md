# Research Note 00003 · Reproducing the finite checks

[Manuscript](note.md) · [Article](https://aporilume.com/prophet-00003.html) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/note-00003-v0.1.0)

From this directory on Linux, CPython 3.14.4, standard library only:

```sh
sha256sum -c SHA256SUMS
python3 -B -m unittest -v test_prophet
```

Expect four passing tests. No network, inputs or random seeds are needed.
The exact rational checks cover 185 schedule/law pairs (n=2 to 4, every
pre-final cutoff budget, masses in quarters on one and the cutoffs),
4,095 ordered compositions through n−1=12, three staircase laws, and
a tie where the fixed policy pays 3 against informed cost 2. Compare
[the recorded outcomes](results.txt). The cases use b=2^d/(k+1), with
the smallest d≥32 making the base-two logs of all scaled cutoffs multiples
of n. They exercise the large-range branch, not the continuous adversary,
arbitrary schedules or the full inverse-boundary estimate. These are not
formal proofs or field data.

APORILUME. Buying before a deadline without knowing the price distribution. Research Note 00003, v0.1.0. https://aporilume.com/
