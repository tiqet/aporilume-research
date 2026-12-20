# Replay · Note 00009 · v0.2.0

APORILUME Research Note 00009 · v0.2.0 · 20 December 2026 · Unreviewed research note · No human review reported or established

Use a clean offline directory. Compare `sha256sum aporilume-00009-v0.2.0.zip` with the SHA-256 in the GitHub release description **before** extraction. The adjacent `.zip.sha256` is not an independent signature. Reject unexpected paths or duplicates. Extract the single top-level directory and change into it. Check all 22 payload files before executing code; stop on any missing or unexpected file, hash mismatch, failure or skip. Read `note.md` alongside `EVIDENCE.md`. The HTML, PDF and all replay inputs are local; citations and historical links are optional external references.

## Exact commands

Use Bash, `sha256sum`, `diff` and CPython 3.14.4 (tested; code uses Python 3.10+ features). Python standard library only. No installation or network needed. Do not use `-O` or `-OO`. Use the clean extracted directory as the working directory for namespace imports. A reference execution of the full checker took a few minutes; allow 600 seconds. The command below intentionally checks the stored record first, then regenerates it. The two operations are not interchangeable.

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -B -S tools/replay/check_log.py
python3 -B -S -m unittest discover -s tests -p test_witness9.py -v
python3 -B -S -u -m simulations.tube9 | diff -u experiments/witness9-run.txt -
```

Expect the coverage and arithmetic message, all three controls passing, and a silent final comparison. A complete run has 62 original intervals per size at depth zero with no rejection or subdivision, then a center and endpoint per size, and a final `complete`. A missing row or even a successful finer cover does not reproduce this record. The three unit controls alone are not the certificate. If there is a discrepancy, retain the actual output and environment without replacing the reference files.

## Reading the record

`simulations/tube9.py` imports `simulations/witness9.py`, which imports `simulations/revision122.py`, which imports `simulations/transverse103.py`. All are unmodified. Importing the helpers does not run their historical campaigns. Do not run their older script entry points. `tools/replay/check_log.py` checks the digest, interval inventory, reported ceilings, endpoint diagnostics and selected inequalities; it does not regenerate the charts.

Parameters: (5024, 5038, 4966, 5076, 5013, 5033)/10000 and the five-cycle signs of Theorem 1. No random starts. The 85-digit Decimal midpoint iterations and formal series produce proposals. The integer checker encloses the functions and right-factor defects at scale 10^75; see §3. For each six-integer row the columns are subset size, left endpoint in eighths of 10⁻¹¹, subdivision depth, residual bound, identity defect bound and factor norm bound. Divide the last three by 10^75. The `center` row gives the 15 lexicographic upper off-diagonal entries followed by five free scaled diagonal coordinates. The sixth is minus their sum; multiply all six by t. `endpoint` reports decimal minor and trace checks at these approximate centers, not the true roots.

## Separate exploratory record

Optional reproduction of the recorded conditioning pilot, not part of the proof:

```bash
set -eo pipefail
python3 -B -S -u -m simulations.witness9 | diff -u experiments/witness9-pilot.txt -
```

The first two lines compare spectra and row-normalized trace singular values. Subsequent columns are size, index in units of 10⁻¹¹, corrections, residual and infinity right-inverse norm. Both sizes reach 68 then stop at 69. The pilot exits normally after reporting those stops. Neither proves branch termination. The two earlier unsuccessful procedures in §7 used the old direction. Their frozen stdout files `logs/R.txt` and `logs/C.txt` are for inspection only; no rerun, retuning or claim of reproducing the old solvers. Both original procedures exited 1. Do not treat successful checks of the files as successful historical experiments.
