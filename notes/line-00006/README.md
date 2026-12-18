# Local packet forwarding on a directed line with a constant competitive ratio

APORILUME (2026). Local packet forwarding on a directed line with a constant competitive ratio. Research Note 00006, v0.1.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.1.0

Read `note.md` or https://aporilume.com/line-00006.html. APORILUME is the issuing research project.

## Reproduction

Run in the directory containing this file. Python 3.14.4 was used, standard library only. Keep assertions enabled. No network, input files or random seed are required.

    sha256sum -c SHA256SUMS
    python3 -B -m unittest -v test_local_frames test_line test_reservation

All nine tests must report `ok` and the final verdict must be `OK`. The individual results are in `results.txt`; elapsed time varies. The tests cover the local scale and service lemmas, constructive packet traces, the Greedy counterexample, and the separate centralized algorithm including a restart regression and an exhaustive small offline comparison. The type-order lower bound and advised local specialization are analytical. The checks do not prove the theorems. See Section 6 for assumptions and negative results.

Eligible research text and original data: CC BY 4.0. Eligible source code: MIT. See LICENSE.md in the archive or repository root. Scientific feedback: research@aporilume.com for private correspondence; GitHub issues and pull requests are public.
