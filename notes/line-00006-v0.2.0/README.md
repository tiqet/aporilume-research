# APORILUME · Research Note 00006 · v0.2.0

APORILUME (2026). Local packet forwarding on a directed line: competitive guarantees and limits of local information. Research Note 00006, v0.2.0. Unreviewed research note. https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.2.0

Read `note.md` or https://aporilume.com/line-00006.html. The standalone ZIP also includes `line-00006-v0.2.0.pdf`. See `LICENSE.md` and `CITATION.cff`. This revision extends rather than withdraws [v0.1.0](https://github.com/tiqet/aporilume-research/releases/tag/note-00006-v0.1.0).

## Offline reproduction

From the directory containing this file, verify the payload and run with assertions enabled (CPython 3.14.4, standard library):

    sha256sum -c SHA256SUMS
    python3 -B -m unittest discover -s . -v
    python3 -B -m unittest discover -s engineering/tests -v
    python3 -B -m engineering.verify

Expected results in `results.txt`. The two discovery passes overlap on the five certificate tests; do not sum them as independent evidence. The first covers §§2–10, including signed rows, the Greedy construction, replanning, parity, Hall bounds, cuts, forced service and reference phases. The randomized statements and asymptotic bounds require the proofs. These scripts are finite checks, not a proof assistant or a production router.

See `engineering/README.md` for the C17 and full deterministic replay checks, data definitions, missing samples and failed gates. The paper's timing and transport figures are historical observations, not results expected from rerunning a benchmark. No live transport is needed.
