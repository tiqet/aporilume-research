# APORILUME · Open Research Intelligence

[Research Note 001: Deterministic Algebraic Multigrid for Graphs with Sublinear Planar Edge Defects](notes/amg-001/note.md) · [PDF](docs/amg-001-v0.1.0.pdf) · [Website](https://aporilume.com/) · [Release](https://github.com/tiqet/aporilume-research/releases/tag/v0.1.0)

Candidate theorem · Not independently human-reviewed · Novelty undetermined. The theorem is restricted to a polynomially small fraction of exceptional edges. No full solver is included.

## Reproduce the one-level checks

From the unpacked v0.1.0 release root, using CPython 3.14.4 on Linux and only the standard library:

```sh
sha256sum -c SHA256SUMS
cd notes/amg-001
python3 -B -m unittest -v test_defect
python3 -B defect.py | diff -u results.txt -
```

Expect five passing tests and no diff. There is no random seed or external input. The deterministic inputs are defined in `cases` in [defect.py](notes/amg-001/defect.py). [Recorded rows](notes/amg-001/results.txt) list side length, family, method, graph edges, surviving unknowns, coarse edges, new series edges, surviving marks and pass flag. Side 3 uses fractions; side 6 uses binary64 and may be platform-sensitive.

`original` eliminates directly. `boost` uses the one-patch approximation. Both check mark counts and positive pivots for symmetric differences against the half and three-halves inverse bounds. The boosted case also checks the graph against one and 48 times the original. The small panel checks the two-space identity and symmetry exactly. These strict pivot tests can reject equality at a bound. See the note for limitations and provenance.

## Citation and reuse

APORILUME. Deterministic Algebraic Multigrid for Graphs with Sublinear Planar Edge Defects. Research Note 001, v0.1.0. https://aporilume.com/

[Citation metadata](CITATION.cff) · [Licenses](LICENSE.md)
