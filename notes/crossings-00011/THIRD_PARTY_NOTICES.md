# Crossings · Third-party notices and provenance

APORILUME Research Note 00011 · v0.1.0 · 2026-12-21. See [LICENSE.md](LICENSE.md).

## Edition contents

- **Manuscript and illustrations.** APORILUME is the issuing project. The founder directed and supervised the work. AI systems assisted with derivation, implementation, formalization, critique and drafting. This is not independent human peer review or evidence of ownership. The original SVG schematics `one-cell.svg`, `reduction.svg` and `terminal.svg` illustrate the manuscript and appear inline in the reader. The bibliography identifies prior work and source-access limits. Cited publications are not included.
- **Reader.** The shared APORILUME reader supplies HTML, CSS and native MathML. The inline JavaScript comes from the project's `navigation.js` (section navigation) and `citation.js` (citation controls). These scripts are software in the reader, not merely build tools. No third-party script or webfont file is bundled.
- **Formal proof.** `lean/` includes the 19 Crossing modules identified in `PROVENANCE.json`, a new minimal `Aporilume.lean` entrypoint importing `Aporilume.CrossingDP`, and `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The entrypoint replaces the broader project import list; it is not part of the original checked tree. Dependency names and pins are configuration, not copies of the dependencies. External dependencies retain their respective licenses; see LEAN.md.
- **Computational evidence.** `computation/` contains original summaries (`shapes.csv`, `certified.csv`, `repair.csv`) of historical observations and `REPLAY.md` with an original Python arithmetic check. It distinguishes reviewer reports from bounded same-implementation replay. The check recomputes totals, not the experiments. Only eligible original exposition, compilation and code fall within the project licenses. No permission is assumed for reviewer implementations, archives or raw logs; they are excluded.

## Embedded PDF fonts

`FONT_INPUTS.txt` records each embedded TrueType subset by face, retained glyph slots, SHA-256 of the installed input and SHA-256 of the inflated subset. The audit compares retained outlines and hinting tables to host inputs. Neither a match nor an unrestricted embedding flag establishes rights. No standalone font files are supplied. The following host package notices are copied verbatim into `notices/`:

- `fonts-lato.txt` (2.015-1build1): Lato, Łukasz Dziedzic; SIL Open Font License 1.1.
- `fonts-liberation.txt` (1:2.1.5-3build1): Liberation, Google Corporation and Red Hat, Inc.; SIL Open Font License 1.1.
- `fonts-freefont-ttf.txt` (20211204+svn4273-4build1): GNU FreeFont contributors; GPL version 3 or later with the special font exception. See “Regarding the use of built font files” in the package notice.

The print engine subsets fonts for document display and printing without intentional glyph edits. OFL document embedding does not put the document under the OFL. The FreeFont exception concerns embedding the font or unaltered portions in a document. Neither statement grants separate rights to redistribute extracted fonts. Retain the package notices, font credits and applicable reserved-name conditions.

## Obtained separately

Python and its standard library support preparation and arithmetic replay. Python-Markdown and a Chromium-based print engine produce the reader and PDF. Formal checking requires Lean and Lake (toolchain `leanprover/lean4:v4.37.0`), Mathlib and its pinned dependencies. These programs, dependency sources, build products and caches are not part of the edition payload. Their own terms apply separately; they do not supply a license for the manuscript, proofs or results.