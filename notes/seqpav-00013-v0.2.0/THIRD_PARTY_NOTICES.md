# Research Note 00013 · v0.2.0 · 2026-12-30

See [LICENSE.md](LICENSE.md) for conditional scope. APORILUME is the issuing project, not a human author. Sources in Section 8 are cited, not redistributed. No external dataset, images or article copies are supplied.

The project reader includes APORILUME HTML, CSS, native MathML, inline navigation and the accompanying citation script. The project’s finite checker includes its input vectors. The 150-name election is synthetic; the corrected input and independent verification of its scores do not certify optimality. The four SeqPAV modules, project configuration and tests are supplied with a minimal replacement import root. The formal comparison uses a second formulation. Explanatory comments and local names in the replay guide have been adapted for this distribution. The SVG and ICO are original APORILUME artwork made of geometric shapes, with no external assets, scripts or fonts. See LICENSE.md for terms. See [README.md](README.md) for scope, changes and external dependency licenses. No third-party software is bundled.

## Embedded PDF fonts

`FONT_INPUTS.txt` records each embedded TrueType subset by face, retained glyph slots, SHA-256 of the installed input and SHA-256 of the inflated subset. The audit compares retained outlines and hinting tables to host inputs. Neither a match nor an unrestricted embedding flag establishes rights. No standalone font files are supplied. The following host package notices are copied verbatim into `notices/`:

- `fonts-lato.txt` (2.015-1build1): Lato, Łukasz Dziedzic; SIL Open Font License 1.1.
- `fonts-liberation.txt` (1:2.1.5-3build1): Liberation, Google Corporation and Red Hat, Inc.; SIL Open Font License 1.1.
- `fonts-freefont-ttf.txt` (20211204+svn4273-4build1): GNU FreeFont contributors; GPL version 3 or later with the special font exception. See “Regarding the use of built font files” in the package notice.

The print engine subsets fonts for document display and printing without intentional glyph edits. OFL document embedding does not put the document under the OFL. The FreeFont exception concerns embedding the font or unaltered portions in a document. Neither statement grants separate rights to redistribute extracted fonts. Retain the package notices, font credits and applicable reserved-name conditions.

## Obtained separately

Python and its standard library support preparation and arithmetic replay. Python and Chromium produce the reader and PDF. Formal checking requires Lean and Lake (toolchain `leanprover/lean4:v4.37.0`), Mathlib and its pinned dependencies. These programs, dependency sources, build products and caches are not part of the edition payload. Their own terms apply separately; they do not supply a license for the manuscript, proofs or results.