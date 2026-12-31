# Research Note 00014 · v0.1.0 · 2026-12-31

See [LICENSE.md](LICENSE.md) for conditional scope. APORILUME is the issuing project, not a human author. Sources in Section 8 are cited, not redistributed. No external dataset, images or article copies are supplied.

The project reader includes APORILUME HTML, CSS, native MathML, inline navigation and the accompanying citation script. The SVG and ICO are original APORILUME geometric artwork. The 32 project modules reuse four modules from APORILUME Research Note 00013 v0.2.0 (SeqPAV, Bound, Core, Two), along with its three build and dependency files. Of these seven files, only Two.lean differs, in one explanatory comment. See `credits/` for the original edition terms and notices. This reuse does not import that edition's data, tests or article. Original checking code, drivers and expected outputs are project materials. Explanatory comments and file locations are adapted for distribution. External tools and dependencies are not included. See REPRODUCE.md for versions and scope.

## Embedded PDF fonts

`FONT_INPUTS.txt` records each embedded TrueType subset by face, retained glyph slots, SHA-256 of the installed input and SHA-256 of the inflated subset. The audit compares retained outlines and hinting tables to host inputs. Neither a match nor an unrestricted embedding flag establishes rights. No standalone font files are supplied. The following host package notices are copied verbatim into `notices/`:

- `fonts-lato.txt` (2.015-1build1): Lato, Łukasz Dziedzic; SIL Open Font License 1.1.
- `fonts-liberation.txt` (1:2.1.5-3build1): Liberation, Google Corporation and Red Hat, Inc.; SIL Open Font License 1.1.
- `fonts-freefont-ttf.txt` (20211204+svn4273-4build1): GNU FreeFont contributors; GPL version 3 or later with the special font exception. See “Regarding the use of built font files” in the package notice.

The print engine subsets fonts for document display and printing without intentional glyph edits. OFL document embedding does not put the document under the OFL. The FreeFont exception concerns embedding the font or unaltered portions in a document. Neither statement grants separate rights to redistribute extracted fonts. Retain the package notices, font credits and applicable reserved-name conditions.

## Obtained separately

Bash and SHA-256 utilities support replay. Python and Chromium produce the reader and PDF. Formal checking requires Lean and Lake (toolchain `leanprover/lean4:v4.37.0`), Mathlib and its pinned dependencies. These programs, dependency sources, build products and caches are not part of the edition payload. Their own terms apply separately; they do not supply a license for the manuscript, proofs or results.
## Dependency pins and licenses

Mathlib is the direct dependency. The other packages are transitive dependencies. The table gives the resolved revisions from `lake-manifest.json` and each package’s top-level `LICENSE`. Compare `git -C .lake/packages/<name> rev-parse HEAD` with the corresponding revision. The Lean 4 toolchain is distributed under Apache-2.0 with separate notices for bundled components. External packages and toolchain binaries are not included; their licenses do not license the SeqPAV sources.

| Package | Git revision | License |
| --- | --- | --- |
| [`mathlib`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE) | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | Apache-2.0 |
| [`plausible`](https://github.com/leanprover-community/plausible/blob/a8bf4891aaf66ddc65658bd750547a9bf92d24e9/LICENSE) | `a8bf4891aaf66ddc65658bd750547a9bf92d24e9` | Apache-2.0 |
| [`LeanSearchClient`](https://github.com/leanprover-community/LeanSearchClient/blob/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c/LICENSE) | `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c` | Apache-2.0 |
| [`importGraph`](https://github.com/leanprover-community/import-graph/blob/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4/LICENSE) | `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4` | Apache-2.0 |
| [`proofwidgets`](https://github.com/leanprover-community/ProofWidgets4/blob/b73b2425e20b658d63cd5ae2ed30be6348834470/LICENSE) | `b73b2425e20b658d63cd5ae2ed30be6348834470` | Apache-2.0 |
| [`aesop`](https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/LICENSE) | `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2` | Apache-2.0 |
| [`Qq`](https://github.com/leanprover-community/quote4/blob/18f91fdfbd847b5caa9f53cab0431d61a070bb7e/LICENSE) | `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` | Apache-2.0 |
| [`batteries`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/LICENSE) | `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` | Apache-2.0 |
| [`Cli`](https://github.com/leanprover/lean4-cli/blob/34f029c3662d55f9d83b8231c636030769aaa555/LICENSE) | `34f029c3662d55f9d83b8231c636030769aaa555` | MIT |
