# Note 00014 v0.1.0 · Replaying the Lean checks

Use a fresh writable extraction on Linux with Bash, `cmp`, standard Unix
utilities, Git, and Lean 4.37.0 (release commit
`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) with matching Lake.
The toolchain and external libraries are not bundled. The toolchain selector
is in `lean/lean-toolchain`. Keep `lean/lake-manifest.json` unchanged: it
pins all nine packages, including mathlib at
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Do not run `lake update`.

From the extraction root:

```bash
bash replay.sh
```

Lake can fetch the locked public dependencies and build from source on a
networked machine. This may require substantial time and disk space. For
an offline run, install the pinned toolchain in advance and provide trusted,
matching package checkouts with their builds. Before the command above,
set `PACKAGES` to the absolute path of that `.lake/packages` directory and run:

```bash
mkdir -p lean/.lake
ln -s "$PACKAGES" lean/.lake/packages
```

Use a compatible writable cache; Lake may write build products there.
Do not copy project build outputs. A missing dependency can block replay.
The script builds explicit targets, not the default umbrella library.
It builds two extra mathlib targets for the checks, then runs each driver in
a separate temporary output directory so that identically named modules
cannot overwrite one another. Each consumer imports the project directly.

| Project target under `Aporilume.SeqPAV` | Separate checks | Expected stdout under `checks/` |
| --- | --- | --- |
| `Cap` | `Verify` | `Verify/axioms.txt`, `Verify/consumer/audit.txt` |
| `Variable` | `Remark42` | `Remark42/audit.txt`, `Remark42/consumer/audit.txt`, `Remark42/consumer/all.txt` |
| `Q1`, `Two` | `QOne` | `QOne/audit.txt`, `QOne/consumer/audit.txt`, `QOne/consumer/all.txt` |

Success ends with `All eight transcripts matched, including axiom lists.`
The script compares complete stdout byte for byte, including declarations,
module scans and named axiom reports. Build messages are not compared.
On failure, check versions, packages and the first mismatch before drawing
conclusions. The three driver scans cover 16, 23 and 35 modules including
check modules, respectively, and report 15, 9 and 10 named axiom queries.
The last includes all 32 project modules. The recorded scans show no flags;
the reported axioms are drawn from `propext`, `Classical.choice`, `Quot.sound`.

Read §7 for scope. Historical identifiers `Theorem12` and `Remark42` refer
to geometric bounds in Proposition 4.1, not the current Theorem 1.2 or
Example 4.2. `Q1` takes admissible cuts as input (Theorem 2.1); `Two`
proves the earlier bound 2, not Proposition A.1. Matching these outputs
does not verify the paper-only arguments or establish priority.

The project reuses APORILUME Note 00013 v0.2.0 (SeqPAV, Bound, Core, Two
and build configuration). The scan in `checks/Remark42/consumer/All.lean`
adapts `checks/Verify/Axioms.lean`; `checks/QOne/consumer/All.lean` in turn
adapts the Remark42 scan.
