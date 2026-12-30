# Spanning trees in clique-free graphs of prescribed diameter and excess

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

For integers `w ≥ 0`, `d ≥ 3` and `r ≥ 4`, the problem asks for the largest number of spanning trees in a connected simple graph of order `d + 1 + w`, diameter exactly `d`, and no clique of order `r`. The rule also describes every graph attaining that maximum, up to unrestricted graph isomorphism.

## Reading the proofs

The [four original statements](lean/Publication.lean) come from [version 1.0.0](https://github.com/AlexZander-666/clique-free-diameter-spanning-trees/releases/tag/v1.0.0), source commit `9ef0d51e787dc9c1ca193555c765381cbc9fed37`. The original signatures and proofs retain their names. See [targets.txt](targets.txt) and the definition of [ExactRule](lean/Count25/Answer.lean).

| Theorem | Scope |
| --- | --- |
| `Publication.general` | Finite rule, upper bound, attainment and all equality graphs |
| `Publication.classification` | Characterization by all eligible codes and lengths |
| `Publication.three` | Value and equality list for excess three |
| `Publication.compare` | Unrooted isomorphism test and rejection certificates with decidable equality and adjacency |

The original rule uses classical finite sets. The additional [Link32.complete](lean/LinkResult.lean) ties one scan to an operation bound, the exact value and both directions of the equality classification. [Link32.explicit](lean/LinkChecks.lean) gives an explicit bound in the stated operation model. A trial length tests feasibility. The description keeps all admissible lengths and may repeat isomorphic graphs. The bound excludes bit complexity, full expansion and deduplication. No claim of a line-by-line formalization of every alternative derivation in the paper is intended.

## Rebuilding offline

Use Linux, Bash, GNU coreutils, Git, Python 3.11 or later at `/usr/bin/python3`, and the Lean 4.33.1 release at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Supply its actual `bin` directory. Prepare the nine clean Git checkouts pinned in [lake-manifest.json](lean/lake-manifest.json) under one directory, with the required dependency objects in each package's `.lake/build/lib/lean`. Use the physical package tree and keep dependencies unchanged. The package and toolchain are trusted inputs. This procedure rebuilds the project only.

From a pristine copy of this directory, choose a **nonexistent** output directory outside the source, packages and toolchain. Its parent must exist. Set `PACKAGES` and `TOOLCHAIN_BIN` to the paths above.

```bash
sha256sum --strict --quiet -c SHA256SUMS
bash rebuild.sh ../proof-output "$PACKAGES" "$TOOLCHAIN_BIN"
```

The script clears inherited search paths and creates an empty cache and object directory. It checks the [module order](modules.tsv), dependency revisions, license files and project-name collisions. It compiles all 182 modules with one Lean thread, replays each using `leanchecker -v` (with `--fresh` for the import-only `Count25`), then checks the signatures, names, types, axioms and tables. Look for a zero exit and `run.json`. Logs are in `tmp/build.log` and `work/`. A failed run requires a new directory.

[dependencies.json](dependencies.json) records the reference platform, executable hashes and the 23 directly imported Mathlib objects. Matching Lean version strings require matching reference bytes. Other platforms must match the Lean version and commit and pass the same proof checks. Their receipts identify the different binaries with `reference_match = false`. The toolchain and transitive dependency binaries are outside the source rebuild.

For interactive use the Lake project is in [lean/](lean/). Its default target is `Joined`. Use a separate working copy for Lake so that its build products stay out of the pristine source.

## Reading the records

* [selected.txt](selected.txt) lists 2,960 distinct names. [declarations.jsonl](declarations.jsonl) gives their modules, Lean-printed types, transitive axiom sets and SHA-256 digests of Lean's string representations of the type expressions. The raw expressions are available in the rebuilt `work/inventory.jsonl`. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms.
* [coverage.tsv](coverage.tsv) separates those names from the other module entries, including compiler-generated constants. The 5,553 entries include 2,593 outside the selection. The name audit covers the selection. Kernel replay operates on modules.
* [cells.tsv](cells.tsv) gives 36 threshold cells across 14 width sequences. `line_1_based` locates the printed row in the corresponding manuscript source `main.tex` (SHA-256 `03a6c7475891ed6398335e7ac6cac202518d31267d1c126e7fac27513814c4ab`). The first 12 cells print only the maximum. The certificates also give the number of maximal labelled graphs and the number attaining the maximum. The columns `b,c,t` give these three values in order. Lean locations are one-based and relative to `lean/`. The last graph reference identifies the end of a group in [graphs.tsv](graphs.tsv), which lists 260 references to 256 distinct counts. The tables serve as indexes. Lean verifies the counts from the source definitions.

## Attribution and terms

Bowen Zuo provided the ideas, decisions and methods and directed the work. Xiaojuan Luo supervised the research direction. The authors reported no grant funding. OpenAI Codex (GPT-6.3 Astra) assisted with mathematical proofs, wrote code and helped formalize and check proofs in Lean. It drafted and edited the manuscript, figures and tables and contributed to the distance proof, deletion recurrence, cofactor calculations and literature comparison.

The inherited software and proof sources are covered by the original [Apache-2.0 license](LICENSE). This copy preserves that text. It makes no separate license grant for additions. External dependencies retain their licenses, listed with their revisions in [dependencies.json](dependencies.json). The paper and its typesetting files are excluded.
