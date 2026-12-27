# Spanning trees in clique-free graphs of prescribed diameter and excess

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Original graph definitions](Lean/Count25/Graph.lean) · [Statements](Lean/Count25/Answer.lean) · [Publication signatures](Lean/Publication.lean)

For every integer w ≥ 0, d ≥ 3 and r ≥ 4, the paper gives a finite rule for the maximum spanning-tree count and **all** equality graphs of order d+1+w, diameter exactly d, with no clique of order r. Complexity of the combinatorial search depends on w. Exact arithmetic still uses the input bit lengths. No polynomial bound in w is claimed. At w=3 the maxima for r=4, 5 and ≥6 are 576, 864 and 1296 at d=3 and 800, 1200 and 1296 at d≥4.

## Reproduction

Check the files in this edition with `sha256sum -c SOURCE.sha256`. Use Python 3.11 or later, Git, GNU C++17, standard Unix tools and Lean 4.33.1. The nine external dependencies must match Lean/lake-manifest.json. Prepare the corresponding Git checkouts with built libraries under one directory, with mathlib at $COUNT25_DEPS/mathlib. Only dependency objects are reused. From the repository root, with a fresh output path, run

    python3 -IB verify.py "$COUNT25_DEPS" ../new-proof-output

This compiles the original 68 Lean modules in import order with one thread, checks the expanded problem contract, compares the complete named type and axiom output to the reference, checks negative controls, and replays each module containing declarations. It also checks the import-only root with a fresh replay, compiles Publication.lean, and audits its four signatures and four proofs using targets.lean. Publication.general, Publication.classification, Publication.three and Publication.compare cover the finite rule, unrestricted equality, the excess-three list and unrooted comparison. The rule uses classical finite sets. Auxiliary counts of orbits and maximal labeled edge sets and the executable programs are outside these proof targets.

For the independent computations, run these commands in order from the repository root. Output paths must be new.

    unzip Count25-checks-s2.zip
    cd Count25-checks
    sha256sum -c SHA256SUMS
    python3 -IB replay.py ../checks-out
    python3 -IB regenerate.py ../generated ../Count25-lean-s2.zip ../checks-out/work/blocks3.json
    python3 -EsB solver.py 3 3 5

The last command returns 864. The winners may repeat isomorphic graphs. In each record, the nonnegative coordinates sum to family.total and obey every subset lower bound in family.lower. The example is one witness. See Count25-checks/README.md for the unrooted comparison commands. The C++ cross-check filters diameter, counts trees once per surviving graph and then updates only the applicable clique thresholds.

The proof ZIP is an unchanged snapshot for the generator comparison. Its sources are also provided under Lean, with a separate publication module added. No executable from a cited third party is needed. To compile the paper, run `pdflatex -no-shell-escape main.tex` twice in paper with amsmath, amsthm, amssymb, geometry, booktabs, hyperref and microtype available.

## Attribution and terms

The question is [Problem 6.1 of Damnjanović, Maccarello and Ranđelović](https://arxiv.org/abs/2612.37954v1). The paper discusses the earlier small-excess data of [JuryBu, result 133](https://github.com/JuryBu/swarm_math/tree/938771286689c10a4df797644faff089b9a112c9/results/133_damnjanovic_2612_37954_kr_free_max_spanning_trees_w012). Bowen Zuo provided the ideas, decisions and methods. AI assisted with code writing and related tasks. Xiaojuan Luo supervised the research direction.

Original software and proof sources are licensed under Apache-2.0. The paper and its LaTeX source are copyright the authors, with rights reserved. External dependencies retain their own licenses.
