# Domino paths in partially covered squares

[Written argument](Linear.md) • [Counting lemmas](Defects.lean) • [Lean reduction](mo-509392.R2.lean) • [Verification receipt](verification.json)

For every square of side $n\ge1000$ with at most $n/100$ uncovered cells, the written argument gives a simple path visiting at least $n^2/40000$ cells and traversing every domino it touches. The same method gives $n^2/80000$ cells after allowing a small number of prescribed dominoes to be changed away from the path. The [original problem](https://mathoverflow.net/questions/509392) allows any number of uncovered cells and remains open in this work.

## What Lean checks

* The standalone file `Defects.lean` proves the interval covering and projection estimate for a decomposed dual walk under explicit cut and projection hypotheses. It also checks the numerical bounds. The geometry establishing these hypotheses is in the written argument.
* The reduction proves that two stated hypotheses imply the exact LeftToSolve target. The first asks for layers of directed cycles and connecting paths avoiding a small forbidden set. The written proof supplies this construction. It remains to formalize the geometric part. The second asks for a long simple path with a bounded number of violations in the remaining packings. It is the unresolved mathematical step.
* The proof of the implication constructs a spiral without repeated vertices, checks the endpoint conditions, and proves a separate lemma recovering a fully respecting path after cutting at violations. It does not assume that the target itself is true.
* The `checks` directory preserves the exact sources passed to pinned Lean 4.33.1 with strict implicit settings, qualified axiom prints and kernel replay. The upstream parent statement is a problem declaration with its original placeholder. It supplies the types and definitions. Its umbrella Mathlib import was narrowed for this worker. The two versions of the reduction respectively add axiom prints and the project's official statement guard plus axiom prints. The parent has upstream blob `2c441326930e0d4ea5fa2a069ef16f045906e31a`. No change to the upstream problem is proposed.

## Background

The checkerboard orientation and spiral strategy build on the [full-tiling answer](https://mathoverflow.net/a/516798). [PR 250632](https://github.com/lefttosolve2/open-math-agents/pull/250632) treats a fixed bound on the number of holes. Earlier LeftToSolve desk notes 1385721 and 1677366 discuss horizontal sweeps and their collisions, and note 1678099 discusses cutting a path at mistakes. The projected defect estimate allows a single constant for a growing number of holes.
