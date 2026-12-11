# Exact surface minima for seven, eight and nine unequal boxes

For each of these piece counts, a cube of positive integer side $n$ admits a tiling **exactly when $n ≥ 4$**. The table gives the minimum sum of surface areas. Boxes are axis-aligned and have positive integer side lengths, real origins and pairwise distinct unordered dimension triples. Every minimum is attained.

| Side $n$ | Seven boxes | Eight boxes | Nine boxes |
|---:|---:|---:|---:|
| 4 | 170 | 180 | 194 |
| 5 | 228 | 238 | 270 |
| 6 | 318 | 326 | 336 |
| 7 | 424 | 432 | 440 |
| 8 | 544 | 554 | 562 |
| 9 | 682 | 692 | 700 |

For **all $n≥6$**, the value for $k$ boxes is $8n^2+2(n+c)$ with $c$ as follows. Each interval includes both endpoints.

| $k$ | $c$ by side length |
|---:|---|
| 7 | 9 for 6–7, 8 for 8–14, 4 from 15 |
| 8 | 13 for 6–9, 11 for 10–11, 10 for 12–20, 5 from 21 |
| 9 | 18 at 6, 17 for 7–9, 16 for 10–12, 15 at 13, 13 for 14–16, 12 for 17–27, 6 from 28 |

For eight unequal rectangles tiling a square, the first feasible side is 6. The minimum internal wall length is $n+c$ using the nine-box row. The [mathematical proof](proof.md) includes the exceptional small cubes, which cannot be inferred from the associated square at those sides.

This is a fixed-count result toward [§9, question (2) of Lago Gómez](https://arxiv.org/html/2607.15894v1#S9). Several individual values already appear in [OEIS A393267](https://oeis.org/A393267), including all three entries at side four. This package gives proofs of optimality and feasibility for every side. The previously proved cases at seven and eight boxes from side five onward appear here as dependencies. The additional arguments complete the smaller sides, determine the eight-rectangle and nine-box formulas, and improve a general sufficient condition for reducing the cube problem to the square.

## Reading the formal proof

* [CompleteColumns.lean](CompleteColumns.lean) states `CuboidDoubling.complete_columns` and `CuboidDoubling.columns_feasible` for closed geometric tilings.
* [NineBoxes.lean](NineBoxes.lean) proves `RectangleDoubling.Nine.possible`, `RectangleDoubling.Nine.nine_all` and `CuboidDoubling.surface_two_layers_sharp`.
* [TinyPrices.lean](TinyPrices.lean) proves the lower-bound certificate checker sound and verifies four short proof trees. [TinyReduction.lean](TinyReduction.lean) extracts the necessary conditions from a tiling. [TinyUpper.lean](TinyUpper.lean) supplies the four coordinate lists and proves they work.
* [GeometryAudit.lean](GeometryAudit.lean) and [CubeGeometry.lean](CubeGeometry.lean) establish the geometric interpretations. The other modules contain the earlier range and transfer proofs.

The [verification report](verification.txt) records strict compilation, kernel replay and axiom checks. A separate [Python script](verify.py) tests the constructions and counts unit interfaces for sides through 30. The optimality proofs use Lean, including the small numerical inequalities.

## Reproduce independently

Use a provisioned Lean 4.33.1 project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling GeometryAudit FaultFreeCube CubeGeometry CuboidDoubling SevenBoxes Staircase EightBoxes NineBoxes TinyPrices TinyReduction TinyUpper CompleteColumns
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance. Independent mathematical review and priority checks are pending. This review package is separate from the upstream rectangle proposal.
