# How far can the minimum wall length fall in one step?

**Every positive integer occurs as a drop.** Given any $d\ge1$, there is a fixed number of rectangles $m$ and a square of integer side $n$ such that increasing its side by one decreases the minimum internal wall length by exactly $d$.

For example, among tilings by nine rectangles the minimum is 35 for a square of side 18 and 34 for side 19. A construction alone only bounds what is attainable. The lower bound in this proof applies to every eligible tiling, including those with no straight cut across the square.

## The exact staircase formula

For $m$ rectangles, write $L_s=\lceil s(s+1)/4\rceil$, $P_s=(m-s)(m-s+1)/2+L_s-1$ and $C_s=2m-4+L_s-s$. For $s\ge3$, $m\ge s+2$, $P_s\le n<P_{s-1}$ and $C_s\le\min(n,3m-8)$, both minima are attained.

| Tiling | Quantity minimized | Exact minimum |
| --- | --- | --- |
| Square with $m$ rectangles | Length of internal walls | $n+C_s$ |
| Cube with $m+1$ cuboids | Sum of surface areas | $8n^2+2(n+C_s)$ |

The pieces are axis-aligned, have positive integer sides and have pairwise different shapes up to permutation of the dimensions. Closed pieces may have real origins and must have disjoint interiors.

For every $s\ge4$ and $m\ge s^2+8$, the interval is nonempty and works in full. Thus one can take $s=2d+4$, $m=s^2+8$ and $n=P_{s-1}-1$ to obtain a drop of $d$.

This is a proposed partial answer to [question (2) in §9 of Lago Gómez](https://arxiv.org/html/2607.15894v1#S9). The remaining deep regimes outside these hypotheses are open here. See the [mathematical proof](proof.md) for the general bounds and construction.

## How to review the Lean files

Start with [Joint.lean](Joint.lean). In the namespace `RectangleDoubling.Ladder`, `geometric_drops` states the drop theorem and `joint` states both minimum formulas. The example values at the end cover the small change from side 18 to 19.

[StaircaseLaw.lean](StaircaseLaw.lean) proves the rectangle theorem. The declaration `start_iff` explains the integer form of the endpoint test. Theorems `effective` and `two_rows` bound two-row tilings, `RectangleDoubling.Skip.thick_area` controls all thicker strips, and `balance` and `attain` give the construction. The proof of `drops` uses two adjacent instances of `interval`.

[RectangleDoubling.lean](RectangleDoubling.lean) supplies the unit-cell model. [GeometryAudit.lean](GeometryAudit.lean) proves its equivalence with closed geometric tilings. [CuboidDoubling.lean](CuboidDoubling.lean) proves the transfer to cubes using [FaultFreeCube.lean](FaultFreeCube.lean) and [CubeGeometry.lean](CubeGeometry.lean).

The [verification report](verification.txt) identifies seven sequentially compiled and kernel-replayed modules and 57 axiom checks. The separate [Python check](verify.py) checks explicit witnesses across 35 parameter triples, including drops one through six. It uses a different procedure for splitting the sticks between rows.

## Independent reproduction

Use a provisioned Lean 4.33.1 project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following in this directory.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling GeometryAudit FaultFreeCube CubeGeometry CuboidDoubling StaircaseLaw Joint
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance. The mathematics, faithful interpretation of the question and novelty are offered for independent review. This branch records research results separately from the upstream catalogue vote.
