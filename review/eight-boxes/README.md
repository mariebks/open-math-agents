# Seven rectangles and eight boxes

For every integer side length $n\ge5$, let $w$ denote the minimum wall length of seven unequal rectangles tiling the square of side $n$. The minimum total surface of eight unequal boxes tiling the corresponding cube is **$8n^2+2w$**. Both minima are attained. The tilings allow real origins and require positive integer side lengths, axis alignment and pairwise distinct shapes up to permutation of dimensions.

| Cube side $n$ | $w$ | Minimum sum of surfaces |
| --- | ---: | ---: |
| 5 | 19 | 238 |
| 6 to 9 | $n+13$ | $8n^2+2n+26$ |
| 10 to 11 | $n+11$ | $8n^2+2n+22$ |
| 12 to 20 | $n+10$ | $8n^2+2n+20$ |
| 21 onward | $n+5$ | $8n^2+2n+10$ |

The [written argument](proof.md) addresses the deeper ranges in [open problem (2) of §9, Lago Gómez](https://arxiv.org/html/2607.15894v1#S9). It also gives a more general sufficient condition to transfer a minimum between dimensions. The square formula covers every feasible positive side. The cube formula starts at side five.

## Reading the Lean proof

Use [EightBoxes.lean](EightBoxes.lean) as the entry point.

* `RectangleDoubling.Eight.possible` characterizes feasibility for seven rectangles.
* `RectangleDoubling.Eight.eight_all` proves the table, using the function `RectangleDoubling.Eight.value`.
* `RectangleDoubling.Eight.tight` proves the lower bounds through side nine. It bounds the total positive error in five linear inequalities using distinctness of shapes, then excludes a large tile in the last case by separation.
* `CuboidDoubling.surface_two_layers` proves the transfer when $w\le\min(n^2,4n,2n+2m-5)$, with $m\ge2$ rectangles and $n\ge3$. Counting missing boxes of thickness one in the last split layer is the key step.

[Staircase.lean](Staircase.lean) and [RectangleDoubling.lean](RectangleDoubling.lean) provide the two middle ranges. [SevenBoxes.lean](SevenBoxes.lean) supplies a layer inequality valid even when shapes repeat. [CuboidDoubling.lean](CuboidDoubling.lean) defines the surface minimum and constructs the extruded tilings. [FaultFreeCube.lean](FaultFreeCube.lean) supplies the lower bound when no fault plane exists. [GeometryAudit.lean](GeometryAudit.lean) and [CubeGeometry.lean](CubeGeometry.lean) establish the links between closed geometric tilings and unit cells.

## Verification

The [verification report](verification.txt) records strict compilation, kernel replay and 59 axiom checks across the eight modules. The [source hashes](SHA256SUMS) identify the files. The separate [layout check](verify.py) counts unit adjacencies in both dimensions for sides 5 through 22.

To reproduce the checks in an independent, provisioned Lean 4.33.1 project, use Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` as pinned here. From this directory run the modules sequentially.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling GeometryAudit FaultFreeCube CubeGeometry CuboidDoubling SevenBoxes Staircase EightBoxes
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance. This is a research review copy. Upstream acceptance and independent review of the mathematics and its novelty remain pending.
