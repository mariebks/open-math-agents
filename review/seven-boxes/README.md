# Minimum total surface area of seven unequal boxes

[Diego Lago Gómez, §9](https://arxiv.org/html/2607.15894v1#S9) reports conjectural values for cube sides 5, 6 and 7 using guillotine cuts. The proof here gives **228, 318 and 424**, respectively, for all axis-aligned tilings. Each box has positive integer side lengths, with no two boxes equal up to permuting axes. Closed boxes can have real origins and must have disjoint interiors.

The [written proof](proof.md) gives explicit layouts and two lower bounds. One uses the small number of distinct rectangle shapes available at each semiperimeter. The other counts the projected areas of boxes outside a chosen layer to strengthen the transfer from two dimensions to three.

| Cube side $n$ | Minimum internal wall for six rectangles | Minimum sum of surfaces for seven boxes |
| --- | --- | --- |
| $5 \le n \le 7$ | $n+9$ | $8n^2+2n+18$ |
| $8 \le n \le 14$ | $n+8$ | $8n^2+2n+16$ |
| $n \ge 15$ | $n+4$ | $8n^2+2n+8$ |

The last two rows were already known. The first row resolves the three proposed values in the cited preprint, subject to independent review. This package makes no claim for $n<5$.

## Reading the formal proof

Start in [SevenBoxes.lean](SevenBoxes.lean). Each minimum includes both a construction and a lower bound on every permitted tiling.

* `RectangleDoubling.Seven.seven_boxes` is the result for $5\le n\le 7$. Three examples specialize it to the numerical minima.
* `RectangleDoubling.Seven.seven_all` proves both columns for all $n\ge 5$.
* `CuboidDoubling.surface_sharp` proves the general reduction for $n\ge3$, $m\ge2$ and an attained square minimum $w\le\min(3n,2n+m-2)$. The $(m+1)$-box minimum is $8n^2+2w$.

[RectangleDoubling.lean](RectangleDoubling.lean) and [GeometryAudit.lean](GeometryAudit.lean) connect the square calculation to closed tilings. [FaultFreeCube.lean](FaultFreeCube.lean) supplies the fault-free lower bound. [CubeGeometry.lean](CubeGeometry.lean) connects the cube model to closed geometric tilings. [CuboidDoubling.lean](CuboidDoubling.lean) defines the surface minimum and proves the basic extrusion construction.

## Verification

The [verification report](verification.txt) records strict compilation, kernel replay and 42 axiom checks across the six modules. The [source hashes](SHA256SUMS) identify the files. The separate [layout check](verify.py) counts unit adjacencies in both dimensions for sides 5 through 18.

To reproduce the checks in an independent, provisioned Lean 4.33.1 project, use Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` as pinned here. From this directory run the modules sequentially.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling GeometryAudit FaultFreeCube CubeGeometry CuboidDoubling SevenBoxes
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance. This is a research review copy. Upstream acceptance and independent review of the mathematics and its novelty remain pending.
