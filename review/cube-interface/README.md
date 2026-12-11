# From cube faces to circle regions

In the standard optimal tiling of a cube of side six by five unequal boxes, the internal walls have **44 unit faces**. Seven circles can divide the plane into **44 regions**. Pick a face in [the interactive example](explore.html) to find its region. Download the HTML file and open it in a browser. It is self-contained.

The [written proof](proof.md) gives the general correspondence for [question (3) in §9 of Lago Gómez](https://arxiv.org/html/2607.15894v1#S9). At each height, read the $n$ unit faces of the large wall in order and then the last face of the narrow wall. The column selects a starting circle and the height selects the number of consecutive disks containing the region. The cuts between sticks give the exceptional regions.

* A vertical step adds one disk and crosses a circle arc.
* A horizontal step exchanges two disks at a crossing. Including the wrap in each row uses every crossing exactly once.
* Full edge adjacency is impossible in the plane. A second construction preserves every contact within each wall and achieves the optimal $n+2$ of $2n$ contacts between the two walls.

This is a proposed answer for marked canonical tilings. In particular, the exterior-line construction for A027688 is a choice of plane model. The correspondence does not classify all optimizers or establish priority.

## Verification guide

| File | What to check |
|---|---|
| [UnitFaces.lean](UnitFaces.lean) | Cell ownership, all three directions of internal faces, and their count |
| [Rosette.lean](Rosette.lean) | Uniqueness of proper cyclic intervals as actual sets |
| [Incidence.lean](Incidence.lean) | Exact changes in the containing disks for the two steps |
| [Correspondence.lean](Correspondence.lean) | Mutually inverse unfolding and folding maps, and the identity between height and containment depth |
| [Junction.lean](Junction.lean) | A five-branch minor certificate and the contact bound assuming that minor is excluded |
| [Regions.lean](Regions.lean) | The full finite label bijection `CubeInterface.regionEquiv`, ordered separators and ordered circle pairs |

The [check report](verification.txt) records strict Lean compilation, kernel replay and 25 axiom checks. Analytic geometry, planar duality and the attaining drawing are proved in the written argument. The independent [Python check](verify.py) computes circle intersections and samples each open arc, then checks the unit faces of 55 canonical tilings.

## Independent reproduction

Use a provisioned Lean 4.33.1 project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In this directory run the following commands.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in UnitFaces Rosette Incidence Correspondence Junction Regions
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance for independent review. This material is separate from the upstream rectangle proposal.
