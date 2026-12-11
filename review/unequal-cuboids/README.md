# Minimum total surface area of unequal cuboids

This is a proposed proof of the middle range of [A393267](https://oeis.org/A393267) and an extension below it. It follows [Diego Lago Gómez, arXiv:2607.15894v1, §§6–7](https://arxiv.org/html/2607.15894v1#S6) and proves the reduction needed for this range directly in Lean. Prepared by GitHub user mariebks with Codex assistance. Independent mathematical and novelty review remain pending.

Write $T(n,k)$ for the minimum sum of the surface areas of $k$ closed axis-aligned boxes tiling $[0,n]^3$. The side lengths must be positive integers and the unordered dimension triples must be pairwise distinct. The boxes may have real origins. There is no restriction on the presence of fault planes.

**Theorem.** Put $T_j=j(j+1)/2$. For $m\ge4$ and $T_{m-2}\le n<T_{m-1}$, excluding $(n,m)=(3,4)$,

$$T(n,m+1)=8n^2+2n+4m-8.$$

For $m\ge6$ the same formula holds throughout the larger range $T_{m-3}+2\le n<T_{m-1}$. For instance, for eight boxes the range is $12\le n\le20$, with minimum $8n^2+2n+20$. This gives $1196$ at $n=12$. The excluded parameter has no corresponding square tiling into four distinct shapes. The theorem makes no claim about the cube at that parameter.

## A further interval

The [next step](next-step.md) determines the exact change below this range. For every $m\ge7$ and $T_{m-4}+4\le n\le T_{m-3}+1$, the minimum wall of the square is $n+2m-3$ and the cube has minimum total surface $8n^2+2n+4m-6$. For seven rectangles, side lengths 10 and 11 have minimum walls 21 and 22. The eight-box cube values are 842 and 1012. This answers an infinite family in [§9, question (2)](https://arxiv.org/html/2607.15894v1#S9). Further steps at smaller sides remain outside this result.

[Staircase.lean](Staircase.lean) proves both minima in `RectangleDoubling.Stair.next_step`. Its theorem `CuboidDoubling.surface_plus` extends the transfer below to $w\le2n+1$ for $m\ge5$. The [finite checks](examples.py) independently test 377 constructions in each dimension and count neighboring unit cells directly for small sides.

## How the reduction works

Let $w$ be the attained minimum internal wall length for a square of side $n$ with $m$ unequal rectangles. We prove that whenever $n\ge3$, $m\ge2$, and $w\le2n$,

$$T(n,m+1)=8n^2+2w.$$

**Construction.** Extrude the square solution to thickness one and fill the rest with a single $(n-1)\times n\times n$ block. Removing one occurrence of the side length one recovers each original rectangle shape. The block has no unit side. The new interface area is $n^2+w$, which gives the asserted total after adding the exterior and counting both sides of each internal wall.

**Lower bound.** Integer side lengths force integer endpoints by intersecting the tiling with generic axis-parallel lines. We work with unit cells. If there is no fault plane, the [fault-free lower bound](FaultFreeCube.lean) already suffices. Otherwise rotate the axes so a fault is normal to $x$.

Put $A=\sum_p y_pz_p$, summing the cross-sectional areas of the boxes once per box. The two layers adjoining the fault use disjoint sets of boxes, each covering area $n^2$, so $A\ge2n^2$. If $W_i$ is the internal wall length in unit layer $i$ normal to $x$, then

$$\tfrac12\sum_p \mathrm{surface}(p)=A+2n^2+\sum_{i=0}^{n-1}W_i.$$

Indeed, a box contributes its transverse semiperimeter in exactly as many layers as its length along $x$. A layer consisting of more than one rectangle has $W_i\ge n$. To see this, a rectangle spanning one square axis would intersect any other rectangle spanning the other axis. Hence at least one axis has no spanning rectangle. Each of the $n$ unit strips parallel to that axis then meets an internal boundary.

If at least two layers split, their walls contribute at least $2n\ge w$. If $A\ge3n^2$, the extra $n^2$ suffices as well. Otherwise at most one box can have a full $n\times n$ cross-section. Indeed, given two such boxes, take a layer meeting a third box. It avoids both full boxes, forcing $A\ge3n^2$.

There must now be one full box, since at most one layer splits. Every other box lies entirely in that single split layer. These $m$ boxes have thickness one, so their projections are pairwise unequal rectangles. The wall in that layer is at least $w$, completing the lower bound.

Apply the rectangle doubling law with $w=n+2m-4$. Both ranges above give $2m\le n+4$, exactly the required $w\le2n$.

## Verification

Start at [ClosedMinima.lean](ClosedMinima.lean) for the joint result in both dimensions. `RectangleDoubling.Stair.closed_ranges` covers every $m\ge7$ from $T_{m-4}+4$ through $T_{m-1}-1$. For the cuboid reduction, see [CuboidDoubling.lean](CuboidDoubling.lean). In the `CuboidDoubling` namespace, `surface_transfer` proves the reduction, `cuboid_doubling` proves the middle range and `cuboid_extended` proves its extension. `SurfaceMinimum` includes both attainment and the universal lower bound. A multiset records each shape with side multiplicities.

All dependencies beyond Mathlib are included. [GeometryAudit.lean](GeometryAudit.lean) derives integer endpoints for real-positioned square tilings. [RectangleDoubling.lean](RectangleDoubling.lean) proves the square law. [FaultFreeCube.lean](FaultFreeCube.lean) supplies the fault-free bound and [CubeGeometry.lean](CubeGeometry.lean) proves the equivalence of closed geometric tilings with the cell model. The latter two modules also establish the separate [fault-free law](https://github.com/mariebks/open-math-agents/tree/7684ffe835de7e7721e0160a86efd63e5b4b58f1/review/fault-free-cube), which allows repeated shapes.

Each module compiled and passed Lean kernel replay. The [check output](verification.txt) lists only the standard Lean axioms. The [checksums](SHA256SUMS) identify the sources used. These checks do not confer upstream acceptance.

For independent reproduction, use Lean 4.33.1 and a provisioned Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, compile and replay each module sequentially.

```sh
set -e
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling FaultFreeCube CubeGeometry CuboidDoubling Staircase GeometryAudit ClosedMinima
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker -v "$module"
done
python3 examples.py
```

In the research workspace, use the preinstalled toolchain and run each check separately under the shared guard.
