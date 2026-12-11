# Every strip height is forced in optimal unequal-rectangle tilings

Choose any integer $H\ge2$. There are infinitely many square tiling problems for which **every** optimum has a tile covering one edge and all but $H$ rows of the square, up to rotation. Thus no fixed bound on the remaining strip height can describe the deep regimes of [Lago Gómez, §9(2)](https://arxiv.org/html/2607.15894v1#S9).

Tiles are axis-aligned with positive integer side lengths, real origins, disjoint interiors and distinct unordered dimension pairs. Wall length counts internal boundaries once. The square minimum is attained. The accompanying cube result minimizes the sum of the surface areas of all pieces with the analogous distinctness condition on triples.

## Which instances force the height?

Put $d=H-1$. For **any** integer $z\ge4(4d+2)^3$, take $m=4z^2$ rectangles and $r=m-4dz-1$. Every side $n$ in the interval

$$\frac{r(r+1)}{2}\le n<\frac{(r+1)(r+2)}{2}$$

works. The [Lean theorem](Forced.lean) proves necessity for every minimizer, provides existence, and bounds the optimum $n+e$. The corresponding minimum for $m+1$ unequal cuboids in a cube is exactly $8n^2+2(n+e)$. The slab requirement is a statement about the square.

The [written proof](proof.md) gives a broader prediction with error estimates. Set $s=m-r$. For $2\le s=o(m)$ with $s/\sqrt m\to c$, the limiting excess per rectangle is determined by the following alternatives.

| Limiting range of $c$ | Forced strip height | Limit of $e/m$ |
|---|---:|---:|
| $0\le c<2\sqrt2$ | 2 | $2+c^2/4$ |
| $2\sqrt2<c<2\sqrt6$ | 3 | $3+c^2/8$ |
| $2\sqrt6<c<2\sqrt{12}$ | 4 | $4+c^2/12$ |
| $2\sqrt{(d-1)d}<c<2\sqrt{d(d+1)}$ | $d+1$ | $d+1+c^2/(4d)$ |

At a transition the two neighboring formulas agree. The written argument allows either neighboring height there. It also treats unbounded $s/\sqrt m$. The uniform limit conclusions and the smaller numerical example are derived in prose. Lean checks the finite tests, construction, geometric transfer, and explicit infinite families. An exact formula for all deep-regime minima remains open here.

## Verification guide

* Start with `RectangleDoubling.Profile.forced` in [Forced.lean](Forced.lean). [ProfileBounds.lean](ProfileBounds.lean) gives the general two-sided estimate and explicit central intervals.
* [ProfileWidth.lean](ProfileWidth.lean) and [ProfileLower.lean](ProfileLower.lean) bound arbitrary tilings. [CenterLower.lean](CenterLower.lean), [OffHeight.lean](OffHeight.lean) and [Exclude.lean](Exclude.lean) specialize the test and exclude other heights.
* [ProfilePieces.lean](ProfilePieces.lean) and [ProfileUpper.lean](ProfileUpper.lean) construct the layouts. The other five modules provide the earlier cell model, geometry and cube reduction.

The [audit](verification.txt) covers 14 modules and 53 fully qualified axiom reports. The [independent script](verify.py) counts pairwise contacts in 275 layouts and checks 180 numerical intervals. These finite examples illustrate the proof.

### Reproduction

Use an already provisioned Lean 4.33.1 project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
set -e
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
mkdir -p .lake/build/lib/lean
for module in RectangleDoubling ProfileWidth ProfileLower OffHeight Exclude CenterLower ProfilePieces ProfileUpper GeometryAudit FaultFreeCube CubeGeometry CuboidDoubling ProfileBounds Forced
do
  lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
python3 verify.py
```

Prepared by GitHub user mariebks with Codex assistance. Independent review of the mathematics, source interpretation and priority is pending. This research package is separate from the rectangle-doubling catalogue proposal.
