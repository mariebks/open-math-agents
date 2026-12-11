# The rectangle doubling law for closed rectangles

This supplement proves [Conjecture 20 of Diego Lago Gómez](https://arxiv.org/html/2607.15894v1#S7) directly for tilings of a closed square by closed rectangles with real-valued positions, positive integer side lengths and disjoint interiors. [The original proof](https://github.com/lefttosolve2/open-math-agents/issues/251926#issuecomment-7608793648) is reproduced unchanged in `RectangleDoubling.lean`. The new file `GeometryAudit.lean` imports it. Both files use the namespace `RectangleDoubling`.

For $m\ge4$ and $\binom{m-1}{2}\le n\lt\binom m2$, excluding $(n,m)=(3,4)$, the minimum internal wall length is $n+2m-4$. The formal theorem includes existence of an attaining tiling and the lower bound for every eligible tiling. Rotations count as the same shape. The excluded size has no eligible tiling.

## What to review

Start with `Plate`, `ClosedTiling`, `UniqueDimensions`, `geometricWall`, and `GeometricMinimum` in [GeometryAudit.lean](GeometryAudit.lean). The predicates quantify over real points. In particular, the tile origins have type ℝ and the hypotheses impose no integer-grid condition.

| Declaration | What it checks |
| --- | --- |
| `closed_iff_half_open` | Covering the closed square with pairwise disjoint interiors is equivalent to unique coverage of its half-open version. Finiteness lets one approach any boundary point without crossing another edge. |
| `interval_grid`, `RealTiling.integral` | In a line partition, the first nonintegral start would have to follow an earlier integral start plus an integer length. Applying this on both axes forces every origin onto the grid. |
| `closed_iff_cell` | Every closed tiling comes from a finite partition of the unit cells, and every such partition gives a closed tiling. |
| `Tiling.wall_eq_sharedLength` | The perimeter identity in Remark 15 agrees with counting adjacent cells of different owners. Count only east and north neighbors to count each shared unit edge once. |
| `ClosedTiling.to_edges` | The conversion preserves the number of tiles, shape distinctness and the wall objective. |
| `geometric_doubling` | The exact attained minimum in the conjectured range, with the infeasible endpoint excluded. |
| `geometric_extended` | For $m\ge6$ the lower endpoint can be reduced to $\binom{m-2}{2}+2$. |
| `geometric_no_four_in_three` | No eligible four-piece tiling of the three-by-three square exists. |

The integer perimeter expression is the objective of Remark 15. The direct count uses combinatorial unit-edge length. No separate treatment of Hausdorff measure or three-dimensional reduction is needed for these theorems.

## Verification

The pinned environment is Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The original source has SHA-256 `1dd59ccb36433c54b88168d7927fa6e6a1eca7918a0c772e4487ee4292cfec85`.

With the pinned dependencies already available, run the following in this directory. Compile each module before replaying its declarations in the kernel.

```sh
mkdir -p .lake/build/lib/lean
lake env lean -j 1 -o .lake/build/lib/lean/RectangleDoubling.olean RectangleDoubling.lean
lake env leanchecker -v RectangleDoubling
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/GeometryAudit.olean GeometryAudit.lean
lake env leanchecker -v GeometryAudit
```

Both modules compiled and passed kernel replay. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. See [verification.txt](verification.txt) for the output. The kernel replay is separate from compilation. Independent mathematical review and the project's official acceptance process remain pending.

Prepared by GitHub user mariebks with Codex assistance for [catalogue proposal #252090](https://github.com/lefttosolve2/open-math-agents/pull/252090).
