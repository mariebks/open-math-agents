# Minimum interface area of a fault-free cube partition

A proposed solution to [question (4) of §9, Diego Lago Gómez, arXiv:2607.15894v1](https://arxiv.org/html/2607.15894v1#S9). Prepared by GitHub user mariebks with Codex assistance. Independent mathematical review and confirmation of novelty are pending.

Consider a closed cube of integer side $n\ge2$ partitioned into $k$ axis-aligned closed boxes with disjoint interiors and positive integer side lengths. Origins may be real. A partition is **fault-free** if every coordinate plane strictly inside the cube meets the interior of a box. As in the [paper's fault-free problem](https://arxiv.org/html/2607.15894v1#S4), dimensions may repeat.

**Result.** The minimum internal interface area, counting each wall once, is

$$I_{\mathrm{ff}}(n,k)=2n^2+n+k-6\qquad(5\le k\le 2n+1).$$

In particular the conjecture holds for every fixed $k\ge5$ as soon as $n\ge\max(3,\lfloor k/2\rfloor)$. The lower bound holds for every fault-free partition into at least two boxes, including beyond this range. Every such partition uses at least five boxes. At $n=2$ the only nontrivial count is five and its minimum is nine.

## Reading the proof

The [written proof](proof.md) accounts for the internal walls by counting columns. It reserves one unit of shadow area per floating box. The surplus bounds how many layers meet boxes that miss both transverse faces in some direction. A straight cut through a layer with too few remaining rectangles would extend to a forbidden fault plane. The proof then constructs partitions attaining the bound.

Both Lean modules are complete. All declarations below are in the `FaultFree` namespace. Start with [CubeGeometry.lean](CubeGeometry.lean) for the precise geometric statement.

| Result | Content |
| --- | --- |
| `geometric_law` | For each fixed box count from five onward, the asserted minimum holds for all sufficiently large cubes. |
| `exact_minimum` | Both existence and optimality throughout the displayed range, including side two. |
| `ClosedTiling.all_lower` and `ClosedTiling.counts` | The general lower bound and the restrictions on the number of boxes. |
| `ClosedTiling.faces` | The closed partition induces a unit-cell partition with the same box count and fault condition. The surface formula equals the direct count of neighboring cells with different owners. |
| `Tiling.interface_lower` and `attains_range` in [FaultFreeCube.lean](FaultFreeCube.lean) | The combinatorial lower bound for side at least three and matching constructions for side at least two. |

The formalization derives integrality of all endpoints from coverage and integer side lengths. It checks the fault condition for all real interior coordinates. The quantity minimized is the sum of $xy+xz+yz$ over box side triples, minus $3n^2$.

## Verification

Both modules compiled and passed separate Lean kernel replays. The [recorded output](verification.txt) lists the axiom dependencies of the principal results. They use only `propext`, `Classical.choice` and `Quot.sound`. The additional [Python check](verify.py) tested 961 constructions through side 32 and directly counted internal unit faces through side 12. The general proof in Lean is independent of these finite tests.

For an independent environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` already provisioned, run these commands sequentially from this directory.

```sh
mkdir -p .lake/build/lib/lean
export LEAN_NUM_THREADS=1
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/FaultFreeCube.olean FaultFreeCube.lean
lake env leanchecker -v FaultFreeCube
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/CubeGeometry.olean CubeGeometry.lean
lake env leanchecker -v CubeGeometry
python3 verify.py
```

The research workspace uses its shared job guard and preinstalled toolchain for each command. The [checksums](SHA256SUMS) cover every source and the recorded output.
