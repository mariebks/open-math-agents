# The next step in the minimum wall length

This is a proposed partial answer to [question (2) of §9, Diego Lago Gómez, arXiv:2607.15894v1](https://arxiv.org/html/2607.15894v1#S9). It determines a full interval below the extended doubling range for every number of rectangles from seven onward. Smaller side lengths can exhibit further steps. Independent review and confirmation of novelty are pending.

Write $T_j=j(j+1)/2$. Let $W^*(n,m)$ be the minimum internal wall length of an axis-aligned tiling of the square of side $n$ by $m$ rectangles with positive integer side lengths and pairwise distinct unordered side pairs. Let $T(n,k)$ denote the corresponding minimum sum of surface areas in the cube for $k$ boxes with distinct unordered dimension triples.

**Theorem.** For every $m\ge7$ and every integer $n$ in

$$T_{m-4}+4\le n\le T_{m-3}+1,$$

the exact attained minima are

$$W^*(n,m)=n+2m-3,\qquad T(n,m+1)=8n^2+2n+4m-6.$$

For $m=7$ this gives $W^*(10,7)=21$ and $W^*(11,7)=22$, with corresponding cube values $842$ and $1012$. At $n=12$ the [preceding doubling formula](README.md) gives $W^*(12,7)=22$ and a cube value of $1196$. For $m=8$ the new interval is $14\le n\le16$.

## Construction

Use an $n\times(n-2)$ rectangle and a strip of height two. In the strip take full-height columns with widths

$$1,2,\ldots,m-5,\quad d=n-4-T_{m-5}.$$

The lower endpoint gives $d\ge m-4$. The remaining width is four. Use a $4\times1$ tile on the top row of that gap, and $1\times1$ and $3\times1$ tiles on the bottom row. No shape repeats, including under rotation. The strip contains $m-4$ columns and three single-row tiles. Its wall is $2(m-4)+4+1=2m-3$. The boundary with the large rectangle costs $n$.

## Lower bound

Throughout this interval $n\ge2m-4$, with equality possible at $m=7,n=10$. Thus $2n+1\ge n+2m-3$.

**A cheap square must have an edge-spanning tile.** If there is no spanning tile, every unit column and row meets at least two tiles. The wall is at least $2n$. Equality would force exactly two tiles on each of these lines. A tile touching neither horizontal edge would give a third tile in a column through it, because the two end tiles are distinct. Hence every tile touches a horizontal edge and, similarly, a vertical one. Every tile would own a corner, impossible for more than four tiles.

If an interior tile spans the full width, every column meets at least three tiles, so again the wall is at least $2n$. Equality forces every row to meet exactly one tile, making all tiles full width. There would then be just three tiles. The transposed case is identical.

It remains to treat a full-width tile along an edge. Its inner edge contributes $n$. Put $q=m-1$ and let $h$ be the height of the remaining strip. Suppose for contradiction the strip wall $V$ is at most $2q-2$. We have $q\ge6$ and $n\ge2q-2$.

**Height one.** Distinct positive lengths would require $n\ge T_q$, which exceeds the upper endpoint $T_{q-2}+1$.

**Height at least three.** In the absence of a full-height tile each column meets at least two pieces, giving $V\ge n$. Equality forces each row to meet one tile and hence all tiles to be full width, impossible with $q\ge6$ and $V=n$.

Remove any full-height tile and close the gap by sliding all pieces to its right. The removed tile separates the remaining tiles into left and right groups, so this preserves disjointness. The width decreases by the width of the removed tile, the height stays fixed and the wall decreases by exactly $h$ by the semiperimeter identity. If the remaining width is at least two, the erosion inequality in [RectangleDoubling.lean](RectangleDoubling.lean) bounds the remaining wall below by $2(q-1)-2$. Thus $V\ge h+2q-4>2q-2$. A remaining width of zero cannot contain any tiles. At width one, the $q-1$ distinct heights require $h\ge T_{q-1}>2q-2$, again impossible.

**Height two.** Let $t$ be the number of single-row tiles, $f=q-t$ the number of full-height columns, and let $D,C$ be the respective sums of their widths. Area and semiperimeter give

$$2n=2C+D,\qquad V=C+D+2f+t-n-2.$$

So $V\le2q-2$ forces $D\le2t$. The single-row widths are distinct positive integers, giving $T_t\le D$ and $t\le3$.

* For $t\le1$ the columns alone require $C\ge T_{q-1}$.
* For $t=2$, the even number $D$ is at least four. Hence $n=C+D/2\ge T_{q-2}+2$.
* For $t=3$, the widths must be $1,2,3$. The $2\times1$ tile precludes a full-height column of width one. The $q-3$ columns require $C\ge T_{q-2}-1$, and $D/2=3$.

Every case contradicts $n\le T_{q-2}+1$. This proves the square minimum.

## Transferring the extra unit to the cube

The construction again uses a unit layer and one full block. The square optimum $w=n+2m-3$ satisfies $w\le2n+1$. The [two-layer argument](README.md) handles $w\le2n$. Only a possible tie at two split layers needs strengthening.

As there, take a fault normal to $x$ and suppose the sum $A$ of transverse box areas is less than $3n^2$. At most one box has full cross-section. If at least two layers split and the total wall length summed over all layers is at most $2n$, two contributions of at least $n$ exhaust this total. Exactly two layers split, both with wall $n$. A square layer with wall $n$ and at least two pieces has just two pieces. Indeed one of the two projection counts is at least $2n$ and the other at least $n$. Equality forces every tile to span one common direction. With $j$ tiles that projection sum is $jn=2n$, so $j=2$. The two layers together use at most four boxes. All other layers use at most one additional full box. This contradicts the required count $m+1\ge8$. The remaining cases of the transfer are unchanged.

## Lean

The [consolidated proof](Staircase.lean) concludes with `RectangleDoubling.Stair.next_step`, which includes both minima. `CuboidDoubling.surface_plus` gives the stronger reduction for any $m\ge5$, $n\ge3$ and $w\le2n+1$. The square proof uses integer unit cells, with wall length given by the semiperimeter identity. [GeometryAudit.lean](GeometryAudit.lean) proves the correspondence to closed rectangles with real origins. [ClosedMinima.lean](ClosedMinima.lean) combines both intervals and both dimensions in `RectangleDoubling.Stair.closed_ranges`. Each geometric minimum quantifies over closed tilings at arbitrary real positions and includes both attainment and optimality.
