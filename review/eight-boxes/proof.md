# Seven unequal rectangles and eight unequal boxes

This is a partial answer to [open question (2) of Diego Lago Gómez, §9](https://arxiv.org/html/2607.15894v1#S9). Write $W^*(n,m)$ for the minimum internal wall length of an $n\times n$ square tiled by $m$ rectangles with distinct unordered dimension pairs. Write $T(n,k)$ for the smallest sum of surface areas of $k$ cuboids tiling an $n$-cube with distinct unordered triples. The tilings are axis-aligned with positive integer side lengths. Pieces may have real origins, are closed and have disjoint interiors.

**Result.** A square of positive integer side $n$ admits seven such rectangles precisely when $n\ge5$. Throughout that range the two minima satisfy

$$W^*(n,7)=n+c(n),\qquad T(n,8)=8n^2+2(n+c(n)).$$

| Side | $c(n)$ | Square minimum | Eight-box minimum |
| --- | ---: | ---: | ---: |
| 5 | 14 | 19 | 238 |
| 6 | 13 | 19 | 326 |
| 7 | 13 | 20 | 432 |
| 8 | 13 | 21 | 554 |
| 9 | 13 | 22 | 692 |
| 10–11 | 11 | $n+11$ | $8n^2+2n+22$ |
| 12–20 | 10 | $n+10$ | $8n^2+2n+20$ |
| 21 onward | 5 | $n+5$ | $8n^2+2n+10$ |

The small cases settle two additional steps. The eight-box result makes no assertion about sides below five. The proof of the square result uses five elementary inequalities and only one geometric obstruction at side nine.

## Lower bounds for sides up to nine

In any subfamily let $q$ be the number of rectangles, $A$ the total area and $P$ the sum of their semiperimeters. For a square tiling, $A=n^2$ and the internal wall is $P-2n$. Let $x\le y$ be the two sides of a shape and $s=x+y$. The following inequalities hold for shapes with $1\le x\le y\le9$.

| Additional restriction | Inequality | Positive errors by shape |
| --- | --- | --- |
| None | $6q\le P+13$ | $4,3,2,2,1,1$ |
| $s\le13$ | $4A+78q\le19P+112$ | $44,29,14,18,0,7$ |
| $s\le14$ | $A+21q\le5P+31$ | $12,8,4,5,0,2$ |
| $x\le2$ | $A+10q\le3P+12$ | $5,3,1,2,0,1$ |
| None | $6q\le A+17$ | $5,4,3,2,2,1$ |

For each row subtract the variable terms on the right from the left for one shape, replace negative values by zero and sum over eligible shapes. Each shape occurs at most once. For the first four rows the columns of errors refer in order to $(1,1),(1,2),(1,3),(2,2),(1,4),(2,3)$. In the last row replace the last shape by $(1,5)$. All other errors vanish. For example, in the second row, $4xy\le s^2\le19s-78$ when $6\le s\le13$. Lean checks these tiny sums directly over the eligible pairs. No packing enumeration is required.

The last inequality at $q=7$ gives $n^2\ge25$. The first gives $P\ge29$, proving the wall bound at $n=5$. For $6\le n\le9$ suppose instead that the wall is at most $n+12$, so $P\le3n+12$. Removing any one rectangle leaves six with semiperimeter sum at least 23. Thus each $s\le3n-11$.

For $n=6,7,8$ this implies $s\le13$. The second inequality now gives

$$4n^2\le19(3n+12)+112-7\cdot78,$$

whose right side is respectively 136, 193 and 250. Each is too small.

At $n=9$, if all $s\le14$, the third inequality gives $A\le5\cdot39+31-7\cdot21=79$, impossible. Choose a tile with $s\ge15$. The other six have area at least 19 by the last inequality. Thus the chosen tile has area at most 62. Since $(9-x)(9-y)\ge0$, its area is at least $9s-81$, ruling out $s\ge16$. At $s=15$ the only possibilities are $6\times9$ and $7\times8$.

The remaining six have $P'\le24$, and no semiperimeter exceeds 14, since five others each cost at least two. Their area is at most $5\cdot24+31-6\cdot21=25$, ruling out $6\times9$. With a $7\times8$ tile, each other rectangle is separated from it in one axis and therefore has a side of length at most two. The fourth inequality now bounds their total area by $3\cdot24+12-6\cdot10=24$. They need 25. This excludes the last case.

## Attainment and the remaining intervals

The five explicit layouts are given as ordered quadruples $(x,y,w,h)$ in the layout definition of [EightBoxes.lean](EightBoxes.lean) and [verify.py](verify.py). For sides 10 and 11 use [the next-step theorem](Staircase.lean) at $m=7$. For 12 through 20 use [the extended doubling theorem](RectangleDoubling.lean). For $n\ge21$ place an $n\times(n-1)$ tile over six unit-height sticks with lengths $1,2,3,4,5,n-15$. These are distinct and achieve $n+5$. The general square layer bound below gives the matching lower bound.

## A stronger transfer to cuboids

For $n\ge3$ and $m\ge2$ suppose a square minimum $w=W^*(n,m)$ is attained. We prove

$$w\le\min(n^2,4n,2n+2m-5)\quad\Longrightarrow\quad T(n,m+1)=8n^2+2w.$$

Extrude the square tiling to thickness one and add the $(n-1)\times n\times n$ block. Removing one unit side from each thin box recovers the original rectangle shape, and the block has no unit side. This attains the sum of surfaces stated above.

For the lower bound, integrality of all origins follows by intersecting with generic lines parallel to the axes. Each line gives an interval partition by integer lengths starting at zero. In the absence of a fault plane the [fault-free bound](FaultFreeCube.lean) gives interface at least $2n^2+n+m-5\ge n^2+w$. Otherwise choose a fault plane normal to the first axis. It meets no box interior. Write $B$ for the sum of the projected areas perpendicular to that axis, counting each box once. Let $V_i$ be the internal wall in the $i$th unit layer. Then

$$\tfrac12\sum \mathrm{surface}=B+2n^2+\sum_i V_i.$$

The layers adjoining the fault have disjoint sets of boxes, so $B\ge2n^2$. Put $E=B-2n^2$. It suffices to prove $E+\sum_iV_i\ge w$. If $B\ge3n^2$ this follows from $w\le n^2$. Otherwise at most one box has full cross-section, since any layer meeting a third box would exclude both full boxes.

A layer with $q\ge2$ pieces is split. Its wall is at least $\min(2n,n+q-2)$, even allowing repetitions of projected shapes. This is the [square layer inequality](SevenBoxes.lean). In particular each split costs at least $n$. If all layers split, this suffices. Otherwise there is a unique full box. At least one layer splits, and if exactly one does, every other box lies in it at thickness one. Their projections have distinct shapes, so its wall alone is at least $w$.

For a split layer of size $q$, the full box and this layer account for $2n^2$ of projected area. The remaining $m-q$ boxes give $E\ge m-q$. With at least three split layers, the selected wall and two further walls plus $E$ give at least $\min(4n,3n+m-2)$, which suffices. Indeed $2n+2m-5\le3n+m-2$ if $m\le n+3$, while $4n\le3n+m-2$ if $m\ge n+2$.

**Exactly two split layers.** If either wall reaches $2n$, apply the preceding area reserve to the other layer, giving the same sufficient bound. Otherwise let their sizes be $q\le r$. The $t=m-q$ boxes outside the smaller layer and the full box lie entirely in the other split layer. They have thickness one, so their projections have distinct shapes. At most one has area one and at most one has area two. Hence $E\ge\max(t,3t-3)$. It follows that

$$E+\sum_i V_i\ge 2n+2m-4-2t+\max(t,3t-3)\ge2n+2m-5.$$

The last step uses $t$ for $t\le1$ and $3t-3$ for $t\ge2$. This completes the transfer. For $m=7$ the table gives $w\le n+14$ and $n\ge5$, so all three required inequalities hold. At $n=5$, the bound $2n+2m-5=19$ is met exactly.
