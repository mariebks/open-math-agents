# The seven-box values for sides five, six and seven

In [§9, immediately before the open problems](https://arxiv.org/html/2607.15894v1#S9), Diego Lago Gómez gives candidate values from guillotine dynamic programming for the sum of surface areas of seven unequal integer-sided boxes tiling an $n$-cube. Here we prove optimality among all axis-aligned tilings.

Let $W^*(n,m)$ denote the minimum length of internal walls in an $n\times n$ square tiled by $m$ rectangles with distinct unordered dimension pairs. Let $T(n,k)$ denote the minimum sum of the surface areas of $k$ boxes tiling the $n$-cube with distinct unordered triples of side lengths. All sides are positive integers. The pieces are closed and have disjoint interiors. Their positions may be real.

**Theorem.** For $5\le n\le7$,

$$W^*(n,6)=n+9,\qquad T(n,7)=8n^2+2n+18.$$

| Side $n$ | Square wall | Cube interface | Sum of box surfaces |
| ---: | ---: | ---: | ---: |
| 5 | 14 | 39 | 228 |
| 6 | 15 | 51 | 318 |
| 7 | 16 | 65 | 424 |

We first prove the square formula by an area argument. We then strengthen the transfer from the square to the cube by one unit at the critical parameter.

## A bound using only the six shapes

Sort the six semiperimeters $s_i=a_i+b_i$ in nondecreasing order. There is only one positive unordered pair summing to two, one summing to three, and two summing to four. Therefore

$$(s_1,\ldots,s_6)\ \ge\ (2,3,4,4,5,5)$$

coordinatewise. Each internal edge contributes to two tiles and each boundary edge to one, so $W=\sum_i s_i-2n$. Suppose $W\le n+8$. Then $\sum_i s_i\le3n+8$.

The sum of squares is maximized under these relaxed constraints by putting all available excess into the largest entry. Indeed, moving one unit from any earlier entry above its lower bound to the last entry increases the sum of squares. Take the earliest such entry to preserve the order. The resulting last entry is at most $3n-10$. Consequently

$$4n^2=4\sum_i a_i b_i\le\sum_i s_i^2\le70+(3n-10)^2.$$

At $n=5,6,7$ the respective upper bounds are $95,134,191$, all strictly less than $100,144,196$. This proves the lower bound without any restriction on how the pieces meet. The Lean proof uses the same estimate by summing the linear upper bound $s^2\le(M+5)s-5M$ on $5\le s\le M=3n-10$ and correcting for the allowed multiplicities of $2,3,4$.

The following explicit tilings attain the bound. Each entry gives the lower-left corner followed by the width and height.

| Side | Six tiles $(x,y,w,h)$ |
| --- | --- |
| 5 | $(0,2,3,3)$, $(3,2,2,3)$, $(0,0,2,2)$, $(2,1,3,1)$, $(2,0,2,1)$, $(4,0,1,1)$ |
| 6 | $(0,2,5,4)$, $(5,3,1,3)$, $(5,2,1,1)$, $(0,0,3,2)$, $(3,0,2,2)$, $(5,0,1,2)$ |
| 7 | $(0,2,7,5)$, $(0,0,1,2)$, $(1,0,2,2)$, $(3,1,4,1)$, $(3,0,1,1)$, $(4,0,3,1)$ |

## Sides eight and above

For $8\le n\le14$, take $m=6$ in the [extended rectangle law](RectangleDoubling.lean) to obtain $W^*(n,6)=n+8$. Concretely, place an $n\times(n-2)$ rectangle over a strip of height two. In the strip place rectangles of widths $2,n-5$ and full strip height, leaving a $3\times2$ end. One row of that end has lengths $1,2$ and the other has length $3$.

For $n\ge15$, the layer bound proved below yields $W^*(n,6)\ge\min(2n,n+4)=n+4$. An $n\times(n-1)$ rectangle and five height-one sticks of lengths $1,2,3,4,n-10$ attain it. The lengths are distinct since $n-10\ge5$.

The transfer below applies in both ranges because their wall values are at most $n+9$. These two ranges recover Proposition 19 and Theorem 21 of [the paper](https://arxiv.org/html/2607.15894v1#S9). The theorem with all three ranges is in [SevenBoxes.lean](SevenBoxes.lean).

## The stronger transfer bound

Suppose $n\ge3$, $m\ge2$ and the minimum $w=W^*(n,m)$ exists. We show

$$w\le\min(3n,2n+m-2)\quad\Longrightarrow\quad T(n,m+1)=8n^2+2w.$$

An upper bound follows from extruding the square solution to thickness one and filling the remainder with a single $(n-1)\times n\times n$ block. Each extruded tile has a unit side that can be removed from its dimension multiset to recover the original pair. The block has no unit side. The internal area is $n^2+w$, so the total surface area is $6n^2+2(n^2+w)$.

For the lower bound, all endpoints are integral. A generic line through a chosen piece parallel to a coordinate axis meets a partition into intervals of integer lengths starting at zero. Doing this in every axis gives the claim. Thus it suffices to work with unit cells.

### A nontrivial square layer with $q$ tiles

Repetitions of shapes are allowed in this auxiliary bound. Its internal wall $V$ satisfies

$$V\ge\min(2n,n+q-2).$$

If no rectangle spans an axis, every unit row and every unit column meets at least two tiles, giving $V\ge2n$. Otherwise, rotate to put a full-width tile of height $n-b$ across the layer. All other rectangles have width at most $n$ and height at most $b$, even if the full-width tile is internal. Here $b>0$ since the layer is nontrivial. Their areas sum to $nb$.

For a rectangle with positive integer dimensions $x\le n$, $y\le b$,

$$\frac{x+y-1}{xy}\ \ge\ \frac{n+b-1}{nb}.$$

Indeed $1/x+1/y-1/(xy)$ decreases weakly in each variable for $x,y\ge1$. Multiplying by $xy$ and summing shows that the sum of the other $q-1$ semiperimeters is at least $n+b+q-2$. Adding the spanning tile's $2n-b$ and subtracting $2n$ gives $V\ge n+q-2$.

### Accounting for boxes outside a split layer

A fault plane is an interior coordinate plane meeting no piece interior. If the cube has no fault plane, the [fault-free bound](FaultFreeCube.lean) gives internal area at least $2n^2+n+m-5$, sufficient since $w\le3n$ and $n\ge3$, $m\ge2$.

Otherwise take a fault normal to $x$. Let $A$ be the sum of the areas of the $yz$ projections, counting each box once. The layers immediately on either side of the fault use disjoint sets of boxes, giving $A\ge2n^2$. Write $V_i$ for the internal wall in the $i$th unit layer normal to $x$. Summing the transverse semiperimeters over the layers gives

$$\tfrac12\sum_p \mathrm{surface}(p)=A+2n^2+\sum_i V_i.$$

It remains to prove $A+\sum_i V_i\ge2n^2+w$. If $A\ge3n^2$, this follows from $n^2\ge3n$. Otherwise at most one box can have full cross-section. Given two such boxes, a layer meeting a third box would be disjoint from both, forcing $A\ge3n^2$.

Call a layer split when it contains at least two projected rectangles. If every layer splits, their walls contribute at least $n^2$, as required. If only one layer splits, every other layer is occupied by the unique full box. All other $m$ boxes lie in the split layer and have thickness one. Their projections have distinct shapes and their wall is at least $w$. Zero split layers are impossible with at most one full box and more than one piece.

There remains the case of a full box and at least two split layers. Choose one split layer with $q$ participating boxes. The full box contributes $n^2$ to $A$, and the $q$ boxes of the selected layer contribute another $n^2$. **The remaining $m-q$ boxes each contribute at least one more unit**, so

$$A\ge2n^2+m-q.$$

The two split layers together contribute at least $\min(2n,n+q-2)+n$. If the minimum is $2n$, the wall contribution alone reaches $3n\ge w$. Otherwise the extra projected area and walls contribute at least

$$(m-q)+(n+q-2)+n=2n+m-2\ge w.$$

This proves the transfer. For $m=6$ and $5\le n\le7$ the square value $w=n+9$ meets both limits. At side five the new limit $2n+m-2=14$ is attained exactly.
