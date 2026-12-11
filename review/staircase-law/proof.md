# Arbitrarily large drops in the minimum wall length

This is a proposed answer for an infinite family of the deep regimes in [question (2), §9 of Diego Lago Gómez](https://arxiv.org/html/2607.15894v1#S9). The answer includes arbitrarily many steps. It leaves open the denser regimes beyond the bounds below.

## Statement

Let $W^*(n,m)$ be the minimum length of internal walls of a square of side $n$ tiled by $m$ axis-aligned rectangles. Side lengths are positive integers, origins may be real, and the unordered dimension pairs are all distinct. Let $T(n,k)$ be the corresponding minimum sum of surface areas for $k$ boxes tiling the cube of side $n$, with distinct unordered triples. In both settings the pieces are closed and their interiors are disjoint.

Write $T_j=j(j+1)/2$, $L_s=\lceil T_s/2\rceil$ and

$$P_s=T_{m-s}+L_s-1,\qquad C_s=2m-4+L_s-s.$$

**Theorem.** Suppose $s\ge3$, $m\ge s+2$ and

$$P_s\le n<P_{s-1},\qquad C_s\le \min(n,3m-8).$$

Then both minima are attained, with

$$W^*(n,m)=n+C_s,\qquad T(n,m+1)=8n^2+2(n+C_s).$$

For every $s\ge4$ and $m\ge s^2+8$, the whole interval is nonempty and satisfies the other hypotheses. This convenient bound is sufficient. The main theorem reaches substantially smaller $m$.

| Index $s$ | First side $P_s$ | Additional wall $C_s$ |
| ---: | ---: | ---: |
| 3 | $T_{m-3}+2$ | $2m-4$ |
| 4 | $T_{m-4}+4$ | $2m-3$ |
| 5 | $T_{m-5}+7$ | $2m-1$ |
| 6 | $T_{m-6}+10$ | $2m+1$ |
| 7 | $T_{m-7}+13$ | $2m+3$ |
| 8 | $T_{m-8}+17$ | $2m+6$ |

The index-three formula continues up to $T_{m-1}-1$ for $m\ge6$ by the [extended doubling theorem](RectangleDoubling.lean). The table gives the left endpoints of the intervals, subject to the stated bounds.

In particular, for every $m\ge9$ the entire interval $T_{m-5}+7\le n\le T_{m-4}+3$ has minimum $n+2m-1$. At $m=9$ the square minima for sides 17, 18, 19 are 34, 35, 34. The corresponding ten-box minima are 2380, 2662, 2956.

**Corollary.** For every positive integer $d$, there are $m,n$ such that

$$W^*(n,m)-W^*(n+1,m)=d.$$

Thus the actual minimum can drop by any prescribed positive integer when the side increases by one and the tile count stays fixed.

## Construction

Take a rectangle $n\times(n-2)$ along one edge. In the remaining strip of height two put $m-s-1$ full-height columns of widths $2,3,\ldots,m-s$, increasing the last width by $n-P_s$. The columns occupy width $n-L_s$. The remaining two rows must each be filled to length $L_s$ by $s$ sticks in total.

Set $\delta=T_s\bmod 2$. Use widths $1,2,\ldots,s-1,s+\delta$. The following two lists prove equal splitting for the four initial cases.

| $s$ | First row | Second row |
| ---: | --- | --- |
| 3 | 1, 2 | 3 |
| 4 | 1, 4 | 2, 3 |
| 5 | 2, 6 | 1, 3, 4 |
| 6 | 4, 7 | 1, 2, 3, 5 |

Increasing $s$ by four preserves $\delta$. If it is zero, add $s+1,s+4$ to the first row and $s+2,s+3$ to the second. If it is one, add $s,s+5$ to the first row and the same two entries to the second. Both rows increase by $2s+5$ and the new widths fill precisely the required set.

The columns have no unit side, the sticks do, and the large rectangle has both dimensions at least three. Distinctness follows even up to rotation. The wall inside the strip is the sum of tile semiperimeters less $n+2$. It is $2(m-s-1)+L_s+s-2=C_s$. The large rectangle adds $n$.

## Reduction to a strip

A generic line through a tile parallel to a coordinate axis sees a partition into intervals of integer lengths starting at zero. Applying this to each axis gives integral endpoints. [GeometryAudit.lean](GeometryAudit.lean) proves the passage from the closed geometric model to the unit-cell model.

If no tile spans either axis, every unit row and column contributes at least one internal crossing, giving wall at least $2n$. A full-width tile strictly between the top and bottom also gives $2n$, by counting two crossings in each column. The transposed case is identical. These bounds suffice because $C_s\le n$.

A full-width tile on the boundary leaves a strip of height $H$ containing $q=m-1$ tiles. The tile's inner edge contributes $n$. Write $V$ for the wall in the strip. We need $V\ge C_s$.

The height-one case would require $n\ge T_{m-1}$ by distinctness. To see why the interval excludes it, set

$$F(u)=2(m-u)(m-u+1)+u(u+1).$$

Then $P_u\le n$ exactly when $F(u)\le4n+4$. Also $F(u)-F(u+1)=4m-6u-2$. From $C_s\le3m-8$ follows $4m\ge s^2-3s+16$, which gives $3s\le2m+5$ because $s^2-9s+26>0$. Thus $F$ is nonincreasing from 0 to $s-1$. Hence $4n+4<F(s-1)\le F(2)$, implying $n<T_{m-1}$.

## Thick strips

For $H\ge3$ we prove a general inequality

$$V\ge\min(n,3q-5).$$

Without any tile of height $H$, every unit column contributes an internal crossing. Otherwise single out one full-height tile. To each shape $x\times y$ assign $D=H(x+y)-xy$. Its sum over the strip is $H(V+H)$. The singled-out tile contributes $H^2$.

For a remaining tile with $y\ge3$, one has $D=Hy+x(H-y)\ge3H$. If $x\ge3$, use $D-3H=(x-3)(H-y)+(H-3)y\ge0$. The only possible deficits are therefore $H+1$ for the unit square, at most 2 for a domino in either orientation, and at most 1 for a $2\times2$ square. Each unordered shape occurs once at most. Consequently

$$HV\ge3H(q-1)-(H+4).$$

Since $H+4<3H$ for $H\ge3$, integrality gives $V\ge3q-5$. This completes the thick-strip case by the assumed bound $C_s\le3m-8$.

## Two rows

Let $t$ be the number of height-one tiles and $f=q-t$ the number of height-two columns. Write $A$ for the sum of column widths. The total stick length is even, say $2L$, by area. The identities for area and semiperimeter give

$$n=A+L,\qquad V=2m-4+L-t.$$

There are two ways a tiling can use the shape $1\times2$.

* If a stick of width two occurs, no column has width one. Thus $A\ge T_{f+1}-1$ and $L\ge L_t$. Set $u=t$.
* Otherwise $A\ge T_f$. Inserting the missing width two among the distinct stick widths gives $2L+2\ge T_{t+1}$. Set $u=t+1$.

In either case $n\ge P_u$ and $V\ge C_u$. If $u<s$, monotonicity on the initial segment would give $F(u)\ge F(s-1)>4n+4$, a contradiction. Therefore $u\ge s$. The difference $L_u-u$ is nondecreasing for $u\ge3$, so $V\ge C_s$. This proves the square minimum for every permitted tiling.

## Consequences

The [cube transfer](CuboidDoubling.lean) applies because the square minimum is at most $2n$. Its upper bound comes from extruding to thickness one and placing a single full block in the rest of the cube. Its lower bound treats arbitrary cuboid tilings, using the fault-free inequality and slicing along a fault when one exists. [Joint.lean](Joint.lean) checks the resulting theorem for closed boxes with real origins.

For the uniform range $m\ge s^2+8$ and $s\ge4$, the inequalities $s+2\le m$, $C_s\le3m-8$, $4C_s+4\le F(s)$ and $F(s)+4\le F(s-1)$ follow by expanding and using $s(s+1)\le4L_s\le s(s+1)+3$. The last two ensure $C_s\le P_s<P_{s-1}$.

Finally take $s=2d+4$, $m=s^2+8$ and $n=P_{s-1}-1$. Consecutive sides $n,n+1$ lie in steps $s,s-1$ respectively. Since $s$ is even, $L_s-L_{s-1}=s/2=d+2$. Therefore $C_s-C_{s-1}=d+1$, proving the drop of exactly $d$ after accounting for the one-unit increase of $n$.
