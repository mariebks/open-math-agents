# Three complete columns for unequal cuboids

Let $T(n,k)$ be the minimum sum of surface areas of $k$ unequal cuboids tiling a cube of side $n$. Let $W^*(n,m)$ be the minimum length of internal walls for $m$ unequal rectangles in a square of side $n$. The side lengths are positive integers, the pieces are axis-aligned, and each unordered shape may occur at most once. Origins may be real. The interiors are disjoint and the closed pieces cover the container.

The [table and formula](README.md) give all feasible values at $k=7,8,9$ and $m=8$. This extends the fixed-count analysis of [Lago Gómez, §§6–9](https://arxiv.org/html/2607.15894v1#S9). The general problem for arbitrary counts remains open here.

## Reduction to unit cells

For each axis, pass a line parallel to it through an interior point of a piece, avoiding all transverse faces parallel to the line. The intervals on that line have integer lengths, so the chosen piece begins at an integer partial sum. Applying this in every direction shows that all origins are integral. The number of unit faces separating different owners therefore gives the interface area $I$, and the total surface is $6n^2+2I$. The square analogue is $W=P-2n$ for total semiperimeter $P$. The formal equivalences appear in [GeometryAudit.lean](GeometryAudit.lean) and [CubeGeometry.lean](CubeGeometry.lean).

## Eight rectangles

The complete square answer starts at $n=6$. At each such side the minimum is $n+c$ where $c$ is the following step function.

| $n$ | 6 | 7–9 | 10–12 | 13 | 14–16 | 17–27 | 28 onward |
|---|---:|---:|---:|---:|---:|---:|---:|
| $c$ | 18 | 17 | 16 | 15 | 13 | 12 | 6 |

Attainment at sides 6 through 13 follows from the eight coordinate lists in [NineBoxes.lean](NineBoxes.lean), definition `layout9`. Each list has distinct shapes and disjoint interiors, fits the square, and has total area $n^2$. The two middle ranges from 14 through 27 follow from the [next step](Staircase.lean) and [extended doubling law](RectangleDoubling.lean). From 28 onward use the rectangle $n$ by $n-1$ and sticks of widths $1,2,3,4,5,6,n-21$. The general square layer bound in [SevenBoxes.lean](SevenBoxes.lean) gives the matching lower bound $\min(2n,n+8-2)=n+6$ there.

### Lower bounds through side 13

For any subfamily let $q,A,P$ denote the count, total area, and total semiperimeter. Each shape is a pair $1\le x\le y$ with $s=x+y$. A linear inequality on individual shapes can be summed after adding the total of its positive errors over all allowed shapes. Distinctness ensures the error is charged at most once per shape.

In particular $6q\le P+13$ and $6q\le A+17$, by summing the positive parts of $6-s$ and $6-xy$. Thus eight rectangles require area at least 31, excluding every side below 6. Removing one rectangle shows its semiperimeter is at most $P-29$ when $q=8$, and at most $P-23$ when $q=7$.

Two small gaps in the possible area sums are useful. When every side is at most six, put $A'=A+4e$, where $e$ counts occurrences of shape $(1,5)$. Then

$$33q\le A'+4P+87,\qquad A'+27q\le 6P+44.$$

These follow by summing the positive parts of $33-xy-4[ (x,y)=(1,5) ]-4s$ and $xy+4[ (x,y)=(1,5) ]+27-6s$ over $1\le x\le y\le6$. At $q=8$ and $P\le35$ this puts $A'$ between 37 and 38, impossible when $A=36$ since $A'\equiv A\bmod 4$. This proves the side-six lower bound. At $q=7$ and $P\le29$ it puts $A'$ between 28 and 29, excluding $A=26$. In this second application the individual semiperimeters are at most six by the deletion bound.

For $7\le n\le13$ suppose a better tiling exists. Then $P\le 3n+c-1$. If all semiperimeters are at most $M$, we have

$$4A+6Mq\le(M+6)P+D_M.$$

Indeed for $6\le s\le M$ we have $4xy\le s^2\le(M+6)s-6M$. Hence $D_M$ need only sum $\max(0,4xy+6M-(M+6)s)$ over the six shapes with $s<6$.

| $n$ | Assumed maximum $P$ | Tested $M$ | $D_M$ | Upper bound on $4A$ |
|---:|---:|---:|---:|---:|
| 7 | 37 | 8 | 52 | 186 |
| 8 | 40 | 11 | 88 | 240 |
| 9 | 43 | 14 | 124 | 312 |
| 10 | 45 | 16 | 150 | 372 |
| 11 | 48 | 19 | 189 | 477 |
| 12 | 51 | 20 | 202 | 568 |
| 13 | 53 | 23 | 241 | 674 |

Each last entry is less than $4n^2$. Through side 11, $M=P_{\max}-29$ suffices automatically. For the last two rows we must examine one exceptionally large rectangle.

* At side 12 its semiperimeter is at least 21, leaving seven rectangles of semiperimeter sum at most 30. Their area is at least 25. If the large tile has $s\ge22$, its area is at least $12s-144\ge120$ by $(12-x)(12-y)\ge0$, leaving at most 24. If $s=21$, its area is at most 110. But the remaining tiles each have semiperimeter at most seven, so $A+16q\le4P+25$ for this subfamily by the same positive-error calculation. They can cover at most 33, short of the 34 needed.
* At side 13 the exceptional tile has $s\ge24$ and the other seven cost at most 29. Their minimum cost of 29 forces $s=24$. An $11$ by $13$ tile leaves area 26, excluded by the area gap. A $12$ by $12$ tile forces every other rectangle to have a unit side by separation on at least one axis. Their semiperimeter sum is therefore their area plus seven, at least 32.

This proves the entire square table. All error sums above are evaluated by Lean over small sets of shapes.

## A stronger square-to-cube transfer

Let $n\ge3$, $m\ge2$ and let $w=W^*(n,m)$ be attained. The sufficient condition proved in [NineBoxes.lean](NineBoxes.lean) is

$$w\le\min(n^2,4n,2n+2m-4)\quad\Longrightarrow\quad T(n,m+1)=8n^2+2w.$$

A slab of thickness one containing the $m$ rectangles, together with one full block in the rest of the cube, gives the upper bound. Removing a unit dimension from any of the thin boxes recovers its rectangle shape. The full block has no unit dimension.

For the lower bound the interface target is $n^2+w$. If there is no fault plane, the [fault-free inequality](FaultFreeCube.lean) gives at least $2n^2+n+m-5$, which suffices. Otherwise take a fault normal to the first coordinate. Let $B$ be the sum of all projected areas normal to it and $V_i$ the internal wall in each unit layer. The layers next to the fault have disjoint box sets, so $B\ge2n^2$. Summing the semisurfaces of the boxes gives $B+2n^2+\sum_i V_i$. Write $E=B-2n^2$. We need

$$E+\sum_i V_i\ge w.$$

This is immediate for $B\ge3n^2$. Otherwise there is at most one box with full cross section. Indeed two full boxes together with any layer meeting a third box already account for at least $3n^2$. Call a layer split when it has at least two boxes. A split layer with $q$ boxes has $V_i\ge\min(2n,n+q-2)$ by the [square layer bound](SevenBoxes.lean), with repeated shapes permitted. If every layer splits, their sum is at least $n^2$. Otherwise there is one full box. If just one layer splits then all $m$ other boxes have thickness one, so the projected shapes are distinct and its wall alone is at least $w$.

For a split layer of size $q$, its boxes and the full box have total projected area $2n^2$. Each of the $m-q$ remaining boxes gives at least one unit to $E$. With at least three split layers, adding two other walls to this layer and its reserve gives at least $\min(4n,3n+m-2)$, which suffices since $3n+m-2$ is the average of $4n$ and $2n+2m-4$. The same argument with two split layers suffices if one wall is at least $2n$.

**Exactly two split layers, both walls below $2n$.** Let their sizes be $q,r$. The $m-q$ boxes missed by the first layer must lie wholly in the second. The analogous $m-r$ boxes lie wholly in the first. These collections are disjoint, have thickness one, and each has projected area $E$. In their union at most one box can have area one, since it would be a unit cube. Hence

$$2E\ge 2((m-q)+(m-r))-1.$$

Integrality gives $E\ge2m-q-r$. Adding the two walls gives at least $2n+2m-4$ as claimed. Using both collections is the improvement over the [earlier transfer](EightBoxes.lean).

For $m=8$ and $n\ge6$ we have $w\le n+18\le\min(n^2,4n,2n+12)$. At side six the new bound is attained exactly. The previous [seven-box](SevenBoxes.lean) and [eight-box](EightBoxes.lean) arguments supply their formulas for $n\ge5$.

## The four remaining small cubes

Let a shape be the sorted triple $p=(a,b,c)$ with $1\le a\le b\le c\le n$. Give it volume $v(p)=abc$ and half-surface $f(p)=ab+ac+bc$. The shapes of a tiling form a set of size $k$ with total volume $n^3$. For any two different shapes $p,p'$ their shortest sides satisfy $a+a'\le n$, since their boxes must be separated on at least one coordinate axis. These are necessary conditions. They suffice for the lower bounds below because the calculated bounds are attained by separate geometric constructions.

For $n\le3$ the sum of the positive parts of $8-v(p)$ over all triples with sides at most three is 24. Thus seven or more distinct boxes require volume at least $7\cdot8-24=32>27$. This proves infeasibility.

For the remaining entries we give small checkable inequalities. Start with the pool $U$ of all sorted triples fitting the cube. Suppose we must choose $q$ from the pool with total volume $V$, and want to prove total half-surface at least $s$. Initially $q=k$, $V=n^3$, and $s$ is the target in the next table.

* At a branch on $p$, omitting it deletes it from the pool. Taking it deletes it and all shapes whose shortest sides sum with its shortest side to more than $n$. In the latter branch subtract $1,v(p),f(p)$ from $q,V,s$ respectively. A negative half-surface target may be replaced by zero.
* A capacity leaf rules out the choice if $V+\sum_{p\in U}(6-v(p))_+<6q$.
* At a price leaf $(a,b)$ check

$$24s+\sum_{p\in U}(a\,v(p)+b-24f(p))_+\le aV+bq+23.$$

Summing the defining inequalities on the chosen shapes bounds $aV+bq$ by 24 times their total cost plus the displayed error. Since costs are integers the 23 units of slack still force cost at least $s$.

Here is the entire certificate in shorthand. Each row asks the listed questions in order. On including a shape, follow the corresponding entry in the right column. If every shape listed in the row was omitted, use the last column. The symbol $X$ means the capacity test. A digit string such as 344 denotes $(3,4,4)$.

| $(n,k)$ | $s$ | Test these shapes | On inclusion, respectively | All omitted |
|---|---:|---|---|---|
| $(4,7)$ | 85 | 444, 344, 334, 333 | $X$, $X$, $(31,80)$, $(32,72)$ | $(20,136)$ |
| $(4,8)$ | 90 | 444, 222, 344 | $X$, $(20,144)$, $X$ | $(17,180)$ |
| $(4,9)$ | 97 | 222 | $(19,160)$ | $(14,234)$ |
| $(5,9)$ | 135 | 555, 455, 445, 444, 355 | $X$, $X$, $(30,96)$, $(30,96)$, continue below | $(16,184)$ |
| After taking 355 | 80 | 255, 245, 244 | $X$, $X$, $X$ | $(20,144)$ |

[TinyPrices.lean](TinyPrices.lean) proves the two leaf rules, proves the branch rule by induction and checks the trees by kernel evaluation. [TinyReduction.lean](TinyReduction.lean) supplies the reduction from actual boxes. [TinyUpper.lean](TinyUpper.lean) gives all four layouts and proves coverage by disjointness and volume. Within each layout the squared space diagonals are distinct, which implies distinct unordered dimension triples. Doubling the four costs yields 170, 180, 194 and 270. Together with the larger-side theorems this determines every positive side for all three cube columns.
