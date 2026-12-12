# How the square's area changes the optimal set of rectangles

Consider the deep regimes of [Lago Gómez, §9(2)](https://arxiv.org/html/2607.15894v1#S9). Let $W(n,m)$ be the least total length of internal walls in a tiling of a square of side $n$ by $m$ axis-parallel rectangles. Sides are positive integers, positions may be real, interiors are disjoint, and every unordered dimension pair occurs at most once. Shared edges count once. We write $W(n,m)=+\infty$ if there is no tiling.

## Result

Let $m$ tend to infinity through integers and let $n=n(m)$ be a positive integer. If $n/m\to c$ with $0<c<\infty$, tilings exist for every sufficiently large $m$, and

$$\lim_{m\to\infty}\frac{W(n,m)}{m^{3/2}}=F(c).$$

The coefficient is exactly $4/3$ for $c\ge 1/\sqrt3$. Below that threshold it is strictly larger and strictly decreasing in $c$. The formulas below give it by a single scalar equation. The value $4/3$ also holds when $m\ll n\ll m^{3/2}$, where both comparisons mean little-oh.

The threshold is set by area. The cheapest $m$ shapes, ignoring fit, occupy about $m^2/3$ square units. When the square is smaller, optimal choices must include thinner rectangles. The proof shows how to put the preferred shapes into one square while keeping the number of additional pieces bounded independently of $m$ at each fixed accuracy.

The [Lean limit theorem](DenseLaw.lean) covers the range with explicit room above the threshold, including every fixed $c>1/\sqrt3$. A [second Lean theorem](Penalty.lean) forces a strict penalty below that threshold. The proof below of the full continuous formula, including equality at the threshold and the smaller ratios, is mathematical prose. Exact finite optima throughout the deep regimes remain open here.

## Computing the coefficient

Write $D=\{(x,y):0<x<y\}$. Think of $x,y$ as the short and long sides divided by $\sqrt m$. For $\lambda\ge0$, choose the unique $r=r(\lambda)>0$ making the region

$$E_\lambda=\{(x,y)\in D:x+y+\lambda xy<r\}$$

have area one. Write $P_\lambda=\int_{E_\lambda}(x+y)\,dx\,dy$ and $A_\lambda=\int_{E_\lambda}xy\,dx\,dy$. Use $\lambda=0$ if $c^2\ge1/3$, otherwise solve $A_\lambda=c^2$. Then $F(c)=P_\lambda$.

At zero the triangle is cut at $x+y=2$. Integrating gives $P_0=4/3$ and $A_0=1/3$. For $\lambda>0$ put $b=1+\lambda r$ and $J=b\log b-b+1$. The equations are

$$2\lambda^2=J,\qquad
P_\lambda=\frac{(b-1)^2-2J}{2\lambda^3},\qquad
A_\lambda=\frac{b^2\log(b)/2-(b^2-1)/4-(b-1)^2+J}{2\lambda^4}.$$

Indeed the substitution $(u,v)=(1+\lambda x,1+\lambda y)$ gives half of $1<u,v$ with $uv<b$. On the full region the integrals of $1,u+v,uv$ are $J,(b-1)^2,b^2\log(b)/2-(b^2-1)/4$.

The area varies continuously and strictly increasingly from zero to infinity with $r$ at fixed $\lambda$. On bounded parameter intervals the required cutoffs stay bounded, since any one bounded subset of $D$ of area greater than one fits for a sufficiently large cutoff. The level curves have area zero. These facts give continuity of the cutoff and both integrals by dominated convergence.

Among all sets of area one, $E_\lambda$ uniquely minimizes the integral of $x+y+\lambda xy$ up to null sets. Exchanging any positive area across its boundary raises the integral. For distinct $\lambda$ the regions differ on positive area, since equality of the two boundary curves would make $xy$ constant all along a nontrivial arc on which $x+y$ was also constant. Comparing the two strict optimality inequalities shows that $A_\lambda$ decreases strictly and $P_\lambda$ increases strictly. Finally, for any $\eta>0$, the part of $D$ with $xy<\eta$ has infinite area by integration near $x=0$. Choose a bounded subset $B$ there of area one. Optimality gives $A_\lambda\le\eta+\lambda^{-1}\int_B(x+y)$ for positive $\lambda$. Hence $A_\lambda\to0$, so the prescribed multiplier exists and is unique.

## Lower bound for arbitrary tilings

For tile dimensions $(h_i,w_i)$, with the smaller dimension listed first, adding perimeters counts the outside boundary once and internal walls twice. Thus

$$W+2n=\sum_i(h_i+w_i),\qquad \sum_i h_iw_i=n^2.$$

This count also holds at T-junctions after subdividing edges. Every horizontal or vertical line through a tile interior that avoids parallel edges is divided into integer lengths. Consequently the tile origins are integral and a feasible minimum is attained. [GeometryAudit.lean](GeometryAudit.lean) checks the transfer.

Take the multiplier above and write $g(x,y)=(r-x-y-\lambda xy)_+$. At each selected shape the normalized price is at least $r-\lambda xy-g(x,y)$. Shape uniqueness permits a sum over **all** positive integer pairs $h\le w$ in the deficit term. Therefore

$$\frac{W+2n}{m^{3/2}}\ge r-\lambda\frac{n^2}{m^2}
 -\frac1m\sum_{1\le h\le w}g(h/\sqrt m,w/\sqrt m).$$

This is a compactly supported Riemann sum. The diagonal contributes $O(m^{-1/2})$. Since $|E_\lambda|=1$, its limit is $r-P_\lambda-\lambda A_\lambda$. The outer boundary is negligible. Either $\lambda=0$ or $A_\lambda=c^2$, giving the claimed lower bound.

## Turning a choice of shapes into a tiling

Fix a positive tolerance $\varepsilon$. Choose a slightly larger multiplier so the new product integral is strictly below $c^2$ and the price integral is below $F(c)+\varepsilon$. Dilate this region about the origin by a factor just greater than one. The area, price and product integrals scale by the second, third and fourth powers of that factor, respectively. We now have strict slack in both integral bounds and area greater than one. Take finitely many disjoint open grid squares with closures inside this region and total area $A>1$. This is possible by inner grid approximation since the boundary has area zero. Denote these squares by $D_1,\dots,D_J$ and their areas by $\alpha_j$. All the constants below may depend on this fixed choice.

**Four-tile blocks.** For family $j$, take the integer heights and widths whose scaled pairs lie in $D_j$. Pair the shortest and longest heights, then the next shortest and next longest, continuing inward. Discard the central height if the count is odd. Do the same for widths. Every height pair has the same sum $H_j$ and every width pair has the same sum $W_j$, since the integers in each interval are consecutive. Both sums are of order $\sqrt m$.

For each choice of a height pair and a width pair, place all four combinations in a two-by-two array. This is a $W_j$ by $H_j$ block. The four shapes differ, no other block uses them, and all are strictly on the same side of the diagonal $x=y$. There are $\alpha_j m/4+O(\sqrt m)$ blocks in family $j$. Even if we used every block, the total area and total semiperimeter would be bounded above by

$$(c^2-\delta)m^2,\qquad (F(c)+\varepsilon+o(1))m^{3/2}$$

for some $\delta>0$ and all sufficiently large $m$. These follow by Riemann summation over the chosen grid squares, which have product integral strictly below $c^2$. Discarding shapes only reduces these two sums.

**Fitting the exact count.** Choose a constant $M$ larger than all $W_j/\sqrt m$ and $H_j/\sqrt m$ for large $m$. Choose constants $L_j>M$ with the closed intervals $[L_j,L_j+M]$ pairwise disjoint. A full row of family $j$ has

$$C_j=\left\lfloor\frac{n-L_j\sqrt m}{W_j}\right\rfloor$$

blocks. Thus $C_j=\Theta(\sqrt m)$ and the gap to its right has width in $[L_j,L_j+M]\sqrt m$.

Use a total of $B=\lfloor(m-J-2)/4\rfloor$ blocks. For each $j<J$, take the largest multiple of $C_j$ no larger than $\alpha_j m/(4A)$. Use all the remaining required blocks from family $J$. In each family this calls for $\alpha_j m/(4A)+O(\sqrt m)$ blocks. Each demand is positive and below supply for large $m$ because $A>1$. For the final family reserve a last row of between one and $C_J$ blocks, including a whole row when the count is divisible by $C_J$.

**Closing the margins.** Stack the full rows of each family to make one band per family, each with height $\Theta(m)$. The sum of the band heights is at most

$$\frac{(c^2-\delta)m^2}{n-O(\sqrt m)}.$$

The reserved row adds only $O(\sqrt m)$. As $n/m\to c>0$, the unused height is still at least a positive multiple of $m$. Fill each band's right gap with one tall rectangle, and give the reserved row its own right filler. Finish with $m-4B-J-1\in\{1,2,3,4\}$ full-width horizontal strips. Use successive heights beginning at one for all but the last and give the remaining height to the last.

No shapes coincide after rotation.

* Core tiles have both dimensions below $M\sqrt m$.
* The tall right fillers have both dimensions above that cutoff. Their shorter sides are their distinct gap widths for large $m$.
* The reserved row's right filler has one dimension on each side of the cutoff.
* Only the top strips have a side equal to $n$, since each occupied row has at least one block, each full row leaves a positive gap, and the cumulative height below the top strips is less than $n$. The strip heights are distinct.

All extra pieces together have semiperimeter $O(m)$, since their number is bounded at fixed tolerance. This gives the upper limit $F(c)+\varepsilon$, and the tolerance was arbitrary. Together with the lower bound this proves the formula.

## A version with explicit finite estimates

For $m\ge64$ put $s=\lfloor\sqrt m\rfloor$, $d=s+2$. Suppose

$$n\ge 10d+30,\qquad 3(n-8d)^2\ge d^2(d+1)^2.$$

Then there is a tiling, and the attained geometric minimum satisfies

$$4ms-6n\ \le\ 3W(n,m)\ \le\ (4s+9)m+24n.$$

The construction here avoids the approximation by families. It uses a second type of block with six tiles. This entire finite statement is verified in [Finite.lean](Finite.lean).

For the lower bound, price a shape with smaller side $h$ by the deficit $(2s-h-w)_+$. At $h=s-i$, the sum of all positive deficits is $i(2i+1)$. Thus the total deficit is at most $(s-1)s(4s+1)/6$. Subtract this from $2sm$ and use $s^2\le m$ to obtain the lower inequality.

For the upper bound, use positive ordered triples $(a,b,c)$ of sum $d+1$. A triple makes one row of height $a$, with widths $a+b-1$ and $2d-(a+b-1)$. The height is at most the smaller width, and the two widths lie strictly on opposite sides of $d$. Either tile recovers the triple from its unordered dimensions. Group each triple with its two cyclic rotations. Except for at most one constant triple, every orbit gives a $2d$ by $d+1$ block of six distinct shapes and total semiperimeter $8d+2$.

There are $d(d-1)/2$ triples, enough to choose $K=\lfloor(m-3)/6\rfloor$ complete orbits. Set $C=\min(K,\lfloor(n-2d)/(2d)\rfloor)$. Use $C$ block columns and $\lfloor K/C\rfloor+1$ block rows, filling the final row's unused space with one rectangle even if the entire row is empty. The parameter estimates in [Parameters.lean](Parameters.lean) leave at least $2d$ units on the right and 21 units above. The final row filler has shorter side $d+1$, unlike all the block tiles. The right-hand rectangle has both sides larger than $d+1$. The top consists of $m-6K-2$ full-width strips of distinct heights, between one and six strips in total.

The cost of these additions and the estimate $6K\le m$ give the upper inequality. In particular, whenever the displayed room conditions hold eventually and $n=o(m^{3/2})$, the ratio $W/(m\lfloor\sqrt m\rfloor)$ tends to $4/3$. This is [the Lean limit theorem](DenseLaw.lean). Since $\lfloor\sqrt m\rfloor/\sqrt m\to1$, it gives the stated limit for $m=o(n)$ with $n=o(m^{3/2})$ as well as every fixed $c>1/\sqrt3$.

## How the area penalty works at finite size

There is also a [formal converse](Penalty.lean) on the small-square side of the threshold. Write $s=\lfloor\sqrt m\rfloor$. Let $k\ge2$ be an integer. For **any** tiling as above, if $s\ge 2k$ and $3kn^2+8s^4\le k s^4$, its wall length $W$ satisfies

$$3k^2(W+2n)\ \ge\ (4k^2+2)ms.$$

For any fixed $0<c<1/\sqrt3$ choose $k$ so $3c^2<1-8/k$. Along $n/m\to c$ both hypotheses then hold eventually. The lower limit of $W/m^{3/2}$ is at least $4/3+2/(3k^2)$, a strict gap.

For the proof let $t=\lfloor s/k\rfloor$ and $d=s-t$. Charge each pair $1\le a\le b$ the amount $s^2(2s-a-b)-2tab$. This is nonpositive outside $a+b\le 2s$. Within $a+b\le 2d$ it is nonnegative, since $ab\le d^2\le s^2$. In the remaining band, replace it by the nonnegative upper bound $s^2(2s-a-b)$. We can now sum the upper bounds over the whole outer triangle without worrying which shapes were used. The product sum on the inner triangle is

$$\sum_{1\le a\le b,\ a+b\le 2d} ab
=\sum_{a=1}^d ad(2d-2a+1)
=\frac{d^2(d+1)(2d+1)}6.$$

Combining this with the earlier deficit sum and $\sum ab=n^2$ gives

$$3s^2(W+2n)\ge4ms^3+2t(d^4-3n^2).$$

Finally $s^4-d^4\le 4ts^3$, so $k(d^4-3n^2)\ge4s^4$. The inequalities $2kt\ge s$ and $m\le2s^2$ give the stated gain. The two sums are proved in [RowPrice.lean](RowPrice.lean), with the concluding algebra in [Gap.lean](Gap.lean).
