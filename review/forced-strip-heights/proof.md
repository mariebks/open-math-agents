# When optimal tilings force a thicker strip

Consider the [deep regimes of Lago Gómez, §9(2)](https://arxiv.org/html/2607.15894v1#S9). Write $W(n,m)$ for the minimum internal wall length for a square of side $n$ tiled by $m$ unequal rectangles. Write $T(n,k)$ for the minimum sum of surface areas for a cube of side $n$ tiled by $k$ unequal cuboids. Pieces have positive integer side lengths and are parallel to the coordinate axes. Each unordered shape can occur at most once. Closed pieces cover the container and have disjoint interiors. Origins can be real.

## The result

Let $A_j=j(j+1)/2$ and choose $s$ so that $A_{m-s}\le n<A_{m-s+1}$. Assume $m\to\infty$ with $2\le s=o(m)$. Put

$$x=\frac{s}{2\sqrt m},\qquad R=1+2x,\qquad P=\min_{d=1,2,\ldots}\left((d+1)m+\frac{s^2}{4d}\right).$$

Then both minima exist for all sufficiently large $m$. They satisfy

$$P-O(sR)\le W(n,m)-n\le P+O(s),\qquad T(n,m+1)=8n^2+2W(n,m).$$

The constants are absolute. In particular, if $s/\sqrt m\to c$ with finite $c\ge0$, then

$$\frac{W(n,m)-n}{m}\longrightarrow \min_{d\ge1}\left(d+1+\frac{c^2}{4d}\right),$$

where the minimum is over integers. The index $d$ also predicts the dimensions of a tile that **every** optimum must contain. For $2\sqrt{(d-1)d}<c<2\sqrt{d(d+1)}$, every minimizing square eventually has an edge tile of size $n$ by $n-d-1$. Its complement is a strip of height $d+1$, after rotation if necessary. The same conclusion holds for $d=1$ at $c=0$. At the transition values the argument permits either neighboring height. When $x\to\infty$, the height $H$ of the remaining strip satisfies $H-1\sim x$.

The [formal proof](Forced.lean) gives an explicit infinite family for each height, with finite error bounds. The uniform asymptotic conclusions above follow from the finite inequalities by the estimates below. Exact finite minima throughout the deep regimes remain an open question here.

## Finite lower tests

A line parallel to either axis through an interior point of a tile, avoiding all parallel tile edges, sees intervals of integer lengths starting at zero. The partial sums give integer tile origins. In these coordinates the wall equals the sum of tile semiperimeters minus the semiperimeter of the container. This follows by counting unit grid edges. See [GeometryAudit.lean](GeometryAudit.lean).

A tiling with no spanning tile costs at least $2n$ because every row and column has a crossing. An interior spanning tile also costs at least $2n$, since every line perpendicular to it has at least two crossings. Otherwise there is an edge slab leaving an $n$ by $H$ strip with $m-1$ pieces. Write $V$ for the wall inside the strip. The square costs $n+V$.

Let $f$ be the number of full-height strip tiles and $t=m-1-f$ the number of shorter tiles. The full tiles have distinct widths, so $A_f\le n$ and $t\ge s-1$. This rules out $H=1$. If $f=0$, every column has a crossing and $V\ge n$. We may take $f\ge1$.

Write $w,h$ for the dimensions of a shorter tile. A column either meets one full tile or at least two shorter tiles. Counting widths and subtracting the outer semiperimeter gives

$$2V\ \ge\ 2H(f-1)+\sum_{\rm short}(w+2h).$$

For any integer $a\ge0$, the sum on the right is at least

$$at-\min(H-1,a)\frac{a(a-1)}2.$$

Indeed only heights $1\le h\le\min(H-1,a)$ can contribute a positive deficit from $a$. At any fixed height the widths are distinct, so the total deficit is bounded by the sum of $a-w$ over $1\le w<a$. This counts a few harmless extra possibilities and simplifies the estimate.

For integers $0\le k\le H$ and $a\ge2k$, replace $H$ by $k$ in the full-column term and use $t\ge s-1$. This proves the test

$$4V\ \ge\ 4k(m-2)+2(a-2k)(s-1)-\min(H-1,a)a(a-1).\tag{1}$$

Choosing $k=K$ and $a=2K$ gives $V\ge K(m-2)-2K^3$ simultaneously for every $H\ge K$. The lower bound holds without any assumption on the arrangement of the shorter tiles. [ProfileWidth.lean](ProfileWidth.lean) and [ProfileLower.lean](ProfileLower.lean) prove the column inequality, the deficit bound and the test, including the version allowing a specified slab as the only exception.

## Finite upper construction

Fix $H=d+1$ with $d\ge1$. Choose an integer $b\ge0$, put $f=m-1-4db$ and set $L=db(2d+4b+3)$. The construction works when $f\ge1$, $A_f+L\le n$ and $2H<n$.

For each $i=0,\ldots,b-1$ put $p=H+4i+1$. For each $j=1,\ldots,H-1$ use a block with two rows.

| Row | Height | Left width | Right width |
|---|---:|---:|---:|
| Top | $H-j$ | $p+1$ | $p+2$ |
| Bottom | $j$ | $p$ | $p+3$ |

Both rows have length $2p+3$. Put all the blocks side by side. Their total width is $L$ and they use each width from $H+1$ to $H+4b$ once at each height from 1 to $H-1$. The smaller and larger dimensions lie on opposite sides of $H$, so no shapes coincide under rotation. Fill the remaining strip width with $f$ full-height tiles of widths $1,\ldots,f$, adding all surplus to the last width. These shapes all contain dimension $H$. The slab of dimensions $n$ by $n-H$ has both sides greater than $H$.

The total semiperimeter of the blocks is $2L+2Hdb$. The full tiles add $n-L+Hf$. Subtracting $n+H$ gives

$$W(n,m)-n\le H(m-2)+db(4b+1).\tag{2}$$

See [ProfilePieces.lean](ProfilePieces.lean) for the blocks and [ProfileUpper.lean](ProfileUpper.lean) for the square. The [geometric bounds](ProfileBounds.lean) use the attained integer minimum and apply the [cube transfer](CuboidDoubling.lean) when the construction costs at most $2n$.

## The asymptotic estimate

Take an integer $d$ attaining $P$. Comparing neighboring indices yields

$$d(d-1)\le x^2\le d(d+1).$$

The lower inequality also holds at $d=1$. In particular $d\le x+1$ and $s/(4d)\le\sqrt{m/2}$. Choosing $\lceil x\rceil$ as a trial index shows $P\le(1+R)m$.

For the upper bound take $b=\lceil s/(4d)\rceil+1=s/(4d)+u$ with $1\le u<2$. Then $m-s-f=1+4du$ and $f\sim m$. Since $d=o(\sqrt m)$, the block width $L$ satisfies

$$L=db(2d+4b+3)\le(2+o(1))dm,\qquad
A_{m-s}-A_f\ge(1+4du)(f+1)\ge(4-o(1))dm.$$

This guarantees the fit even at the smallest side of the interval. Subtracting $P$ from the right side of (2) gives

$$(2u+1/4)s+(4u^2+u)d-2(d+1)=O(s).$$

Here $d=O(s)$ since $s\ge2$. The construction gives $W<2n$ eventually because $P+O(s)=o(m^2)$ and $n\sim m^2/2$. The square minimum is attained, since all origins are integral and the set of layouts is finite. The cube transfer now gives the asserted exact relation to $T$.

For the lower bound take an optimum. Its wall is below $2n$, so it has a slab and the remaining strip admits (1). Write $K=\lceil4R\rceil$. If $H\ge K$, the bound $K(m-2)-2K^3$ would exceed $P+O(s)$ since $K=o(\sqrt m)$ and $K\ge4R$. Hence $H<K$.

Put $q=H-1$, take $k=H$ and $a=\max(2H,\lceil s/q\rceil)$. Replacing the minimum in (1) by $q$ and completing the square yields

$$V\ge Hm+\frac{s^2}{4q}-H(s+1)-\frac a2+\frac{qa}4-\frac q4\left(a-\frac{s}{q}\right)^2.$$

The absolute rounding error in the parentheses is at most $2H$, and $a\le2H+s+1$. The loss is $O(Hs+H^3)=O(sR)$ since $H=O(R)$ and $R^2=O(s)$ for $2\le s\le m$. This proves the estimate, retaining the actual height of the optimum in the stronger lower bound.

For bounded $s/\sqrt m$, only boundedly many heights are possible. If $s/\sqrt m\to c$, any index that fails to minimize the limiting expression costs an extra fixed positive multiple of $m$ eventually, contradicting the two bounds. For $x\to\infty$, use

$$q+\frac{x^2}{q}=2x+\frac{(q-x)^2}{q}.$$

The trial index $\lceil x\rceil$ gives $(q-x)^2/q\le1/\lceil x\rceil+O(sR/m)=o(x)$, which forces $q/x\to1$. This proves both height statements.

## An explicit family with forced height

The following quantitative specialization is checked in Lean. Fix $d\ge1$. Take

$$m=4z^2,\quad s=4dz+1,\quad r=m-s,\quad A_r\le n<A_{r+1}.$$

For $z\ge10(d+1)$ the excess $e=W(n,m)-n$ satisfies

$$(2d+1)m-2(4d+2)(2dz+1)\le e\le (2d+1)m+9dz+5d.$$

Use $H=d+1$ and $b=z+1$ in (2). There are $f=r-4d\ge2z^2$ full columns, so $A_r-A_f\ge4df\ge8dz^2$. The width $d(z+1)(2d+4z+7)$ is at most $8dz^2$. For the lower bound put $K=4d+2$. Up through $H=K$, take $a=4z$, $k=H$ in (1), bounding the deficit by $(H-1)a^2$. The result is at least $(2d+1)m-2H(2dz+1)$. For larger $H$ use the tail test. See [CenterLower.lean](CenterLower.lean) and [ProfileBounds.lean](ProfileBounds.lean).

Now assume $z\ge4K^3$. Let $C=4K^2$. For any $H\le K$ different from $d+1$, use $a=4z+C$ if $H<d+1$ and $a=4z-C$ if $H>d+1$. In both cases $a\ge2H$. With the same quadratic bound on the deficit, the change to the lower bound on $4V$ is

$$8z\,|d-(H-1)|C-(H-1)C^2\ \ge\ 7zC.$$

This exceeds the needed margin since $8H+16Hdz+36dz+20d+4\le7zC$. Thus $V$ would exceed the construction bound by at least one. For $H\ge K$, use $K(m-2)-2K^3$ again. This also beats the upper bound, since $9dz+5d+1\le m$, $4(2d+2)\le3K$ and $8K^2+8\le m$. A minimizing tiling must therefore have the prescribed edge slab. See [OffHeight.lean](OffHeight.lean), [Exclude.lean](Exclude.lean) and [Forced.lean](Forced.lean).

As a smaller numerical illustration, let $m=4{,}000{,}000$ and $s=8001$. In the whole interval from $7{,}968{,}030{,}004{,}000$ to $7{,}968{,}033{,}995{,}999$, (2) with $H=3,b=1001$ gives $e\le20{,}018{,}004$. Testing $a=\lceil8000/(H-1)\rceil$, $k=H$ for $2\le H\le9$ gives $e\ge23{,}985{,}996$ at height two and $e\ge21{,}303{,}326$ at heights four through nine. Heights from ten onward cost at least $39{,}998{,}080$ by the exact test at $k=10,a=20$. Thus even here height three is forced. The numerical illustration uses the finite tests directly and does not require the larger sufficient threshold.
