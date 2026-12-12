# Wall length when the square is crowded

Use the [same tiling model, notation and coefficient formulas](proof.md). Suppose $T=(m/n)^2\to\infty$ and $T\le(1-\eta)\log m$ for a fixed $0<\eta<1$. In this range the side ratio $n/m$ tends to zero. Tilings exist at every sufficiently large index, and

$$W(n,m)\sim \sqrt2\, e^{-1/4}m^{3/2}\frac{e^{T/2}}{T^{3/2}}.$$

This is a written proof. The fixed-ratio argument alone would not suffice because its constants depend on the ratio. The estimates below give the required uniformity.

## Choosing the multiplier

Write $L=\log b$ and use the formulas for $A_\lambda,P_\lambda$ in the main proof with $A_\lambda=1/T$. As $L\to\infty$,

$$A_\lambda=\frac{L-5/2+O(Le^{-L})}{(L-1+e^{-L})^2},
\quad T=L+\tfrac12+O(1/L),
\quad P_\lambda\sim \frac{\sqrt2 e^{L/2}}{L^{3/2}}.$$

This gives the proposed equivalent for $m^{3/2}P_\lambda$.

For the lower bound, use the same deficit function $g=(r-x-y-\lambda xy)_+$. It decreases in each coordinate. Thus its Riemann sum on the full positive quadrant, sampled at the upper right corners of squares of side $m^{-1/2}$, is at most its integral. Halving and restoring half the diagonal costs $O(r\sqrt{r/\lambda}/\sqrt m)$ since a point on the diagonal in the support has $x\le\sqrt{r/\lambda}$. Here $r\asymp e^{L/2}/\sqrt L$ and $\lambda\asymp e^{L/2}\sqrt L$, so this error is $o(P_\lambda)$. This gives $W+2n\ge (1-o(1))m^{3/2}P_\lambda$, with $2n$ negligible.

## Choosing families with uniform estimates

Use $L'=L+T^{-1}$ and its multiplier $\lambda'$. The exact formula for $A$ gives $dA/dL\sim -L^{-2}$ by differentiation, so $A_{\lambda'}\le T^{-1}-\Omega(T^{-3})$ while $P_{\lambda'}\sim P_\lambda$. Dilate the new region by $q=1+T^{-5}$. In the coordinates

$$(x,y)=q(e^s-1,e^t-1)/\lambda'$$

the scaled domain comes from $0<s<t$, $s+t<L'$. Use grid size $d=T^{-6}$ and retain open rectangles in the $s,t$ plane with indices $i,j$ satisfying

$$1\le i<j,\qquad L'-8\log T\le(i+j)d,\qquad (i+j+2)d\le L'.$$

Each interval runs from the index times $d$ to the next multiple of $d$. The images are open Cartesian rectangles in $x,y$. Ignore shared boundaries.

* The area density in $s,t$ is $q^2 e^{s+t}/(\lambda')^2$, with $(\lambda')^2\asymp Te^{L'}$. The omitted part lies in $s<d$, $t-s<2d$, $s+t>L'-2d$, or $s+t<L'-8\log T+2d$. Integrating first along $s+t=z$ with $0<s<z/2$ gives lost area $O(d/T+d+T^{-8})$. The retained area $S$ is therefore at least $1+T^{-5}$. Its product integral is at most $q^4 A_{\lambda'}\le T^{-1}-\Omega(T^{-3})$, and its price integral is at most $q^3 P_{\lambda'}\sim P_\lambda$.
* There are $J=O(T^{14})$ families. Each has area $\alpha_j\gg T^{-21}$ by the density bound on its box. Also $xy\gg T^{-21}$ throughout, using $1-e^{-s},1-e^{-t}\gg d$.
* In physical units (multiply $x,y$ by $\sqrt m$) every interval length and lower endpoint is at least $d\sqrt m/\lambda'\gg m^{\eta/2}T^{-13/2}$. All endpoints are bounded by $R=O(m^{1-\eta/2}/\sqrt T)$. Counting integers in an interval and discarding the middle integer if needed gives relative error $O(m^{-\eta/2}T^7)$ in the count. The average of the retained integers differs from the interval midpoint by at most one. Since a family is a Cartesian product, the same relative error controls its price and product sums. This error is smaller than every fixed negative power of $T$.

## Fitting and finishing

Use the four-tile blocks of the main proof. Available counts are $\alpha_jm/4$ up to the relative error just proved. The total available area is at most $(T^{-1}-\Omega(T^{-3}))m^2$. The sum of semiperimeters is at most $(1+o(1))m^{3/2}P_\lambda$.

Choose a physical cutoff $M=3R$ with $R$ an upper bound of the order above. Leave space for a gap of width at least $2jM$ in family $j$, indexed from 1. Each full row has $C_j=\lfloor(n-2jM)/W_j\rfloor$ blocks, with $W_j$ the block width. The actual gap is in $[2jM,(2j+1)M]$. The largest gap is $G=O(m^{1-\eta/2}T^{14})$, and $1\le C_j=O(m^{1-\eta/2}T^6)$ by the interval bounds.

As before set $B=\lfloor(m-J-2)/4\rfloor$. In each family except the last, round $\alpha_j m/(4S)$ down to a multiple of $C_j$ and use the remaining demand in the last family. The total rounding error including $O(J)$ count adjustments is $O(m^{1-\eta/2}T^{20})=o(mT^{-26})$. This fits inside the surplus of even the smallest family, which is $\gg mT^{-26}$. Reserve one nonempty last row. Each family's remaining full band contains $\gg mT^{-21}$ blocks of area $\gg mT^{-21}$ each. Thus every band height is $\gg mT^{-42}$ and exceeds $G$.

The total height including the reserved row is at most

$$\frac{(T^{-1}-\Omega(T^{-3}))m^2}{n-G}+M
\le n-\Omega(n/T^2).$$

Now use one right filler per full band, one for the reserved row and between one and four full-width strips. The dimension separations in the main proof apply with the physical cutoff $M$. The added semiperimeter $O(nT^{14})$ is negligible. This constructs the required tiling and gives the matching upper bound.

For the far edge where $T$ is comparable to $\log m$ with ratio tending to one, see the separate [capacity theorem](capacity.md). It locates the largest feasible count. The optimal wall length near that edge is a separate question.
