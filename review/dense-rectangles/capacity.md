# How many unequal rectangles can a square hold?

Let $M(n)$ be the maximum number of integer-sided rectangles in a tiling of an $n$ by $n$ square, with all unordered dimension pairs distinct. This is the last nonzero column in row $n$ of [OEIS A385240](https://oeis.org/A385240). The small instance problem appears in [Duisenberg's collection](https://ken.duisenberg.com/potw/archive/arch00/000728sol.html). This note addresses the asymptotic question, which also gives the boundary of feasibility for [the wall problem](proof.md).

**Theorem.** With natural logarithms and Euler's constant $\gamma$,

$$\frac{M(n)^2}{n^2}
=\log n-\tfrac12\log\log n+\log 2+2\gamma-\tfrac32+o(1).$$

In particular $M(n)\sim n\sqrt{\log n}$. The same expansion holds if we restrict the construction to successive straight cuts across the current piece. The proof below is in prose. The Lean modules in this directory address wall length.

## The area obstruction

For real $D\ge1$, let $C(D)$ and $V(D)$ be the count and total area of the integer pairs $1\le a\le b$ with $ab\le D$. Then

$$C(D)=\tfrac D2(\log D+2\gamma-1)+O(\sqrt D),$$
$$V(D)=\tfrac{D^2}4(\log D+2\gamma-\tfrac12)+O(D^{3/2}).$$

Indeed, with $q=\lfloor\sqrt D\rfloor$ the count is $\sum_{a\le q}\lfloor D/a\rfloor-q(q-1)/2$. Use the harmonic sum $\log q+\gamma+O(1/q)$, then integrate $C$ from 1 to $D$ and subtract that integral from $D C(D)$.

For any choice of $m$ shapes of total area $n^2$, sum the positive differences between $D$ and each possible shape area. We obtain

$$mD-n^2\le DC(D)-V(D).$$

Take $D_0$ to solve $D_0^2(\log D_0+2\gamma-\tfrac12)=4n^2$ on the increasing branch. Thus $M(n)\le C(D_0)+O(\sqrt{D_0})$. We will realize at least $C(D_0)-o(D_0)$ tiles.

## Leave a small reserve

Put $L=\log n$. Define $D$ by solving the same equation with $n^2$ replaced by $n^2(1-L^{-5/4})$ and rounding the solution down. Then $D\sim D_0\sim 2n/\sqrt L$ and the mean value theorem gives $C(D)=C(D_0)+O(DL^{-1/4})$. The reserve $n^2-V(D)$ is asymptotic to $n^2L^{-5/4}$.

We group the shapes under the hyperbola into Cartesian products of integer intervals. Set $U=\lfloor(1-L^{-2})\sqrt D\rfloor$. Use singleton groups for the short sides $a$ through $\lceil2L^4\rceil$. From there, starting each group at the next unused $\ell$, use $g=2\lfloor \ell/(2L^3)\rfloor$ consecutive short sides. Stop if the end of a group would exceed $U$ and discard the tail. There are $J=O(L^4)$ groups by geometric growth. Write $[\ell,u]$ for a group of size $g$, including the singletons. In the group take the same width interval

$$[u,\lfloor D/u\rfloor]$$

for every short side. Its size is at least a constant times $D/(uL^2)$, even at the largest retained $u$.

The discarded tail has $O(D/L^4+\sqrt D)$ shapes since both dimensions there are within $O(\sqrt D/L^2+1)$ of $\sqrt D$. For a nonsingleton group, each short side $a$ loses at most $O(D/(aL^3)+1)$ widths from rounding the two endpoints inward. Summing gives $O(D/L^2+\sqrt D)$ lost shapes. All retained pairs have the required order, so uniqueness reduces to disjointness of the pairs.

## Bands of equal blocks

In a nonsingleton group pair the extreme heights, then the next extremes, and so on. Each pair sums to $H=\ell+u$. For a singleton set $H=u$ and use its only height. Pair widths in the same manner, omitting a central width if the count is odd. Each combination of a height pair and a width pair makes one four-tile block. In a singleton group the block has two tiles. Its width before adjustment is $B=u+\lfloor D/u\rfloor\asymp D/u$.

Fix $P=\lfloor n/B\rfloor-1$ block columns. This is positive for large $n$ since $B=O(D)=o(n)$. Before pairing widths we may remove the largest $2r$ of them for any $r\in\{0,\ldots,2J\}$. This changes the block width to $B-2r$ while keeping $P$ fixed. Use all complete rows of $P$ blocks, omitting any last incomplete row. This gives a band whose right gap has width

$$G=n-P(B-2r),\qquad B\le G<2B+4JP.$$

The choices yield different widths. In each successive band choose one avoiding both dimensions of every previous gap filler. There are fewer than $2J$ forbidden numbers. Hence one rectangle can fill each gap without repeating an earlier filler, even after rotation.

Here are the quantitative checks.

* The initial width supply is $\gg \sqrt D/L^2$, so trimming and possibly omitting a middle width leaves a fixed positive fraction. These losses over all groups cost $O(J\sqrt D)$ tiles. Omitting incomplete rows costs $O(Jn/\sqrt D)$ tiles because $P\ll n/\sqrt D$. Both are $o(D)$.
* Each group has $\gg gD/(uL^2)$ blocks before omitting the last row. Dividing by $P\ll nu/D$ gives $\gg gn/(u^2L^3)$ rows, which tends to infinity uniformly since $g/u\gg L^{-4}$ and $u\le\sqrt D$. Its final band height is $\gg gn/(uL^3)\gg n/L^7$. Thus each gap filler has area $\gg\sqrt D\, n/L^7>D$, so it cannot repeat a core tile.
* We have $G/n=O(D/(un)+J/\sqrt D)=o(1)$ uniformly. The area of a filler is the area of its band's core times $G/(n-G)$. For each short side $a$, the total core area is at most $\sum_{b\le D/a}ab=O(D^2/a)$. Using $u\ge a$ and summing the first part of the relative error gives $O((D^3/n)\sum_a a^{-2})=O(D^3/n)$. The second part contributes $O(n^2J/\sqrt D)$. Together these are $o(n^2L^{-5/4})$, strictly inside the reserve.

Stack the filled bands. Since each has width $n$ and their combined area is less than $n^2$, the remaining height is a positive integer. Fill it by a single width-$n$ tile. All earlier dimensions are less than $n$, since each band has positive core and gap widths and the stack has height less than $n$. This is a tiling with at least $C(D)-o(D)$ pieces. All cuts may be made successively by separating bands, gap fillers, rows, blocks and their constituents.

## The constant term

Write $H_0=\log D_0+2\gamma-\tfrac12$. We proved $M(n)=D_0(H_0-\tfrac12)/2+o(D_0)$. Hence

$$\frac{M(n)^2}{n^2}=\frac{(H_0-\tfrac12+o(1))^2}{H_0}
=H_0-1+o(1).$$

Finally $\log D_0=\log n-\tfrac12\log\log n+\log2+o(1)$, giving the expansion claimed above. The result estimates the largest feasible count. It makes no assumption that smaller counts form an unbroken interval.
