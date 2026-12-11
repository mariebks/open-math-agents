# The fault-free interface law for an arbitrary number of boxes

This is a proposed solution of open problem (4) in [Diego Lago Gómez, arXiv:2607.15894v1, §9](https://arxiv.org/html/2607.15894v1#S9). It uses the floating identity, the corner count, and the six-box construction of [§4](https://arxiv.org/html/2607.15894v1#S4). The new step is to set aside one unit for each floating box and charge interior layers to the remaining shadow area. This removes the dependence of the lower bound on a six-box case analysis.

**Theorem.** Partition an $n\times n\times n$ cube into $k\ge 2$ axis-aligned boxes of positive integer side lengths. A fault plane is an interior coordinate plane meeting no box interior. Let $I$ be the total area of internal interfaces, counted once. Repetition of dimensions is allowed, as in the paper's fault-free problem. For $n\ge3$, every fault-free partition satisfies

$$I\ge 2n^2+n+k-6.$$

For every $5\le k\le 2n+1$ this is attained. Thus for each $k\ge5$ the conjectured equality holds whenever $n\ge\max(3,\lceil(k-1)/2\rceil)$. There are no fault-free partitions with $2\le k\le4$. For $n=2$ the only possible nontrivial fault-free count is five, and the same formula holds there.

The lower bound has no restriction on $k$ other than nontriviality. No assertion of attainment beyond $2n+1$ is needed. For example, the paper reports $I_{\rm ff}(3,8)=24$, strictly above the bound $23$.

## The lower bound

Pass a line parallel to one axis through the interior of a chosen box. Choose both transverse coordinates away from the finitely many box boundaries in those directions. The line cuts the cube into a sequence of intervals of integer lengths, so the starting coordinate of the chosen box is their partial sum from the cube boundary. Applying this to every box and axis proves that all endpoints are integral. We work with half-open intervals and unit cells, using the eight extreme cells as corners. Any noninteger coordinate plane inside the cube passes through the interior of a unit cell, so it is enough to test integer cuts.

The total internal area is half the sum of the box surfaces minus $3n^2$. Indeed, each internal unit face is counted twice and each of the $6n^2$ exterior unit faces once. Equivalently, count positive-axis neighbors with different owners, examining each pair only from the cell with the lower coordinate.

A box cannot span two axes. Otherwise an interior endpoint on its remaining axis gives a fault plane. A box spanning all three axes would fill the cube.

Call a box a **span** when it extends the full length of the cube in one axis. Let $t$ be their number. Sum the areas perpendicular to their spanning axes to obtain $U$, and let $D=n^2-U$. The total volume of the spans is $nU$, so $D\ge0$. If there is a nonspanning box, $D$ is a positive integer.

A box **floats** in an axis when it misses both opposing faces normal to that axis. Write $E(P)$ for the sum of its perpendicular shadow areas in all the axes in which it floats. Put

$$E=\sum_P E(P),\qquad F(P)=\max(E(P)-1,0),\qquad F=\sum_P F(P).$$

Let $s$ be the number of spans that own a corner. Each such span owns two corners, every other box owns at most one, and the boxes with no corners are exactly those that float in at least one axis. This gives $8-s$ boxes owning corners and $k-8+s$ boxes with none. In particular $k\ge4$.

Counting along unit columns gives the paper's floating identity. A column containing a box spanning its direction has no internal interfaces in that direction. Otherwise the end boxes are different, with one additional interface for each intervening box. Summing and using the corner count gives

$$I=3n^2-U+\sum_P E(P)=2n^2+D+F+k-8+s.$$

The required estimate is therefore

$$\boxed{D+F+s\ge n+2.}\tag{1}$$

### Paying for the spans

Each span contributes at least one unit to $F+s$. A span owning corners contributes one to $s$. A span missing the corners floats in a transverse axis, so it has a shadow of area at least $n$ and contributes at least $n-1$ to $F$.

For $t=0$ we have $D=n^2$. For $t=1$ we have $U\le(n-1)^2$ and hence $D\ge2n-1$. For $t=2$ the two boxes have disjoint intervals in at least one axis. Neither spans that axis, so the sum of the two shadow areas is at most $(n-1)$ times the sum of those interval lengths. Thus $U\le n(n-1)$ and $D\ge n$. Each of these bounds proves (1).

Now let $t\ge3$. If a span misses the corners then $F+s\ge t+n-2$, which suffices for $t\ge4$. For $t=3$ at least one box is nonspanning since $k\ge4$, so $D\ge1$ supplies the extra unit.

Consequently a counterexample must have $t=s\ge3$ and every span must own a cube edge. Also $D+s\ge4$, using $D\ge1$ if $s=3$. Failure of (1) forces $F<n-2$.

### Three directions

Suppose spans occur in all three directions. Any $x$ span and any $y$ span must have disjoint $z$-intervals. The same holds for the two other pairs with the axes rotated. Since every span is anchored at the ends of both transverse axes, fixing one $y$ span and one $z$ span forces every $x$ span to the same corner of the $yz$ square. Two such spans would overlap. Rotating the argument shows there is exactly one span per direction.

Write their respective transverse side lengths as $(u,v)$, $(w,v')$, $(w',u')$, with corresponding letters on the same axis. Then $u+u',v+v',w+w'\le n$. In particular,

$$U\le uv+w(n-v)+(n-w)(n-u).$$

For fixed $v,w$ the right side is affine in $1\le u\le n-1$. At the two endpoints it equals $n^2-n+1$ minus $(v-1)(w-1)$ and $(n-1-v)(n-1-w)$, respectively. Hence $D\ge n-1$, proving (1).

### Charging layers

Fix the $x$ axis. If a box floats in $y$ or $z$, assign to it every **interior** unit $x$-layer it meets, with indices $1,\ldots,n-2$. The number assigned is at most $F(P)$. Indeed a floating transverse shadow has area at least the box's $x$-length $\ell$. A box touching an $x$-end meets at most $\ell-1$ interior layers. A box missing both ends has an additional floating shadow in $x$ of area at least one, which pays for the subtraction in $F(P)$.

If every layer in $R\subseteq\{0,\ldots,n-1\}$ meets some box floating transversely, the union bound gives $|R\cap\{1,\ldots,n-2\}|\le F$. Including the two boundary layers gives

$$|R|\le F+2.\tag{2}$$

### When a cut on a slice extends across the cube

Call an $x$-layer clean if no box meeting it floats in $y$ or $z$. Its transverse rectangles partition the $yz$ square, and each contains a corner. A rectangle spanning $y$ contains at least two.

**Claim.** A clean layer must contain at least two rectangles from boxes that do not span $x$.

Suppose instead there is at most one. The projection of every box lies in a single rectangle of this layer. This is immediate for an $x$ span. Every other box avoids the shadows of all $x$ spans, since each such span occupies its shadow at every $x$. The complement of those shadows in the layer is precisely the one remaining rectangle, if present. Thus the projection of any other box lies in that rectangle. A straight cut of the layer therefore lifts to a fault plane across the whole cube.

To see that such a cut exists, first consider a rectangle spanning $y$ or $z$. An interior endpoint in the other axis gives the cut, since the rectangle covers the full width. No rectangle can span both transverse axes.

If no rectangle spans either transverse axis, the layer consists of four rectangles, one per corner. Along each side, the two incident corner rectangles cover the side without overlap of their interiors and hence share one splitting point. Let $b,b'$ be the left widths along the lower and upper edges, and $c,c'$ the lower heights along the left and right edges. The four areas sum to

$$bc+(n-b)c'+b'(n-c)+(n-b')(n-c')=n^2+(b-b')(c-c').$$

Coverage gives $b=b'$ or $c=c'$, and either equality gives a straight cut. This proves the claim.

If three or more spans are parallel to $x$, every layer contains at least three of their rectangles. There is room for at most one further corner owner in a clean layer, contradicting the claim. Every layer must therefore meet a transverse float, and (2) gives $F\ge n-2$, again impossible in a counterexample.

### Two directions

The remaining possibility has two $x$ spans, at least one $y$ span, and no $z$ span, after permuting axes. Let $R$ consist of the $x$-coordinates covered by at least one $y$ span. Every layer indexed by $R$ contains the two $x$ spans and a $y$ span. In a clean layer these already own all four corners, leaving room for at most one rectangle that does not span $x$. The claim rules this out, so (2) gives $|R|\le F+2$.

Set $g=n-|R|$. Fix a $z$-layer $z_0$ meeting a $y$ span. No $x$ span can meet it, because perpendicular spans have disjoint $z$ intervals. At every $x$ outside $R$, all $n$ cells along $y$ at height $z_0$ thus lie outside the spans. This accounts for $ng$ cells.

There is at least one more such cell. Mark a $z$-layer when it meets an $x$ span. Some layer is marked and $z_0$ is unmarked. At the boundary of an adjacent marked and unmarked pair a box must cross, by fault-freeness. It cannot span $x$ because it enters the unmarked layer. It cannot span $y$ because it enters the marked layer. There are no $z$ spans. This nonspanning box meets at least two layers, so one of its cells lies off $z_0$.

The nonspanning volume $nD$ therefore exceeds $ng$. Integrality gives $D\ge g+1$. Combining with $n-g\le F+2$ yields $D+F\ge n-1$, enough since $s\ge3$. This proves (1) in all cases.

## Attainment and the small counts

For $k=5$, put $L=[0,1)$, $H=[1,n)$ and $A=[0,n)$. Use the five Cartesian products

$$(A,L,L),\quad(L,A,H),\quad(H,H,A),\quad(L,H,L),\quad(H,L,H).$$

They partition the eight products of $L,H$ along the three axes. One box spans each axis, so no fault plane exists. Here $E=0$ and $U=1+(n-1)+(n-1)^2=n^2-n+1$, as required.

For $k=6$ and $n\ge3$ start with the paper's construction. With $B=[0,n-1)$ and $T=[n-1,n)$, the six boxes are

$$(A,H,B),\quad(H,A,T),\quad(L,L,L),\quad(H,L,B),\quad(L,L,H),\quad(L,H,T).$$

These fill the bottom and top slabs, with the fifth box crossing the seam $z=n-1$. The first two boxes prevent faults normal to $x,y$. The first also crosses every interior $z$-plane below the seam. Here $U=(n-1)^2+(n-1)$ and $E=0$, giving $I=2n^2+n$.

Choose any $k-6$ of the following $2n-5$ cuts. Cut the fifth box normally to $z$ at any subset of $2,\ldots,n-2$, and the sixth normally to $y$ at any subset of $2,\ldots,n-1$. Every cut costs one unit of interface and adds one box. The uncut first and second boxes still cross the respective cut planes, and a piece of the fifth box still crosses $z=n-1$. Thus all counts through $2n+1$ attain the bound.

Finally, fewer than four boxes cannot cover eight corners. Four would have to be four anchored spans, giving $D=F=0$ and $s=4$. For $n\ge3$ this contradicts (1).

When $n=2$, avoiding the central plane on each axis requires a span in that axis. No box can float, so $k=8-s$ and $s\ge3$. If there were four boxes, each would occupy two corners. On a face perpendicular to $x$, each $x$ span contributes one corner and all other boxes contribute either zero or two. Hence there must be an even number of $x$ spans, and the same holds in both other directions. Three positive even counts are impossible with four boxes. This leaves just the five-box case. Each span has unit cross-section, so $U=s$ and $E=0$. Substitution in the floating identity gives the claimed value $9$.

This proof concerns the fault-free problem with repeated shapes allowed. The unequal-box minimum over all partitions is a separate question.
