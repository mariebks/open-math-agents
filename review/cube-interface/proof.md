# A cube interface and a circle arrangement

Diego Lago Gómez asks in [§9, question (3)](https://arxiv.org/html/2607.15894v1#S9) why the minimum-interface polynomials of a family of cuboid tilings also count plane regions. Here is a candidate answer for the standard optimal construction, with a choice of origin and direction. The correspondence sends individual unit faces to whole regions. It explains the quadratic term by containment depth and the constant term by the cuts in one column.

## The theorem

Fix $k\ge4$ and $n\ge(k-2)(k-1)/2$. Choose $k-2$ distinct positive integers summing to $n$, in any order from bottom to top. Such a list exists by adding the excess over the threshold to the largest of $1,\ldots,k-2$. In the standard construction from the [paper](https://arxiv.org/html/2607.15894v1), one block fills all but a unit slab. A plate fills all but a unit column of this slab. The list divides the column into sticks. Mark the column, the upward direction and the large wall.

Write $N=n+1$. Draw $N$ circles of radius two with centers at the vertices of a unit regular $N$-gon, numbered clockwise starting from a marked vertex. Use the following target regions.

| Pieces | Target | Count |
|---|---|---|
| 4 | All bounded regions | $n^2+n+1$, [A002061](https://oeis.org/A002061) at $N$ |
| 5 | All regions | $n^2+n+2$, [A014206](https://oeis.org/A014206) at $n$ |
| 6 | All regions after one exterior line | $n^2+n+3$, [A027688](https://oeis.org/A027688) at $n$ |
| $k\ge 7$ | All regions after $k-5$ parallel exterior lines | $n^2+n+k-3$ |

There is a bijection from the internal unit faces to these regions. On vertical faces the level equals the number of containing disks. Moving up one level crosses a circle arc. Moving right through the unfolded row exchanges two disks at a circle crossing. If the row is read cyclically, its transitions over all levels use each crossing exactly once.

The exterior lines in the last two rows are part of the proposed construction. The OEIS entry for A027688 gives the polynomial. No particular plane arrangement for it is assumed. The method of labeling circle regions by containment is known, as in [A318274](https://oeis.org/A318274). The proposed link here is to the individual faces, cut heights and incidences of the cube.

## Reading the cube

Index the unit cells by $0\le x,y,z<n$. The block has $x>0$, the plate has $x=0,y>0$, and the sticks have $x=y=0$. Let $S$ be the $k-3$ partial sums strictly between 0 and $n$. The owner of a column cell is specified by the number of cuts at or below $z$. Inspecting each pair of adjacent cells in the three positive directions gives exactly these internal faces.

| Positive normal | Cell immediately before the face | Label |
|---|---|---|
| $x$ | $(0,y,z)$ | $(s,\ell)=(n-1-y,z+1)$ |
| $y$ | $(0,0,z)$ | $(s,\ell)=(n,z+1)$ |
| $z$ | $(0,0,t-1)$ for $t\in S$ | separator $t$ |

Thus each level $1\le\ell\le N-1$ has a row of $N$ faces. The last two block-wall faces are called $P,Q$ and the narrow wall face is $R$. The row order goes through $P,Q,R$. They meet along the same edge, so the full contact graph also contains $P$–$R$.

## Reading the plane

A region means a connected component of the plane with all the indicated curves removed. Every pair of center distances is positive and at most 2, strictly less than the sum of the radii. Hence each pair of circles crosses twice. Three centers are noncollinear, and their only equidistant point is the origin, which is at distance 1. There are no triple crossings. The connected arrangement has $N(N-1)$ vertices and twice as many edges. Euler's formula gives $N(N-1)+2$ regions. This also attains the circle maximum, since the first circle creates two regions and each additional circle can create at most twice the number of preceding circles.

Write $D_i$ for the open disk with center at angle $\theta_i$, and use angles increasing clockwise. All disks contain the origin. Along the ray at angle $\theta$, the exit from disk $i$ occurs at radius

$$
\rho_i(\theta)=u+\sqrt{3+u^2},\qquad u=\cos(\theta-\theta_i).
$$

This follows from the quadratic equation for the boundary. The exit radius increases strictly with $u$ because its derivative with respect to $u$ is $1+u/\sqrt{3+u^2}>0$.

Send face $(s,\ell)$ to the region whose containing disks are precisely

$$I(s,\ell)=\{s,s+1,\ldots,s+\ell-1\}\pmod N.$$

To see existence, lift the indices from $s$ to $s+N-1$ before reducing modulo $N$. The midray of the first $\ell$ centers has angular distance at most $(\ell-1)\pi/N$ from those centers, and at least $(\ell+1)\pi/N$ from every omitted center. This also covers a wrapping interval. Choose a radius between the maximum omitted exit and the minimum selected exit. All $N(N-1)$ resulting labels are distinct. A proper nonempty cyclic interval has a unique member whose successor is absent, and its length and this last member determine its start.

The origin gives the full label, and a point of radius greater than 3 gives the empty label. Disk membership is constant within a region. We have exhibited as many distinct labels as there are regions, so each label represents exactly one connected region. In particular the empty label is the unique unbounded region.

## Two kinds of incidence

For $j=s+\ell\bmod N$, take the midpoint direction of the clockwise center arc from $s$ to $j$, traveling exactly $\ell$ steps. Its two endpoint disks have equal exit radius

$$r_\ell=\cos(\pi\ell/N)+\sqrt{3+\cos^2(\pi\ell/N)}.$$

Call the common exit $p(s,\ell)$. Exactly the $\ell-1$ intervening disks contain this crossing. The two regions $I(s,\ell)$ and $I(s+1,\ell)$ occupy opposite sectors there. Their closures cannot meet elsewhere, since both circle memberships change and the reverse crossing interchanges the intervening and excluded centers. There is at least one other center. The ordered pair $(s,j)$ determines the direction, with its reverse giving the other crossing on the opposite ray. This proves the crossing bijection. Each row has $N-1$ successive physical transitions plus one added wrap from $N-1$ to 0. The wrap is a labeling convention.

For the vertical step take $1\le\ell<N-1$. On circle $j=s+\ell$ follow its exit point as the ray turns. Lift the other center angles into $(\theta_j-2\pi,\theta_j)$. Over the half-turn ending at $\theta_j$, the crossing directions occur at $(\theta_i+\theta_j)/2$ in this order. Between the directions for $s-1$ and $s$, precisely the other disks $s,\ldots,j-1$ contain the exit. Indeed the centers closer to the ray than $j$ have angles strictly between $2\theta-\theta_j$ and $\theta_j$. The two sides of this open arc have labels $I(s,\ell)$ and $I(s,\ell+1)$. This proves the shared-arc assertion.

## Matching the separators

List the cuts as $t_1<\cdots<t_{b+1}$, where $b=k-4$. The cut at height $t$ has the two faces $Q,R$ just below it, so distinguish their crossing $p(N-2,t)$. The radii $r_t$ strictly decrease with $t$. Marking these crossings records the entire cut set.

Send the highest cut to the all-inside region. When $b=0$, the bounded regions have now been exhausted. When $b\ge1$, draw the vertical lines

$$x=3+r_{t_i}\qquad(2\le i\le b).$$

They all lie beyond the disks and occur in decreasing order of their abscissae. The old exterior has exactly $b$ components after adding the lines. The component nearest the disks remains connected because every old exterior point can travel radially to a circle of radius between 3 and the least line abscissa, staying on the left of that line. The other components are strips and the far half-plane. For $b=1$ there is simply the old exterior. Match $t_1,\ldots,t_b$ to these components from right to left.

This is invertible. The exceptional regions give a cut by rank. A proper label gives $s,\ell$, hence $z=\ell-1$ and either $y=n-1-s$ on the large wall or the narrow-wall face if $s=n$. The correspondence works for each ordered stick list. It does not require a classification of all optimal tilings.

## How much edge adjacency can any plane model preserve?

There is a sharp obstruction even if we allow arbitrary finite planar subdivisions. Require connected regions, count adjacency only across a positive-length boundary arc, and preserve every within-wall grid edge and every consecutive pair in the narrow wall. At most **$n+2$ of the $2n$ cross-wall contacts** $P_iR_i,Q_iR_i$ can then survive. A different planar subdivision achieves this bound and keeps every separator contact. The circle correspondence above makes a different incidence claim.

Suppose three levels $a<b<c$ retained both contacts. At $b$ the three junction faces form a triangle. In the four columns $F,P,Q,R$, where $F$ is the block face just before $P$, contract the rows from $a$ to $b-1$ into one vertex, including $F_b$. Contract rows $b+1$ through $c$ into a second vertex. Both sets are connected by the vertical edges and the complete end rows. Each touches all three middle triangle vertices. They also touch one another via $F_b,F_{b+1}$. This gives a $K_5$ minor. A planar dual remains planar under deletion and contraction, whereas a simple planar graph on five vertices has at most nine edges. The ten edges are impossible. There can be at most two double rows, so the total is at most $n+2$. The fourth column exists because $n\ge3$.

For attainment start with $n+1$ columns separated by the vertical lines $x=1,\ldots,n$ and $n$ rows separated by $y=1,\ldots,n-1$. The last three columns are $P,Q,R$. Above $y=n$ replace the last two vertical rays by straight segments meeting at $(n-1/2,n+1)$ and a single vertical ray from there upward. Reflect this operation below $y=0$ across $y=n/2$. This creates $P$–$R$ contacts in precisely the two end rows. Both $P$–$Q$ and $Q$–$R$ remain in every row. For each cut $t$ remove the grid edges strictly inside $|x-n|+|y-t|<1/4$ and draw its diamond boundary. Each new face contacts exactly the four $Q,R$ cells above and below its cut. The diamonds are disjoint and leave positive lengths of every previous contact. Thus exactly $n-2$ physical contacts are lost and there are no extra contacts.

## Verification scope

[UnitFaces.lean](UnitFaces.lean), [Rosette.lean](Rosette.lean), [Correspondence.lean](Correspondence.lean), [Incidence.lean](Incidence.lean) and [Regions.lean](Regions.lean) prove the finite face and label claims. [Junction.lean](Junction.lean) proves the explicit minor certificate and the contact bound under exclusion of that minor. The passage from labels to regions, planar duality, and the drawing attaining the bound are mathematical arguments in this note. They have not been formalized in Lean.
