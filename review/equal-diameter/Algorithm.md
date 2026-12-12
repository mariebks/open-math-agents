# Equal-diameter convex partitions in polynomial time

**Problem.** [Nandakumar R, MathOverflow 509623](https://mathoverflow.net/questions/509623) asks for an efficient algorithm partitioning a convex polygon into $n$ convex pieces of equal diameter, and in particular for a method for general triangles.

**Theorem.** A single exact real-arithmetic program takes the $m$ vertices of any full-dimensional convex polygon in the plane and any positive integer $n$, and returns polygons forming such a partition in time polynomial in $m+n$. The pieces have positive area and pairwise disjoint interiors. The program needs only rational constants, field operations, comparisons and indexed real roots of polynomials of bounded degree. Both the degree bound and the program are independent of $m,n$ and the input coordinates.

The time bound uses the real-tape model of [the formal question](https://github.com/lefttosolve2/open-math-agents/blob/6b4784d4dcad86c61390498c2b212690cf0b5b8e/statements/mo-509623.lean). The result concerns equal diameter alone. It makes no claim about bit complexity, equal areas, or minimizing the common diameter.

## The construction in brief

For $n\ge64$, set aside an interior rectangle in which we can make any number of pieces from $k$ to $2k$, all with the same prescribed diameter, where $k=\lfloor n/2\rfloor$. Cut the rest of the polygon into four caps. We will need at most **eight pieces per cap** to hit this same diameter. Once the caps are finished we know how many pieces to make in the rectangle.

The essential freedom is that cutting a rectangle along a diagonal leaves two triangles with exactly the original diameter. The issue is making all the surrounding pieces fit this diameter.

## 1. A cut at a prescribed diameter

Write $D(K)$ for Euclidean diameter. A proper line cut meets the interior of $K$ and gives two closed convex polygons, called caps. For each fixed oriented unit normal, as the offset increases between the supports, one cap grows and the other shrinks.

**Bisection lemma.** Suppose $0<d<D(K)$. If a proper cut gives both caps diameter at most $d$, some proper cut gives both caps diameter exactly $d$.

*Proof.* At any proper cut both caps depend continuously on the normal and offset in the Hausdorff metric. For each cap, compactness shows any limit of points belongs to the limiting cap. Conversely, approximate any point of that cap by moving a little toward an interior point strictly on its side. Such points remain in nearby caps. A finite net gives Hausdorff continuity. The diameter changes by at most twice the Hausdorff distance.

Let $S$ be the set of unit normals for which a proper cut has both diameters at most $d$. It is closed. For a converging sequence of such normals pass to a convergent subsequence of the bounded offsets. A supporting line is impossible in the limit, because the larger cap would eventually contain any fixed pair of interior points at distance greater than $d$. Such a pair exists by moving the endpoints of a diameter slightly toward an interior point. Thus the limit cut is proper, and continuity applies.

The set $S$ is nonempty by hypothesis and misses a normal perpendicular to a diameter segment. Every cut with that normal leaves the entire segment in at least one cap. By connectedness of the unit circle choose a boundary point of $S$. It belongs to $S$ and, by continuity, no proper cut in that direction can give both diameters strictly below $d$.

Take a feasible cut in this direction. If one cap has diameter strictly below $d$, slide the line to grow that cap until its diameter first reaches $d$. This happens at a proper cut since the growing cap eventually contains the chosen interior pair. The other diameter cannot increase and must stay equal to $d$ until that first hitting time. Continuity gives the conclusion, including in the presence of plateaus. $\square$

**Controlled cut.** Assume again $D(K)>d$. Specify a coordinate, and bisect the coordinate range of $K$ at its midpoint. One can do either of the following.

* Finish $K$ with two pieces of diameter $d$.
* Split $K$ into two pieces of diameter at least $d$, with each piece of diameter strictly above $d$ having at most half the old range in the specified coordinate.

Indeed, if both midpoint caps have diameter at least $d$, use them. Otherwise, if both have diameter at most $d$, use the bisection lemma. In the remaining case slide the cut to grow the smaller cap until it reaches $d$. The other cap is contained in its original half. If it now has diameter below $d$, the new cut qualifies for the bisection lemma on $K$. All cuts in this argument are proper. One can search directly for a cut satisfying either conclusion.

**Eight-piece bound.** Suppose $K$ has horizontal range at most $11/32$, vertical range at most $1$, and $D(K)\ge d\ge5/16$. Stop on equality with $d$. Otherwise apply the controlled cut on every unfinished piece, first halving the $x$ range, then halving the $y$ range twice. A piece still unfinished after these three levels would have squared diameter at most

$$
(11/64)^2+(1/4)^2=377/4096 < 400/4096=(5/16)^2.
$$

This is impossible. The binary tree has at most eight leaves, all of diameter $d$.

## 2. An adjustable number of pieces

Normalize a diameter of the original polygon to the segment with endpoints $(0,0)$ and $(1,0)$. A farthest pair of vertices suffices. Use coordinates given by dot products with the diameter vector and a perpendicular of the same length, divided by its squared length. The inverse is a similarity. The polygon is contained in $0\le x\le1$, and its vertical range is at most one.

Choose a noncollinear vertex $(a,b)$ and reflect the vertical coordinate if necessary so $0<b\le1$. The polygon contains the triangle formed with the diameter endpoints. At level $tb$, the triangle’s horizontal slice runs from $ta$ to $1-t+ta$. In particular the polygon contains

$$
[11/32,21/32]\times[0,5H],\qquad H=b/16,
$$

since $t\le5/16$ and $0\le a\le1$.

Let $k=\lfloor n/2\rfloor$. In this section $n\ge64$. Take the central rectangle
$$
R=[11/32,21/32]\times[2H,3H],\qquad
d^2=(5/16)^2+(H/k)^2.
$$

Two vertical cuts leave a central column and two outer caps. Within the column cut at the top and bottom of $R$. These cuts leave $R$ and four convex polygons with disjoint interiors. The two outer polygons have diameter at least $11/32$ from the original diameter segment, and $d^2\le26/256<(11/32)^2$. The two remaining polygons each contain a rectangle of width $5/16$ and height $2H$, so their diameters also exceed $d$. All four satisfy the range bounds of Section 1.

Apply the eight-piece bound to each, producing $q$ pieces in total with $4\le q\le32$. Divide $R$ into $k$ congruent horizontal rectangles. Each has diameter $d$. Since $k\le n-q\le 2k$, cut exactly $n-q-k$ of them along a diagonal. A triangle formed this way contains the full diagonal and lies in the original rectangle. Its diameter is therefore $d$. This gives exactly $n$ pieces and works for arbitrarily thin polygons.

## 3. Bounded values of n

For $1\le n<64$ it suffices to find a bounded number of line cuts. Here is an elementary existence proof that keeps the search small in its description. Fix $n-1$ line directions all distinct modulo parallelism, none parallel to an input edge. One can take the first $n-1$ available slopes among the integers from zero to $m+n$, since at most $m$ slopes are forbidden. Peel off one cap at each cut, using the directions in the given order. Each subsequent direction is transverse to every edge that can have been created so far.

For a list of $r-1$ remaining directions let $F_r(K)$ be the minimum possible maximum diameter under this rule, allowing cuts at supports. At a support, the smaller cap is a singleton by transversality. A point can be repeated, with value zero. For a polygon, $F_1(K)=D(K)$. For $r>1$ normalize the offset to $t\in[0,1]$ between the supports and write $A_t$ for the increasing cap, $B_t$ for the decreasing cap. Define

$$
F_r(K)=\min_{0\le t\le1}\max\{D(A_t),F_{r-1}(B_t)\},
$$

where the second term uses the remaining directions after the first.

At each stage take as admissible inputs the singletons and the full-dimensional polygons with no edge parallel to any remaining cut direction. The functions are continuous on this domain. For proper cuts use the Hausdorff argument in Section 1, allowing the polygon to vary as well. For instance a point strictly on the required side can be approximated from the varying polygons while staying strictly on that side. At a support the small cap converges to the unique contact point and the large cap converges to the whole polygon. At a singleton everything collapses. This proves joint continuity in $K,t$ at each step of the induction. Taking the minimum on a fixed compact interval preserves continuity and attains the minimum.

The values are monotone under inclusion. Restrict a cutting scheme on a larger polygon to the smaller one, clipping each offset to its support interval when needed. More explicitly, for an offset interior to the smaller range both caps shrink. Below the range the growing cap becomes a point and the shrinking cap contains the entire smaller polygon before restriction. Above the range the growing cap originally contains the smaller polygon and the remaining value becomes zero. Induct on the remaining directions. Also $F_r(K)>0$ on full-dimensional polygons, since even a scheme with point pieces covers $K$ and cannot cover it by finitely many points.

It follows that $D(A_t)$ and $F_{r-1}(B_t)$ are continuous, respectively nondecreasing and nonincreasing, and have opposite strict order at the two endpoints for a polygon. At any crossing in the open interval their common value realizes the displayed minimum. Recursing from such a crossing gives equal diameters and positive-area pieces throughout. This proves the required existence. For the present bounded range we find all the offsets simultaneously.

## 4. Exact computation and complexity

The continuous arguments above prove existence of cuts. They require no numerical limits in the algorithm. In the large-$n$ construction each controlled cut uses a fresh search for a single line. Only a bounded number of such cuts are needed. For bounded $n$ the search in Section 3 has fewer than 64 offset variables. We explain why these searches are polynomial in the number of input vertices and use roots of uniformly bounded degree.

### Describing the searches

Recover a half-plane description of the input polygon by testing oriented lines through pairs of input vertices and retaining the closed sides containing the polygon. Every edge is included. A cell after successive cuts is described by these inequalities and its chosen cut sides. Use an arbitrary nonzero normal and offset for a line in Section 1. In Section 3 the normals are fixed and the actual offsets may be used directly. Require that all final cells have interior. This amounts to the existence of a point satisfying their defining inequalities strictly. It ensures proper cuts.

For a cell $C$ and a squared diameter $s$, impose

$$
\forall x,y\in C,\quad \|x-y\|^2\le s,\qquad
\exists x,y\in C,\quad \|x-y\|^2=s.
$$

The same $s$ works for all pieces in Section 3. For a controlled cut we can require both squared diameters to equal the prescribed value, or require each cell to have either that diameter or larger diameter and at most the prescribed half-range. The latter range test compares the designated coordinates of every pair of points in the cell. The range of the parent is known from its vertices.

These are first-order formulas over the reals. Each call involves a bounded number of cells and a bounded number of real variables, including all quantified coordinates. Additional input edges increase only the number of inequalities. There are polynomially many polynomials of bounded degree. The constant dimension in Section 3 can be large. The bound is theoretical and the algorithm has not been optimized for practical running time.

### Why bounded-degree roots suffice

For clarity, here is the fixed-dimensional sign-invariant cylindrical decomposition argument used to sample solutions. Put the desired output variables first, then the quantified variables in prefix order. Project away the last variable by keeping all coefficients and all minors of the Sylvester matrices for pairs of polynomials and for a polynomial and its derivative. Include every possible degree truncation to account for specialization. Nonzero constants need no root data. If there are $s$ polynomials of degree at most $b$, this gives $O_b(s^2)$ polynomials whose degrees are bounded in terms of $b$ alone. Repeat in the fixed number of variables.

Over a connected sign-invariant cell for the projection, each polynomial is identically zero in the last variable throughout the cell or has constant actual degree. Ranks of the applicable Sylvester matrices are constant. This fixes the degrees of the gcds, since the nullity of the Sylvester map for $f,g$ is the degree of their gcd, as is seen by factoring it out of $Af+Bg=0$ with the usual bounds $\deg A<\deg g,\ \deg B<\deg f$. In particular the number of distinct complex roots of a nonconstant polynomial is constant by pairing with its derivative.

Locally, small disjoint disks around the distinct roots each keep their total multiplicity by continuity of polynomial roots as a multiset. With a constant number of distinct roots, none of these clusters can split. Real roots remain real by conjugation. Coincident roots of different polynomials cannot separate either, since their gcd degree is fixed, multiplicities are locally fixed, and no new coincidence can arise locally between disjoint disks. Thus the ordered distinct real roots of the entire family are continuous functions with fixed memberships. Their graphs and the intervening open regions are connected and sign-invariant. They give a stack of cells above each base cell, including the unbounded regions.

Start lifting from dimension zero with a sample for each base cell. On specialization at a sample, omit zero and constant polynomials and obtain the distinct real roots of each remaining polynomial by the permitted root instruction. To determine the exact number of available indices first, recursively find the roots of the derivative, count critical points where the polynomial vanishes, and add the number of open monotonicity intervals with strictly opposite endpoint signs. At infinity use the leading term. This avoids every invalid index, including for repeated roots. Sort and deduplicate the union of root lists. Sample the intervening intervals by midpoints or by a displacement of one on an unbounded end, and use zero when there are no roots. Evaluate signs at the samples. Propagate truth up the stacks by existential or universal quantification and keep a successful sample for the leading outputs.

The degree bounds after all projections depend only on the fixed starting bounds. Each lift introduces at most polynomially many cells per base cell, and the number of levels is bounded. Arithmetic, comparisons, and root extraction therefore take polynomially many operations. The many coefficients of the geometric input need never be combined into one polynomial of growing degree.

### Producing the vertex lists

For each resulting half-plane intersection, enumerate all nonparallel pairs of boundary lines and retain their intersection if feasible. This includes every vertex since the intersection is a bounded full-dimensional polygon. The convex hull of the resulting list is exactly the cell. Duplicates can be removed by equality tests. The explicit rectangles and triangles in Section 2 need only their corners. Undo the normalization and write each list length followed by its coordinate pairs.

The algorithm uses only bounded-size instructions and rational constants. Degrees and root indices can be dispatched by finitely many branches with fixed offsets and indices. Equality uses two sign tests. The floor of $n/2$ is obtainable by repeated subtraction in $O(n)$ steps. All loops and arrays have polynomial bounds in $m+n$. For a direct single-tape implementation carry a fixed register block, starting immediately to the left of the input. Moving it past one data cell by adjacent swaps takes a constant number of operations and preserves the order of the data cells. Keep a count of the data cells to its left. Access to any polynomially bounded index then takes polynomial time by scanning. Finite program control implements loops and branches, and emission is one cell at a time. This proves the claimed polynomial bound on the precise machine in the question.

## Context

The [earlier fair-partition theorem of Akopyan, Avvakumov and Karasev](https://arxiv.org/abs/1804.03057) gives existence with a second equalized quantity. The [parallel-cut analysis by accorneroluca](https://github.com/accorneroluca/open-math-agents/tree/a550c5b1d1250b315ad66b57e45c533fe7a88e95/research/mo-509623) studies the exact algebraic and approximation approaches to diameter alone. Here the adjustable rectangle keeps the number of unknown line cuts bounded even as the requested number of pieces tends to infinity.

This is a written mathematical solution. Full formal verification of the program in Lean remains open.
