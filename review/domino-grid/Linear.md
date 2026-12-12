# Long domino-respecting paths with a linear number of uncovered cells

**Theorem.** Let $n\ge 1000$. Every partial domino packing of the $n$ by $n$ grid with at most $n/100$ uncovered cells admits a simple domino-respecting path with at least $n^2/40000$ cells.

The constant in this result is uniform as the number of uncovered cells grows. It applies to odd and even boards. The case of arbitrary partial packings in [MathOverflow 509392](https://mathoverflow.net/questions/509392) remains open here.

The [full-tiling answer](https://mathoverflow.net/a/516798) gives a checkerboard construction and a way of spiraling along nested cycles. The [earlier bounded-hole argument](https://github.com/lefttosolve2/open-math-agents/pull/250632) allows the constant to depend on a fixed bound on the number of holes. Below, two directed distances on the dual grid produce nested cycles directly. The point of using both distances is that **repeated winding around the same defect costs us at most twice its mass in the interval estimate**.

## 1. Weights and defects

Use the cells as grid vertices with coordinates $1,\ldots,n$ in both directions. Color them alternately black and white. Call the prescribed matching $M$ and let $H$ count the uncovered cells.

Start with weight one on each edge. Along each of the four sides, raise the weights of edges pairing positions $1,2$ then $3,4$ and so on to two. Write $w(e)$ for these weights. The total at every vertex is four except for at most four missing units overall when $n$ is odd.

Orient an edge outside $M$ from white to black with magnitude $a(e)=w(e)$. Orient an edge in $M$ from black to white with magnitude $a(e)=4-w(e)$. Write $\delta(v)$ for the outgoing minus incoming magnitude at $v$. An uncovered vertex contributes at most four and a covered vertex contributes only its missing boundary weight to the sum
$$D=\sum_v|\delta(v)|\le 4H+4.$$
The incident magnitudes sum to at most six at every vertex. Each directed cycle uses the domino at every vertex it visits. Uncovered vertices are sources or sinks.

## 2. A lower bound on a directed dual distance

Draw the ordinary plane dual, with the bounded faces indexed by their southwest corners. Each dual edge crossing an oriented grid edge $e$ costs $a(e)$ from its right face to its left face and costs zero in reverse. Let $s$ be the face with both coordinates $\lfloor n/2\rfloor$, and $t$ the exterior face. Choose simple shortest paths from $s$ to $t$ and from $t$ to $s$. Write $A,B$ for their respective costs. We claim that
$$\lfloor n/2\rfloor\le 2(A+B)+3D. \tag{1}$$

Concatenate the two paths and split the resulting closed walk at repeated vertices into simple circuits, retaining every traversed edge with multiplicity and direction. The exterior occurs in exactly one circuit. Backtracking across a single edge and back is allowed as a two-step circuit.

Choose the horizontal coordinate if the first path exits through the west or east side and the vertical coordinate otherwise. The projected coordinates of all the bounded faces visited by the first path include at least $\lfloor n/2\rfloor$ distinct integers, since steps between bounded faces change the coordinate by at most one.

For any circuit of cost $c$, write $c'$ for its reverse cost. It uses at most $c+c'$ edges since each crossed magnitude is at least one. For a simple Jordan circuit, $c'-c$ equals, up to sign, the sum of divergences on one side. Indeed the sign of the crossing specifies which way each cut edge points and internal contributions cancel. A two-step backtrack has $c'=c$.

The circuit through $t$ therefore accounts for at most $2c+D$ distinct projected coordinates. For each other circuit, its projected coordinates form an integer interval $I$, and
$$|I|\le 2c+\sum_{x\in I} d_x,\qquad
d_x=\sum_{v\text{ projecting to }x}|\delta(v)|.$$
To see the local bound, draw the interior dual edges as straight lines between square centers. If $I$ ranges from $u$ to $v$, the interior lies between projected coordinates $u+1/2$ and $v+1/2$. Its grid vertices have integer coordinate in $I$.

Retain a minimal subfamily covering the union of all interior intervals. No point belongs to more than two retained intervals. Among intervals through a given point, one going farthest left and one going farthest right already cover every other such interval. Hence summing the local bound pays each $d_x$ at most twice and each retained cost at most once. Adding the exterior circuit proves (1).

## 3. Nested directed cycles

Put $r=\lfloor n/100\rfloor$. By (1), $H\le n/100$ and $n\ge1000$, either $A$ or $B$ is at least $8r$. Reverse all dual costs if needed so that the distance $F$ **from** $s$ satisfies $F(t)\ge 8r$. The values are integers. The absolute change across each edge is at most its magnitude, and the change from right to left has one fixed weak sign at every edge. Every face has a shortest path from $s$ along which $F$ is nondecreasing, including when some lengths vanish.

For a threshold $j$, select all primal edges separating $F<j$ from $F\ge j$. The signed differences of the superlevel indicator around a vertex telescope to zero. Since their signs relative to the orientations agree globally, the selected edges have equal indegree and outdegree at each vertex. At a matched vertex one direction has only one available edge, and at an unmatched vertex one direction is absent. Consequently the selected edges consist of vertex-disjoint simple directed cycles.

Fix a shortest dual path from $s$ to $t$ in this cost convention. It crosses just one selected edge for each $1\le j\le F(t)$. The cycle $C_j$ containing that edge separates $s$ from $t$. Faces with $F<j$ lie inside it by low-level connectivity to $s$. The incident faces at any primal vertex have spread at most three, since their total cyclic variation is at most six. Hence cycles at levels differing by at least four are disjoint. The one at the lower level lies strictly inside the other, since it touches a low face and cannot meet the higher cycle.

Take the $r$ levels $4r,4r+4,\ldots,8r-4$. Each cycle avoids every boundary vertex by the spread bound at the exterior face. Call these cycles $D_1,\ldots,D_r$ in order from outside inward.

## 4. Disjoint paths across the cycles

Trace one strand eastward from every row on the west side. On entering each column, traverse a vertical domino there if present, then continue east. On each column the output rows are a permutation of the input rows, given by disjoint swaps. Every horizontal edge belongs to precisely one strand. Every vertical domino is shared by two strands in opposite orders. Each uncovered cell lies on just one strand.

Discard the strands meeting any uncovered cell. At most $H$ disappear. Each remaining strand is directed either as traced or in reverse. Indeed it traverses every incident domino and its edges alternate between matching and nonmatching edges. Strands of the same direction are vertex-disjoint because a shared vertical domino was traversed in opposite orders before any reversal.

Let $m=\lfloor n/2\rfloor$. Take the $2r$ edges from column $m$ to column $m+1$ in rows $m-r+1,\ldots,m+r$. These are on distinct strands. Both incident faces of each are at dual cost at most $3r$ from $s$, using a vertical dual walk. Their endpoints lie inside every chosen cycle and off it by the spread bound, since $3r+3<4r$. At least $2r-H\ge r$ of these strands survive. Choose $k\ge r/2$ of one direction and follow them in their directed orientation from their starting boundary to the central edges. They are vertex-disjoint paths from the exterior to the interior of all the cycles.

## 5. The spiral

Start at a black vertex of $D_1$. On $D_i$, for $i<r$, mark the last point where each of the $k$ directed paths meets $D_i$ in its own traversal. Starting at the current vertex, follow the directed cycle to the last mark in cyclic order before returning to the start. This traverses at least $k-1$ edges. Follow the marked path to its first subsequent meeting with $D_{i+1}$. Such a meeting exists because that path ends inside $D_{i+1}$.

The open connecting arc lies in the open annulus between the two cycles. It cannot meet $D_i$ again by the choice of the mark. The new part intersects the preceding spiral only at its starting vertex. Continue until reaching $D_r$, then take one further step along it if needed to end at a white vertex. This is a simple directed path beginning at black and ending at white. All dominoes it touches occur along the path, including at the two endpoints.

The cycle portions give at least $(r-1)(k-1)$ edges. Since $n\le125(r-1)$ and $n\le320(k-1)$, the claimed bound follows.

## A stability consequence

Let $E$ be any set of at most $n/500$ forbidden cells. In the construction above, remove from the chosen cycle family and the chosen strand family every member meeting $E$. The two families are separately vertex-disjoint, so each loses at most $n/500$ members. Every surviving strand still crosses all surviving cycles. There are at least
$r-n/500-1 \ge n/200$
transitions between successive remaining cycles and at least
$r/2-n/500 \ge n/400$
surviving strands. Both inequalities hold from $n=1000$ onward. If there are $h$ transitions and $k'$ remaining strands, the spiral visits at least $hk'$ cells because each transition includes the first edge of a connector. The path avoids $E$ and visits at least $n^2/80000$ cells.

These cycles and strands give the first hypothesis in the accompanying Lean reduction. Use as a layer the vertices of a cycle together with the open connecting arcs out of it, and use the final cycle alone for the last layer. These sets are disjoint by nesting. Take the last intersections with a cycle as its marks and use the directed grid edges for the relation.

In particular, suppose deleting at most $n/1000$ prescribed dominoes allows the remaining packing to extend to one with at most $n/100$ uncovered cells. Apply this argument to that extension, forbidding both endpoints of every deleted domino. The path also respects the original packing.

For packings far from every such extension, the second hypothesis in the reduction only asks for a simple path of quadratic size with a bounded number of exceptions to the domino rule. Cutting at cells whose required edge is missing gives consecutive respecting pieces. A satisfied edge cannot touch a bad cell, so none of the cuts breaks a satisfied edge. The Lean proof quantifies the loss and shows that a longest surviving piece suffices. Proving that the approximate path always exists in this remaining regime is still open here.
