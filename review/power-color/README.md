# From bounded monochromatic paths to finite cube coverings

A partial result on [Mark Sapir's question](https://mathoverflow.net/questions/88864) and [the Cartesian metric formulation](https://lefttosolve.com/p/mo-88864). The main theorem here gives a necessary condition for **every** coloring. The linear lower bound applies to the **additive** case. The unrestricted growth problem remains open in this work.

## The transfer

There is a fixed infinite simple graph $G$ of degree at most $2^{24}$ with the following property. Give $G^n$, $n\ge 1$, the sum of coordinate distances. Let $c$ be a $k$-coloring such that every injective monochromatic path with consecutive distances at most $s$ has at most $B$ vertices. There are edges $x_i y_i$ of $G$, one per coordinate, and a map $f$ from the binary $n$-cube to itself with

* $d_H(b,f(b))\le\lfloor n/10\rfloor$ for every bit vector $b$,
* $f(b)=f(b')$ whenever $d_H(b,b')\le s$ and $c(z_b)=c(z_{b'})$.

Here the $i$th coordinate of $z_b$ is $x_i$ for a zero bit and $y_i$ for a one bit. The covering condition is independent of $B$. Within each color, different fibers of $f$ have mutual distance greater than $s$.

The Lean theorem `PowerColor.global_transfer` uses an arbitrary allowed-step relation containing all simultaneous one-edge moves on at most $s$ coordinates. Cartesian distance at most $s$ has this property, because unchanged coordinates cost zero and each of those edges costs one. The Lean source states the graph using a symmetric, irreflexive edge predicate and a finite neighbor bound. The identification with the Mathlib graph metric in the original question is the preceding elementary observation.

## Construction and proof

Let $d=2^{24}$. At each depth $r\ge 1$, form the finite set of words of length at most $r$ on $d$ letters with no equal consecutive letters. A toggle with label $j$ pops an initial $j$, and otherwise prepends $j$ if there is room. It fixes a full word in the remaining case. It is an involution.

The vertices at depth $r$ are all permutations $x$ of this word set. The neighbor with label $j$ is the composition $\sigma_j x$ obtained by applying the toggle to the output of $x$. Evaluating at $x^{-1}(\varnothing)$ shows that no labeled edge is a loop. The disjoint union over depths is the promised fixed infinite graph.

Restrict $c$ to products of the single layer $r=B+1$. Join two identically colored tuples when they differ in at most $s$ coordinates and move by one labeled edge in every changed coordinate. Choose one representative $R(z)$ in each component. A shortest walk from the representative to $z$ is injective. It has at most $B$ vertices. Consequently the word
$$z_i(R(z)_i^{-1}(\varnothing))$$
has length strictly less than $r$. The length starts at zero and increases by at most one per step. At $z$, every toggle except possibly the first letter of this word increases its length by exactly one. Choose this exceptional label $\ell_i(z)$, using a fixed default for the empty word.

Choose base vertices $x_i$ and edge labels $w_i$ independently and uniformly. Fix a bit vector $b$. Changing the base to $z_b$ while retaining $w$ is a bijection, by involutivity. Conditional on $z_b$, the vector of labels is therefore uniform. The number of label vectors agreeing with $\ell(z_b)$ on at least $m=\lfloor n/10\rfloor+1$ coordinates is at most $2^n d^{n-m}$, by choosing $m$ agreements and specifying the remaining coordinates. Since $4^n<d^m$, the union bound over all $2^n$ corners gives a single box with fewer than $m$ such agreements at every corner.

For each corner and coordinate choose the endpoint with **smaller** word length as measured using the representative of that corner, breaking ties in favor of the base. This defines $f(b)$. At a nonexceptional coordinate the other endpoint has length one greater, so $f(b)_i=b_i$. Equal-colored corners at Hamming distance at most $s$ have a common representative and hence exactly the same choices. This proves the transfer.

## Consequence at scale two

Suppose color equality is precisely equality of $\sum_i g_i(z_i)$ for some functions into an arbitrary abelian group. The functions may differ by coordinate and the group may be infinite. Then
$$k\ge n-2\lfloor n/10\rfloor \ge 4n/5.$$

In the selected box, classify coordinates by the increment $g_i(y_i)-g_i(x_i)$. There are at most $k$ classes, since distinct increments give distinct colors on the single-bit neighbors of the base. Swapping two bits of the same class preserves color and costs at most two moves. Hence it preserves $f$. Pair off coordinates within each class, leaving at most one unpaired per class. Take opposite bits on each pair and reverse them all, one pair at a time. The two resulting vectors differ in at least $n-k$ positions but have equal centers. The triangle inequality bounds this distance by $2\lfloor n/10\rfloor$. This is `PowerColor.additive_lower`.

An arbitrary coloring need not preserve swaps simply because two single-bit neighbors have the same color. A polynomial lower bound for the general finite covering problem at a fixed scale would suffice for the growth question. Indeed each fixed power has bounded degree at that scale and admits a finite proper coloring, and any positive power lower bound implies the requested limit with a smaller exponent.

## Verification

The standalone source `Cube.lean` includes 36 qualified axiom queries. The accompanying receipt records strict implicit settings, the pinned Lean 4.33.1 and Mathlib revisions, source hash, compilation and kernel replay. This is an independent research result. It does not assert the full LeftToSolve theorem.
