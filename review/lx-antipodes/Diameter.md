# A two-position potential proof of H1

This is a hand proof for the statement in `Inputs.lean.in`. It uses the
examples from Uskov et al. cited in `Proof.md`. No upper bound or
classification is needed. All positions are zero-based. Write $[P]$ for the
integer indicator of a proposition. All subtractions in the proof are in
$\mathbb Z$, including those in the rotation bounds.

## 1. From words to tokens

Let $L=\mathrm{finRotate}\ n$, $X=t(n)$, and $N=n-1$. For a permutation
$p$, consider any word $w$ with product $p^{-1}$. Starting from the row $p$,
right multiplication by its letters sorts the row. Token $i$ is the entry
originally at position $i$, whose label is $p(i)$. After a prefix with
product $u$, its position is $x_i=u^{-1}(i)$. In particular, initially
$x_i=i$ and finally $x_i=p(i)$. Appending $L$ takes each $x_i$ to
$[x_i-1]_n$ and appending $X$ exchanges positions 0 and 1. Here $[z]_n$
is the least nonnegative residue.

Let $R,S$ be the numbers of rotations and exchanges so far. Let $e_i,b_i$
count rotations for which token $i$ is at position 0, respectively 1,
immediately **before** the rotation. Then

$$
 R+S=|u|,\qquad \sum_i e_i=R.
$$

In this display $|u|$ denotes the prefix length. For a formal proof one can
induct by appending a letter to the list. The position map is always a
permutation, so exactly one $e_i$ increases at a rotation.

### Rotation identity

Put $M(x)=\max(x,1)$. At any prefix,

$$
 R=N e_i+M(i)-M(x_i)+b_i.                                      \tag{1}
$$

An exchange preserves $M$. In a rotation the change in $M$ is $N-1$ at
position 0, zero at position 1, and $-1$ elsewhere. This proves (1) by
induction. At the endpoint write $a_i=M(i)-M(p(i))$.

Two small prefix constraints will be useful.

* If $R\ge1$, then $b_0+b_1\ge1$.
* If $R\ge2$, then $b_0+b_1+b_2\ge2$.

Before the first rotation the unordered pair of tokens at positions 0 and
1 is $\{0,1\}$. Immediately after it the pair consists of the token
previously at 1 and token 2. Any intervening exchanges preserve that pair.
The first two contributions to the $b_i$ therefore both lie among tokens
0, 1 and 2. Later contributions are nonnegative. For induction, one can
carry the auxiliary facts that at $R=0$ the first two tokens belong to
$\{0,1\}$ and position 2 holds token 2, and at $R=1$ the first two tokens
belong to $\{0,1,2\}$.

### Pair potential

For $i<j$ let $z_{ij}=e_j-e_i+[x_i>x_j]$. Then

$$
 S\ \ge\ \sum_{i<j}|z_{ij}|.                                   \tag{2}
$$

Initially every summand is zero. At a rotation only comparisons involving
the token at 0 change, and the increment of its $e$ cancels each change
in $z$. At an exchange the comparison of precisely the two exchanged
tokens changes. Its absolute value grows by at most one. In a double sum
over ordered indices with $i<j$, the exceptional pair is the minimum and
maximum of the two token indices.

Both witnesses have $p=J\tau$, where $J(v)=[1-v]_n$. Put

$$
 u_i=[\tau(i)\ge2],\qquad d_i=e_i-u_i.
$$

The ordinary integer representative is $p(i)=1-\tau(i)+n u_i$.
Comparing two such representatives gives
$[p(i)>p(j)]=[\tau(i)<\tau(j)]+u_i-u_j$. Indeed within either class
of $u$ the order reverses, and the class $u=1$ has all its labels above
the class $u=0$. Thus the endpoint summand in (2) is

$$
 |d_j-d_i+[\tau(i)<\tau(j)]|.                                  \tag{3}
$$

### Parity bound

Write $P_{ij}=[d_i\equiv d_j\bmod 2]$, and $B=\sum_{i<j}P_{ij}$.
For a pair in increasing $\tau$ order, (3) is at least $P_{ij}$
because it is odd when $P_{ij}=1$. For an inversion of $\tau$ the
lower bound is $1-P_{ij}$. Consequently

$$
 S\ge B+\sum_{\substack{i<j\\ \tau(i)>\tau(j)}}(1-2P_{ij}).       \tag{4}
$$

One may add 2 to this bound when a specified increasing pair has
$P_{ij}=0$ and (3) equals 2.

If the two parity classes have sizes $c,n-c$, then

$$
 2B=c(c-1)+(n-c)(n-c-1).
$$

To prove this by finite sums, double the sum over $i<j$ by symmetry, add
the $n$ diagonal terms, and count all ordered pairs of equal parity by
class. Either parity class can be chosen for $c$. Completing the square
or expanding the product gives

$$
 \begin{aligned}
 n=2m     &\implies B=m^2-m+(c-m)^2\ge m^2-m,\\
 n=2m+1   &\implies B=m^2+(c-m)(c-m-1)\ge m^2 .
 \end{aligned}                                                   \tag{5}
$$

The last inequality uses integrality. In Lean split on $c\le m$.

## 2. Rotation bounds by residue counts

Write $R=kN+s$, $0\le s<N$. Since $-N<a_i<N$, put

$$
 \rho_i=a_i+N[a_i<0],\qquad
 C_i=k-[a_i>0]+[0<\rho_i\le s].
$$

These formulas use signed integers even if $k=0$. Directly for each sign
of $a_i$, one has $0\le R-a_i-NC_i<N$. By (1),

$$
 e_i\le C_i,\qquad
 b_i=(R-a_i-NC_i)+N(C_i-e_i).
$$

Thus with $F=\sum_i C_i-R$,

$$
 0\le F=\sum_i(C_i-e_i)
       = k-s-\#\{i:a_i>0\}+\#\{i:0<\rho_i\le s\}.               \tag{6}
$$

If $F=0$, all $e_i=C_i$. If $F=1$, exactly one $e_i$ is $C_i-1$,
and the rest equal $C_i$. This follows by removing a positive term from
the sum of nonnegative integer deficits. When $e_i=C_i$, the value of
$b_i$ is just the displayed remainder. These observations avoid division
of negative numbers.

## 3. Even degree

Let $n=2m$, $m\ge3$, and $\tau=(1\ 2)$. The row $p=J\tau$ begins
with $1,n-1,0$, followed by $p(i)=n+1-i$ for $3\le i<n$. Its data are

| $i$ | $u_i$ | $a_i$ | $\rho_i$ |
| --- | --- | --- | --- |
| $0$ | 0 | $0$ | $0$ |
| $1$ | 1 | $1-N$ | $1$ |
| $2$ | 0 | $1$ | $1$ |
| $3\le i\le m$ | 1 | $2i-n-1$ | $2i-2$ |
| $m+1\le i\le 2m-1$ | 1 | $2i-n-1$ | $2i-n-1$ |

There are $m$ positive $a_i$. The last two rows give the even residues
$4,6,\ldots,2m-2$ and odd residues $1,3,\ldots,2m-3$, each once.
Thus among $0,\ldots,N-1$ residue 1 occurs three times and 2 is missing,
with every other residue occurring once. Equation (6) becomes

$$
 F=k-m+[s\ge1]+[s=1].                                         \tag{7}
$$

Equivalently the last two rows contribute
$\max(0,\lfloor s/2\rfloor-1)$ and $\lfloor(s+1)/2\rfloor$
to the last count in (6).

At $s=1$ or $s=2$, the values of $C_i-u_i$ are

$$
 \begin{cases}
 k & 0\le i\le2,\\
 k-1 & 3\le i\le m+1,\\
 k-2 & m+2\le i\le 2m-1 .
 \end{cases}                                                    \tag{8}
$$

At $s=1$, saturation of $e_0,e_1,e_2$ would imply
$(b_0,b_1,b_2)=(1,0,0)$. This contradicts the two-rotation constraint
whenever $R\ge2$.

Put $R_*=(m-1)N$. By (7) the only possibility with $k<m-1$ is
$k=m-2,s=1,F=0$. Here $m\ge3$ gives $R\ge2$, so the preceding
contradiction applies. For $k=m-1$ the case $s=0$ is impossible by (7).

The only inversion of $\tau$ is $(1,2)$, so (4) and (5) always give
$S\ge m^2-m-1$. This suffices when $R\ge R_*+3$, since

$$
 R_*+3+m^2-m-1=3m^2-4m+3 .
$$

All cases with $k\ge m$ are included since $N\ge5$. Two cases remain.

* **$k=m-1,s=2$.** Here $F=0$. By (8) the class of parity $k$ has
  size $3+(m-2)=m+1$. Hence $B=m^2-m+1$ by (5), and $S\ge m^2-m$.
* **$k=m-1,s=1$.** Here $F=1$. The unique deficit must be among
  indices 0, 1 and 2 by the two-rotation constraint. If it is at 1 or
  2, then $P_{12}=0$ and (4) gives $S\ge B+1$. If it is at 0 then
  $d_0=k-1$, $d_1=d_2=k$. The special pair $(1,2)$ loses 1, while
  $(0,1)$ contributes 2 above its parity bound. Again $S\ge B+1$,
  hence $S\ge m^2-m+1$.

In each case $R+S\ge3m^2-4m+3$.

## 4. Odd degree

Let $n=2m+1$, $m\ge3$. Use $\tau=(2\ 3\ \ldots\ m+1)^{-1}$,
so $\tau(2)=m+1$, $\tau(i)=i-1$ for $3\le i\le m+1$, and
$\tau(i)=i$ elsewhere. For a direct permutation construction its inverse
sends $m+1$ to 2, increments $2,\ldots,m$, and fixes all other inputs.
Here $u_i=[i\ge2]$. The row $p=J\tau$ has the following data.

| $i$ | $p(i)$ | $a_i$ | $\rho_i$ |
| --- | --- | --- | --- |
| $0$ | $1$ | $0$ | $0$ |
| $1$ | $0$ | $0$ | $0$ |
| $2$ | $m+1$ | $1-m$ | $m+1$ |
| $3\le i\le m+1$ | $2m+3-i$ | $2i-2m-3$ | $2i-3$ |
| $m+2\le i\le2m$ | $2m+2-i$ | $2i-2m-2$ | $2i-2m-2$ |

There are $m-1$ positive $a_i$. The last two rows give the odd residues
$3,5,\ldots,2m-1$ and even residues $2,4,\ldots,2m-2$ exactly once.
Equation (6) gives

$$
 F=k-(m-1)-[s\ge1]+[s\ge m+1].                                \tag{9}
$$

The row counts for $0<\rho_i\le s$ are respectively
$\max(0,\lfloor(s+1)/2\rfloor-1)$ and $\lfloor s/2\rfloor$.

The inversions of $\tau$ are just $(2,j)$ for $3\le j\le m+1$.
Thus $S\ge m^2-(m-1)$ from (4) and (5). For $k\ge m$ this gives
$R+S\ge 2m^2+m^2-m+1$ as desired.

By (9), $k<m-1$ is impossible. With $k=m-1$ the only possibilities
are $s=0$ or $s\ge m+1$, both with $F=0$. At $s=0$ saturation gives
$b_0=b_1=0$, contrary to the first-rotation constraint since $R>0$.

Suppose $m+1\le s\le 2m-1$. Define

$$
 T=\lfloor(s+3)/2\rfloor,\qquad U=m+1+\lfloor s/2\rfloor .
$$

Then $3\le T\le m+1\le U\le 2m$. The table and saturation imply

$$
 d_i=\begin{cases}
 k & 0\le i\le T,\\
 k-1 & T<i\le U,\\
 k-2 & U<i\le 2m .
 \end{cases}                                                    \tag{10}
$$

Indeed $C_2=k+1$, and on the last two table rows the conditions
$\rho_i\le s$ say respectively $i\le T$ and $i\le U$. The class with
parity $k$ has size $c=T+1+2m-U$. The exceptional pairs in (4) lose 1
each for $3\le j\le T$ and gain 1 each for $T<j\le m+1$. Thus

$$
 S\ge B+(m+1-T)-(T-2)=B+m+3-2T.
$$

For even $s$, $c=m+1$ and $2T=s+2$, giving $S\ge m^2+m+1-s$.
For odd $s$, $c=m+2$ and $2T=s+3$, giving $S\ge m^2+m+2-s$
by (5). Since $R=2m(m-1)+s$, both cases give $R+S\ge3m^2-m+1$.
The terminal intervals may be empty when $T=m+1$ or $U=2m$.
The displayed counts still apply, including at $m=3$.

## 5. Passing to the exact distance

The set in the definition of `dist` must be shown nonempty before
using its natural-number infimum. One route is the following independent
generation argument, which can also be shared with the upper bounds.

1. Positive words for $L^i X L^{n-i}$ realize every adjacent swap
   $(i\ i+1)$ for $0\le i<n-1$, by conjugation and $L^n=1$.
2. Every transposition $(i\ j)$ with $i<j$ is a product of these swaps,
   by induction on $j-i$. For $j>i+1$ conjugate $(i\ j-1)$ by
   $(j-1\ j)$.
3. Products of realizable permutations are realizable by list
   concatenation. Transposition induction on permutations gives the result.
   Alternatively, left multiply a nonidentity permutation $\sigma$ by
   $(i\ \sigma(i))$ at a moved point $i$. This fixes $i$ and preserves
   every old fixed point, giving induction on the number of moved points.

Now apply the word bound to a word attaining the infimum for $p^{-1}$
and use $\mathrm{dist}(n,p^{-1})\le\mathrm{diam}(n)$. For $n\ge6$ the
two parity cases have $m=\lfloor n/2\rfloor\ge3$, proving H1.
