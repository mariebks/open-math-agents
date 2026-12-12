# A proof of the permutation conjecture for OEIS A365059

December 12, 2026 · Research manuscript for independent review

The sequence is [Scott R. Shannon’s A365059](https://oeis.org/A365059/internal). Put $s(m)=\sum_{p\mid m,\ p\ {\rm prime}}p$. Start with $a_1=2$. After $a_i$, choose $a_{i+1}$ to be the smallest unused positive multiple of $d_i=s(a_i)$. Thus $a_2=4$, as in the published terms.

**Theorem.** Every integer at least two occurs exactly once.

The argument is a mathematical proof using the classical quantitative three-primes theorem of Vinogradov. The status of Lean verification is separate. I use the observations in the [earlier reduction by jh005479-sudo](https://github.com/jh005479-sudo/open-math-agents/blob/fac8d1ebd734f292dab874974d913aa83b33b4d6/reductions/oeis-a365059.R1.lean) that a large multiplier forces an entire multiplication block and a recurrent state forces all its multiples. A note by wzwzwz9394 at [Left to Solve](https://lefttosolve.com/p/oeis-a365059) suggests pairing multipliers to control the size of a state. I give all the needed arguments below.

## 1. Two consequences of greediness

Write $a_{i+1}=d_i k_i$ and call $d_i$ the state. Every step is defined, since infinitely many multiples are available before excluding the finite history. Inductively, every term and every state is at least two. Terms never repeat.

Say that $B(d,K)$ holds if all $d,2d,\ldots,Kd$ occur as terms, in any order. If $k_i>K$ then $B(d_i,K)$ holds already by time $i$. Also, if a state $d$ occurs at least $K$ times, then $B(d,K)$ holds. Otherwise a permanently missing multiple $jd$, $j\le K$, would make each of those $K$ distinct successors one of just $j-1$ smaller positive multiples of $d$. In particular every state itself occurs as a term.

## 2. A polynomial bound at the first large multiplier

We need the size of the base of a block under control. The elementary inequalities
$$s(uv)\le s(u)+s(v),\qquad s(u)\le u,\qquad s(u)\le u/2+2\quad(u\ {\rm composite})$$
hold for positive integers. The first follows by taking the union of prime supports. For the other two, induct on $u$ and factor a composite $u=vw$ with $v,w\ge2$. Then $s(u)\le v+w\le u/2+2\le u$.

**Lemma.** For each integer $K\ge1$ some $d\ll K^{9/8}$ satisfies $B(d,K)$, with an absolute implied constant.

Consider any finite prefix for which every transition has $k_i\le K$. We bound the final state. Take $C=10000$. Define
$$
W(d)=
\begin{cases}
2(d+2)^{16}&d\text{ and }d+2\text{ both prime},\\
2d^{16}&d\text{ prime but }d+2\text{ composite},\\
d^{16}&d\text{ composite}.
\end{cases}
$$
All states are at least two. If $d_i>CK$ is composite then
$d_{i+1}+2\le d_i/2+K+4\le 2d_i/3$, so $W$ decreases.

For each prime $p>CK$ that occurs as a state with an outgoing transition in the prefix, let $h$ be the largest multiplier used from $p$ in this prefix. All $p,2p,\ldots,hp$ occur by the transition producing $hp$. Group the transitions **ending in these terms** together. They exist since $p>2$. These groups are disjoint, since the other factor is at most $K$ and each such prime exceeds $K$.

The state immediately before $jp$ is a multiple of $p$, since the multiplier is at most $K<p$. Its potential is at least $W(p)$, even if it is a proper multiple, since $(2p)^{16}\ge2(p+2)^{16}$. The state at $jp$ is $p+s(j)$.

For $h=1$ there is no net increase. For $h=2$ there is still none. If $p+2$ is prime, then $p+4$ is divisible by three as $p>3$, so $W(p+2)=W(p)$. Otherwise $(p+2)^{16}\le2p^{16}$.

For $h\ge3$, pair $j$ and $3j$ for all $1\le j\le\lfloor h/3\rfloor$ not divisible by three. The pairs are disjoint, and there are at least $h/12$ of them. Since $s(3j)=s(j)+3$, at least $h/12$ of the resulting states are even and larger than two. Each of these contributes at most $(p+K+2)^{16}$ to the sum of the final potentials. All others contribute at most twice that. Hence the total is at most
$$
(2-1/12)h(p+K+2)^{16}\le 2h p^{16}\le h W(p).
$$
For the middle inequality use $(1+3/10000)^{16}<1.01$. The entire group therefore has nonpositive net change.

Every transition from a state larger than $CK$ has now either been grouped or individually shown to decrease the potential. The remaining transitions end in distinct terms no larger than $CK^2$, and their final states are at most $(C+1)K$. Their total positive contribution is $O(K^{18})$. Telescoping gives $d_{\rm final}^{16}\le W(d_{\rm final})\ll K^{18}$.

The multipliers cannot stay bounded by $K$ forever. Otherwise all terms would be bounded, contradicting injectivity. Apply the prefix estimate immediately before the first multiplier greater than $K$, and use Section 1. This proves the lemma.

## 3. The supply of equal sums

By [Vinogradov’s theorem, in the formulation of D. M. Kane, Theorem 1](https://cseweb.ucsd.edu/~dakane/chebGold.pdf), every sufficiently large odd $L$ has $\gg L^2/(\log L)^3$ ordered representations as a sum of three primes. The singular series is bounded below uniformly on odd arguments. The weighted statement implies this lower bound by deleting the negligible contribution of higher prime powers and dividing by $(\log L)^3$.

Here is the precise consequence needed. Let $X$ be a large integer, $1\le d\le X^{700}$, and let $w>0$ be a fixed integer. For every odd $L$ in $[X^w/2,X^w]$, at least $X^{2w-1}$ **distinct** positive $j\le X^{3w}$ satisfy
$$s(dj)=s(d)+L.$$
Indeed, discard triples with a repeated prime or with a prime dividing $d$. This costs at most $3L(1+\log_2 d)$ ordered triples, since fixing one prime leaves at most $L$ possibilities for a second one. The remaining distinct primes $p,q,r$ give $j=pqr$. Unique factorization costs at most a factor of six. The lower bound follows for sufficiently large $X$, uniformly in $L,d$.

## 4. Compressing the next state

Suppose $B(d,X^P)$, $d\le X^{700}$, and $A=s(d)\le X^Q$. For fixed positive integer exponents choose $w$ satisfying
$$3w\le P,\qquad w\le Q<4w,\qquad Q<700.$$
We claim there is a $d'\le X^{700}$ with
$$
B(d',X^{2w-1}),\qquad s(d')\le X^{\lfloor Q/2\rfloor+1}.
$$

Put $Y=X^w$ and $T=A+Y$. Choose $m=\lceil\sqrt T\rceil$ and take the smallest nonnegative integer $r\ge\sqrt{m^2-T}$ of the parity making $m^2-r^2-A$ odd. The parity of a square agrees with the parity of its root, so this is possible with $r<\sqrt{m^2-T}+2$. We have
$$
0\le T-(m^2-r^2)\le4\sqrt{m^2-T}+4=O(T^{1/4})=o(Y).
$$
The last estimate follows from $Q<4w$ and $T\le 2X^Q$. Thus $d'=m^2-r^2=A+L$ with $L$ odd and $Y/2\le L\le Y$. Both factors $m-r,m+r$ are positive, so
$$s(d')\le(m-r)+(m+r)=2m\le X^{\lfloor Q/2\rfloor+1}$$
for large $X$. Also $d'\le2X^Q\le X^{700}$.

Each of the distinct $j$ in Section 3 lies within the old block. The terms $dj$ therefore occur and give at least $X^{2w-1}$ occurrences of state $d'$. Section 1 gives the new block. Notice that the iteration only requires a bound on $s(d')$, while $d'$ itself may be much larger.

## 5. Five steps and a prime power

Apply Section 2 with $K=X^{600}$. It gives $d\ll X^{675}$, hence $d,s(d)\le X^{676}$ for large $X$. The following five applications of Section 4 are valid simultaneously for all sufficiently large integers $X$.

| Available exponent $P$ | Bound exponent $Q$ | Choice $w$ | New $P$ | New $Q$ |
|---:|---:|---:|---:|---:|
| 600 | 676 | 200 | 399 | 339 |
| 399 | 339 | 133 | 265 | 170 |
| 265 | 170 | 88 | 175 | 86 |
| 175 | 86 | 58 | 115 | 44 |
| 115 | 44 | 38 | 75 | 23 |

Thus $B(d,X^{75})$ with $A=s(d)\le X^{23}$. Choose $p=2$ if $A$ is odd and $p=3$ otherwise. Let $p^h$ be the least power of $p$ at least $2X^{23}$. Then $p^h<6X^{23}$, and $L=p^h-A$ is odd and at least $X^{23}$. The same three-primes estimate as in Section 3, now with $X^{23}\le L<6X^{23}$, gives three distinct primes avoiding the factors of $d$ and summing to $L$. Their product $j$ is less than $216 X^{69}\le X^{75}$ for large $X$. Consequently $dj$ occurs and has state $p^h$. The term $p^h$ itself occurs by Section 1.

As $X$ tends to infinity, we have unboundedly large powers of either 2 or 3 among the terms. For one fixed such prime $p$, infinitely many of its powers occur. Hence state $p$ recurs infinitely often and all its multiples occur.

## 6. Propagation to all integers

Fix any prime $q$. Let $F=\{p\}$ if $q^e-p$ is odd and $F=\{p,5\}$ otherwise. The choice is independent of $e\ge1$. For all large $e$, the odd integer $q^e-\sum_{f\in F}f$ is a sum of three distinct primes outside $F$, by the same counting argument. Multiply these three primes by $\prod_{f\in F}f$. This is a multiple of $p$, so it occurs. Its state is $q^e$. Hence the term $q^e$ occurs. There are infinitely many such powers, so state $q$ recurs infinitely often. All positive multiples of every prime occur. Together with injectivity and the lower bound two, this proves the theorem.
