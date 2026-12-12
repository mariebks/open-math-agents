# A permutation from sums of distinct prime divisors

[Scott R. Shannon’s sequence A365059](https://oeis.org/A365059/internal) starts at $a_1=2$. Write $s(m)$ for the sum of the distinct primes dividing a positive integer $m$, with $s(1)=0$. Given $a_1,\ldots,a_i$, take $a_{i+1}$ to be the least positive multiple of $s(a_i)$ missing from this list.

**Theorem.** Every integer at least two occurs exactly once.

The [Lean proof](https://github.com/mariebks/open-math-agents/blob/df9f40dde9e1160733c7b14eee1e88f543226c33/research/oeis-a365059/Permutation.lean) checks this statement using finite sums and elementary estimates for primes. Sudharsan Rajendiran formalized the [problem](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a365059.lean). I use the block and recurrence observations in [the earlier reduction](https://github.com/jh005479-sudo/open-math-agents/blob/fac8d1ebd734f292dab874974d913aa83b33b4d6/reductions/oeis-a365059.R1.lean) and a suggestion to pair multipliers from [the desk notes](https://lefttosolve.com/p/oeis-a365059).

The proof exploits two ways to create a long list of multiples of a single number. Greediness supplies the first list. To get the next one, we find many terms in the first list with *exactly the same* sum of prime divisors. We choose this common sum to be a difference of squares. Its factorization keeps its own sum of prime divisors under control. Repeating the construction eventually gives enough freedom to hit powers of any fixed prime.

## 1. Greediness

Write $d_i=s(a_i)$ and $a_{i+1}=d_i k_i$. Call $d_i$ the state and $k_i$ the multiplier. A finite initial segment leaves infinitely many positive multiples available. Induction shows that all terms and states are at least two. Terms are distinct by construction.

Write $B(d,K)$ when all of $d,2d,\ldots,Kd$ occur, in any order.

* If $k_i>K$, then $B(d_i,K)$ holds by time $i$.
* If the state $d$ occurs at least $K$ times, then $B(d,K)$ holds. Indeed, if some $jd$ with $1\le j\le K$ never occurred, all $K$ successors would be distinct elements of the set of $j-1$ smaller positive multiples.

In particular, a state always occurs somewhere as a term. If every prime occurs infinitely often as a state, every integer at least two occurs as a term.

We use
$$
s(uv)\le s(u)+s(v),\qquad s(u)\le u,\qquad
s(u)\le u/2+2\quad(u\text{ composite}).
$$
The first inequality follows from the union of prime supports, with equality for coprime arguments. For the other two, induct on $u$. In the composite case write $u=vw$ with both factors at least two. Then $s(u)\le v+w\le u/2+2\le u$.

## 2. A bound at the first large multiplier

**Lemma 1.** For every positive integer $K$, some $d\ll K^{9/8}$ satisfies $B(d,K)$. The implied constant is absolute.

Consider a finite prefix in which every multiplier used is at most $K$. Give a state $d$ potential
$$
W(d)=
\begin{cases}
2(d+2)^{16} & d,\ d+2 \text{ both prime},\\
2d^{16} & d\text{ prime},\ d+2\text{ composite},\\
d^{16} & d\text{ composite}.
\end{cases}
$$

A transition from a composite $d>10000K$ cannot increase the potential. The next state is at most $d/2+2+K$, and even after adding two this is at most $2d/3$.

Suppose a transition from a prime $p>10000K$ with multiplier $k$ increases the potential. Its new state is $p+s(k)$ because $k<p$. The increase is at most $0.02p^{16}$, since
$$
(p+K+2)^{16}\le (1+3/10000)^{16}p^{16}<1.01p^{16}.
$$
Also $k\ge3$. For $k=1$ the state is unchanged. For $k=2$ the new state is $p+2$. If it is prime, $p+4$ is divisible by three, so $W(p+2)=W(p)$. Otherwise the displayed bound rules out an increase.

Each such increase can be charged to a large decrease. Set
$$
t=3\left\lfloor\frac{k-3}{9}\right\rfloor+1.
$$
Both $t$ and $3t$ are at most $k$. Since $3\nmid t$, the sums $s(t)$ and $s(3t)$ differ by three. Choose $j$ from this pair so that $s(j)$ is odd. Greediness ensures that $pj$ occurs in the prefix ending with $pk$. It cannot be the initial term. The state immediately before $pj$ is a multiple of $p$, since the multiplier used to produce $pj$ is at most $K<p$. This state has potential at least $2p^{16}$. At $pj$ the new state $p+s(j)$ is even and greater than two. Its potential is at most $1.01p^{16}$.

At most nine increases can be charged to this decrease. The term $pj$ determines $p$ uniquely since $j\le K<p$ and every prime under consideration exceeds $K$. It then determines $j$, hence $t$ by reduction modulo three, and hence a group of nine possible values of $k$. For fixed $p,k$ the term $pk$ occurs only once. Since $9\cdot0.02<0.99$, all increases from states above $10000K$ are covered.

The remaining transitions end in distinct terms at most $10000K^2$. Each ends in a state at most $10001K$, so the sum of their positive gains is $O(K^{18})$. Telescoping gives $d_{\rm final}^{16}\le W(d_{\rm final})\ll K^{18}$.

If no multiplier exceeded $K$, this would bound every state, hence every term, contradicting distinctness. Apply the prefix bound just before the first multiplier greater than $K$, then use Section 1. This proves Lemma 1.

## 3. Prescribing a sum of distinct primes

**Lemma 2.** For all sufficiently large integers $m$ and every set $F$ of at most $2^m$ forbidden primes, there is a set $S$ of at most $m^{10}$ primes outside $F$, each at most $2^{12m}$, whose subset sums contain every integer in
$$
[b,b+2^{12m}]\quad\text{for some }0\le b\le 2^{10m}.
$$
Every product of a subset of $S$ costs at most $2^{12m^{11}}$.

Here and below, intervals of sums consist of integers. We need only the elementary estimate
$$
\pi(2^v)\ge 2^v/v-1,\qquad v\ge3.
$$
Indeed, for $z=2^v$ the power of each prime dividing $\binom z{z/2}$ is at most $z$, by the factorial valuation formula. Also $\binom z{z/2}\ge 2^z/z$, for example by summing the binomial coefficients and using the deficit of the two endpoints relative to the maximum. Thus $2^z\le z^{\pi(z)+1}$.

Put $B=m^3$ and $Z=2^{8m}$. At every scale $3m\le v\le12m$, even after excluding any $4\cdot 2^m$ primes, there are more than $2\cdot 2^v/B$ primes up to $2^v$. In particular, this holds after deleting $F$ and any further $m^{10}$ primes.

**Pairs.** For any integer $a\ge1$ with $Ba\le Z$, two remaining primes up to $Z$ have difference $at$ for some $1\le t\le B$. Give a prime $p$ the two labels
$$
\left(\left\lfloor p/(Ba)\right\rfloor,\ p\bmod a\right).
$$
There are at most $(Z/(Ba)+1)a\le2Z/B$ choices. Two primes with the same labels give the claim.

Some gap $1\le g\le B$ can still be found after *any* further deletion of at most $2B$ primes from the supply outside $F$. Otherwise choose a blocking set for each of the $B$ gaps and delete their union. This removes at most $2B^2\le m^{10}$ primes and contradicts the pair assertion at $a=1$. Take $B$ disjoint pairs of gap $g$ and choose one prime per pair. Their sums cover a progression $b_0+g[0,B]$.

If sums already cover $c+g[0,L]$, adjoining a fresh pair of gap $gt$ with $1\le t\le L+1$ gives a progression of length parameter $L+t$ with a translated base. The two index intervals overlap or touch. At stage $j=0,\ldots,5m-1$ use $B$ fresh pairs from the pair assertion with $a=g2^j$. This is available since $B^2 2^{5m}\le Z$. Each gap in units of $g$ lies between $2^j$ and $B2^j$. Starting with length parameter at least $B2^j$, we reach at least $B2^{j+1}$. The resulting progression has length parameter at least $B2^{5m}$ and base $c\le m^{10}Z\le 2^{9m}$.

**From a progression to an interval.** Choose $g$ unused allowed primes greater than $g$ and at most $2^{3m}$, all with the same residue modulo $g$. There are more than $g^2$ eligible primes, and the chosen residue is a unit modulo $g$. Sums of prefixes of length $0,\ldots,g-1$ represent every residue and cost at most $g2^{3m}$ in sum. Set $b=c+g2^{3m}\le2^{10m}$. For each $y\in[b,b+2^{4m}]$ subtract an appropriate prefix sum to obtain a number congruent to $c$ modulo $g$ and lying between $c$ and $c+gB2^{5m}$. Hence every such $y$ is a subset sum.

To extend $[b,b+2^v]$ to $[b,b+2^{v+1}]$, use $B$ further primes between $2^v/B$ and $2^v$. They are available by the same prime count. Each new prime translates the existing interval by at most its length, and the total translation is at least $2^v$. Repeat for $4m\le v<12m$. Throughout, the total number of primes used is at most
$$
(5m+1)2B+B+8mB\le m^{10}.
$$
The product bound follows immediately. This proves Lemma 2.

## 4. A finite Fourier estimate

Take a large integer $n$ and write
$$
x=2^n,\quad Y=x^{400},\quad R=x^{251},\quad L=4x^{149},
\qquad H=n^{60},\quad T=n^{16},\quad E=n^6.
$$
Choose an integer $a$ between $R$ and $2R$, and put
$$
f(i)=2ai+i^2,\qquad D=2a+L,\qquad N=f(L)=LD.
$$
Then $8Y\le N\le20Y$.

**Lemma 3.** Let $P,Q$ be sets of positive integers at most $Y$, each of cardinality at least $Y/n^2$. For every integer $3Y\le y\le5Y$ there are at least $Lx^{395}$ representations
$$
f(i)+p+q+u=y,\qquad
0\le i<L,\quad p\in P,\quad q\in Q,\quad 0\le u<H.
$$

Write $e(t)=\exp(2\pi\mathrm{i}t)$ and define
$$
A(\theta)=\sum_{i=0}^{L-1}e(\theta f(i)),\qquad
U(\theta)=\sum_{u=0}^{H-1}e(\theta u).
$$
We claim that for $1\le k<N$,
$$
|A(k/N)U(k/N)|\le LH/E. \tag{1}
$$
Conjugation reduces this to $\theta=k/N\in(0,1/2]$. For $0<t\le1/2$ we use $|1-e(t)|\ge t$, hence geometric sums with increment $t$ have modulus at most $2/t$.

**High frequencies.** If $8\theta T\ge1$, then $|U(\theta)|\le16T\le H/E$, as required.

**Low frequencies.** If $2\theta D\le1$, put $w_i=e(\theta f(i))$. As $w_L=w_0$, we have
$$
(e(\theta D)-1) A(\theta)
=\sum_{i=0}^{L-1}(e(\theta D)w_i-w_{i+1}).
$$
The successive increments $2a+2i+1$ differ from $D$ by at most $L$. Each summand has modulus at most $16\theta L$ by the elementary Lipschitz bound for $e$. Thus $|A(\theta)|\le16L^2/D\le L/E$.

**Middle frequencies.** In the remaining range put $h=\lceil T/(\theta L)\rceil$. We have
$$
T\le\theta hL,\qquad 4\theta h T\le1,\qquad 4EhT\le L.
$$
Indeed $\theta hT\le T^2/L+\theta T$ and $hT\le 2DT^2/L+T$. Use $8T^2\le L$, $8ET\le L$ and $16EDT^2\le L^2$. All these inequalities hold uniformly for large $n$ since $L^2/D$ is bounded below by a constant times $x^{47}$.

For $0\le i<L$ put $V_i=\sum_{j=0}^{T-1} w_{i+jh}$, extending the same quadratic formula for $w_i$ to all indices. Translating the summation interval by $jh$ changes the sum by at most $2jh$, so
$$
\left|TA(\theta)-\sum_{i=0}^{L-1}V_i\right|\le hT^2.
$$
Expand $\sum_i|V_i|^2$. The diagonal contributes $LT$. For two distinct shifts the phase difference is linear in $i$ with absolute increment $2\theta h|j-j'|$ between $2T/L$ and $1/2$. Each off-diagonal sum has modulus at most $L/T$. This gives $\sum_i|V_i|^2\le2LT$. Cauchy–Schwarz yields
$$
|A(\theta)|\le L\sqrt{2/T}+hT\le L/E
$$
by $8E^2\le T$ and the shift bound. This proves (1).

**Counting.** We can count modulo $N$ since $f(i)<N$, $p+q+u<3Y\le y$ and $y<N$. A congruence in the stated ranges is an equality. For a set $P$ write $P_k=\sum_{p\in P}e(kp/N)$ and define $Q_k$ in the same way. By character orthogonality the number of representations is
$$
\frac1N\sum_{k=0}^{N-1}e(-ky/N)A(k/N)U(k/N)P_kQ_k.
$$
The zero term is $LH|P||Q|/N$. Since all elements in each set are distinct modulo $N$, orthogonality also gives $\sum_k |P_k|^2=N|P|$, and likewise for $Q$. By (1) the remaining terms have total modulus at most
$$
\frac{LH}{EN}\sum_k(|P_k|^2+|Q_k|^2)
=\frac{LH}E(|P|+|Q|).
$$
The ratio to the main term is at most $40n^2/E$, less than $1/2$ for large $n$. Half the main term is at least $LHY/(40n^4)\ge Lx^{395}$. This proves Lemma 3.

The important point is that this estimate needs only the sizes of the two sets. When we take them to consist of primes, we will need no bound for an exponential sum over primes.

## 5. Making many states coincide

Continue to write $x=2^n$. Call the following assertion $\mathcal L(n,r)$, for nonnegative integers $r\le n^{14}$. There exists a positive $d$ with
$$
d\le x^{2100},\qquad s(d)\le x^{1000},\qquad B(d,x^{880+10r}).
$$

**Lemma 4.** Uniformly for all sufficiently large $n$ and $0\le r\le n^{14}$, $\mathcal L(n,r)$ implies the existence of a positive $d'$ with
$$
d'\le x^{1001},\qquad s(d')\le x^{501},\qquad B(d',x^{458+9r}).
$$

Fix $d$ as in $\mathcal L(n,r)$, put $A=s(d)$, and use the scales of Section 4. We will build many distinct integers $j\le x^{880+10r}$ for which $s(dj)$ is the same integer $d'$.

**Small adjustments.** Use Lemma 2 with the prime divisors of $d$ forbidden and
$$
m=8(\lfloor\log_2 n\rfloor+1).
$$
There are at most $2100n$ forbidden primes. For large $n$ we have $2100n\le 2^m$, $H\le 2^{12m}$ and $12m^{11}\le n$. We get a set $S$ and $b\le x$. For each $0\le u<H$ fix a subset of $S$ with sum $b+u$. Write $c(u)$ for its product. Then $c(u)\le x$.

**Extra primes.** Take a set $U$ of primes up to $x^{10}$ and two sets $P,Q$ of primes up to $Y$, disjoint from one another, from $S$, and from the prime divisors of $d$. We can ensure
$$
|U|\ge x^{10}/n^2,\qquad |P|,|Q|\ge Y/n^2.
$$
Indeed, apply the prime count of Section 3 first at $v=10n$ and then at $v=400n$, removing the forbidden sets and dividing the latter supply into two parts. Let $\mathcal J$ be all $(r+7)$-element subsets of $U$. Since $|U|\ge (r+7)(x^9+1)$ for large $n$,
$$
|\mathcal J|\ge x^{9(r+7)}.
$$
This follows by counting ordered choices without replacement and dividing by $(r+7)!$. Every $J\in\mathcal J$ has sum $\sigma(J)\le (r+7)x^{10}\le Y$.

**Choosing the squares.** Set
$$
M=\left\lfloor\sqrt{A+b+R^2+4Y}\right\rfloor+1,\qquad
a=\left\lfloor\sqrt{M^2-A-b-4Y}\right\rfloor,\qquad
C=M^2-A-b-a^2.
$$
We have $M\le 2x^{500}$. The first rounding raises the squared quantity by at most $2M$, which is smaller than $R^2$ for large $n$. Hence $R\le a\le 2R$. The second rounding leaves $4Y\le C\le4Y+2a\le5Y$.

For each $J\in\mathcal J$, apply Lemma 3 with $y=C-\sigma(J)$. Summing the resulting counts and choosing a single index $i<L$, we obtain at least
$$
x^{395}|\mathcal J|\ge x^{458+9r}
$$
tuples $(J,p,q,u)$ satisfying
$$
f(i)+\sigma(J)+p+q+u=C.
$$
For each tuple form
$$
j=\left(\prod_{\ell\in J}\ell\right)pq\,c(u).
$$
The four prime supports are disjoint and avoid $d$. They also identify the tuple uniquely. Indeed $j$ recovers $J,p,q$ by unique factorization and then $u$ by the sum equation. Each product is at most
$$
x^{10(r+7)+800+1}\le x^{880+10r}.
$$
So all $dj$ occur. At those distinct terms the common state is
$$
d'=s(dj)=A+b+C-f(i)=M^2-(a+i)^2.
$$

This number is positive by its construction as a sum. Its two positive factors $M-(a+i)$ and $M+(a+i)$ add up to $2M$. Consequently $s(d')\le2M\le x^{501}$ and $d'\le M^2\le x^{1001}$. Section 1 gives the asserted block, proving Lemma 4.

## 6. Iteration and completion

We prove $\mathcal L(n,r)$ by induction on $r$, simultaneously for all $n$ above a fixed threshold with $r\le n^{14}$. The threshold is chosen large enough for the preceding uniform estimates.

For $r=0$, apply Lemma 1 to $K=x^{880}$. Then $d\ll x^{990}$, which is sufficient even for the stronger bound on $s(d)$.

For the step to $r+1$ at scale $n$, use the inductive hypothesis at the **larger** scale $k=\lfloor199n/100\rfloor$. This is valid since $r\le k^{14}$. Apply Lemma 4 there. The resulting block works at scale $n$, because $1.98n\le k\le1.99n$ and
$$
1001(1.99)<2100,\quad 501(1.99)<1000,\quad
(458+9r)(1.98)\ge 890+10r.
$$
This proves the induction without any dependence of the threshold on $r$.

Finally set $r=n^{14}$ and $m=2100n$. We obtain $d\le 2^m$ and
$$
B(d,2^{12m^{11}}),
$$
since $12(2100n)^{11}\le n(880+10n^{14})$ for sufficiently large $n$. Apply Lemma 2 again with the primes dividing $d$ forbidden. For every integer $2^{11m}\le y\le2^{12m}$, the difference $y-s(d)-b$ lies in $[0,2^{12m}]$. Some subset has sum $y-s(d)$. Its product $j$ satisfies $j\le 2^{12m^{11}}$, so $dj$ occurs and has state $y$. By Section 1, $y$ itself occurs as a term.

Fix a prime $q$. For every sufficiently large $n$, $q\le 2^m$. The largest power of $q$ at most $2^{12m}$ exceeds $2^{11m}$, since multiplying it by $q$ would exceed $2^{12m}$. Such powers occur as terms and are unbounded as $n$ grows. At each the state is $q$. Thus every prime recurs infinitely often as a state. Section 1 now proves the theorem.

## Guide to the formal proof

The [Lean file](https://github.com/mariebks/open-math-agents/blob/df9f40dde9e1160733c7b14eee1e88f543226c33/research/oeis-a365059/Permutation.lean) uses zero-based time internally. Its term at time $i$ is $a_{i+1}$. The bridge to the stated indexing is `Shannon.v_eq`.

| Argument | Main declarations in the namespace `Shannon` |
| --- | --- |
| Greedy blocks and recurrence | `block_of_hits`, `covers` |
| Potential and bounded first block | `charged`, `high_cost`, `state_bound`, `first_block` |
| Prime subset sums | `binary_primes`, `amplify_strip`, `digit_interval` |
| Fourier bounds and count | `wave_low`, `wave_middle`, `smooth_bound`, `mode_energy`, `many_reps` |
| Coinciding states | `select_many`, `encode_injective`, `encoded_term`, `compress_level` |
| Scale induction and prime recurrence | `next_level_renormalize`, `terminal_prime`, `permutation_of_compression`, `permutation` |
