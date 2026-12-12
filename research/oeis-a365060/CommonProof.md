# Why the common-factor sequence A365060 is a permutation

[Scott R. Shannon's sequence](https://oeis.org/A365060) starts with $2,4,6,5,10,7,14,3,9,\ldots$. Let $s(n)$ be the sum of the distinct prime divisors of $n$. Starting from $a_1=2$, always choose the least unused **positive** integer $a_{i+1}$ with $\gcd(a_{i+1},s(a_i))>1$.

**Theorem.** Each integer at least two occurs exactly once.

The [Lean proof](https://github.com/mariebks/open-math-agents/blob/0c7d20a8b05d2a644a527d79023af5b683414e9c/research/oeis-a365060/CommonPermutation.lean) uses the formalization by Sudharsan Rajendiran with the positivity condition restored, as identified in [review 111612](https://github.com/lefttosolve2/open-math-agents/issues/111612). This also gives a direct check that $a_2=4$. The earlier formalization admitted $0$, which would make $a_2=0$.

## 1. Long blocks of multiples

There are always new candidates, since every multiple of $s(a_i)$ works apart from those already used. All terms are at least two and pairwise distinct. For every step, choose a prime $p_i$ dividing both $s(a_i)$ and $a_{i+1}$, and write $a_{i+1}=p_i k_i$. We show that the cofactors $k_i$ are unbounded. Greediness then implies that for each $K$ there is some prime $p$ such that **all** $p,2p,\ldots,Kp$ occur, in any order.

Suppose to the contrary that $k_i\le K$ always. Since $s(uv)\le s(u)+s(v)$ and $s(v)\le v$, we have
$$
p_{i+1}\le s(p_i k_i)\le p_i+K.
$$
Here the first inequality for $s$ comes from the union of prime supports. For the second, the sum of the distinct prime divisors is at most their product if there is at least one, and the empty sum is zero.

To handle a possible transition between twin primes, use
$$
W(p)=
\begin{cases}
p+2 & p+2\text{ prime},\\
p & \text{otherwise}.
\end{cases}
$$
Every increase in $W$ is at most $K+2$. If $p=p_i\ge6$ and $k_i=1$, the prime stays the same. If $k_i=2$, the new prime divides $p+2$. A proper divisor is at most $(p+2)/2$, so its potential is at most $p$. In the other case $p+2$ is prime and $p+4$ is divisible by three, so $W(p+2)=W(p)$.

Consider any increase with $p_i=p>2(K+1)(K+2)+8$. Then $k_i\ge3$. By the time $pk_i$ is selected, the term $3p$ has occurred. Write $a_{t+1}=3p$ with $t\le i$. Since $k_t\le K<p$, necessarily $p_t=p$. But $p_{t+1}$ divides $s(3p)=p+3$, an even number greater than two, so
$$
W(p_t)-W(p_{t+1})\ \ge\ p-(p+3)/2-2\ >\ (K+1)(K+2).
$$

Charge the increase at $i$ to this decrease at $t$. For fixed $t$ the prime $p_t$ is fixed, and the multiplier $k_i$ identifies $a_{i+1}$, hence $i$. There are at most $K$ charges to $t$. In every prefix the decreases therefore cover all increases from primes above the threshold. Only finitely many other steps are possible, because they lead to distinct terms bounded by $K$ times the threshold. Telescoping bounds $W(p_i)$ uniformly, hence also $a_{i+1}\le Kp_i$. This contradicts distinctness.

## 2. Every prime divides the sum arbitrarily late

Fix a prime $q$ and an arbitrary positive bound $B$. Take a set $V$ of $q^2+3$ distinct primes greater than $B+q$. Take $K$ as large as the product of all members of $V$, and choose $p$ with the block of Section 1.

Remove $p$ from $V$ if present and reserve one remaining prime $r$. More than $q^2$ primes remain. At least $q$ have a common residue modulo $q$, necessarily nonzero. In any ordering of these $q$ primes, the sums of prefixes of lengths $0$ through $q-1$ give all residues modulo $q$. Choose a prefix $T$ whose sum is congruent to $-p-r$.

Set $j=r\prod_{u\in T}u$. Then $1\le j\le K$, so $pj$ is a term. It is greater than $B$ and
$$
s(pj)=p+r+\sum_{u\in T}u\equiv0\pmod q.
$$
Thus there are infinitely many indices $i$ with $q\mid s(a_i)$.

If a positive multiple $m$ of $q$ never occurred, it would be eligible at every such index. This would force infinitely many distinct successors below $m$, which is impossible. Every integer at least two has a prime divisor, completing the proof.

## Verification

The [standalone source](https://github.com/mariebks/open-math-agents/blob/0c7d20a8b05d2a644a527d79023af5b683414e9c/research/oeis-a365060/CommonPermutation.lean) contains the complete formal argument. In the namespace `ShannonCommon`, the key lemmas are `charged`, `large_block`, `prime_return`, `all_multiples`, `a_two` and `permutation`. All 21 listed declarations passed axiom checks in Lean 4.33.1, followed by kernel replay. This independent result concerns the corrected OEIS statement. The catalogue still records the refutation of its earlier version.
