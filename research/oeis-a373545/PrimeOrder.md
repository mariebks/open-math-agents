# Prime order and the exact range of A373545

In [Scott R. Shannon's sequence](https://oeis.org/A373545), start with 1 and 2. After an odd term greater than 1 choose the least unused positive integer that shares a nontrivial factor with it. After an even term choose the least unused positive integer coprime to it.

**Theorem.** The sequence takes every positive integer once, with the sole exceptions of $2^k$ for $k\ge 2$. Each prime occurs before any of its larger multiples. The primes occur in strictly increasing order and each odd prime $p$ is followed immediately by $2p$.

The argument allows consecutive odd terms. The additional conjecture of Michael De Vlieger that each odd prime occupies an odd *index* remains open here.

## The first multiple

Fix an odd prime $p$. Before its first multiple appears, $p$ is an eligible choice after any even term. In particular, if the successor of an even term is strictly before that first multiple, the successor is odd and belongs to $3,5,\ldots,p-2$.

Suppose the first multiple $y$ of $p$ follows an odd term $x$. Pick a prime $q$ common to $x$ and $y$. We have $q\ne p$ by the definition of $y$, so $y\ge pq$. By the least-choice rule applied to $x$, every one of the numbers

$$2q,4q,\ldots,(p-1)q$$

has already appeared. All are even, so all occur strictly before $x$. Their successors are distinct odd numbers from $3$ to $p-2$. This puts $(p-1)/2$ distinct values in only $(p-3)/2$ places.

Thus a first multiple follows an even term and must be $p$ itself. The same argument makes the smaller primes unavoidable before $p$. Indeed, any absent smaller odd prime would still be coprime to the even term preceding $p$ and would have been preferred. Since $2p$ is unused when $p$ is chosen, it comes next.

## Occurrence and coverage

Each choice exists, for example by taking a sufficiently large multiple of the preceding odd term or a sufficiently large prime after an even term. Terms never repeat and therefore eventually exceed any fixed bound.

There are infinitely many even terms. This fact is also proved in the [earlier R1 by @Air-crypto](https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L200-L238). To see it directly, suppose all even terms are at most $B$ and take three consecutive terms beyond $B(B+1)$. If the first two share a prime $q$ with $2q\le B$, the unused $2q(B+1)$ was a smaller eligible choice for the second term. If $2q>B$, then $2q$ itself was eligible. The second term, odd and divisible by $q$, would have to be $q$, forcing the third term to be $2q$. Both alternatives give contradictions.

An odd prime with no multiple in the sequence would bound the successors of infinitely many even terms. Hence all primes occur. Now take any odd $m>1$. An arbitrarily late pair $p,2p$ with $p>m$ gives a predecessor $2p$ coprime to $m$. If $m$ never occurred, the successor of $2p$ would be at most $m$, again impossible. Finally, for any positive $m$ divisible by an odd prime $q$, arbitrarily late odd multiples of $q$ make $m$ eligible unless it has already occurred. This proves coverage. No power of two above 2 can follow an even term, nor can it share an odd prime with an odd predecessor.

## Formal verification

[Coverage.lean](Coverage.lean) uses the exact sequence definitions in [Sudharsan Rajendiran's statement](https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/statements/oeis-a373545.lean). It credits the preliminary lemmas and existing occurrence and doubling argument from R1. The counting proof begins at `PrimeOrder.no_new_factor`. The statements about the original indices are `PrimeOrder.primes_sorted`, `PrimeOrder.range_exact` and `PrimeOrder.pairs`.

Checked with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, strict implicits, axiom checks and kernel replay. Source SHA-256 `b0d31ead5c0f9a612dbf9758a937ffc8a576df68d14bdb778060ba95fd89fafa`.
