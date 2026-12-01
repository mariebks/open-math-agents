# An upper bound for the iterated sum of divisors, OEIS A007497

Let $a_1=2$ and $a_{n+1}=\sigma(a_n)$, where $\sigma(m)$ is the sum of the positive divisors of $m$. For every integer $n\ge2$,

$$\frac{a_{n+1}}{a_n}<2\log n.$$

This proves the upper inequality proposed by Benoit Cloitre in 2003. The accompanying lower inequality and the later divisibility conjecture remain open in general. The same certificates prove the lower inequality for $2\le n<1000$ and divisibility by 9 for $35\le n\le1000$. [OEIS A007497](https://oeis.org/A007497)

## Proof

Write $R(v)=1.782v+0.649/v$. Robin’s unconditional Theorem 2 gives $\sigma(m)/m\le e^\gamma\log\log m+0.6483/\log\log m$ for $m\ge3$. In particular, $\sigma(m)/m\le R(\log\log m)$ for $m\ge1000$. The Lean proof verifies $e^\gamma<1.782$ using $\gamma<H_{2048}-\log 2048$. The independent integer checker uses $H_{10000}-\log 10000$. The function $R$ is increasing on $[1,\infty)$, since $R'(v)=1.782-0.649/v^2>0$ there. The distinct divisors $1,m$ show $\sigma(m)\ge m+1$ for $m\ge2$, so $a_n\ge n+1$. The bound is Theorem 2 of G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. 63 (1984), 187–213. It also appears as equation (1.3) in Christian Axler’s paper. [A new upper bound for the sum of divisors function](https://doi.org/10.1017/S0004972717000624)

Direct integer verification establishes the inequality for $2\le n<1000$ and gives $\log a_{1000}<2058$. For $x\ge1000$ set

$$ E(x)=2058+(x-1000)\log(2\log x). $$

If $n\ge1000$ were the first failure, all earlier ratios from index 1000 onwards would be smaller than $2\log n$. Summing their logarithms gives $\log a_n\le E(n)$, including the case $n=1000$. Since $a_n\ge n+1$, we have $\log\log a_n>1$. Monotonicity now gives $a_{n+1}/a_n\le R(\log E(n))$. It suffices to show $R(\log E(n))<2\log n$.

For $1000\le n<32768$ the included integer verifier checks that inequality directly with outward-rounded logarithms. Throughout this interval the verified margin exceeds $0.006$.

For $n\ge32768$ write $s=\log n\ge10$ and $t=\log(2s)$. Then $t\ge\log 9>2.058$, so $n\le E(n)\le nt$. Using $\log z\le z-1$, we have $\log(2s)=\log20+\log(s/10)\le3s/10$. Hence

$$ \log t\le\log3+\log(s/10)\le1.1+s/10-1\le s/9. $$

It follows that $s\le\log E(n)\le 10s/9$. Consequently

$$R(\log E(n))\le 1.782\,(10s/9)+0.649/10 = 1.98s+0.0649<2s.$$

This contradicts a first failure at any index.

## A sharper eventual constant

For every $c>e^\gamma$ there is an index $N$ such that $a_{n+1}/a_n<c\log n$ for all $n\ge N$. Indeed, the proved upper inequality gives $\log a_n\le2n\log n$ by induction. Taking another logarithm bounds $\log\log a_n$ by $\log n+\log(2\log n)$. Robin’s correction term stays bounded, and $\log(2\log n)/\log n$ tends to zero. The kernel proof in `Asymptotic.lean` gives the eventual inequality for each $c$.

## Lean verification

The final declaration in `Kernel.lean` proves the upper inequality for every $n\ge2$ from one explicit hypothesis, Robin’s published unconditional divisor-sum estimate. Lean checks the finite orbit, the logarithmic inequalities, the numerical bound on $e^\gamma$, and the passage to all later indices. The final axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.

To replay the proof, use Python 3.8 or newer, Lean 4.33.1 and the project’s pinned formal-conjectures checkout with its Mathlib cache. From this directory in a full checkout of the repository, run

```sh
python3 replay_lean.py --project ../.oma/formal-conjectures \
  --statement ../statements/oeis-a007497.lean
```

The optional `--build DIR` keeps the generated Lean sources and compiled files in an empty directory. The script validates the SHA-256 digest of the original sequence declaration and compiles it in a fresh directory. That project file contains the open conjecture as a placeholder. The axiom audit lists every axiom used by the final theorem.

- `SigmaCert/Arithmetic.lean` proves the soundness of modular exponentiation, Lucas primality certificates and the prime-power formula for each divisor sum.
- `SigmaCert/Orbit.lean` checks successive orbit values, the strict ratio at every index from 2 to 999 and the upper bound for $\log a_{1000}$. The generator supplies 956 small prime proofs, 4,246 Lucas certificates and the factorizations of the first 999 orbit values.
- `SigmaCert/Remaining.lean` reuses these factorizations to check the lower ratio and divisibility by 9 in the stated finite ranges. The generated theorem is `SigmaCert.finiteRemaining`.
- `Bridge.lean` covers all 31,768 integers from 1,000 to 32,767 with 163 consecutive blocks. For a positive rational $m/d$, comparisons between $m^{2048}$ and $2^k d^{2048}$ enclose its logarithm using Mathlib’s bounds on $\log 2$. Lean checks every integer comparison and the coverage of the interval.
- `SigmaCert/Robin.lean` proves $e^\gamma<891/500$. `RobinTransfer.lean` combines this bound with the inequality in Robin’s Theorem 2. `Upper.lean` supplies the induction along the sequence.

### An external Lean theorem with the strict bound above 5,040

The package also provides `upper_of_robin_over_5040`. This route uses the strict bound $\sigma(m)<e^\gamma m\log\log m$ only for $m>5040$. Lean checks that $a_{1000}>5040$ and that the orbit is nondecreasing, so every application is above that cutoff.

The published `ArithSolution.lean` file declares the theorem under the name `robin_inequality`. Its authors provide a separate kernel audit. We checked that the exact theorem type in their public challenge composes with our proof. To reproduce the interface check, add `--external-interface /path/to/ArithChallenge.lean` to the replay command. [External theorem source](https://math.mit.edu/~drew/grh/ArithSolution.lean) · [Exact interface](https://math.mit.edu/~drew/grh/ArithChallenge.lean) · [Published axiom audit](https://math.mit.edu/~drew/grh/arith-audit.log)

With the external proof libraries installed, `--with-external-robin` compiles `WithExternalRobin.lean`, which applies the published theorem to obtain the upper inequality with no hypothesis. The local replay checked the interface and our implication. The external verification report covers the large dependency and its axiom audit. The proof from the 1984 estimate above is independent of this alternative. [External verification report](https://math.mit.edu/~drew/grh/index.html#arithmetic-consequences)

## What the two open assertions require

For a positive integer $m$, write $j$ for the number of its distinct odd prime factors. The elementary estimate

$$\left(\frac{\sigma(m)}{m}\right)^2\le 4(2j+1)$$

implies that any index satisfying the proposed lower bound must have $j>((\log n)^2-16)/32$ distinct odd prime factors in $a_n$. To see the estimate, bound each prime-power ratio by $p/(p-1)$ and allow a factor of 2 for the prime 2. Order the odd primes increasingly. The $i$-th one is at least $2i+1$ for $i\ge1$. Its squared factor is at most $((2i+1)/(2i))^2\le(2i+1)/(2i-1)$. Multiplication telescopes. Lean verifies the estimate and its consequence in `LowerSupport.lean`.

The exact criterion in `Divisibility.lean` tests $9\mid\sigma(m)$ from the prime powers $p^e$ in $m$. Assign each prime power its contribution in the table. The divisor sum is divisible by 9 exactly when the contributions sum to at least 2.

| Residue of $p$ modulo 9 | Contribution |
| --- | --- |
| 0, 3 or 6 | 0 |
| 1, 4 or 7 | 2 if $9\mid e+1$, otherwise 1 if $3\mid e+1$, otherwise 0 |
| 2 or 5 | 0 for even $e$. For odd $e$, 2 if $3\mid e+1$ and 1 otherwise |
| 8 | 0 for even $e$ and 2 for odd $e$ |

For each fixed positive divisor $d$ and bound $B$, there is a multiple $m>B$ of $d$ for which $3\nmid\sigma(m)$. One witness is $m=(d(B+1))^{18}$, since every exponent in its factorization has contribution zero. Thus a proof of eventual divisibility along this particular orbit needs more information than one fixed divisor of the current iterate.

## Independent integer check

Run `python3 verify.py` in this directory with ordinary Python 3.8 or newer. The script uses only the standard library. It starts at 2, proves the supplied primes from trial division and Lucas certificates, completely factors each iterate, and constructs the next integer by the prime-power divisor-sum formula. The published sequence table supplied candidate factors during discovery. [OEIS table](https://oeis.org/A007497/b007497.txt)

For a Lucas certificate of $p$, the verifier checks the complete prime factorization of $p-1$, $a^{p-1}=1\pmod p$, and $\gcd(a^{(p-1)/q}-1,p)=1$ for each prime divisor $q$ of $p-1$. For every prime divisor $r$ of $p$, the order of $a$ modulo $r$ must then be $p-1$, giving $p-1\le r-1$ and hence $r=p$.

The Python logarithm routine separates a power of two and expands $\log(u)=2\operatorname{atanh}((u-1)/(u+1))$ on $1\le u\le2$. It bounds the first 16 terms using directed integer rounding and bounds the positive remainder by a geometric series. The rounding scale is $2^{-48}$.
