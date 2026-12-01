# An upper bound for the iterated sum of divisors, OEIS A007497

Let $a_1=2$ and $a_{n+1}=\sigma(a_n)$, where $\sigma(m)$ is the sum of the positive divisors of $m$. For every integer $n\ge2$,

$$\frac{a_{n+1}}{a_n}<2\log n.$$

This proves the upper inequality proposed by Benoit Cloitre in 2003. The accompanying lower inequality and the later divisibility conjecture remain open. [OEIS A007497](https://oeis.org/A007497)

## Proof

Write $R(v)=1.782v+0.649/v$. Robin’s unconditional Theorem 2 gives $\sigma(m)/m\le e^\gamma\log\log m+0.6483/\log\log m$ for $m\ge3$. In particular, $\sigma(m)/m\le R(\log\log m)$ for $m\ge1000$. The finite checker verifies $e^\gamma<1.782$ using $\gamma\le H_{10000}-\log 10000$. The function $R$ is increasing on $[1,\infty)$, since $R'(v)=1.782-0.649/v^2>0$ there. The distinct divisors $1,m$ show $\sigma(m)\ge m+1$ for $m\ge2$, so $a_n\ge n+1$. The bound is Theorem 2 of G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. 63 (1984), 187–213. It also appears as equation (1.3) in Christian Axler’s paper. [A new upper bound for the sum of divisors function](https://doi.org/10.1017/S0004972717000624)

Direct integer verification establishes the inequality for $2\le n<1000$ and gives $\log a_{1000}<2058$. For $x\ge1000$ set

$$ E(x)=2058+(x-1000)\log(2\log x). $$

If $n\ge1000$ were the first failure, all earlier ratios from index 1000 onwards would be smaller than $2\log n$. Summing their logarithms gives $\log a_n\le E(n)$, including the case $n=1000$. Since $a_n\ge n+1$, we have $\log\log a_n>1$. Monotonicity now gives $a_{n+1}/a_n\le R(\log E(n))$. It suffices to show $R(\log E(n))<2\log n$.

For $1000\le n<32768$ the included integer verifier checks that inequality directly with outward-rounded logarithms. Throughout this interval the verified margin exceeds $0.006$.

For $n\ge32768$ write $s=\log n\ge10$ and $t=\log(2s)$. Then $t\ge\log 9>2.058$, so $n\le E(n)\le nt$. Using $\log z\le z-1$, we have $\log(2s)=\log20+\log(s/10)\le3s/10$. Hence

$$ \log t\le\log3+\log(s/10)\le1.1+s/10-1\le s/9. $$

It follows that $s\le\log E(n)\le 10s/9$. Consequently

$$R(\log E(n))\le 1.782\,(10s/9)+0.649/10 = 1.98s+0.0649<2s.$$

This contradicts a first failure at any index.

## Reproduction and verification scope

Run `python3 verify.py` from this directory with ordinary Python 3.8 or newer. The verifier uses the standard library and integer arithmetic. All filenames are resolved relative to the script. The prime data serve as hints. The verifier proves their primality from trial division and Lucas certificates, starts from the integer 2, completely factors each current iterate using the certified primes, and constructs the next integer by the prime-power divisor-sum formula. The numerical proof therefore runs independently of the OEIS table. The table supplied candidate factors during discovery. [Published table](https://oeis.org/A007497/b007497.txt)

For a Lucas certificate of a candidate $p$, the verifier checks the complete prime factorization of $p-1$, $a^{p-1}=1\pmod p$, and $\gcd(a^{(p-1)/q}-1,p)=1$ for each prime divisor $q$ of $p-1$. For every prime divisor $r$ of $p$, the order of $a$ modulo $r$ must then be $p-1$, giving $p-1\le r-1$ and therefore $r=p$.

The logarithm routine separates a power of two and expands $\log(u)=2\operatorname{atanh}((u-1)/(u+1))$ on $1\le u\le2$. It bounds the first 16 terms using directed integer rounding, and bounds the positive remainder by a geometric series. The rounding scale is $2^{-48}$.

`Upper.lean` imports the project’s actual A007497 statement. Lean 4.33.1 verifies that the rounded Robin bound and the specified finite checks imply the strict upper inequality at every index. Its axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. Robin’s theorem is supplied by the published proof, and `verify.py` supplies the finite checks. The Lean file exposes those two inputs as hypotheses.


`Bridge.lean` independently proves the finite analytic inequality at every integer from 1,000 to 32,767 in the Lean kernel. It covers the interval with 163 consecutive blocks. For a positive rational `m/d`, comparisons between `m^2048` and `2^k d^2048` enclose its logarithm using Mathlib’s bounds on `log 2`. Lean checks the exact integer comparisons, the monotonic bounds within each block and the coverage of the whole interval. This file only imports Mathlib. Its axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.
