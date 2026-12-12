# A permutation theorem for A370047

The sequence [A370047](https://oeis.org/A370047) was proposed by Scott R. Shannon.
Write $S(x)$ for the sum of the prime factors of $x$ **with** multiplicities,
with $S(1)=0$. Begin with $1,2$. After $x$, append the least unused positive $y$ for which

$$
\gcd(x,y)>1,\qquad \gcd(S(x),S(y))>1.
$$

**Theorem.** Every positive integer occurs exactly once.

The proof below uses two published theorems on primes. The accompanying Lean
file proves the entire implication from two explicit consequences of those theorems.
The two analytic inputs themselves remain unformalized in that file.

## 1. Representing an integer as a sum of primes with small product

We will use the following two estimates, for all sufficiently large integers $m$.

1. For every integer $m^{30}\le n<(m+1)^{30}$ there are at least $m^{15}$
   integers $4\le r\le m^{16}$ with $n-r$ prime.
2. With $g(p)$ denoting the prime after $p$,
   $\sum_{p\le m^{16}} (g(p)-p)^2 < m^{21}$, summing over primes.

For the first, take $X=n-m^{16}$. The final displayed estimate on the
[last page of Baker, Harman and Pintz, *The difference between consecutive primes, II*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)
gives $\gg X^{0.525}/\log X$ primes between $X$ and $X+X^{0.525}$.
Uniformly in the specified range of $n$, we have $X\sim m^{30}$.
The interval ends before $n-4$, and the lower bound has order
$m^{15.75}/\log m$, which exceeds $m^{15}$ for large $m$.

For the second, use [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/abs/2212.10867).
Her sum up to $x$ is $O_\varepsilon(x^{1.23+\varepsilon})$.
With $\varepsilon=0.02$ and $x=m^{16}$ this is $O(m^{20})$.
The theorem includes the gap starting at the last prime up to $x$.

**Splitting lemma.** For all large $m$ and $m^{30}\le n<(m+1)^{30}$ there exist
primes $p,q$ and an integer $k$ with

$$
n=p+q+k,\qquad q\le m^{16},\qquad 2\le k\le m^6.
$$

For each $r$ in the first estimate, take $q$ to be the largest prime at most $r-2$.
It exists because $r\ge4$. Then $q+2\le r\le g(q)+1$.
If $k=r-q>m^6$, the gap $d=g(q)-q$ is at least $m^6$.
At most $d$ different integers $r$ belong to this gap. Thus charging $m^6$
to each such bad $r$ costs at most $d^2$ per gap. The second estimate shows
there are fewer than $m^{15}$ bad $r$. A good one gives the lemma with $p=n-r$.

**Product lemma.** There is a constant $C$ such that every integer $n\ge2$
has a positive integer $t$ with

$$
S(t)=n,\qquad 2000t\le n^2+C.
$$

Every $n\ge2$ is a sum of twos and threes, so the minimum such product $P(n)$
without the size constraint exists. First take $D\ge1$ large enough that
$P(n)\le Dn^2$ below the threshold for the splitting lemma. Beyond that threshold
apply the lemma and strong induction, using $S(uv)=S(u)+S(v)$ and $k<n$.
This gives

$$
P(n)\le pqP(k)\le Dn\,m^{16}m^{12}\le D n^2/m^2.
$$

In particular $P(n)\le Dn^2$, closing the induction. The stronger displayed bound
gives $2000P(n)\le n^2$ as soon as $m^2\ge2000D$. A fixed $C$ handles the rest.

**Consequence.** For any primes $p,q$ there is a positive even integer $k$ satisfying

$$
2q\mid p+S(k),\qquad 100k\le q^2+C.
$$

Indeed choose $n$ in $[2,2q+2]$ congruent to $-p-2$ modulo $2q$ and use $k=2t$
from the product lemma. Since $n\le3q$, we have $100k=200t\le(9q^2+C)/10$.

## 2. Why a recurring pair suffices

At every step after $x\ge2$ there are arbitrarily large eligible candidates,
since $S(x^e)=eS(x)$. Hence the walk is infinite and injective, and eventually
exceeds each fixed bound. For $d,e\ge2$, call $(d,e)$ a pair of $x$ if
$d\mid x$ and $e\mid S(x)$. A pair recurs if it belongs to arbitrarily large
terms of the walk.

Suppose $(d,e)$ recurs. Every $y\ge2$ with that pair must occur. Otherwise
at an occurrence of the pair sufficiently late for all subsequent terms to
exceed $y$, greediness forces a successor at most $y$. Now for any $D,E\ge2$
the integers $(dD)^{eEj}$, $j\ge1$, have both pairs $(d,e)$ and $(D,E)$.
They must all occur, so $(D,E)$ recurs. Apply this to $(y,S(y))$ for every $y\ge2$.

Assume for a contradiction that no pair recurs. For each bound $B$,
eventually **no term has a pair with both coordinates at most $B$**.
This follows by taking a maximum over finitely many pairs.

## 3. Two cost bounds on a tail

Write $u(x)$ for the least prime factor of $x$ and $b(x)$ for that of $S(x)$.
We use $2\le S(x)\le x$ for $x\ge2$ and $u(x)\le S(x)$. The upper bound
follows by induction from $a+b\le ab$ for $a,b\ge2$.

There is a tail on which every transition $x\to y$ satisfies, with $u=u(x)$ and $b=b(x)$,

$$
C\le S(x),\qquad 100y\le u(b^2+C),\qquad
2\mid S(x)\ \Longrightarrow\ y\le3u.
$$

To see this, choose $B\ge\max(C,2)$ larger than every term having either
the pair $(2,2)$ or $(3,2)$. Work on the tail where $\max(u,b)>B$,
which implies $S(x)>B$. Use the consequence of the product lemma for
$p=u,q=b$. The candidate $u k$ is eligible, has the pair $(2,2)$
and is at least $\max(u,b)$, so has never occurred. This gives the first
cost estimate. When $S(x)$ is even, $b=2$, hence $u>B$ is odd.
Then $3u$ is eligible, has pair $(3,2)$ and is unused, proving the other estimate.

We also need the following strengthening. Let $p$ divide both $x,y$, and
$q$ divide both $S(x),S(y)$, with $p,q$ prime. Put $y=pk$.
If $y$ is composite, then
$$
50y\le u q^2,\qquad 50k\le q^2.
$$
Indeed $100k\le q^2+C$. If $q^2<C$, then $2\le k\le C$ and $q\le C$,
so $y$ would have the forbidden small pair $(k,q)$. Thus $q^2\ge C$
and both inequalities follow.

## 4. The invariant

Choose $M\ge\max(10,C)$ at least as large as the first term of the tail.
Call $x$ controlled when all the following hold.

* $x\le M^3$ and $2S(x)\le M^2$.
* Every prime divisor of $S(x)$ is at most $M$.
* If $S(x)$ is odd, then $u(x)a\le M^2$ for every prime $a\mid x$.

Every $x$ in $[2,M]$ is controlled. We prove that from a controlled term
$x$ on the tail, at least one of the next **two** terms is controlled.
This contradicts eventual escape beyond $M^3$.

Let $x\to y\to z$ be successive terms and choose common primes $p,q$
as above, so $x=pr$, $y=pk$. Since $b(x)\le M$, the basic cost bound gives

$$
50y\le u(x) M^2,\qquad 50k\le M^2.
$$

**Size and sum.** If $S(x)$ is prime, it is at most $M$, as are $p$ and $u(x)$.
Thus $y\le M^3$ and $S(y)=p+S(k)\le M+M^2/50\le M^2/2$.
Otherwise $b(x)^2\le S(x)$, $x$ is composite, and $r\ge2$.
Writing $u=u(x)$, both $p$ and $S(r)$ are at least $u$, so

$$
100y\le 2uS(x)=2u(p+S(r))\le4pS(r).
$$

Hence $k\le S(r)\le r$, $y\le x$ and $S(y)\le S(x)$.

**The odd-sum condition at $y$.** Suppose $S(y)$ is odd. If $k=1$, then
$S(y)=p=q\le M$, and $y=p$ is controlled. If $k$ is prime, one of $p,k$
must be $2$, so every prime factor $a$ of $y$ has $u(y)a\le2S(y)\le M^2$.

It remains to treat composite $k$. If $a\mid y$ is a prime different from $p$,
then $a\mid k$ and $k/a\ge u(y)$, giving $u(y)a\le k\le M^2$.
For $a=p$, the case of even $S(x)$ would imply $pk\le3u\le3p$,
impossible for composite $k$. Thus $up\le M^2$ by the old odd-sum condition.
Now $u(y)^2\le k$, and

$$
(u(y)p)^2\le p^2k=py\le pu M^2\le M^4.
$$

**A new large divisor.** If all prime factors of $S(y)$ are at most $M$,
the preceding paragraphs already show that $y$ is controlled.
Otherwise let $R>M$ be a prime dividing $S(y)$. We have $q\le M<R$,
so $qR\mid S(y)$. In particular neither $S(y)$ nor $y$ is prime.

If $S(x)$ is odd, then $up\le M^2$. The strengthened cost bound gives
$$
50p^2\le50py\le puq^2\le M^2q^2,\qquad 50k\le q^2\le Mq.
$$
Consequently $p\le Mq/2$ and $S(y)\le p+k<Mq$, contradicting $qR\mid S(y)$.

If $S(x)$ is even, then $S(x)\ge C$ and $u>B\ge2$, so $S(x)>2$ and $x$ is composite.
It follows that $y^2\le9u^2\le9x\le9M^3$.
Since $k\ge2$ and $pk=y\le3u\le3p$, we have $u(y)\le3$.
Write $S(y)=Rd$. Then $d\ge2$ and $d^2\le y^2/M^2\le9M$, so $b(y)^2\le9M$.
Applying the cost bound one last time,

$$
100z\le u(y)(b(y)^2+C)\le3(9M+C)\le30M.
$$

This makes $z$ controlled, completing the two-step argument and the proof.

## Credits and scope

Scott R. Shannon posed the conjecture. Sudharsan Rajendiran supplied the Lean
statement used by [LeftToSolve](https://lefttosolve.com/p/oeis-a370047).
An earlier note there by @wzwzwz9394 described a conditional proof using
Baker–Harman–Pintz and Jia. The argument above instead uses the second moment
of prime gaps and gives the explicit recurrence and two-step invariant.
No claim of priority is intended. The recorded formal implication and the
use of published analysis in this written proof are separate results.
