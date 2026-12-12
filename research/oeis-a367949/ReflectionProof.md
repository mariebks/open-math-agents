# A greedy walk with square sums of distinct prime factors

*Research draft, 12 December 2026. [Walk.lean](Walk.lean) verifies the greedy and reflection lemmas. [Complete.lean](Complete.lean) verifies the corrected square-completion identity and its prime representation estimate. The formal version needs only the large and polynomial prime ranges. The two Lean files are standalone. The full theorem is proposed here for review.*

## Statement and method

Write $s(t)=\sum_{p\mid t}p$ for the sum over distinct prime divisors of a positive integer. Let $\mathcal S=\{t\ge1:s(t)\text{ is a square}\}$. Starting at 1, take after $x$ the least unused positive $y$ with $x+y\in\mathcal S$.

**Theorem.** This walk visits every positive integer exactly once.

This is the permutation conjecture of Robert Israel in [OEIS A367949](https://oeis.org/A367949). The argument builds on the idea of reflecting an omitted integer in allowed sums, discussed by @thejaytang and @wzwzwz9394 in the [LeftToSolve notes](https://lefttosolve.com/p/oeis-a367949). The two elementary prime lemmas used below come from our [A365059 proof](https://github.com/mariebks/open-math-agents/blob/df9f40dde9e1160733c7b14eee1e88f543226c33/research/oeis-a365059/Permutation.lean). The present argument uses no theorem on ternary Goldbach representations or on primes in short intervals.

The key counting choice is to measure errors at a record of the counting function of the visited set divided by a small power below one. This allows successive reflections to use progressively closer scales. At the last scale even an almost uniform distribution, after averaging over short arithmetic progressions, suffices.

## 1. Reflection and records

There is always a choice because $s(7\cdot2^j)=9$ for $j\ge1$. Denote the visited set by $V$, the successor on it by $f$, and put $A(x)=|V\cap[1,x]|$. The map $f$ is injective. If $m>0$ is omitted, then every sufficiently large $s_0\in\mathcal S$ gives $s_0-m\notin V$. Indeed a visited $s_0-m$ must have successor at most $m$, so there are only finitely many exceptions.

Suppose we take independent positive integer samples $S_i$ from $\mathcal S$ at scales $X_i$, with $cX_i\le S_i\le C X_i$ for $i\ge 1$, and $S_0\le C X_0$ with its minimum tending to infinity, for fixed positive constants. Here and throughout, constants can depend on the fixed design of the samples. Set $r_0=S_0-m$, $r_i=S_i-r_{i-1}$. The number of samples is fixed. The scales increase with each ratio tending to infinity, so all $r_i$ are positive for large parameters. Assume $r_0$ is omitted. If $r_i\in V$ and $r_{i-1}\notin V$, then $f(r_i)\le r_{i-1}\le C X_{i-1}$. Thus for every $k$,

$$
\mathbb P(r_k\in V)\le \sum_{i=1}^k A(CX_{i-1})\,\|\rho_i\|_\infty,\qquad
\rho_i(j)=\mathbb P(r_i=j).
\tag{1}
$$

We construct the samples for every sufficiently large $X=X_k$. They will give, with one fixed $\eta>0$,

$$
\sum_{i=1}^k (X_{i-1}/X)^{1-\eta}\, X\|\rho_i\|_\infty=o(1),
\qquad \rho_k(j)\gg 1/X\quad(X/4\le j\le X).
\tag{2}
$$

We also show $A(x)/x^{1-\eta}$ is unbounded. Take integers $X$ tending to infinity at which this quotient sets a record. Then $A(t)\le A(X)(t/X)^{1-\eta}$ for $1\le t\le X$. Formula (1) gives $o(A(X)/X)$, but the second bound in (2) gives at least a positive constant times $A(X)/X$ since $A(X/4)\le4^{\eta-1}A(X)$. This will prove the theorem.

## 2. Prime supplies and completing a square

We recall two finite lemmas from the A365059 proof, with their hypotheses spelled out. Both are kernel-checked there as `Shannon.digit_interval` and `Shannon.many_reps`.

* For sufficiently large integers $b$, given at most $2^b$ forbidden primes, one can choose at most $b^{10}$ other primes at most $2^{12b}$ whose subset sums cover $[a,a+2^{12b}]$ for some $0\le a\le2^{10b}$.
* Let $l\ge100$, $u\ge l^{100}$ be integers. Set $D=u^{400}$, $R=u^{251}$, and let $R\le h\le2R$. For any two sets $P,Q$ of integers in $[0,D]$ each of size at least $D/l^2$, and every integer $3D\le y\le5D$, there are $i\ge0,\ p\in P,\ q\in Q,\ 0\le v< l^{60}$ satisfying
$$
2hi+i^2+p+q+v=y.
$$

Our elementary prime supply is $\pi(2^j)\ge2^j/j-1$ for $j\ge3$, via the central binomial coefficient. In particular we have $\gg U/\log U$ primes in $[U/(\log U)^2,U]$, by using a dyadic endpoint below $U$ and discarding the smaller integers.

Use a parameter $Y=2^n$, with $n$ a large integer. Suppose a collection of products has a common prime sum $D_0=Y^{1+o(1)}$, with prime supports confined to the following ranges. The large primes are in $[Y/n^3,Y]$, and the other primes are either at most $n^B$ for a fixed $B$, or in $[Y^\gamma/n^3,Y^\gamma]$ with a fixed $0<\gamma<1/10$. There is one common additional multiplier of size $\le Y^3$ supported on new primes which completes the sum to a square. We can also avoid any prescribed $n^{O(1)}$ individual primes.

Indeed take $b$ a sufficiently large constant times $\log n$ in the first lemma. Forbid all primes at most $n^B$ and the prescribed primes. The resulting primes are still below $Y^\gamma/n^3$. Their entire product is at most $2^{12b^{11}}=Y^{o(1)}$, and their subset sums include $[a,a+n^{60}]$. Choose the integer $u$ by $u^{502}\le D_0/2<(u+1)^{502}$, set $D=u^{400}$ and take $h=\lfloor\sqrt{D_0+a-2D}\rfloor$. Then $D=Y^{400/502+o(1)}$ and $u^{251}\le h\le2u^{251}$. We can take disjoint prime pools $P',Q'\subset[D/n^3,D]$, each of size at least $D/n^2$, outside the prescribed primes. Apply the second lemma with $l=n$, $P=D-P'$, $Q=D-Q'$ and

$$
y=2D+n^{60}-1+D_0+a-h^2=4D+o(D).
$$

Indeed $0\le D_0+a-2D-h^2<2h+1=o(D)$. The equation $2hi+i^2+p+q+v=y$ now gives
$$
(h+i)^2=h^2+y-p-q-v=D_0+(a+n^{60}-1-v)+(D-p)+(D-q).
$$
Use a subset for the parenthesized adjustment and the two pool primes. This proves the assertion. In the first draft the signs of the square offset were reversed. The corrected choice of $h$ and $y$ is verified as `Mirror.square_center` and `Mirror.complete_square` in the companion file. There the optional intermediate range $[Y^\gamma/n^3,Y^\gamma]$ is absent. The lower cutoff on the two complementary prime pools in this manuscript takes care of that range.

For small denominators put $J=\lfloor(\log n)^{1/3}\rfloor$ and $L=J!$. There is a sample $S_0$ on $[L,Y]\cap\mathcal S$ uniform modulo $L$. For each integer $t$ in $[L,2L)$ apply the first lemma with $b=\lceil\log_2(4L)\rceil$, avoiding the prime divisors of $tL$. Some subset has sum $w$ with $s(t)+w$ square, since $s(t)\le 2L$ and the interval is much longer than the gap to the next square. For that subset's product $d$ use $t d^{\varphi(L)}$. This preserves the residue by Euler's theorem. Its logarithm is $O(L(\log L)^{11})=n^{o(1)}$ since $L=n^{o(1)}$. Take the uniform sample over these choices. As $L\to\infty$ it gives the required initial omission.

## 3. Independent product distributions

Here are two elementary building blocks at a scale $P\to\infty$. In any fixed finite number of uses of the same scale we can reserve disjoint pools of primes, each of cardinality $\gg P/\log P$, in $[P/(\log P)^2,P]$. All the groups used in one product have disjoint prime supports.

* **Large groups.** Take a fixed number $d\ge2$ of distinct primes from a pool. By pigeonholing their sum and then their product in a dyadic interval, obtain a uniform set of distinct products in $[M,2M]$, of one prime sum, with
$$
M=P^{d+o(1)},\qquad
\#\text{products}\gg P^{d-1}/(\log P)^{d+1}.
$$
Indeed there are $\gg(P/\log P)^d$ distinct products, at most $dP$ sums and $O_d(\log P)$ intervals.
* **Pairs.** Split a pool into lower and upper portions separated by $\gg P/\log P$ by discarding its middle third. Pigeonhole the sum $s$ of one prime from each side and the dyadic product range. We get a uniform variable $Z=p(s-p)\in[M,2M]$ with $\gg P/(\log P)^3$ choices of $p$ and $M=P^{2+o(1)}$. Two product values differ by at least a constant times $(P/\log P)|p-p'|$ by the separation of the portions.

Call an integer variable $Z$ on $[M,2M]$ regular to resolution $W$ with loss $D$ when any interval of length $M/W'$ has probability at most $D/W'$ for $1\le W'\le W$. Constant factors in the length only change the constant in the bound. A large group is regular up to $M$ with loss $P^{1+o(1)}$ by counting integers. A pair group is regular up to $P^{1/2}$ with loss $(\log P)^{6}$ by its spacing and cardinality. A product containing such an independent factor inherits its regularity at the scale of the product, by conditioning on all other factors.

We will also need a residue estimate. For $2\le q\le P^{1/2}$ a pair satisfies
$$
\sum_{v\bmod q}\mathbb P(Z\equiv v)^2
\ll (\log P)^6 q^{-3/4}.
\tag{3}
$$
A collision requires $q\mid(p-p')(s-p-p')$. Thus for some $d\mid q$ we have $d\mid p-p'$ and $q/d\mid s-p-p'$. These two linear forms determine the pair, and there are $O(P^2/q)$ choices for their values for each $d$. Use $\tau(q)\ll q^{1/4}$ and the cardinality bound. The divisor estimate follows by bounding $e+1\le p^{e/4}$ for all primes $p\ge16$, and allowing a fixed constant for each smaller prime.

## 4. Fourier estimates

Write $e(t)=\exp(2\pi i t)$ and $\widehat Z(\theta)=\mathbb E\,e(\theta Z)$. Norms of frequencies denote distance to the nearest integer. We integrate over the circle of total length one. For a sum or difference of independent samples the absolute value of its transform is the product of absolute values. Fourier inversion bounds the maximum point mass by the integral of that product. Parseval bounds the squared $L^2$ norm of each transform by the maximum point mass.

**Local energy.** For a variable on scale $M$ regular at resolution $W$, and any center $\alpha$,
$$
\int_{|\beta|\le W/M}|\widehat Z(\alpha+\beta)|^2\,d\beta
\ll D/M \qquad (1\le W\le M).
\tag{4}
$$
For $W<M/20$ multiply the integrand by the squared modulus of the normalized geometric sum over $0\le j<\lfloor M/(10W)\rfloor$ of $e(j\beta)$, bounded below by a positive constant in the window. Expand over the whole circle. Only pairs of values within $M/(10W)$ can contribute, and each pair carries weight $O(W/M)$. The remaining case follows directly from Parseval and the point mass bound. The argument applies just as well when $Z$ lies between fixed positive constant multiples of $M$.

**Real frequency decay.** Let $Z=F A B$ with $F$ a positive integer, $A,B$ independent regular variables on scales $M_A,M_B$ with loss $D$ to resolution $W$. Let $F M_A M_B\asymp M$. For $1\le v=|\beta|M$, $v^2\le W$,
$$
|\widehat Z(a/q+\beta)|\ll q^{1/2}D^{1/2}(1+D)^{1/2}v^{-1/4}.
\tag{5}
$$
To see this, divide $A/M_A$ into $N=\lceil v^2\rceil$ bins of length $1/N$ on $[1,2]$, using closed right endpoint on the last bin. Replace $A/M_A$ by its left endpoint only in the real phase. The error is $O(1/v)$. Each bin has mass $O(D/N)$. Keep the residue of $A$ modulo $q$ as a second label. Cauchy–Schwarz, followed by extending the labels to all bins and residues, bounds the square of the new mean by $O(D/N)$ times the sum over those labels of the squared means over $B$. Expanding with independent $B,B'$ and summing the geometric progressions in the bin index gives
$$
\ll q D\,\mathbb E\min\left(1,\frac{C M_B}{v |B-B'|}\right).
$$
For bounded $v$ use the trivial bound. For large $v$ the geometric increment in absolute value is $|\beta|F M_A |B-B'|/N<1/2$, which justifies this estimate, with the minimum interpreted as 1 on the diagonal. Split at $|B-B'|=M_B/\sqrt v$ and use regularity to get (5). Conditioning on further independent factors in $F$ is harmless when the scales stay comparable.

**Rational frequency decay.** At a reduced fraction $a/q$, condition on $F$ and set $b=q/\gcd(F,q)$. Orthogonality on the residues and Cauchy–Schwarz give
$$
|\widehat{F A B}(a/q)|\le \sqrt b\,\|\mathcal L(A\bmod b)\|_2\,\|\mathcal L(B\bmod b)\|_2.
\tag{6}
$$
The norm here is counting measure on the residues. Thus two pair groups at scale $P$ give $\ll(\log P)^6 b^{-1/4}$ for $b\le P^{1/2}$. Two large groups with $M_A,M_B\ge b$, on supports of sizes at least $M_A/D,M_B/D$, give $\ll D b^{-1/2}$.

**One large-scale bilinear estimate.** Let $A,B$ be uniform on subsets of $[M_A,2M_A]$, $[M_B,2M_B]$ of sizes at least $M_A/Y^2,M_B/Y^2$, with $M_A\ge M_B\ge Y^{20000}$. Suppose $F\le Y^{20}$ and $X/Y^{201}\le F M_A M_B\le X/Y^{199}$. If
$$
|\widehat{F A B}(\theta)|>Y^{-100},
$$
then there is a reduced $a/q$ with
$$
q\le Y^{10000},\qquad |\theta-a/q|\le Y^{10000}/X
\tag{7}
$$
on the circle.

In fact Cauchy–Schwarz in $A$ and extension of its squared mean to the entire integer interval show that
$$
Y^{-200}\ll Y^2\,\mathbb E_{B,B'}\min(1,1/(M_A\|F\theta(B-B')\|)).
$$
Consequently at least $M_B/Y^{220}$ distinct integers $d=B-B'$ satisfy $\|F\theta d\|\le Y^{210}/M_A$ for large $Y$. Here we used the point mass bound $Y^2/M_B$ on each difference. Two such integers have a positive difference $h\le Y^{230}$. Write $h F\theta=k+\epsilon$ with $k$ integral and $|\epsilon|\le 2Y^{210}/M_A$. For all these $d$ one has $|\epsilon d|\le 2Y^{210}$ and $\|\epsilon d\|\le Y^{440}/M_A$. By pigeonholing the nearest integer there are two such $d$ separated by at least $M_B/Y^{450}$ with the same nearest integer. Thus $|\epsilon|\le 2Y^{890}/(M_A M_B)$. Dividing by $hF$ and reducing gives (7).

## 5. The scales and samples

All exponents below are fixed, chosen for slack. Take $\eta=10^{-8}$, $n=\lfloor(\log_2 X)/10^7\rfloor$, $Y=2^n$, so $X=Y^{10^7+o(1)}$. Use the following sequence of scales, determined backwards from $X_k=X$. The ratios are $X_i/X_{i-1}$ starting from the second sample in R.

| Stage | Count | Ratio | Sample |
|---|---:|---:|---|
| Initial | 1 | $X_0=Y$ | $S_0$ from Section 2 |
| R | 2048 | $Y^{200}$ between these samples | ordinary, pairwise disjoint prime supports across R |
| M | 1 | $Y^{200000}$ | two large groups, for (7) |
| B | 1 | $Y^{200}$ | ordinary |
| I | 128 | $Y^{1/1000}$ | ordinary |
| II | 128 | $n^{400}$ | ordinary |
| III | 128 | $n^{1/10000}$ | ordinary |
| Last | 1 | $n^{1/10000}$ | ordinary with triangular multiplier |

Except $S_0$, every sample is on $[c X_i,C X_i]$ and has maximum point mass at most $Y^{30}/X_i$. The first scale in R exceeds $Y^{9000000}$. The exact ratio from $X_0$ to this scale is immaterial.

Here is an ordinary sample. Take independent groups from Section 3 as follows. The two groups in each row use separate prime pools.

| Name | Two groups of this kind | Parameter $P$ |
|---|---|---|
| G0 | Large, each with $10^{12}$ factors | $Y^{10^{-7}}$ |
| G1 | Pair | $Y$ |
| G2 | Pair | $n^{1000000}$ |
| G3 | Pair | $(\log n)^{1000000}$ |

A G0 group has scale $Y^{100000+o(1)}$, with loss at most $Y^{10^{-6}}$ for regularity and for raw support density. G1 and G2 have loss at most $n^7$ and $(\log n)^7$, respectively, for regularity. To fill the remaining scale, use a further large group with $P=Y$. If $X_i=Y^{b_i+o(1)}$ and the exponent of the product in the table is $200004$, take $\lfloor b_i\rfloor-200004-10$ factors in this last group. All counts are positive fixed integers. The stage M sample uses instead only two large groups with $P=Y$, splitting $\lfloor b_i\rfloor-10$ factors as evenly as possible.

The product of the groups has a fixed prime sum $Y^{1+o(1)}$. Its scale, the product of the lower dyadic endpoints, is $Y^{\lfloor b_i\rfloor-10+o(1)}$. Include one fixed small prime for adjusting the scale, and, for the last sample only, all primes up to $2T$ where $T=\lfloor n^{1/3}\rfloor$. At the last sample the small G3 primes are below $2T$ for sufficiently large $n$. **Omit G3 in this last sample** to keep the prime supports disjoint. The added product costs $Y^{o(1)}$ since $(2T)!\le(2T)^{2T}$. Apply Section 2 to complete the square and multiply by a power of the fixed prime until the lower endpoint is at least $X_i$, or $X_i/T$ at the last sample. This uses a total fixed multiplier at most $Y^{12}$, including the prime adjustment. In R use different fixed primes in the different samples and choose the supplementary primes successively, avoiding all earlier fixed primes and the full pooled ranges as in Section 2. There are only a fixed number of samples. The variable prime pools for different R samples are also disjoint. This ensures that even the unions of possible prime supports are disjoint across R.

The maximum point mass claim follows by unique factorization. Relative to their scales the losses for the large groups are at most $P^{1+o(1)}$ each and for the pairs at most $P^{1+o(1)}$ each. Even after the fixed multiplier and $2T$ the combined loss is less than $Y^{30}$. At M the lower endpoint satisfies the scale condition of (7). At the last sample take 2 as adjusting prime. Before applying the triangular multiplier the resulting variable $D$ satisfies
$$
X/T\le D\le 1024 X/T.
$$
Multiply it by $U+U'$ for independent uniform integers on $[\lceil 10^{-6}T\rceil,T]$. All possible factors are already in the support, so this changes no prime sum. Conditioning on these integers preserves the stated point mass bound and all regularity estimates needed at this sample.

This construction also establishes the records used in Section 1. For a separate parameter $Z\to\infty$ use an ordinary sample at scale $Z$ with $Y=2^{\lfloor(\log_2 Z)/10^{12}\rfloor}$, filling the scale as above. Take the adjusting prime to be 2. Its support in $[Z,1024Z]$ has at least $Z/Y^{30}$ elements. At the first exit above $H=8192 Z$, let $x\le H$ be the predecessor. Every allowed sum in $(x,x+H]$ yields a visited neighbor by greediness. For each of the products in the support let $v$ be its value. For $x\le H/2$ take the smallest power of 2 times $v$ exceeding $H/2$, giving a sum in $(H/2,H]$. For $x>H/2$ take the smallest power times $v$ exceeding $x$, giving a sum in $(x,2x]\subseteq(x,x+H]$. These choices are possible since $v\le 1024 Z<H/2$. They preserve the prime sums because 2 is already included. Distinct products remain distinct since all the varying factors are odd. Thus $A(H)\ge Z/Y^{30}$, proving the required unboundedness.

## 6. Bounding the transforms of the reflections

Call the intervals in (7) the arcs, indexed by reduced fractions modulo 1. They are disjoint for large $Y$ by the lower bound $1/(qq')$ for the separation of distinct reduced fractions. Their total length is $O(Y^{30000}/X)$.

Fix $i$ in I, II, III or Last. Off these arcs M gives a factor at most $Y^{-100}$. Apply Cauchy–Schwarz and Parseval to the last two factors, with $R_i=X_i/X_{i-1}\le Y^{.0011}$. The contribution to the integral of $|\widehat\rho_i|$ is at most
$$
Y^{-100}Y^{30}\sqrt{R_i}/X_i=o(1/X_i).
$$

On an arc $a/q+\beta$, replace the initial factor and the 2048 factors in R by their values at $a/q$, with the appropriate signs from the reflections. The initial deterministic shift $m$ can be included in the first factor. All those samples have size $O(X/Y^{200000})$. The inequality $|e(t)-1|\le2\pi|t|$ and telescoping give an absolute error $O(Y^{-190000})$, hence an integrated error $o(1/X)$. The product of these replaced factors is bounded in modulus by
$$
w(q)=
\begin{cases}
1 & q=1,\\
0 & 2\le q\le J,\\
q^{-150} & J<q\le Y^{10000}.
\end{cases}
\tag{8}
$$
Indeed the middle case follows from uniformity modulo $J!$. For $q>J$, in each R sample consider the largest divisor of $q$ supported on its possible primes. These divisors are pairwise coprime, so at most one exceeds $\sqrt q$. In every other sample we can condition on all groups except the indicated pair below and have $q^{1/2}\le b\le q$ in (6).

* For $Y^{1/2}\le q$ use G0, giving $\ll Y^{.000001}q^{-1/4}$.
* For $n^{200}\le q<Y^{1/2}$ use G1, giving $\ll n^6 q^{-1/8}$.
* For $(\log n)^{200}\le q<n^{200}$ use G2, giving $\ll (\log n)^6 q^{-1/8}$.
* For $J<q<(\log n)^{200}$ use G3, giving $\ll (\log\log n)^6 q^{-1/8}$.

Each of these bounds is at most $q^{-.08}$ for sufficiently large $n$, uniformly in its range. Since $.08\cdot2047>150$, (8) follows.

Next put $v=|\beta|X_i$. We discard parts of the arcs as we reach later stages. The following table specifies a range to discard whenever the stage in the first column has been reached. All earlier discards remain in force.

| From stage | Range of $v$ | Use all 128 factors of | Groups |
|---|---|---|---|
| II | $Y^{.2}\le v\le Y^{10000}$ | I | G0 |
| III | $n^{200000}\le v\le Y^{.2}$ | II | G1 |
| Last | $n^{1/8}\le v\le n^{200000}$ | III | G2 |

In the three rows, for any such factor $j$, the ratio $X_i/X_j$ is at most $Y^{.128+o(1)}$, $n^{51200+o(1)}$, $n^{.0128}$ respectively. Thus $v_j=|\beta|X_j\ge v^{1/4}$. Its square is at most $Y^{20000},Y^{.4},n^{400000}$ respectively, within the resolution of the groups. By (5) each of the 128 factors is bounded by $q^{1/2}v^{-1/40}$ for large $n$. Indeed the factor $v_j^{-1/4}$ is at most $v^{-1/16}$ and the remaining losses $O(Y^{.000001}),O(n^7),O((\log n)^7)$ are absorbed by $v^{1/16-1/40}$. Their product is at most $q^{64}v^{-3.2}$. With (8), the integral on each discarded range is $o(1/X_i)$ by integrating $v^{-3.2}$ from the stated lower endpoint to infinity, since $\sum_q q^{65}w(q)=O(1)$.

For $i$ in I, II or III the remaining windows have $v\le Y^{10000},Y^{.2},n^{200000}$ respectively. Apply (4) to the final two factors using G0, G1 or G2 respectively. These groups are present even in the preceding sample at the beginning of a block. The windows in the units of that preceding sample can only be smaller. Cauchy–Schwarz on each window and $\sum_q q w(q)=O(1)$ now give
$$
X_i\|\rho_i\|_\infty\ll \sqrt{R_i}
\begin{cases}
Y^{.000001}&i\text{ in I},\\
n^7&i\text{ in II},\\
(\log n)^7&i\text{ in III}.
\end{cases}
\tag{9}
$$

## 7. The final distribution

The remaining windows for $i=k$ have radius $V_*=n^{1/8}$ in units of $1/X$. Write $H_*=\lceil10^{-6}T\rceil$, $N=T-H_*+1$. Conditional on $D$ in the last sample, the absolute value of its transform is
$$
\left|\frac1N\sum_{u=H_*}^T e(Du\theta)\right|^2 .
$$
This has period $1/D$ and integral $1/(DN)$ over a period. Each window is shorter than a period since $V_*=o(T)$. Therefore on every window the last factor alone has integral $O(1/X)$. Summing with (8) shows that all the windows with $q>1$ contribute $o(1/X)$, using $J\to\infty$.

At zero compare $r_k$ with
$$
r_*=(D U+E)+(D U'+E')-r_{k-1}
$$
where, given $D$, the new variables $E,E'$ are independent uniform integers from $0$ to $D-1$, conditionally independent of everything else. The integral of the absolute difference of the two transforms on $|\theta|\le V_*/X$ is $O(V_*^2/(TX))=o(1/X)$ by the bound on the phase error from $E+E'$. Given $D$, the two enlarged terms are independent uniform integers on the same interval $[D H_*,D(T+1)-1]$ of length $DN\asymp X$ in integer points. Thus $|\widehat r_*(\theta)|\ll (X|\theta|)^{-2}$ for $0<|\theta|\le1/2$, by the geometric sum estimate. Its integral outside the zero window is $O(1/(XV_*))=o(1/X)$. Fourier inversion now yields, uniformly in the integer $j$,
$$
\rho_k(j)=\mathbb P(r_*=j)+o(1/X).
$$

Conditional on $D,r_{k-1}$ the enlarged sum has the triangular distribution given by two such intervals. Its maximum mass is $1/(DN)$. For $X/4\le j\le X$ and large $n$ we have
$$
1/4096\le (j+r_{k-1})/(DT)\le 1.1 ,
$$
since $0<r_{k-1}\le C X/n^{.0001}=o(X)$. These values stay a fixed distance inside the limiting endpoints $2\cdot10^{-6}$ and $2$. Explicitly the number of ordered pairs with sum $j+r_{k-1}$ is the smaller of $j+r_{k-1}-2D H_*+1$ and $2D(T+1)-1-j-r_{k-1}$, hence $\gg X$. This proves the lower bound in (2), as well as $X\|\rho_k\|_\infty=O(1)$.

## 8. Conclusion

Each term in the first estimate of (2) is
$$
\frac{X_i\|\rho_i\|_\infty}{R_i}(X/X_{i-1})^\eta .
$$
For R, M and B the numerator is at most $Y^{30}$ by the point mass bound for the new independent sample. The ratio is at least $Y^{200}$ and $X^\eta=Y^{.1+o(1)}$. In I, II and III respectively, (9) bounds the displayed quantity up to fixed factors by
$$
Y^{.000001-.0005+.129\eta},\qquad
n^{7-200+51201\eta},\qquad
(\log n)^7 n^{-.00005+.013\eta}.
$$
All tend to zero. For Last the bound is $O(n^{-.0001(1-\eta)})$. The number of terms is fixed, proving (2). Applying the record argument of Section 1 rules out every omitted positive integer. Distinctness is built into the greedy rule, which finishes the proof.
