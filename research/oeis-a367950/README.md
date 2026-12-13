# A367950 is a permutation

[AllCube.lean](AllCube.lean) proves the complete [OEIS A367950](https://oeis.org/A367950) conjecture in Lean. Start with 1. At each step take the least unused positive integer that, when added to the previous term, gives a number whose distinct prime divisors sum to a perfect cube. Every positive integer occurs exactly once.

The standalone file includes the catalogue definitions and proves `Mirror.permutation`, with conclusion `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`. It has no hypotheses. It passed strict Lean 4.33.1 compilation, an axiom audit and kernel replay using Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. To reproduce the check in a project with that revision and the pinned toolchain, run

```sh
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o AllCube.olean AllCube.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose AllCube'
```

The standalone source has SHA-256 `23c63fbde8dcf12e12c08639c805e49716bf464f7e81eda2a619e7a3f8fc9d21`. The submission imports the catalogue statement and uses `type_of%` to pin the exact target.

## How the proof works

Call an integer allowed if its distinct prime divisors sum to a cube. Let $V$ be the visited set and $A(x)$ the number of visits to integers at most $x$.

1. **Reflect an omission.** Suppose the walk misses $m$. For each sufficiently large allowed $s$, the integer $s-m$ is missed too. If the walk reached $s-m$, its successor would be at most $m$ by greediness. Distinctness bounds the number of such predecessors by $m$. More generally, at most $b$ visited integers can be reflected to a missed positive integer at most $b$.
2. **Choose a record.** For a fixed large $k$, take arbitrarily large $X$ where $A(x)^k/x^{k-1}$ sets a record. The existence of these records is proved in the file. At least half the visits up to $X$ lie between $X/4$ and $X$. The same record also controls how likely it is to land on an exceptional predecessor at each earlier scale.
3. **Build allowed samples.** Products of pairs of primes with prescribed pair sums have a controlled sum of prime divisors. An extra coprime factor makes the total a cube. The proof constructs both the supply of prime pairs and the extra factor. The values of a pair with sum $t$ have the form $x(t-x)$, which makes it possible to bound collisions modulo an integer.
4. **Spread out by successive reflections.** Start at an unvisited point and update $z$ to $s-z$ using successively larger independent allowed samples. Each step adds very little to the probability of hitting $V$. On the other hand, the absolute values of the Fourier coefficients multiply under these updates. Representatives of residues modulo a factorial cancel small denominators exactly. The quadratic collision estimates, a product sample, and two runs at shorter scales control the remaining frequencies.
5. **Count visits a second way.** The last update uses multiples of an integer $d$ for which every required small multiple is allowed. Fourier inversion gives probability at least $1/(200000000X)$ to each integer between $X/4$ and $X$. The record then gives a lower bound of $A(X)/(400000000X)$ for hitting $V$. The accumulated upper bound is strictly smaller. This contradiction excludes every omission.

### The new step for cubes

The proof for [the square condition](https://github.com/mariebks/open-math-agents/blob/aa3b32c0a4086325b86a80921a6caa291ebcf24a/research/oeis-a367949/All.lean) gives the reflection and sampling argument. Changing the target to a cube affects how we construct allowed samples. Suppose the factors already chosen contribute $D$ to the sum of prime divisors. We need a factor $u$ with $D+\operatorname{sopf}(u)$ a cube, subject to bounds on its size, its number of prime divisors and the primes it may use.

At a scale from `SmallScale`, take $n$ to be the base-two exponent of the scale, so $n\ge100$. The lemma `room_adjust` gives a large parameter $x\ge n^{100}$ with $2x^{450}\le D<4x^{450}$. Write $Y=x^{400}$ and $H=n^{60}$. A set of small primes supplies a consecutive interval of sums beginning at $b$. For a suitable center $a$ between $x^{150}$ and $2x^{150}$ put $y=D+b+H+2Y-1-a^3$, so $3Y\le y\le5Y$. We seek two more primes $p,q$ from disjoint reserved pools and integers $0\le i<L=4x^{100}$ and $0\le v<H$ with

$$
(a+i)^3-a^3+v+(Y-p)+(Y-q)=y.
$$

Then use the small primes for the sum $b+H-1-v$. The product of those primes and $p,q$ is the desired factor.

Let $N=(a+L)^3-a^3$. We have $8Y\le N\le80Y$, so the displayed equation is equivalent to its congruence modulo $N$. The key estimate for a nontrivial frequency $\theta=k/N$ is

$$
\left|\sum_{i<L}e^{2\pi\mathrm{i}\theta((a+i)^3-a^3)}
       \sum_{v<H}e^{2\pi\mathrm{i}\theta v}\right|
\le LH/n^6.
$$

By symmetry take $0<\theta\le1/2$. At the lowest frequencies compare successive terms to a fixed rotation and telescope, using the equality of the endpoint phases. In the next range one difference gives a quadratic with slowly varying increments. Above that range a second difference gives a geometric progression. At the highest frequencies the sum over $v$ supplies the bound by itself. Finite Fourier inversion and the second moments of the two prime pools now show that the zero frequency dominates the error. Each pool only needs size at least $Y/n^2$.

## Where to read

| Step | Lean declarations in `Mirror` |
| --- | --- |
| Greedy walk | `greedy`, `reflect`, `first_draw`, `bijective` |
| Record and error estimates | `peaks`, `Peak.mass`, `Track.next`, `Track.endgame` |
| Cubic cancellation | `cubic_low`, `cubic_middle`, `cubic_high`, `smooth_bound` |
| Prime pools and adjustment | `many_reps`, `pick_primes`, `cube_center`, `complete_cube` |
| Allowed samples | `representatives`, `Tier.single`, `split_sample` |
| Fourier estimates | `Rigid.on_grid`, `local_cap`, `Prefix.batch`, `last_sample` |
| Final assembly | `arena_for`, `Arena.opening`, `Arena.middle`, `Arena.big`, `Arena.refine_top`, `Arena.refine_mid`, `Arena.finish`, `all_seen` |

Robert Israel proposed the conjecture. The catalogue statement credits @max-otc. The family $3\cdot5^k$ for $k>0$ in [note 494165 by @perturbedmuffin](https://lefttosolve.com/p/oeis-a367950) proves that a new term always exists. The reflection argument builds on [discussion of A367949](https://lefttosolve.com/p/oeis-a367949) by @thejaytang and @wzwzwz9394. The prime estimates draw on [our A365059 proof](https://github.com/mariebks/open-math-agents/blob/df9f40dde9e1160733c7b14eee1e88f543226c33/research/oeis-a365059/Permutation.lean).
