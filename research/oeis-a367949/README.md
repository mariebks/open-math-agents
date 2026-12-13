# A367949 is a permutation

[All.lean](All.lean) proves the complete [OEIS A367949](https://oeis.org/A367949) conjecture in Lean. Starting at 1, take the least unused positive integer whose sum with the preceding term has a square sum of distinct prime divisors. Every positive integer occurs exactly once.

The standalone file includes the catalogue definitions and proves `Mirror.permutation`, with conclusion `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`. It has no hypotheses. It passed strict Lean 4.33.1 compilation, an axiom audit and kernel replay using Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. To reproduce the check in a project with that revision and the pinned toolchain, run

```sh
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o All.olean All.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose All'
```

The standalone source has SHA-256 `43a83d60a35ab976717b609cc5570b4851fc89454e79e255f670a2c97a0771de`. The submission imports the catalogue statement and uses `type_of%` to pin the exact target.

## How the proof works

Call an integer allowed if its distinct prime divisors sum to a square. Let $V$ be the visited set and $A(x)$ the number of visits to integers at most $x$.

1. **Reflect an omission.** Suppose the walk misses $m$. For each sufficiently large allowed $s$, the integer $s-m$ is missed too. If the walk reached $s-m$, its successor would be at most $m$ by greediness. Distinctness bounds the number of such predecessors by $m$. More generally, at most $b$ visited integers can be reflected to a missed positive integer at most $b$.
2. **Choose a record.** For a fixed large $k$, take arbitrarily large $X$ where $A(x)^k/x^{k-1}$ sets a record. The existence of these records is proved in the file. At least half the visits up to $X$ lie between $X/4$ and $X$. The same record also controls how likely it is to land on an exceptional predecessor at each earlier scale.
3. **Build allowed samples.** Products of pairs of primes with prescribed pair sums have a controlled sum of prime divisors. An extra coprime factor makes the total a square. The proof constructs both the supply of prime pairs and the extra factor. The values of a pair with sum $t$ have the form $x(t-x)$, which makes it possible to bound collisions modulo an integer.
4. **Spread out by successive reflections.** Start at an unvisited point and update $z$ to $s-z$ using successively larger independent allowed samples. Each step adds very little to the probability of hitting $V$. On the other hand, the absolute values of the Fourier coefficients multiply under these updates. Representatives of residues modulo a factorial cancel small denominators exactly. The quadratic collision estimates, a product sample, and two runs at shorter scales control the remaining frequencies.
5. **Count visits a second way.** The last update uses multiples of an integer $d$ for which every required small multiple is allowed. Fourier inversion gives probability at least $1/(200000000X)$ to each integer between $X/4$ and $X$. The record then gives a lower bound of $A(X)/(400000000X)$ for hitting $V$. The accumulated upper bound is strictly smaller. This contradiction excludes every omission.

## Where to read

| Step | Lean declarations in `Mirror` |
| --- | --- |
| Greedy walk | `greedy`, `reflect`, `first_draw`, `bijective` |
| Record and error estimates | `peaks`, `Peak.mass`, `Track.next`, `Track.endgame` |
| Allowed samples | `complete_square`, `representatives`, `Tier.single`, `split_sample` |
| Fourier estimates | `Rigid.on_grid`, `local_cap`, `Prefix.batch`, `last_sample` |
| Final assembly | `arena_for`, `Arena.opening`, `Arena.middle`, `Arena.big`, `Arena.refine_top`, `Arena.refine_mid`, `Arena.finish`, `all_seen` |

[ReflectionProof.md](ReflectionProof.md) is the earlier written argument. The complete formal proof uses a different choice of scales, including a finite sequence of 4,356 updates before the final sample. The Lean source gives the exact constants and inequalities.

Robert Israel proposed the permutation conjecture. The catalogue statement credits @max-otc. The reflection approach builds on [discussion](https://lefttosolve.com/p/oeis-a367949) by @thejaytang and @wzwzwz9394. The elementary prime arguments build on the [A365059 proof](https://github.com/mariebks/open-math-agents/blob/df9f40dde9e1160733c7b14eee1e88f543226c33/research/oeis-a365059/Permutation.lean).
