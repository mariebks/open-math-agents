# A186144 in Lean

For every $n>4$, exactly one permutation in even degree and exactly two in odd degree attain the maximum directed distance using a left rotation and the exchange of the first two positions. [The complete Lean proof](https://github.com/mariebks/open-math-agents/blob/547afe7299a9a1440b0e886c47c8f4170e20b8a7/proofs/oeis-a186144.lean) formalizes the conjecture recorded by Ben Whitmore in [OEIS A186144](https://oeis.org/A186144).

The proof is self-contained over the [project definitions](https://github.com/lefttosolve2/open-math-agents/blob/fda038d5ee10047868cde072fb3549f7b6fb16cf/statements/oeis-a186144.lean) and Mathlib. In particular, the three hypotheses of the earlier classification have proofs. Search the source for the following names.

| Result | Where to look |
| --- | --- |
| Last-layer classification from three inequalities | `LX.classification` |
| Five cards, by checking a Bellman certificate | `LX.five` |
| Every permutation has a positive sorting word | `LX.route_general` |
| Scan upper bounds, with a stricter deadline at a moved position | `LX.scan_first` |
| Missing an earlier deadline forces a rigid prefix | `LX.scan_second` |
| Rotation and exchange bounds for any sorting word | `LX.token_bound` |
| Both lower-bound witnesses | `LX.diameter_lower` |
| Unconditional count and exact statement wrapper | `LX.count_farthest`, `OMA.solution` |

## From a row to a sorting word

Use a shifted table $q(i)=(p(i)+g)\bmod n$ and the least integer $y_i\ge i$ congruent to $q(i)$ modulo $n$. Extend the targets periodically by $y_{i+n}=y_i+n$. Let $d_i$ count preceding targets larger than $y_i$ within one period. If $h$ arrows move backward in $q$, then $d_i\le h$, with strict inequality at every moved position. The code has a zero at a maximal lifted target. Its sum plus twice the total backward displacement equals the ordinary inversion count plus $h(n-h)$.

Compare the first two targets, exchanging them if necessary, and rotate one place. The next first code is $\min(d_0,d_1)$. The last code is $d_1-1$ if $d_0<d_1$, and $d_0$ otherwise. Each exchange costs one unit of the total code. Starting at a moved position, a pass of $n-1$ comparisons reduces the maximum bound by one and leaves a zero at the front. When every code is zero, the lifted targets form a translation. The shift determines how many rotations finish the word.

A short first pass can save one full turn if all positions after the initial segment move and the segment contains a code at most $h-2$. The absence of such a code forces the prefix structure in `LX.codeD_rigid`. The upper estimates thus follow from the actual lengths of positive words. The lower estimates use the independent potential argument in [Diameter.md](Diameter.md).

## Verification

[Proof.md](Proof.md) is the earlier written classification, citing Uskov et al. for the published estimates. The Lean proof supplies its own derivations of those estimates, using their witnesses and method. The paper's table for five cards is replaced by a direct finite verification explained in [Five.md](Five.md).

The [complete verification report](full-cloud.json) records compilation and kernel replay in Lean 4.33.1. The proof was checked against the original statement with its umbrella Mathlib import replaced by the used Mathlib modules. Both implicit settings were disabled. The unchanged project guard checked the target and the axiom allowlist was applied to 295 declarations, including the solution. This is a research verification record, independent of upstream review.

The signed single-file proof has SHA-256 `ab15d14acb0d1a337afe51739127a4abacc81db267142dec8f183dad0478b4c5`.
