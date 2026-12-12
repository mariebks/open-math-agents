# The five-card certificate

[FiveCards.lean](FiveCards.lean) proves `LX.five : OMA.S_oeis_a186144.a 5 = 2` unconditionally. Read a sorting row as a permutation $p$ in one-line notation with labels starting at zero. Its sorting distance is the directed word distance of $p^{-1}$. A right multiplication swaps the first two entries or rotates the row to the left.

The table in `LX.score5` gives a score determined by the first four entries, which uniquely determine the fifth. The kernel checks that the score vanishes exactly at the identity and that at every other row it equals one plus the smaller score of the two possible next rows. Following a minimizing move gives a word of the indicated length. Conversely, each generator lowers the score by at most one. This proves the distance interpretation without assuming the diameter.

The maximum score is 11, attained precisely at the two sorting rows `10342` and `01342`. The corresponding vertices in the statement's convention are their inverses.

The [verification report](five-cloud.json) covers all 29 declarations including definitions and records strict Lean 4.33.1 and kernel replay. This standalone file and [the classification for larger sizes](Verification.md) each include the original definitions. Check them separately. The three published estimates in the larger-size classification remain hypotheses in Lean.
