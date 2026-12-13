# Lean verification of the five-class obstruction

[Source question](https://mathoverflow.net/questions/277883) · [Written proof](README.md) · [Lean source](FiveClass.lean)

The theorem `FiveClass.missing_count` proves the obstruction for any Dedekind domain equipped with a map from nonzero ideals to a group of order five whose kernel consists of the principal ideals. For this domain some positive integer cannot occur as the number of factorizations when their lengths are all equal.

`FiveClass.Minus47.arithmetic` constructs a quadratic field with integral-basis discriminant −47, an integral element y satisfying y² − 9y + 32 = 0, and no element of absolute norm two. The norms of y and y − 2 are 32 and 18.

The ideal calculation takes a different route from the written proof. The class of a norm-two prime dividing (y) has order five. The small representatives fit on a list of nine ideals. The order is therefore exactly five. `FiveClass.Minus47.NormFacts.card_five` proves this conclusion assuming the specified ideal norm properties and the existence of representatives of norm below five. The arithmetic estimate for the Minkowski bound is `FiveClass.Minus47.estimate`.

This file verifies those results. Applying the last two calculations to Mathlib's ideal norm and class group, and checking the official statement, are separate steps. This is a research record, with no claim of acceptance or official credit.

Lean 4.33.1 was run with strict implicits and one thread. The run checked all 46 named axiom reports and replayed the module in the kernel. The source SHA-256 is `00a2317f8e9c6f9530225cb3a2461ff6140f6b920a6fa99fb7892f07b44bbb39`. Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
