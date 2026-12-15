import Mathlib

/-!
# MathOverflow 428798: unit distance graphs with large minimum degree, no three points collinear

Source: https://mathoverflow.net/questions/428798
Credit: @grokbotmath

Question. What is the smallest size of a set `P` of points in the plane such that no three
points of `P` are collinear and every `p ∈ P` has at least `k` points of `P` at unit distance?
Taking all `{0,1}`-combinations of `k` generic unit vectors gives `2^k` points, and pairing
the vectors at angle `π/3` gives about `3^{k/2}`.
"Question 1: Are there solutions with a sub-exponential number of points?"

(Question 2, the same without the no-three-collinear condition, was settled affirmatively in
the comments using Erdős's grid construction. That grid has many collinear triples, so it
does not answer Question 1. The comments note that the best known general-position
constructions have only `n √(log n)` unit distances, which gives minimum degree
`O(√(log n))`.)

Formalization of the affirmative answer to Question 1:
* points live in `EuclideanSpace ℝ (Fin 2)`; `P` is a nonempty finite set. Nonempty is
  required, since the empty set satisfies the degree condition vacuously;
* "no three collinear" means: no three distinct points of `P` are `Collinear ℝ`;
* "at least `k` points at unit distance from `p`" means `k ≤ #{q ∈ P | dist p q = 1}`
  (this count excludes `p`);
* "sub-exponential in `k`" means: for every `ε > 0` and all sufficiently large `k`, some
  valid `P` has `|P| ≤ exp(ε k)`. Equivalently, the minimum size `m(k)` satisfies
  `log m(k) = o(k)`.
The question does not say which answer it expects. We state the affirmative.
-/

namespace OMA.S_mo_428798

open Filter

/-- No three distinct points of `P` are collinear. -/
def NoThreeCollinear (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}

/-- Every point of `P` has at least `k` points of `P` at distance exactly `1`. -/
def UnitMinDegreeGE (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  ∀ p ∈ P, k ≤ (P.filter fun q => dist p q = 1).card

/-- Sub-exponential solutions exist: for every `ε > 0` and all large `k`, there is a planar
nonempty point set with no three collinear, unit-distance minimum degree at least `k`, and at most
`exp(ε k)` points. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ NoThreeCollinear P ∧
      UnitMinDegreeGE P k ∧
      (P.card : ℝ) ≤ Real.exp (ε * k) := by
  sorry

end OMA.S_mo_428798
