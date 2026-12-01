import ArithChallenge
import Kernel

/-- The published arithmetic challenge's exact theorem type suffices for the full upper inequality. -/
theorem IteratedSigma.upper_from_published_signature (known : type_of% @robin_inequality) :
    ∀ n : ℕ, 2 ≤ n → (OMA.S_oeis_a007497.a (n+1) : ℝ) / OMA.S_oeis_a007497.a n < 2*Real.log n :=
  IteratedSigma.upper_of_robin_over_5040 known

#print axioms IteratedSigma.upper_from_published_signature
