import ArithSolution
import Kernel

/-- A007497's upper inequality, using the published proof of the strict divisor bound above 5,040. -/
theorem IteratedSigma.upper :
    ∀ n : ℕ, 2 ≤ n → (OMA.S_oeis_a007497.a (n+1) : ℝ) / OMA.S_oeis_a007497.a n < 2*Real.log n :=
  IteratedSigma.upper_of_robin_over_5040 robin_inequality

#print axioms IteratedSigma.upper
