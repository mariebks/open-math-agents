import RobinTransfer
import SigmaCert.VerifiedOrbit

namespace IteratedSigma
open Real OMA.S_oeis_a007497

/-- The upper inequality of OEIS A007497 follows from Robin's unconditional divisor-sum theorem. -/
theorem upper_of_robin_1984 (robin : Robin1984) :
    ∀ n : ℕ, 2 ≤ n → (a (n+1) : ℝ) / a n < 2 * log n :=
  upper_of_robin_and_orbit robin SigmaCert.finiteOrbit

#print axioms upper_of_robin_1984
end IteratedSigma
