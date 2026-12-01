import RobinTransfer
import SigmaCert.VerifiedOrbit

namespace IteratedSigma
open Real OMA.S_oeis_a007497

/-- The upper inequality of OEIS A007497 follows from Robin's unconditional divisor-sum theorem. -/
theorem upper_of_robin_1984 (robin : Robin1984) :
    ∀ n : ℕ, 2 ≤ n → (a (n+1) : ℝ) / a n < 2 * log n :=
  upper_of_robin_and_orbit robin SigmaCert.finiteOrbit

/-- A second interface uses the strict divisor-sum inequality only above 5,040. -/
theorem upper_of_robin_over_5040
    (h : ∀ m : ℕ, 5040 < m → (ArithmeticFunction.sigma 1 m : ℝ) <
      exp eulerMascheroniConstant * (m:ℝ) * log (log (m:ℝ))) :
    ∀ n : ℕ, 2 ≤ n → (a (n+1) : ℝ) / a n < 2 * log n := by
  have anchor : 5040 < a 1000 := by rw [SigmaCert.orbitPart31.1]; decide +kernel
  apply upper_of_orbit_bound_and_checks
  · intro n hn
    let m := a n
    have hbig : 5040 < m := anchor.trans_le (orbit_mono (by decide) hn)
    have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm3 : (3:ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    have hfirst : 1 ≤ log m := by
      linarith only [log_le_log (by norm_num : (0:ℝ)<3) hm3,log_three_gt_d9]
    have hnn := log_nonneg hfirst
    change (ArithmeticFunction.sigma 1 m : ℝ)/m ≤ 891/500*log (log m)+649/1000/log (log m)
    have rat : (ArithmeticFunction.sigma 1 m : ℝ)/m < exp eulerMascheroniConstant*log (log m) := by
      apply (div_lt_iff₀ hm).2
      simpa only [mul_right_comm] using h m hbig
    have hc := mul_le_mul_of_nonneg_right SigmaCert.exp_gamma_bound.le hnn
    exact rat.le.trans (hc.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) hnn)))
  · exact ⟨SigmaCert.finiteOrbit.1,SigmaCert.finiteOrbit.2,fun _ hn ht => Bridge.analytic_bridge hn ht⟩

#print axioms upper_of_robin_over_5040
#print axioms upper_of_robin_1984
end IteratedSigma
