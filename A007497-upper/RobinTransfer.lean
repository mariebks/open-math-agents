import Upper
import Bridge
import SigmaCert.Robin

namespace IteratedSigma
open Real OMA.S_oeis_a007497

/-- Robin (1984), Théorème 2. The weak inequality here follows from the published upper estimate. -/
def Robin1984 : Prop := ∀ m : ℕ, 3 ≤ m →
   (ArithmeticFunction.sigma 1 m : ℝ) / m ≤
     exp eulerMascheroniConstant * log (log m) + (6483/10000) / log (log m)

/-- With the numerical bridge in the kernel, it suffices to supply the first 1,000 orbit values. -/
theorem upper_of_robin_and_orbit (hr : Robin1984)
    (orbitStart : (∀ n : ℕ, 2 ≤ n → n < 1000 → (a (n+1) : ℝ) / a n < 2 * log n) ∧
      log (a 1000) ≤ 2058) :
    ∀ n : ℕ, 2 ≤ n → (a (n+1) : ℝ) / a n < 2 * log n := by
  apply upper_of_robin_and_checks
  · intro m hm
    have hm3 : (3:ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    have hm1 : 1 ≤ log (m:ℝ) := by
      linarith only [log_le_log (by norm_num : (0:ℝ)<3) hm3,log_three_gt_d9]
    have hnn : 0 ≤ log (log (m:ℝ)) := log_nonneg hm1
    change (ArithmeticFunction.sigma 1 m:ℝ) / m ≤
      891/500 * log (log m) + (649/1000) / log (log m)
    apply (hr m (by omega)).trans
    exact add_le_add (mul_le_mul_of_nonneg_right SigmaCert.exp_gamma_bound.le hnn)
      (div_le_div_of_nonneg_right (by norm_num) hnn)
  · exact ⟨orbitStart.1,orbitStart.2,fun _ hn ht => Bridge.analytic_bridge hn ht⟩

end IteratedSigma
