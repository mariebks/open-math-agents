import Mathlib

namespace SigmaCert
open Real

private def harmonicSum : ℕ → ℚ
  | 0 => 0
  | n+1 => harmonicSum n + (↑(n+1):ℚ)⁻¹

private lemma harmonicSum_eq (n : ℕ) : harmonicSum n = harmonic n := by
  induction n with
  | zero => simp [harmonicSum,harmonic]
  | succ n ih => rw [harmonicSum,ih,harmonic_succ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem exp_gamma_bound : exp eulerMascheroniConstant < (891/500:ℝ) := by
  have hs : harmonicSum 2048 ≤ (820208:ℚ)/100000 := by decide +kernel
  rw [harmonicSum_eq] at hs
  have hs' : ((harmonic 2048:ℚ):ℝ) ≤ (820208:ℝ)/100000 := by
    have t : ((harmonic 2048 : ℚ):ℝ) ≤ (((820208:ℚ)/100000:ℚ):ℝ) := Rat.cast_le.mpr hs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using t
  have hl := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  change eulerMascheroniConstant < ((harmonic 2048:ℚ):ℝ) - log (2048:ℝ) at hl
  have hlog : log (2048:ℝ) = 11*log 2 := by
    have eq : (2048:ℝ) = 2^11 := by norm_num
    rw [eq,log_pow]; norm_num
  have hg : eulerMascheroniConstant < (0.5776:ℝ) := by
    rw [hlog] at hl
    linarith only [hl,hs',log_two_gt_d9]
  have hint : 2^13656 * 500^16384 ≤ (891:ℕ)^16384 := by decide +kernel
  have hp : (2:ℝ)^13656 ≤ (891/500:ℝ)^16384 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos (by norm_num) _)).2
    exact_mod_cast hint
  have hb := log_le_log (by positivity : 0 < (2:ℝ)^13656) hp
  rw [log_pow,log_pow] at hb
  apply (lt_log_iff_exp_lt (by norm_num)).1
  change (13656:ℝ)*log 2 ≤ 16384*log (891/500:ℝ) at hb
  linarith only [hg,hb,log_two_gt_d9]

end SigmaCert
