import Kernel

/-! The ratio constant can be reduced asymptotically to any real number above exp(γ). -/
namespace IteratedSigma
open Filter Real OMA.S_oeis_a007497

private lemma positive_term {n : ℕ} (hn : 2 ≤ n) : 3 ≤ a n := by
  have h := orbit_mono (by decide : 1 ≤ 2) hn
  change 3 ≤ _ at h
  exact h

private lemma log_term_upper (hr : Robin1984) (n : ℕ) (hn : 2 ≤ n) :
    log (a n) ≤ 2*(n:ℝ)*log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    change log 3 ≤ 2*2*log 2
    linarith only [log_three_lt_d9,log_two_gt_d9]
  | succ n hn ih =>
    have hpos : 0 < (a n:ℝ) := by exact_mod_cast (by have := positive_term hn; omega : 0 < a n)
    have hnext : 0 < (a (n+1):ℝ) := by
      exact_mod_cast (by have := positive_term (show 2 ≤ n+1 by omega); omega : 0 < a (n+1))
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hratio := upper_of_robin_1984 hr n hn
    have hstep := log_le_log (div_pos hnext hpos) hratio.le
    rw [log_div hnext.ne' hpos.ne'] at hstep
    have hsmall := log_le_sub_one_of_pos (by linarith : 0 < 2*log (n:ℝ))
    have hmono := log_le_log hnpos (by linarith : (n:ℝ) ≤ n+1)
    push_cast
    have hproduct := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2*((n:ℝ)+1))
    nlinarith only [ih,hstep,hsmall,hproduct]

/-- Every constant strictly above exp(γ) works at all sufficiently large indices. -/
theorem eventually_upper_of_exp_gamma_lt (hr : Robin1984) (c : ℝ)
    (hc : exp eulerMascheroniConstant < c) :
    ∀ᶠ n : ℕ in atTop, (a (n+1):ℝ)/a n < c * log n := by
  let g := exp eulerMascheroniConstant
  have gp : 0 < g := exp_pos _
  let d := (c-g)/(2*g)
  have dp : 0 < d := div_pos (by exact sub_pos.mpr hc) (by positivity)
  have balance : 2*(g*d) = c-g := by dsimp [d]; field_simp
  let T := (g*log (2/d)+2)/(g*d)
  have lim : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop T, eventually_ge_atTop (1000:ℕ)] with n hT hn
  have hn2 : 2 ≤ n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have sp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  have anchor : 5040 < a 1000 := by rw [SigmaCert.orbitPart31.1]; decide +kernel
  have hm := anchor.trans_le (orbit_mono (by decide) hn)
  have hm27 : (3:ℝ)^3 ≤ a n := by norm_num; exact_mod_cast (by omega : 27 ≤ a n)
  have h3 := log_le_log (by norm_num : 0 < (3:ℝ)^3) hm27
  rw [log_pow] at h3
  norm_num at h3
  have hm3 : 3 ≤ log (a n) := by linarith only [h3,log_three_gt_d9]
  have v1 : 1 ≤ log (log (a n)) := by
    linarith only [log_le_log (by norm_num : (0:ℝ)<3) hm3,log_three_gt_d9]
  have ll := log_le_log (by linarith only [hm3]) (log_term_upper hr n hn2)
  rw [log_mul (mul_pos (by norm_num) np).ne' sp.ne',
      log_mul (by norm_num) np.ne'] at ll
  have split : log (2/d) + log (d*log (n:ℝ)) = log 2 + log (log (n:ℝ)) := by
    rw [log_div (by norm_num) dp.ne',log_mul dp.ne' sp.ne']
    ring
  have ht := log_le_sub_one_of_pos (mul_pos dp sp)
  have hll : log (log (a n)) ≤ log n + log (2/d) + d*log n := by linarith only [ll,split,ht]
  have havg := mul_le_mul_of_nonneg_left hll gp.le
  have hcst : (6483/10000:ℝ) / log (log (a n)) ≤ 1 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have budget : g*log (2/d)+2 ≤ log (n:ℝ)*(g*d) := (div_le_iff₀ (mul_pos gp dp)).mp hT
  have hbal := congrArg (fun z : ℝ => z*log (n:ℝ)) balance
  have raw := hr (a n) (by omega)
  have hnext : a (n+1) = ArithmeticFunction.sigma 1 (a n) := by
    cases n with
    | zero => omega
    | succ j => rfl
  rw [hnext]
  change _ ≤ g * log (log (a n)) + _ at raw
  nlinarith only [raw,havg,hcst,budget,hbal]

#print axioms eventually_upper_of_exp_gamma_lt
end IteratedSigma
