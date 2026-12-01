import SigmaCert.Arithmetic
import OMAStatements.S_oeis_a007497

namespace SigmaCert
open Real OMA.S_oeis_a007497

/-- The certificate for one divisor-sum operation and one logarithmic comparison. -/
structure Row where
  fs : List Factor
  k : ℕ

def validRows : List Row → ℕ → ℕ → ℕ → ℕ → Bool
  | [], start, m, finish, target => decide (start = finish ∧ m = target)
  | r :: rs, start, m, finish, target =>
    decide (0 < start ∧ 0 < m ∧ value r.fs = m) && factorsOK r.fs &&
    decide (start < 2 ∨ (2^r.k ≤ start^2048 ∧
      2048000000 * sigmaValue r.fs < 2 * 693147 * r.k * m)) &&
    validRows rs (start+1) (sigmaValue r.fs) finish target

def UpperAt (n : ℕ) : Prop := (a (n+1) : ℝ) / a n < 2 * log n

private theorem prefix_log {n k : ℕ} (h : 2^k ≤ n^2048) :
    (k:ℝ)*0.693147 / 2048 ≤ log n := by
  have h' : (2:ℝ)^k ≤ (n:ℝ)^2048 := by exact_mod_cast h
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^k) h'
  rw [log_pow,log_pow] at hl
  have h2 : (0.693147:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have hm := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans hl
  norm_num at hm
  linarith only [hm]

private theorem recurrence (n : ℕ) (hn : 0 < n) :
    a (n+1) = ArithmeticFunction.sigma 1 (a n) := by
  cases n with
  | zero => omega
  | succ k => rfl

theorem validRows_sound (rs : List Row) {start m finish target : ℕ}
    (hc : validRows rs start m finish target = true) (hs : a start = m) :
    a finish = target ∧ ∀ n, start ≤ n → n < finish → 2 ≤ n → UpperAt n := by
  induction rs generalizing start m with
  | nil =>
    simp only [validRows,decide_eq_true_eq] at hc
    exact ⟨hc.1 ▸ hc.2 ▸ hs,by intros; omega⟩
  | cons r rs ih =>
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hstart,hpos,hm⟩,hfac⟩,hbound⟩,hrest⟩ := hc
    have hn : a (start+1) = sigmaValue r.fs := by
      rw [recurrence _ hstart,hs,←hm,sigma_sound _ hfac]
    obtain ⟨hend,htail⟩ := ih hrest hn
    refine ⟨hend,?_⟩
    intro n hlo hhi htwo
    by_cases heq : n = start
    · subst n
      obtain ⟨hpow,hineq⟩ := hbound.resolve_left (by omega)
      have hlog := prefix_log hpow
      have hineq' : (2048000000:ℝ)*(sigmaValue r.fs : ℝ) <
          2*693147*(r.k:ℝ)*(m:ℝ) := by exact_mod_cast hineq
      unfold UpperAt
      rw [hn,hs]
      apply (div_lt_iff₀ (by exact_mod_cast hpos)).2
      have mulh := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m)
      nlinarith only [hineq',mulh]
    · exact htail n (by omega) hhi htwo

theorem anchor_log (m k : ℕ) (hm : 0 < m) (h : m^2048 ≤ 2^k)
    (hk : k*693147181 ≤ 2058*2048*1000000000) : log (m:ℝ) ≤ 2058 := by
  have h' : (m:ℝ)^2048 ≤ (2:ℝ)^k := by exact_mod_cast h
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hl := log_le_log (by positivity : 0 < (m:ℝ)^2048) h'
  rw [log_pow,log_pow] at hl
  have h2 : log 2 ≤ (0.693147181:ℝ) := by linarith only [log_two_lt_d9]
  have upper := hl.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))
  have kb : (k:ℝ)*693147181 ≤ 2058*2048*1000000000 := by exact_mod_cast hk
  norm_num at upper kb
  linarith only [upper,kb]

end SigmaCert
