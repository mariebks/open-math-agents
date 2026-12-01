import SigmaCert.Orbit

namespace SigmaCert
open Real OMA.S_oeis_a007497

def OtherAt (n : ℕ) : Prop :=
  (2 ≤ n → (1/2:ℝ) * log n < (a (n+1):ℝ) / a n) ∧ (34 < n → 9 ∣ a n)

def otherRows : List Row → ℕ → Bool
  | [], _ => true
  | r :: rs, n =>
    decide (n < 2 ∨ (n^2048 ≤ 2^(r.k+1) ∧
      693148 * (r.k+1) * value r.fs < 2 * 2048000000 * sigmaValue r.fs)) &&
    decide (n ≤ 34 ∨ 9 ∣ value r.fs) && otherRows rs (n+1)

private theorem index_log_upper {n k : ℕ} (hn : 0 < n) (h : n^2048 ≤ 2^k) :
    log n ≤ (k:ℝ)*0.693148 / 2048 := by
  have h' : (n:ℝ)^2048 ≤ (2:ℝ)^k := by exact_mod_cast h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := log_le_log (by positivity : 0 < (n:ℝ)^2048) h'
  rw [log_pow,log_pow] at hl
  have h2 : log 2 ≤ (0.693148:ℝ) := by linarith only [log_two_lt_d9]
  have hm := hl.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))
  norm_num at hm
  linarith only [hm]

theorem otherRows_sound (rs : List Row) {start m finish target : ℕ}
    (hc : validRows rs start m finish target = true) (htest : otherRows rs start = true)
    (hs : a start = m) : ∀ n, start ≤ n → n < finish → OtherAt n := by
  induction rs generalizing start m with
  | nil =>
    simp only [validRows,decide_eq_true_eq] at hc
    intros
    omega
  | cons r rs ih =>
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hstart,hpos,hm⟩,hfac⟩,_⟩,hrest⟩ := hc
    simp only [otherRows,Bool.and_eq_true,decide_eq_true_eq] at htest
    obtain ⟨⟨hbound,hdiv⟩,hnext⟩ := htest
    have hstep : a (start+1) = ArithmeticFunction.sigma 1 (a start) := by
      cases start with
      | zero => omega
      | succ k => rfl
    have hy : a (start+1) = sigmaValue r.fs := by rw [hstep,hs,←hm,sigma_sound _ hfac]
    intro n hlo hhi
    by_cases heq : n = start
    · subst n
      constructor
      · intro htwo
        obtain ⟨hpow,hnumer⟩ := hbound.resolve_left (by omega)
        have hlog := index_log_upper hstart hpow
        rw [hm] at hnumer
        have hr : (693148:ℝ)*((r.k:ℝ)+1)*(m:ℝ) < 2*2048000000*(sigmaValue r.fs:ℝ) := by
          exact_mod_cast hnumer
        rw [hy,hs]
        apply (lt_div_iff₀ (by exact_mod_cast hpos)).2
        have h := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m)
        push_cast at h
        nlinarith only [hr,h]
      · intro hlarge
        rw [hs,←hm]
        exact hdiv.resolve_left (by omega)
    · exact ih hrest hnext hy n (by omega) hhi

end SigmaCert
