import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Valuation.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem nat_valuation_le_one (w : Valuation ℝ Γ) (n : ℕ) : w (n : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, w.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih w.map_one.le

private theorem nat_valuation_power (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    (n : ℕ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : ℝ) = w 5 ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 5 (by decide)
  have hcop : Nat.Coprime m 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by decide)
  have hprod : (m : ℝ) * (b : ℝ) = 1 + 5 * (↑(m * b / 5 : ℕ) : ℝ) := by
    have h := (Nat.mod_add_div (m * b) 5).symm
    rw [hb] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun r : ℕ => (r : ℝ)) h
  have hsmall : w (5 * (↑(m * b / 5 : ℕ) : ℝ)) < w 1 := by
    rw [w.map_one, w.map_mul]
    exact (mul_le_of_le_one_right zero_le (nat_valuation_le_one w _)).trans_lt h5
  have hm1 : w (m : ℝ) = 1 := by
    apply le_antisymm (nat_valuation_le_one w m)
    calc
      1 = w ((m : ℝ) * (b : ℝ)) := by
        rw [hprod, w.map_add_eq_of_lt_left hsmall, w.map_one]
      _ ≤ w (m : ℝ) := by
        rw [w.map_mul]
        exact mul_le_of_le_one_right zero_le (nat_valuation_le_one w b)
  exact ⟨k, by rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, w.map_mul,
    w.map_pow, hm1, mul_one]⟩

/-- A valuation making 5 small takes only integral powers of its value on nonzero rationals. -/
theorem rational_valuation_power (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    (q : ℚ) (hq : q ≠ 0) : ∃ k : ℤ, w (q : ℝ) = w 5 ^ k := by
  have h5ne : w 5 ≠ 0 := w.ne_zero_iff.mpr (by simp)
  obtain ⟨a, ha⟩ := nat_valuation_power w h5 q.num.natAbs
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
  obtain ⟨b, hb⟩ := nat_valuation_power w h5 q.den q.den_ne_zero
  have hnum : w (q.num : ℝ) = w 5 ^ a := by
    rcases Int.natAbs_eq q.num with h | h
    · rw [h, Int.cast_natCast, ha]
    · rw [h, Int.cast_neg, Int.cast_natCast, w.map_neg, ha]
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  rw [Rat.cast_def, w.map_div, hnum, hb, zpow_sub₀ h5ne, zpow_natCast, zpow_natCast]

/-- The nonzero terms have distinct valuations, with exponents distinguished modulo N. -/
theorem power_independent (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : w u ^ N = w 5)
    (p : Polynomial ℚ) (hp : p ≠ 0) (hdeg : p.natDegree < N) :
    Polynomial.aeval u p ≠ 0 := by
  have hu0 : w u ≠ 0 := by
    intro h
    rw [h, zero_pow hN.ne'] at hu
    exact (w.ne_zero_iff.mpr (by simp : (5 : ℝ) ≠ 0)) hu.symm
  have hu1 : w u ≠ 1 := by
    intro h
    rw [h, one_pow] at hu
    exact h5.ne hu.symm
  let f : ℕ → ℝ := fun i => (p.coeff i : ℝ) * u ^ i
  have hval (i : ℕ) (hi : i ∈ p.support) :
      ∃ k : ℤ, w (f i) = w u ^ ((i : ℤ) + (N : ℤ) * k) := by
    obtain ⟨k, hk⟩ := rational_valuation_power w h5 (p.coeff i)
      (Polynomial.mem_support_iff.mp hi)
    refine ⟨k, ?_⟩
    dsimp only [f]
    rw [w.map_mul, w.map_pow, hk, zpow_add₀ hu0, zpow_mul, zpow_natCast,
      zpow_natCast, hu, mul_comm]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => w (f i))
    (Polynomial.support_nonempty.mpr hp)
  obtain ⟨l, hl⟩ := hval j hj
  have hjN := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt hdeg
  have hlt : ∀ i ∈ p.support \ {j}, w (f i) < w (f j) := by
    intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    refine lt_of_le_of_ne (hmax i his) ?_
    intro h
    obtain ⟨k, hk⟩ := hval i his
    have hiN := (Polynomial.le_natDegree_of_mem_supp i his).trans_lt hdeg
    rw [hk, hl] at h
    have hexp := zpow_right_injective₀ (zero_lt_iff.mpr hu0) hu1 h
    have hmod := congrArg (fun t : ℤ => t % (N : ℤ)) hexp
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt hiN,
      Nat.mod_eq_of_lt hjN, Int.natCast_inj] at hmod
    exact hij (Finset.mem_singleton.mpr hmod)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change (∑ i ∈ p.support, f i) ≠ 0
  apply w.ne_zero_iff.mp
  rw [w.map_sum_eq_of_lt hj hlt, hl]
  exact zpow_ne_zero _ hu0

end BoundaryPacking

#print axioms BoundaryPacking.rational_valuation_power
#print axioms BoundaryPacking.power_independent
