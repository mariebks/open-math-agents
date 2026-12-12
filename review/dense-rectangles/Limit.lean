import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The lower and upper wall estimates give the same normalized limit. -/

namespace RectangleDoubling.Dense

open Filter

/-- The boundary contribution and the rounding error both vanish after
normalization by the number of tiles times its integer square root. -/
theorem law (n : ℕ → ℕ) (v : ℕ → ℤ)
    (small : Tendsto (fun m : ℕ => (n m : ℝ) / ((m : ℝ) * (m.sqrt : ℝ))) atTop (nhds 0))
    (h : ∀ᶠ m : ℕ in atTop,
      4 * (m : ℤ) * m.sqrt - 6 * (n m : ℤ) ≤ 3 * v m ∧
      3 * v m ≤ (4 * (m.sqrt : ℤ) + 9) * m + 24 * (n m : ℤ)) :
    Tendsto (fun m : ℕ => (v m : ℝ) / ((m : ℝ) * (m.sqrt : ℝ))) atTop
      (nhds (4 / 3 : ℝ)) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact (eventually_ge_atTop (b * b)).mono fun _ hm => Nat.le_sqrt.mpr hm
  have err : Tendsto (fun m : ℕ => (9 : ℝ) / m.sqrt) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).comp hs
  have four : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (nhds 4) := tendsto_const_nhds
  have lo : Tendsto (fun m : ℕ => (4 - 6 * ((n m : ℝ) / ((m : ℝ) * (m.sqrt : ℝ)))) / 3)
      atTop (nhds (4 / 3 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using (four.sub (small.const_mul 6)).div_const 3
  have hi : Tendsto (fun m : ℕ =>
      (4 + 9 / (m.sqrt : ℝ) + 24 * ((n m : ℝ) / ((m : ℝ) * (m.sqrt : ℝ)))) / 3)
      atTop (nhds (4 / 3 : ℝ)) := by
    simpa only [mul_zero, add_zero] using ((four.add err).add (small.const_mul 24)).div_const 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with m hm hp
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hp
    have hs' : 0 < (m.sqrt : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hp)
    have bound := Int.cast_mono (R := ℝ) hm.1
    push_cast at bound
    field_simp
    linarith only [bound]
  · filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with m hm hp
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hp
    have hs' : 0 < (m.sqrt : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hp)
    have bound := Int.cast_mono (R := ℝ) hm.2
    push_cast at bound
    field_simp
    linarith only [bound]

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.law
