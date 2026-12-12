import RectangleDoubling
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For a threshold `2*d`, a tile with short side `d-i` can have positive
deficit `2*d - (w+h)` only in the range from 1 to `2*i`. Distinct shapes
make those deficits distinct within each row of fixed short side.
-/

open Finset
open scoped BigOperators

namespace RectangleDoubling.Dense

private theorem twice_triangle (m : ℕ) :
    2 * (∑ j ∈ range m, (j : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

theorem row_bound {T : Finset Rect} {d i : ℕ} (hd : DifferentShapes T)
    (hf : ∀ r ∈ T, i = d - min r.w r.h ∧ r.w + r.h < 2*d) :
    (∑ r ∈ T, (2 * (d : ℤ) - ((r.w + r.h : ℕ) : ℤ))) ≤
      (i : ℤ) * (2 * (i : ℤ) + 1) := by
  let g : Rect → ℕ := fun r => 2*d - (r.w + r.h)
  have hinj : ∀ r ∈ T, ∀ s ∈ T, g r = g s → r = s := by
    intro r hr s hs he
    by_contra hne
    have hr' := hf r hr
    have hs' := hf s hs
    dsimp only [g] at he
    have hp : (r.w = s.w ∧ r.h = s.h) ∨ (r.w = s.h ∧ r.h = s.w) := by omega
    exact hp.elim (hd r hr s hs hne).1 (hd r hr s hs hne).2
  have hsub : T.image g ⊆ range (2*i+1) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    have := hf r hr
    rw [mem_range]
    dsimp only [g]
    omega
  calc
    _ = ∑ j ∈ T.image g, (j : ℤ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro r hr
      have := (hf r hr).2
      dsimp only [g]
      omega
    _ ≤ ∑ j ∈ range (2*i+1), (j : ℤ) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      omega
    _ = _ := by
      have h := twice_triangle (2*i+1)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
      linarith only [h]

theorem rows_sum (d : ℕ) :
    6 * (∑ i ∈ range d, (i : ℤ) * (2 * (i : ℤ) + 1)) =
      (d : ℤ) * ((d : ℤ) - 1) * (4 * (d : ℤ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- A lower bound obtained by charging every possible positive deficit once. -/
theorem lower {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) (d : ℕ) :
    6 * (wall (square n) S + 2 * (n : ℤ)) +
      (d : ℤ) * ((d : ℤ) - 1) * (4 * (d : ℤ) + 1) ≥
      12 * (d : ℤ) * (S.card : ℤ) := by
  have h : (∑ r ∈ S, (2 * (d : ℤ) - ((r.w + r.h : ℕ) : ℤ))) ≤
      ∑ i ∈ range d, (i : ℤ) * (2 * (i : ℤ) + 1) := by
    calc
      _ ≤ ∑ r ∈ S, ∑ i ∈ range d, if i = d - min r.w r.h then
            (if r.w + r.h < 2*d then 2 * (d : ℤ) - ((r.w + r.h : ℕ) : ℤ)
              else 0) else 0 := by
        apply sum_le_sum
        intro r hr
        by_cases hp : r.w + r.h < 2*d
        · rcases (ht.1.1 r hr).1 with ⟨hw, hh⟩
          have hi : d - min r.w r.h ∈ range d := mem_range.mpr (by omega)
          simp [sum_ite_eq', hi, hp]
        · simp only [if_neg hp, ite_self, sum_const_zero]
          omega
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← sum_filter, ← sum_filter]
        refine row_bound (hd.subset ?_) ?_
        · intro r hr
          exact (mem_filter.mp (mem_filter.mp hr).1).1
        · intro r hr
          rcases mem_filter.mp hr with ⟨hr', hp⟩
          exact ⟨(mem_filter.mp hr').2, hp⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  simp only [wall, square, Nat.cast_sum]
  linarith only [h, rows_sum d]

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.row_bound
#print axioms RectangleDoubling.Dense.rows_sum
#print axioms RectangleDoubling.Dense.lower
