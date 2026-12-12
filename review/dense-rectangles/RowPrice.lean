import DenseLower

/-!
For short side `x = h+1`, the admissible long sides range from `x` to
`2*d-x`. Their mean is `d`. Writing `i = d-x`, there are `2*i+1` choices,
and their total deficit is precisely the row bound in `DenseLower`.
-/

open Finset
open scoped BigOperators

namespace RectangleDoubling.Dense

private theorem reverse_rows (f : ℕ → ℤ) (d : ℕ) :
    (∑ h ∈ range d, f (d - (h+1))) = ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', sum_range_succ f d]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]

private theorem row_offsets (i : ℕ) :
    (∑ j ∈ range (2*i+1), (j : ℤ)) = (i : ℤ) * (2 * (i : ℤ) + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2*i.succ+1 = 2*i+1+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_succ]
    ring

private theorem odd_rows (d : ℕ) :
    (∑ i ∈ range d, (2 * (i : ℤ) + 1)) = (d : ℤ)^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem row_pair (d x : ℕ) (hx : x ≤ d) :
    (∑ j ∈ range (2*(d-x)+1), (x : ℤ) * ((x+j : ℕ) : ℤ)) =
      (d : ℤ) * ((d : ℤ) * (2 * ((d-x : ℕ) : ℤ) + 1) -
        ((d-x : ℕ) : ℤ) * (2 * ((d-x : ℕ) : ℤ) + 1)) := by
  rw [← mul_sum]
  simp only [Nat.cast_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    row_offsets, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hx]
  ring

theorem triangle_pair (d : ℕ) :
    6 * (∑ h ∈ range d, ∑ j ∈ range (2*(d-(h+1))+1),
      ((h+1 : ℕ) : ℤ) * ((h+1+j : ℕ) : ℤ)) =
      (d : ℤ)^2 * ((d : ℤ)+1) * (2*(d : ℤ)+1) := by
  let f : ℕ → ℤ := fun i => (d : ℤ) *
    ((d : ℤ) * (2 * (i : ℤ) + 1) - (i : ℤ) * (2 * (i : ℤ) + 1))
  calc
    _ = 6 * (∑ h ∈ range d, f (d-(h+1))) := by
      congr 1
      apply sum_congr rfl
      intro h hh
      exact row_pair d (h+1) (mem_range.mp hh)
    _ = _ := by
      rw [reverse_rows]
      dsimp only [f]
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, odd_rows]
      linarith only [congrArg (fun z : ℤ => (d : ℤ) * z) (rows_sum d)]

theorem triangle_cost (d : ℕ) :
    6 * (∑ h ∈ range d, ∑ j ∈ range (2*(d-(h+1))+1),
      (2*(d : ℤ) - ((h+1 : ℕ) : ℤ) - ((h+1+j : ℕ) : ℤ))) =
      (d : ℤ) * ((d : ℤ)-1) * (4*(d : ℤ)+1) := by
  let f : ℕ → ℤ := fun i => (i : ℤ) * (2 * (i : ℤ) + 1)
  calc
    _ = 6 * (∑ h ∈ range d, f (d-(h+1))) := by
      congr 1
      apply sum_congr rfl
      intro h hh
      have hx : h+1 ≤ d := mem_range.mp hh
      dsimp only [f]
      simp only [Nat.cast_add, sum_sub_distrib, sum_add_distrib, sum_const,
        card_range, nsmul_eq_mul, row_offsets, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_sub hx]
      ring
    _ = _ := by
      rw [reverse_rows]
      exact rows_sum d

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.triangle_pair
#print axioms RectangleDoubling.Dense.triangle_cost
