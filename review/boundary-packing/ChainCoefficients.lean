import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem chain_nat_le (w : Valuation ℝ Γ) (n : ℕ) : w (n : ℝ) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, w.map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih w.map_one.le

private theorem chain_mul_le (w : Valuation ℝ Γ) {x y : ℝ} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [w.map_mul]
  exact mul_le_mul_of_nonneg hx hy zero_le zero_le

private theorem chain_square_le (w : Valuation ℝ Γ) {q M : Γ} (hq : q ≤ 1)
    {v d : ℝ} (hv : w v ≤ M) (hd : w d ≤ q * M) :
    w ((v + d) ^ 2 - v ^ 2) ≤ q * M ^ 2 := by
  have hd' : w d ≤ M := hd.trans (mul_le_of_le_one_left zero_le hq)
  rw [show (v + d) ^ 2 - v ^ 2 = d * (v + (v + d)) by ring, sq M, ← mul_assoc]
  exact chain_mul_le w hd (w.map_add_le hv (w.map_add_le hv hd'))

/-- After clearing the denominator of the first center, the unperturbed
    quadratic contributes exactly 5⁴ times twice the square of the shift. -/
theorem first_chain_bound (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {M : Γ} (hm : 1 ≤ M) {u z a b : ℝ} (hu : w u ≤ M) (hz : z = u - 42 / 5)
    (ha : w (a - 7) ≤ w 5 ^ 5) (hb : w (b - 30) ≤ w 5 ^ 4) :
    w (z ^ 2 + (a * z + 2 * b) ^ 2 - 72) ≤ w 5 ^ 2 * M ^ 2 := by
  have h42 : w 42 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 42
  have h7 : w 7 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 7
  have h300 : w 300 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 300
  have h10 : w 10 ≤ 1 := by simpa only [Nat.cast_ofNat] using chain_nat_le w 10
  have hs : w (5 * z) ≤ M := by
    rw [show 5 * z = 5 * u - 42 by rw [hz]; ring]
    exact w.map_sub_le ((chain_mul_le w h5.le hu).trans (one_mul M).le) (h42.trans hm)
  let v := 7 * (5 * z) + 300
  let d := (a - 7) * (5 * z) + (b - 30) * 10
  have hv : w v ≤ M :=
    w.map_add_le ((chain_mul_le w h7 hs).trans (one_mul M).le) (h300.trans hm)
  have hd : w d ≤ w 5 ^ 4 * M := by
    have ha' : w (a - 7) ≤ w 5 ^ 4 :=
      ha.trans (pow_le_pow_of_le_one zero_le h5.le (by decide : 4 ≤ (5 : ℕ)))
    exact w.map_add_le (chain_mul_le w ha' hs) (chain_mul_le w hb (h10.trans hm))
  have he : (5 : ℝ) ^ 2 * (z ^ 2 + (a * z + 2 * b) ^ 2 - 72) =
      ((v + d) ^ 2 - v ^ 2) + 5 ^ 4 * (u * u + u * u) := by
    dsimp only [v, d]
    rw [hz]
    ring
  have hpos : 0 < w 5 := zero_lt_iff.mpr (w.ne_zero_iff.mpr (by simp))
  apply (mul_le_mul_iff_right₀ (pow_pos hpos 2)).mp
  rw [← w.map_pow, ← w.map_mul, he]
  have huu : w (u * u) ≤ M ^ 2 := by rw [sq]; exact chain_mul_le w hu hu
  have hp : w ((5 : ℝ) ^ 4) ≤ w 5 ^ 4 := (w.map_pow 5 4).le
  have hbound := w.map_add_le (chain_square_le w (pow_le_one₀ zero_le h5.le) hv hd)
    (chain_mul_le w hp (w.map_add_le huu huu))
  simpa only [w.map_pow, ← mul_assoc, ← pow_add, Nat.reduceAdd] using hbound

/-- The congruences on the two affine terms control the error for each
    subsequent link, including the last one with the prescribed endpoint. -/
theorem next_chain_bound (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {M : Γ} (hm : 1 ≤ M) {x y D E a : ℝ} (hx : w x ≤ M) (hy : w y ≤ M)
    (hD : w (D - 1) ≤ w 5 ^ 2) (hE : w (E - 1) ≤ w 5 ^ 2)
    (ha : w (a - 1) ≤ w 5 ^ 2) :
    w ((D + x - y) ^ 2 + (E + a * (x + y)) ^ 2 -
      (2 + 4 * x + 2 * x ^ 2 + 2 * y ^ 2)) ≤ w 5 ^ 2 * M ^ 2 := by
  have h1 : w 1 ≤ M := w.map_one.le.trans hm
  have hq : w 5 ^ 2 ≤ 1 := pow_le_one₀ zero_le h5.le
  have hM : w 5 ^ 2 ≤ w 5 ^ 2 * M := le_mul_of_one_le_right zero_le hm
  have hxy := w.map_add_le hx hy
  have hleft := chain_square_le w hq (w.map_sub_le (w.map_add_le h1 hx) hy) (hD.trans hM)
  have hright := chain_square_le w hq (w.map_add_le h1 hxy)
    (w.map_add_le (hE.trans hM) (chain_mul_le w ha hxy))
  rw [show (D + x - y) ^ 2 + (E + a * (x + y)) ^ 2 -
      (2 + 4 * x + 2 * x ^ 2 + 2 * y ^ 2) =
      ((1 + x - y + (D - 1)) ^ 2 - (1 + x - y) ^ 2) +
      ((1 + (x + y) + ((E - 1) + (a - 1) * (x + y))) ^ 2 - (1 + (x + y)) ^ 2) by ring]
  exact w.map_add_le hleft hright

end BoundaryPacking

#print axioms BoundaryPacking.first_chain_bound
#print axioms BoundaryPacking.next_chain_bound
