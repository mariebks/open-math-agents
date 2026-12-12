import Spacing
import Mathlib.Tactic.Ring

/-!
The roof is the lower envelope of perturbations of tangents to a concave
quadratic. The estimates below allow quarter-unit windows, leaving room
around the tenth-unit windows guaranteed by the spacing argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

noncomputable def roofC (m : ℕ) : ℝ := 1 / (100000 * (m : ℝ)^5)

theorem roofC_pos {m : ℕ} (hm : 2 ≤ m) : 0 < roofC m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold roofC
  exact div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (by linarith only [hm']) _))

theorem roof_scale {m : ℕ} (hm : 2 ≤ m) :
    10 * (m : ℝ)^2 * roofC m = spacingEpsilon m * spacingT m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith only [hm']
  unfold roofC spacingEpsilon spacingT
  rw [← mul_div_assoc, div_mul_div_comm]
  have h₁ : 100000 * (m : ℝ)^5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm0)
  have h₂ : 100 * (m : ℝ) * (100 * (m : ℝ)^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm0) (mul_ne_zero (by norm_num) (pow_ne_zero _ hm0))
  apply (div_eq_div_iff h₁ h₂).2
  ring

private theorem roof_center {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    1 ≤ 2*(i : ℝ)-1 ∧ 2*(i : ℝ)-1 ≤ 2*(m : ℝ)-1 := by
  have h : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
  constructor <;> linarith only [h, h']

/-- The two coefficient errors together move the line by at most c. -/
private theorem roof_error {M c a b v e x : ℝ}
    (hM : 2 ≤ M) (hx : 0 ≤ x) (hx' : x ≤ 3*M)
    (ha : |a + 2*c*v| < c/(10*M)) (hb : |b - (e+c*v^2)| < c/(10*M)) :
    |a*x+b - (e-c*x^2+c*(x-v)^2)| ≤ c := by
  have hδ : 0 ≤ c/(10*M) := (abs_nonneg _).trans ha.le
  have heq : 10*M*(c/(10*M)) = c := mul_div_cancel₀ _ (by linarith only [hM])
  have hsum : (x+1)*(c/(10*M)) ≤ c := by
    exact (mul_le_mul_of_nonneg_right
      (show x+1 ≤ 10*M by linarith only [hx', hM]) hδ).trans_eq heq
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  apply abs_le.mpr
  exact ⟨by linarith only [hsum, mul_le_mul_of_nonneg_right ha₁.le hx, hb₁],
    by linarith only [hsum, mul_le_mul_of_nonneg_right ha₂.le hx, hb₂]⟩

variable {m i j : ℕ} {a b : ℕ → ℝ} {L x : ℝ}

theorem roof_slope (hm : 2 ≤ m)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) : |a i| ≤ 1 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  have hsmall : 10 * (m : ℝ)^2 * roofC m ≤ 1 := by
    rw [roof_scale hm]
    linarith only [he', mul_le_mul_of_nonneg_left ht he.le]
  have hv := roof_center hi him
  have hvlo : 0 ≤ 2*(i : ℝ)-1 := by linarith only [hv.1]
  have hvhi : 1 + 2*(2*(i : ℝ)-1) ≤ 10*(m : ℝ)^2 := by
    linarith only [hv.2, hm', sq_nonneg ((m : ℝ)-1)]
  have hδ : roofC m / (10*(m : ℝ)) ≤ roofC m := by
    apply (div_le_iff₀ (by linarith only [hm'] : 0 < 10*(m : ℝ))).2
    linarith only [hc, mul_le_mul_of_nonneg_left hm' hc.le]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (ha i hi him)
  have hmax := (mul_le_mul_of_nonneg_right hvhi hc.le).trans hsmall
  exact abs_le.mpr ⟨by linarith only [h₁, hδ, hmax],
    by linarith only [h₂, hδ, hmax, mul_nonneg hc.le hvlo]⟩

theorem roof_bounds (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hb : ∀ k, 1 ≤ k → k ≤ m →
      |b k - (spacingEpsilon m + roofC m*(2*(k : ℝ)-1)^2)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) (hx : 0 ≤ x) (hxL : x ≤ L) :
    spacingLo m ≤ a i*x+b i ∧ a i*x+b i ≤ spacingHi m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ)^2 := by
    linarith only [hm', sq_nonneg ((m : ℝ)-1)]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hL
  have hx' : x ≤ 3*(m : ℝ) := by linarith only [hxL, (abs_le.mp hL).2, hm']
  obtain ⟨hl, hu⟩ := abs_le.mp (roof_error hm' hx hx' (ha i hi him) (hb i hi him))
  obtain ⟨hv, hv'⟩ := roof_center hi him
  have hs (z : ℝ) (h : -(3*(m : ℝ)) ≤ z) (h' : z ≤ 3*(m : ℝ)) :
      roofC m*z^2 ≤ roofC m*(9*(m : ℝ)^2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  have hsx := hs x (by linarith only [hx, hm']) hx'
  have hsv := hs (x-(2*(i : ℝ)-1)) (by linarith only [hx, hm', hv'])
    (by linarith only [hx', hv])
  have hslack := mul_le_mul_of_nonneg_left hm2 hc.le
  unfold spacingLo spacingHi
  constructor
  · linarith only [roof_scale hm, hl, hsx, hslack,
      mul_nonneg hc.le (sq_nonneg (x-(2*(i : ℝ)-1)))]
  · linarith only [roof_scale hm, hu, hsv, hslack, mul_nonneg hc.le (sq_nonneg x)]

theorem roof_caps (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (hi : 1 ≤ i) (him : i ≤ m) (hxwin : |x-(2*(i : ℝ)-1)| ≤ 1/4) :
    spacingHi m < x ∧ spacingHi m < L-x := by
  obtain ⟨he, he', _, ht, _⟩ := spacing_parameters hm
  have hH : spacingHi m ≤ 1/100 := by
    unfold spacingHi
    linarith only [he', mul_le_mul_of_nonneg_left ht he.le]
  obtain ⟨hv, hv'⟩ := roof_center hi him
  rw [Nat.cast_mul, Nat.cast_ofNat] at hL
  exact ⟨by linarith only [hH, hv, (abs_le.mp hxwin).1],
    by linarith only [hH, hv', (abs_le.mp hxwin).2, (abs_le.mp hL).1]⟩

theorem roof_strict (hm : 2 ≤ m)
    (ha : ∀ k, 1 ≤ k → k ≤ m →
      |a k + 2*roofC m*(2*(k : ℝ)-1)| < roofC m/(10*(m : ℝ)))
    (hb : ∀ k, 1 ≤ k → k ≤ m →
      |b k - (spacingEpsilon m + roofC m*(2*(k : ℝ)-1)^2)| < roofC m/(10*(m : ℝ)))
    (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hij : i ≠ j) (hxwin : |x-(2*(i : ℝ)-1)| ≤ 1/4) :
    a i*x+b i < a j*x+b j := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := roofC_pos hm
  obtain ⟨hv, hv'⟩ := roof_center hi him
  obtain ⟨hl, hu⟩ := abs_le.mp hxwin
  have hx : 0 ≤ x := by linarith only [hl, hv]
  have hx' : x ≤ 3*(m : ℝ) := by linarith only [hu, hv', hm']
  have hei := (abs_le.mp (roof_error hm' hx hx' (ha i hi him) (hb i hi him))).2
  have hej := (abs_le.mp (roof_error hm' hx hx' (ha j hj hjm) (hb j hj hjm))).1
  have hnear : (x-(2*(i : ℝ)-1))^2 ≤ 1/16 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hfar : 3 ≤ (x-(2*(j : ℝ)-1))^2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [hu, h', sq_nonneg (x-(2*(j : ℝ)-1)+2)]
    · have h' : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith only [hl, h', sq_nonneg (x-(2*(j : ℝ)-1)-2)]
  linarith only [hei, hej, hc, mul_le_mul_of_nonneg_left hnear hc.le,
    mul_le_mul_of_nonneg_left hfar hc.le]

end BoundaryPacking

#print axioms BoundaryPacking.roofC_pos
#print axioms BoundaryPacking.roof_scale
#print axioms BoundaryPacking.roof_slope
#print axioms BoundaryPacking.roof_bounds
#print axioms BoundaryPacking.roof_caps
#print axioms BoundaryPacking.roof_strict
