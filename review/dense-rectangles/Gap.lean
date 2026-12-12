import RectangleDoubling

namespace RectangleDoubling.Dense

/-- Extract the area contribution from a deficit estimate at two cutoffs. -/
theorem area_gain {s m n d t : ℕ} {v : ℤ} (hsm : s^2 ≤ m)
    (h : 6 * (s : ℤ)^2 * (v + 2 * (n : ℤ)) +
      (s : ℤ)^2 * s * ((s : ℤ) - 1) * (4 * (s : ℤ) + 1) +
      12 * (t : ℤ) * (n : ℤ)^2 ≥
      12 * (s : ℤ)^3 * m + 2 * (t : ℤ) * (d : ℤ)^2 *
        ((d : ℤ) + 1) * (2 * (d : ℤ) + 1)) :
    3 * (s : ℤ)^2 * (v + 2 * (n : ℤ)) ≥
      4 * (m : ℤ) * (s : ℤ)^3 + 2 * (t : ℤ) * ((d : ℤ)^4 - 3 * (n : ℤ)^2) := by
  have hsm' : (s : ℤ)^2 ≤ (m : ℤ) := by exact_mod_cast hsm
  have h₁ := mul_le_mul_of_nonneg_left hsm' (show 0 ≤ 4 * (s : ℤ)^3 by positivity)
  have h₂ : 0 ≤ 3 * (s : ℤ)^4 + (s : ℤ)^3 +
      6 * (t : ℤ) * (d : ℤ)^3 + 2 * (t : ℤ) * (d : ℤ)^2 := by positivity
  linarith only [h, h₁, h₂]

/-- When the normalized area is bounded below the threshold, a cutoff
shift between s/(2k) and s/k yields a uniform gain in the leading term. -/
theorem area_gap {s m n d t k : ℕ} {v : ℤ} (hs : 0 < s) (hst : s = d + t)
    (htlo : s ≤ 2*k*t) (hthi : k*t ≤ s) (hm : m ≤ 2*s^2)
    (hn : k*(3*n^2) + 8*s^4 ≤ k*s^4)
    (h : 3 * (s : ℤ)^2 * (v + 2 * (n : ℤ)) ≥
      4 * (m : ℤ) * (s : ℤ)^3 + 2 * (t : ℤ) * ((d : ℤ)^4 - 3 * (n : ℤ)^2)) :
    3 * (k : ℤ)^2 * (v + 2 * (n : ℤ)) ≥
      (4 * (k : ℤ)^2 + 2) * (m : ℤ) * (s : ℤ) := by
  have htlo' : (s : ℤ) ≤ 2 * (k : ℤ) * t := by exact_mod_cast htlo
  have hthi' : (k : ℤ) * t ≤ (s : ℤ) := by exact_mod_cast hthi
  have hm' : (m : ℤ) ≤ 2 * (s : ℤ)^2 := by exact_mod_cast hm
  have hn' : (k : ℤ) * (3 * (n : ℤ)^2) + 8 * (s : ℤ)^4 ≤
      (k : ℤ) * (s : ℤ)^4 := by exact_mod_cast hn
  have hloss : (s : ℤ)^4 ≤ (d : ℤ)^4 + 4 * (t : ℤ) * (s : ℤ)^3 := by
    rw [hst, Nat.cast_add]
    have hpos : 0 ≤ 6 * (d : ℤ)^2 * (t : ℤ)^2 +
        8 * (d : ℤ) * (t : ℤ)^3 + 3 * (t : ℤ)^4 := by positivity
    linarith only [hpos]
  have hgap : 4 * (s : ℤ)^4 ≤ (k : ℤ) * ((d : ℤ)^4 - 3 * (n : ℤ)^2) := by
    linarith only [hn', mul_le_mul_of_nonneg_left hloss (Int.ofNat_nonneg k),
      mul_le_mul_of_nonneg_left hthi' (show 0 ≤ 4 * (s : ℤ)^3 by positivity)]
  refine (mul_le_mul_iff_right₀ (show 0 < (s : ℤ)^2 by positivity)).mp ?_
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℤ)^2 by positivity),
    mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * (k : ℤ) * t by positivity),
    mul_le_mul_of_nonneg_left htlo' (show 0 ≤ 4 * (s : ℤ)^4 by positivity),
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * (s : ℤ)^3 by positivity)]

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.area_gain
#print axioms RectangleDoubling.Dense.area_gap
