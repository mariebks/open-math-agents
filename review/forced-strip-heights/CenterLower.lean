import ProfileLower

namespace RectangleDoubling.Profile

/-- At the center of the profile, the price `4*z` cancels the linear
height cost up to height `4*d+2`. Above that height use the fixed cap. -/
theorem central_test {d z v : ℕ} (hd : 1 ≤ d) (hz : 10*(d+1) ≤ z)
    (hv : v + 2*(4*d+2)*(2*d*z+1) ≤ (2*d+1)*(4*z*z)) :
    ∀ H : ℕ, 2 ≤ H → Test (4*z*z) (4*d*z+1) v H := by
  intro H hH
  have hm : 2 ≤ 4*z*z := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul (show 2 ≤ 4*z by omega) (show 1 ≤ z by omega)
  have hcost (k : ℕ) : 4*k*(4*z*z-2) + 4*k*2 = 4*k*(4*z*z) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  rcases le_total H (4*d+2) with hk | hk
  · have ha : 2*H ≤ 4*z := by omega
    refine ⟨H,4*z,le_rfl,ha,?_⟩
    rw [Nat.add_sub_cancel]
    have hdef : min (H-1) (4*z) * (4*z*(4*z-1)) ≤ (H-1)*(4*z*(4*z)) :=
      Nat.mul_le_mul (min_le_left _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hprice := Nat.mul_le_mul_right (2*d*z+1) (Nat.mul_le_mul_left 2 hk)
    have hwidth := congrArg (fun x : ℕ => x*(4*d*z)) (Nat.sub_add_cancel ha)
    have hheight := congrArg (fun x : ℕ => x*(4*z*(4*z)))
      (show H-1+1=H by omega)
    linarith only [hv, hdef, hprice, hwidth, hheight, hcost H]
  · apply tail hk
    have hv' : v ≤ (2*d+1)*(4*z*z) := (Nat.le_add_right _ _).trans hv
    have hs : (4*d+2)*(4*d+2)+1 ≤ z*z := by
      have h : (4*d+2)+1 ≤ z := by omega
      nlinarith only [Nat.mul_le_mul h h, hd]
    have hc := Nat.mul_le_mul_left (8*(4*d+2)) hs
    have hdef := Nat.mul_le_mul_left (2*(4*d+2))
      (Nat.mul_le_mul_left (2*(4*d+2)) (Nat.sub_le (2*(4*d+2)) 1))
    linarith only [hv', hc, hdef, hcost (4*d+2)]

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.central_test
