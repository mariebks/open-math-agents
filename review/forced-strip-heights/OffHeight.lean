import ProfileLower

namespace RectangleDoubling.Profile

/-- Below the tail cutoff, any height other than `d+1` admits a price
that beats the central construction by at least one unit. -/
theorem offHeight {d z H : ℕ} (hd : 1 ≤ d) (hz : 4*(4*d+2)^3 ≤ z)
    (hh : 2 ≤ H) (hne : H ≠ d+1) (hk : H ≤ 4*d+2) :
    Test (4*z*z) (4*d*z+1) ((2*d+1)*(4*z*z)+9*d*z+5*d+1) H := by
  let K := 4*d+2
  let C := 4*K^2
  have hKC : K*C ≤ z := by
    calc
      K*C = 4*(4*d+2)^3 := by dsimp only [C,K]; ring
      _ ≤ z := hz
  have hK : K ≤ C := by
    dsimp only [C,K]
    linarith only [hd, Nat.zero_le (d*d)]
  have hC : C ≤ z := by
    simpa only [one_mul] using
      (Nat.mul_le_mul_right C (show 1 ≤ K by omega)).trans hKC
  have hz1 : 1 ≤ z := by omega
  have hm : 2 ≤ 4*z*z := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (show 2 ≤ 4*z by omega) hz1
  -- The quadratic loss uses at most one eighth of the guaranteed gain.
  have hquad : (H-1)*C^2 ≤ z*C := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right C
      ((Nat.mul_le_mul_right C (show H-1 ≤ K by omega)).trans hKC)
  have hcost : 8*H + 16*H*d*z + 36*d*z + 20*d + 4 ≤ 7*z*C := by
    have hb : 8*H + 16*H*d + 56*d + 4 ≤ 7*C := by
      dsimp only [C,K]
      linarith only [hk, Nat.mul_le_mul_right d hk, hd, Nat.zero_le (d*d)]
    linarith only [Nat.mul_le_mul_right z hb,
      Nat.mul_le_mul_left (8*H+20*d+4) hz1]
  -- Expand at price 4*z. The sign of d-(H-1) determines the shift.
  have hprice : ∃ a : ℕ, 2*H ≤ a ∧
      4*((2*d+1)*(4*z*z)) + (H-1)*(a*a) + 8*z*C ≤
        4*H*(4*z*z) + 2*a*(4*d*z) + (H-1)*C^2 := by
    have hheight := congrArg (fun x : ℕ => x*(4*z*z)) (show H-1+1=H by omega)
    by_cases h : H < d+1
    · refine ⟨4*z+C, by omega, ?_⟩
      have hgap := Nat.mul_le_mul_right (z*C) (show H-1+1 ≤ d by omega)
      linarith only [hheight, hgap]
    · refine ⟨4*z-C, by omega, ?_⟩
      have hgap := Nat.mul_le_mul_right (z*C) (show d+1 ≤ H-1 by omega)
      have he := Nat.sub_add_cancel (show C ≤ 4*z by omega)
      have hw := congrArg (fun x : ℕ => x*(4*d*z)) he
      have hs := congrArg (fun x : ℕ => (H-1)*(x*x)) he
      have hc := congrArg (fun x : ℕ => (H-1)*x*C) he
      linarith only [hheight, hgap, hw, hs, hc]
  obtain ⟨a, ha, hb⟩ := hprice
  refine ⟨H, a, le_rfl, ha, ?_⟩
  rw [Nat.add_sub_cancel]
  have hdef : min (H-1) a * (a*(a-1)) ≤ (H-1)*(a*a) :=
    Nat.mul_le_mul (min_le_left _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hwidth := congrArg (fun x : ℕ => x*(4*d*z)) (Nat.sub_add_cancel ha)
  have hsize := congrArg (fun x : ℕ => 4*H*x) (Nat.sub_add_cancel hm)
  linarith only [hb, hquad, hcost, hdef, hwidth, hsize]

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.offHeight
