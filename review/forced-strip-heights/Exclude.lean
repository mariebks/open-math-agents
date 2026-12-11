import OffHeight

namespace RectangleDoubling.Profile

theorem exclude {d z H : ℕ} (hd : 1 ≤ d) (hz : 4*(4*d+2)^3 ≤ z)
    (hh : 2 ≤ H) (hne : H ≠ d+1) :
    Test (4*z*z) (4*d*z+1) ((2*d+1)*(4*z*z)+9*d*z+5*d+1) H := by
  let K := 4*d+2
  have hK : K = 4*d+2 := rfl
  rcases le_total H K with hk|hk
  · exact offHeight hd hz hh hne hk
  apply tail hk
  have hkz : 4*K ≤ z := by
    have ha : 1 ≤ K^2 := by nlinarith
    have hb := Nat.mul_le_mul_left (4*K) ha
    change 4*K^3 ≤ z at hz
    linarith
  have hgap : 9*d*z+5*d+1 ≤ 4*z*z := by
    nlinarith [Nat.mul_le_mul_right z hkz]
  have hbase : 4*(2*d+2) ≤ 3*K := by omega
  have hm : 2 ≤ 4*z*z := by nlinarith
  have hpoly : 8*K*K+8 ≤ 4*z*z := by
    nlinarith [Nat.mul_le_mul hkz hkz]
  have hcost : 4*K*(4*z*z-2)+4*K*2=4*K*(4*z*z) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  have hdef := Nat.mul_le_mul_left (2*K)
    (Nat.mul_le_mul_left (2*K) (Nat.sub_le (2*K) 1))
  linarith only [hgap,Nat.mul_le_mul_right (4*z*z) hbase,
    Nat.mul_le_mul_left K hpoly,hcost,hdef]

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.exclude
