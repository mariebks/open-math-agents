import RectangleDoubling

namespace RectangleDoubling.Dense

/-- The square has room for the rows of six-tile blocks and the reserved margins.
The number of columns is capped at the number of blocks. -/
theorem parameters (n m d : ℕ) (hd : 10 ≤ d) (hm : m ≤ (d-1)^2)
    (hm' : (d-2)^2 ≤ m) (hn : 10*d+30 ≤ n)
    (ha : d^2*(d+1)^2 ≤ 3*(n-8*d)^2) :
    ∃ K C t : ℕ, 0 < C ∧ C ≤ K ∧ 0 < t ∧ t ≤ 6 ∧ m = 6*K+2+t ∧
      6*K+2 ≤ d*(d-1) ∧ C*(2*d)+2*d ≤ n ∧ (K/C+1)*(d+1)+21 ≤ n := by
  let K := (m-3)/6
  let L := (n-2*d)/(2*d)
  have hm64 : 64 ≤ m := by
    rw [pow_two] at hm'
    exact le_trans (Nat.mul_le_mul (by omega : 8 ≤ d-2) (by omega : 8 ≤ d-2)) hm'
  have hmb : m ≤ d*(d-1) := by
    rw [pow_two] at hm
    exact le_trans hm (Nat.mul_le_mul_right (d-1) (by omega))
  have hq : 6*K + (m-3)%6 = m-3 := Nat.div_add_mod (m-3) 6
  have hr := Nat.mod_lt (m-3) (by decide : 0 < 6)
  have hk : 0 < K := by omega
  have hblocks : 6*K+2 ≤ d*(d-1) := by omega
  have hl : (2*d)*L + (n-2*d)%(2*d) = n-2*d := Nat.div_add_mod (n-2*d) (2*d)
  rw [Nat.mul_comm (2*d) L] at hl
  have hlr := Nat.mod_lt (n-2*d) (by omega : 0 < 2*d)
  have hwidth : n-8*d ≤ L*(2*d) := by omega
  have hlpos : 0 < L := by
    by_contra hh
    rw [Nat.eq_zero_of_not_pos hh, zero_mul] at hwidth
    omega
  refine ⟨K, min K L, (m-3)%6+1, by omega, min_le_left _ _, by omega, by omega,
    by omega, hblocks, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2*d) (min_le_right K L)
    omega
  by_cases h : K ≤ L
  · rw [min_eq_left h, Nat.div_self hk]
    omega
  rw [min_eq_right (by omega : L ≤ K)]
  have hcount : 6*K ≤ d*(d+1) :=
    le_trans (by omega : 6*K ≤ d*(d-1)) (Nat.mul_le_mul_left d (by omega))
  have hrows : 3*(L*(2*d))*((K/L)*(d+1)) ≤ 3*(L*(2*d))*(n-8*d) := by
    calc
      _ = (6*((K/L)*L))*(d*(d+1)) := by ring
      _ ≤ (6*K)*(d*(d+1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.div_mul_le_self K L))
      _ ≤ (d*(d+1))*(d*(d+1)) := Nat.mul_le_mul_right _ hcount
      _ = d^2*(d+1)^2 := by ring
      _ ≤ 3*(n-8*d)^2 := ha
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hwidth)
  have hscale : 0 < 3*(L*(2*d)) := Nat.mul_pos (by decide) (Nat.mul_pos hlpos (by omega))
  have hheight := Nat.le_of_mul_le_mul_left hrows hscale
  rw [Nat.add_mul, one_mul]
  omega

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.parameters
