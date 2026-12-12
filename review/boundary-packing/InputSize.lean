import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Rat.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OMA.S_mo_512085

structure Input where
  vertices : List (ℚ × ℚ)
  pointCount : ℕ

def encodeNat (n : ℕ) : List Bool :=
  let bits := (Nat.digits 2 n).map fun b => b == 1
  List.replicate bits.length true ++ [false] ++ bits

def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ encodeNat x.den

def encodeInput (I : Input) : List Bool :=
  List.replicate I.pointCount true ++ [false] ++ encodeNat I.vertices.length ++
    (I.vertices.map fun p => encodeRat p.1 ++ encodeRat p.2).flatten

/-- A common bound for both parts of a reduced rational. -/
def RatBound (x : ℚ) (B : ℕ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B

namespace RatBound

variable {x y : ℚ} {A B : ℕ}

theorem mono (hx : RatBound x A) (h : A ≤ B) : RatBound x B :=
  ⟨hx.1.trans h, hx.2.trans h⟩

theorem intCast {n : ℤ} (hn : n.natAbs ≤ B) (hB : 1 ≤ B) : RatBound (n : ℚ) B :=
  ⟨hn, hB⟩

theorem natCast {n : ℕ} (hn : n ≤ B) (hB : 1 ≤ B) : RatBound (n : ℚ) B :=
  ⟨hn, hB⟩

/-- The common factor removed when reducing the fraction has absolute value at least one. -/
theorem intDiv {n d : ℤ} (hd : d ≠ 0) (hnB : n.natAbs ≤ B) (hdB : d.natAbs ≤ B) :
    RatBound ((n : ℚ) / d) B := by
  rw [← Rat.divInt_eq_div]
  generalize he : Rat.divInt n d = q
  rcases q with ⟨a, b, hb, hc⟩
  obtain ⟨r, hr, hn, hd'⟩ := Rat.divInt_num_den hd he
  rw [hn, Int.natAbs_mul] at hnB
  rw [hd', Int.natAbs_mul, Int.natAbs_natCast] at hdB
  have hp := Int.natAbs_pos.mpr hr
  exact ⟨(Nat.le_mul_of_pos_right a.natAbs hp).trans hnB,
    (Nat.le_mul_of_pos_right b hp).trans hdB⟩

theorem intDivNat {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hnB : n.natAbs ≤ B) (hdB : d ≤ B) :
    RatBound ((n : ℚ) / d) B := by
  rw [← Rat.mkRat_eq_div, ← Rat.divInt_ofNat, Rat.divInt_eq_div]
  exact intDiv (Int.natCast_ne_zero.mpr hd) hnB hdB

theorem neg (hx : RatBound x A) : RatBound (-x) A := by
  simpa only [RatBound, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using hx

theorem inv (hx : RatBound x A) : RatBound x⁻¹ A := by
  by_cases h : x.num = 0
  · have hA : 1 ≤ A := Nat.le_trans x.pos hx.2
    simp only [RatBound, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign,
      if_pos h, Nat.zero_mul]
    exact ⟨Nat.zero_le _, hA⟩
  · simpa only [RatBound, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign,
      if_neg h, Nat.one_mul, Int.natAbs_natCast] using And.intro hx.2 hx.1

theorem add (hx : RatBound x A) (hy : RatBound y B) :
    RatBound (x + y) (2 * (A * B)) := by
  rw [Rat.add_def', Rat.mkRat_eq_div, Nat.two_mul]
  refine intDivNat (Nat.mul_ne_zero x.den_nz y.den_nz) ?_ ?_
  · refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.mul_comm y.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  · exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right _ _)

theorem sub (hx : RatBound x A) (hy : RatBound y B) :
    RatBound (x - y) (2 * (A * B)) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : RatBound x A) (hy : RatBound y B) : RatBound (x * y) (A * B) := by
  rw [Rat.mul_def', Rat.mkRat_eq_div]
  refine intDivNat (Nat.mul_ne_zero x.den_nz y.den_nz) ?_ (Nat.mul_le_mul hx.2 hy.2)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx.1 hy.1

theorem div (hx : RatBound x A) (hy : RatBound y B) : RatBound (x / y) (A * B) := by
  rw [Rat.div_def]
  exact hx.mul hy.inv

theorem pow (hx : RatBound x A) (k : ℕ) : RatBound (x ^ k) (A ^ k) := by
  simp only [RatBound, Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  exact ⟨Nat.pow_le_pow_left hx.1 k, Nat.pow_le_pow_left hx.2 k⟩

end RatBound

private theorem binary_length_le (n : ℕ) : (Nat.digits 2 n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.pos_of_ne_zero hn
    have hd := Nat.div_lt_self hp (show 1 < 2 by decide)
    rw [Nat.digits_def' (show 1 < 2 by decide) hp, List.length_cons]
    exact Nat.succ_le_of_lt ((ih _ hd).trans_lt hd)

private theorem encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ 2 * n + 1 := by
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_map,
    List.length_cons, List.length_nil]
  have := binary_length_le n
  omega

private theorem encodeRat_length_le {x : ℚ} {B : ℕ} (hx : RatBound x B) :
    (encodeRat x).length ≤ 4 * B + 3 := by
  rw [encodeRat, List.length_append, encodeInt, List.length_cons]
  have hn := encodeNat_length_le x.num.natAbs
  have hd := encodeNat_length_le x.den
  obtain ⟨h₁, h₂⟩ := hx
  omega

private theorem vertices_length_le {vs : List (ℚ × ℚ)} {B : ℕ}
    (hv : ∀ v ∈ vs, RatBound v.1 B ∧ RatBound v.2 B) :
    (vs.map fun p => encodeRat p.1 ++ encodeRat p.2).flatten.length ≤
      vs.length * (8 * B + 6) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hx, hy⟩ := hv v List.mem_cons_self
    have h₁ := encodeRat_length_le hx
    have h₂ := encodeRat_length_le hy
    have htail := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/-- A polynomial majorant suffices, so we may charge one bit per unit of magnitude
for the binary digits, including those in the vertex count. -/
theorem encoded_input_bound {I : Input} {k B : ℕ} (hk : I.vertices.length ≤ k)
    (hv : ∀ v ∈ I.vertices, RatBound v.1 B ∧ RatBound v.2 B) :
    (encodeInput I).length ≤ I.pointCount + 2 + k * (8 * B + 8) := by
  have hn := encodeNat_length_le I.vertices.length
  have hs := (vertices_length_le hv).trans (Nat.mul_le_mul_right _ hk)
  simp only [encodeInput, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  rw [Nat.mul_add k] at hs ⊢
  omega

end OMA.S_mo_512085

#print axioms OMA.S_mo_512085.RatBound.mono
#print axioms OMA.S_mo_512085.RatBound.intCast
#print axioms OMA.S_mo_512085.RatBound.natCast
#print axioms OMA.S_mo_512085.RatBound.intDiv
#print axioms OMA.S_mo_512085.RatBound.intDivNat
#print axioms OMA.S_mo_512085.RatBound.neg
#print axioms OMA.S_mo_512085.RatBound.inv
#print axioms OMA.S_mo_512085.RatBound.add
#print axioms OMA.S_mo_512085.RatBound.sub
#print axioms OMA.S_mo_512085.RatBound.mul
#print axioms OMA.S_mo_512085.RatBound.div
#print axioms OMA.S_mo_512085.RatBound.pow
#print axioms OMA.S_mo_512085.encoded_input_bound
