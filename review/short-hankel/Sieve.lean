import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ShortHankel

def wedge {R : Type} [CommRing R] (x y : Fin 4 → R) : Fin 6 → R :=
  ![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 0 * y 3 - x 3 * y 0,
    x 1 * y 2 - x 2 * y 1, x 1 * y 3 - x 3 * y 1, x 2 * y 3 - x 3 * y 2]

def front (a : Fin 5 → ℤ) : Fin 4 → ℤ := ![a 0, a 1, a 2, a 3]
def back (a : Fin 5 → ℤ) : Fin 4 → ℤ := ![a 1, a 2, a 3, a 4]

def detH (a : Fin 5 → ℤ) : ℤ :=
  a 0 * a 2 * a 4 + 2*a 1*a 2*a 3 - (a 2)^3 - a 0*(a 3)^2 - a 4*(a 1)^2

/-- Determinant of the symmetric matrix with rows
    (W23, −W13, W12), (−W13, W03+W12, −W02), (W12, −W02, W01). -/
def dual (W : Fin 6 → ℤ) : ℤ :=
  W 5 * (W 2 + W 3) * W 0 + 2 * W 4 * W 3 * W 1 -
  (W 2 + W 3)*(W 3)^2 - W 5 * (W 1)^2 - W 0 * (W 4)^2

def volume (x y z : Fin 4 → ℤ) : ℤ :=
  (x 0*y 1 - x 1*y 0)*z 3 - (x 0*y 2 - x 2*y 0)*z 2 + (x 1*y 2 - x 2*y 1)*z 1

theorem dual_wedge (a : Fin 5 → ℤ) :
    dual (wedge (front a) (back a)) = detH a ^ 2 := by
  simp [dual,wedge,front,back,detH]
  ring

theorem dual_scale (W : Fin 6 → ℤ) (n : ℤ) :
    dual (fun i => n * W i) = n^3 * dual W := by
  unfold dual
  ring

theorem carry_wedge (a : Fin 5 → ℤ) (q : Fin 4 → ℤ) (m n : ℤ)
    (hq : ∀ i, back a i = m * front a i + n * q i) :
    wedge (front a) (back a) = fun i => n * wedge (front a) q i := by
  funext i
  fin_cases i <;> simp [wedge,hq] <;> ring

theorem carry_det (a : Fin 5 → ℤ) (q : Fin 4 → ℤ) (m n : ℤ)
    (hq : ∀ i, back a i = m * front a i + n * q i) :
    detH a = n^2 * volume (front a) q q := by
  have e0 := hq 0
  have e1 := hq 1
  have e2 := hq 2
  have e3 := hq 3
  simp [front,back] at e0 e1 e2 e3
  simp [detH, volume, front]
  rw [e3,e2,e1,e0]
  ring

theorem carry_dual (a : Fin 5 → ℤ) (q : Fin 4 → ℤ) (m n : ℤ) (hn : n ≠ 0)
    (hq : ∀ i, back a i = m * front a i + n * q i) :
    dual (wedge (front a) q) = n * volume (front a) q q ^ 2 := by
  have e := dual_wedge a
  rw [carry_wedge a q m n hq,dual_scale,carry_det a q m n hq] at e
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  rw [e]
  ring

theorem int_carries {N : ℕ} (a : Fin 5 → ℤ) {c r : ZMod N}
    (h : ∀ i : Fin 5, (a i : ZMod N) = c*r^(i : ℕ)) :
    ∃ (m : ℤ) (q : Fin 4 → ℤ), (m : ZMod N) = r ∧
      ∀ i, back a i = m * front a i + (N : ℤ)*q i := by
  let m : ℤ := ZMod.cast r
  have hm : (m : ZMod N) = r := ZMod.intCast_zmod_cast r
  have eq (i : Fin 4) : (N : ℤ) ∣ back a i - m * front a i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm]
    fin_cases i <;> simp [front,back,h] <;> ring
  choose q hq using eq
  exact ⟨m,q,hm,fun i => by rw [← hq i]; ring⟩

end ShortHankel

namespace ShortHankel

/-- The coefficients of `u ∧ W` vanish, with coordinates ordered 01, 02, 03, 12, 13, 23. -/
def containsVec (u : Fin 4 → ℤ) (W : Fin 6 → ℤ) : Prop :=
  u 0 * W 3 - u 1 * W 1 + u 2 * W 0 = 0 ∧
  u 0 * W 4 - u 1 * W 2 + u 3 * W 0 = 0 ∧
  u 0 * W 5 - u 2 * W 2 + u 3 * W 1 = 0 ∧
  u 1 * W 5 - u 2 * W 4 + u 3 * W 3 = 0

def pack {R : Type} [CommRing R] (W : Fin 6 → R) : Fin 3 → R :=
  ![W 0 + W 5, W 1 - W 4, W 2 + W 3]

private theorem four_squares {a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [pow_two] at h
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have hd := mul_self_nonneg d
  have hz : a * a = 0 ∧ b * b = 0 ∧ c * c = 0 ∧ d * d = 0 := by omega
  simpa only [mul_eq_zero, or_self] using hz

-- On the kernel of pack, taking the wedge with u scales squared lengths by ‖u‖².
private theorem wedge_norm (a b c d x y z : ℤ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) =
      (a * (-z) - b * y + c * x) ^ 2 + (a * y - b * z + d * x) ^ 2 +
      (a * (-x) - c * z + d * y) ^ 2 + (b * (-x) - c * y + d * (-z)) ^ 2 := by
  ring

theorem pack_injective {u : Fin 4 → ℤ} (hu : u ≠ 0) {W V : Fin 6 → ℤ}
    (hw : containsVec u W) (hv : containsVec u V) (he : pack W = pack V) : W = V := by
  let D : Fin 6 → ℤ := fun i => W i - V i
  have hD : containsVec u D := by
    obtain ⟨w₀, w₁, w₂, w₃⟩ := hw
    obtain ⟨v₀, v₁, v₂, v₃⟩ := hv
    simp only [containsVec, D, mul_sub]
    omega
  have e₀ : W 0 + W 5 = V 0 + V 5 := congrFun he 0
  have e₁ : W 1 - W 4 = V 1 - V 4 := congrFun he 1
  have e₂ : W 2 + W 3 = V 2 + V 3 := congrFun he 2
  have h₅ : D 5 = -D 0 := by unfold D; omega
  have h₄ : D 4 = D 1 := by unfold D; omega
  have h₃ : D 3 = -D 2 := by unfold D; omega
  unfold containsVec at hD
  rw [h₃, h₄, h₅] at hD
  obtain ⟨p, q, r, s⟩ := hD
  have hz : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
      (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2) = 0 := by
    rw [wedge_norm, p, q, r, s]
    ring
  rcases mul_eq_zero.mp hz with h | h
  · obtain ⟨a, b, c, d⟩ := four_squares h
    exfalso
    apply hu
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  · have hh : D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 + (0 : ℤ) ^ 2 = 0 := by rw [h]; ring
    obtain ⟨x, y, z, _⟩ := four_squares hh
    funext i
    apply sub_eq_zero.mp
    change D i = 0
    fin_cases i
    · exact x
    · exact y
    · exact z
    · exact h₃.trans (by rw [z, neg_zero])
    · exact h₄.trans y
    · exact h₅.trans (by rw [x, neg_zero])

end ShortHankel

/-! A finite counting obstruction for bounded integral lifts of modular parameterizations. -/

namespace ShortHankel

private abbrev Digit (d : ℕ) := ↥(Finset.Icc (-(d : ℤ)) (d : ℤ))

private theorem card_digit (d : ℕ) : Fintype.card (Digit d) = 2*d+1 := by
  unfold Digit
  rw [Fintype.card_coe, Int.card_Icc]
  omega

private theorem quot_mem {P D : ℕ} (hp : 0 < (P : ℤ)) {z : ℤ}
    (hz : |z| ≤ (D : ℤ)*P) :
    z / (P : ℤ) ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  apply Finset.mem_Icc.mpr
  constructor
  · rw [Int.le_ediv_iff_mul_le hp, neg_mul]
    exact hl
  · by_contra bad
    have h := (Int.le_ediv_iff_mul_le hp).mp
      (show (D : ℤ) + 1 ≤ z / (P : ℤ) by omega)
    rw [add_mul, one_mul] at h
    omega

/-- Each residue vector has at most `(2*D+1)^3` lifts in the box. If even counting
the parameters with multiplicity leaves fewer than `P^2` possibilities, some
positive multiple of `P` up to `P^3` is missed. -/
theorem count_bound {ι : Type} [Fintype ι] {P K D : ℕ} (hp : 1 < P)
    (hc : Fintype.card ι * (2*K+1) * (2*D+1)^3 * P.totient < P)
    (F : ι → ZMod P → (ZMod P)ˣ → Fin 3 → ZMod P)
    (G : ι → ℤ → (Fin 3 → ℤ) → ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ P^2 ∧
      ¬ ∃ (i : ι) (k : ℤ) (v : Fin 3 → ℤ) (m : ZMod P) (s : (ZMod P)ˣ),
        |k| ≤ (K : ℤ) ∧ (∀ t, |v t| ≤ (D : ℤ)*P) ∧
        (∀ t, (v t : ZMod P) = F i m s t) ∧ G i k v = (P : ℤ)*j := by
  classical
  have hp' : 0 < (P : ℤ) := by omega
  let _ : NeZero P := ⟨by omega⟩
  let A := (((ι × Digit K) × (Fin 3 → Digit D)) × (ZMod P)ˣ) × ZMod P
  have small : Fintype.card A < P^2 := by
    unfold A
    simp only [Fintype.card_prod, Fintype.card_pi_const, card_digit,
      ZMod.card_units_eq_totient, ZMod.card, pow_two]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  let decode : A → ℤ := fun ⟨⟨⟨⟨i, k⟩, u⟩, s⟩, m⟩ =>
    G i k.val (fun t => ((F i m s t).val : ℤ) + (P : ℤ) * (u t).val)
  by_contra missing
  have cover (j : Fin (P^2)) : ∃ a : A, decode a = (P : ℤ) * ↑(j.val + 1) := by
    obtain ⟨i, k, v, m, s, hk, hv, hres, hG⟩ :=
      Classical.byContradiction (fun h => missing ⟨j.val + 1, Nat.succ_pos _, j.isLt, h⟩)
    let u : Fin 3 → Digit D := fun t => ⟨v t / (P : ℤ), quot_mem hp' (hv t)⟩
    have recover : (fun t => ((F i m s t).val : ℤ) + (P : ℤ) * (u t).val) = v := by
      funext t
      rw [← hres t, ZMod.val_intCast]
      exact Int.emod_add_mul_ediv (v t) (P : ℤ)
    refine ⟨⟨⟨⟨⟨i, ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk)⟩⟩, u⟩, s⟩, m⟩, ?_⟩
    change G i k (fun t => ((F i m s t).val : ℤ) + (P : ℤ) * (u t).val) = _
    rw [recover]
    exact hG
  let encode : Fin (P^2) → A := fun j => Classical.choose (cover j)
  have spec (j : Fin (P^2)) : decode (encode j) = (P : ℤ) * ↑(j.val + 1) :=
    Classical.choose_spec (cover j)
  have hinj : Function.Injective encode := by
    intro j l h
    have e := spec j
    rw [h, spec l] at e
    have eq := mul_left_cancel₀ hp'.ne' e
    apply Fin.ext
    omega
  have hle := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_fin] at hle
  exact small.not_ge hle

end ShortHankel

/-! Sieve moduli with few units, obtained from a finite divisor sum. -/

namespace ShortHankel

private theorem totient_mul_le (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    by_cases h : p ∣ a * b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- Each block [2^j, 2^(j+1)) contributes at least T after scaling by 2A. -/
private theorem dyadic_sum (A T : ℕ) (hA : 0 < A) (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ i < 2 ^ m, T ≤ (A * i + 1) * f i) :
    m * T ≤ 2 * A * ∑ i ∈ Finset.range (2 ^ m), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two] at h ⊢
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.mul_add]
    refine Nat.add_le_add (ih fun i hi ↦ h i (by omega)) ?_
    let r := 2 ^ m
    have hr : 0 < r := Nat.pow_pos (by decide : 0 < 2)
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      r * T = ∑ _i ∈ Finset.range r, T := by simp
      _ ≤ ∑ i ∈ Finset.range r, r * (2 * A) * f (r + i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hidx : r + i < r + r := Nat.add_lt_add_left hi' r
        have hcoef : A * (r + i) + 1 ≤ r * (2 * A) := by
          have hlt := Nat.mul_lt_mul_of_pos_left hidx hA
          rw [← mul_two, Nat.mul_comm A (r * 2), Nat.mul_assoc r 2 A] at hlt
          exact hlt
        exact (h (r + i) hidx).trans (Nat.mul_le_mul_right _ hcoef)
      _ = r * (2 * A * ∑ i ∈ Finset.range r, f (r + i)) := by
        rw [← Finset.mul_sum, Nat.mul_assoc]

/-- A modulus avoiding all positive integers through `K`, with fewer than
one unit per `L` residues when `L` is positive. -/
theorem sieve_modulus (K L : ℕ) :
    ∃ P : ℕ, 1 < P ∧ (∀ n : ℕ, 0 < n → n ≤ K → Nat.Coprime n P) ∧
      L * P.totient < P := by
  let A := K.factorial
  have hA : 0 < A := Nat.factorial_pos K
  let m := 2 * A * (L + 2)
  let s := Finset.range (2 ^ m)
  let d := fun i : ℕ ↦ A * i + 1
  let P := ∏ i ∈ s, d i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ Nat.succ_pos (A * i)
  have hd : ∀ i ∈ s, d i ∣ P := fun i hi ↦ Finset.dvd_prod_of_mem d hi
  have hinj : Function.Injective d := by
    intro i j hij
    exact Nat.mul_left_cancel hA (Nat.add_right_cancel hij)
  have hsub : s.image d ⊆ P.divisors := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨hd i hi, hP.ne'⟩
  have hsum : (∑ i ∈ s, (P / d i).totient) ≤ P := by
    calc
      _ = ∑ x ∈ s.image d, (P / x).totient :=
        (Finset.sum_image (f := fun x ↦ (P / x).totient) hinj.injOn).symm
      _ ≤ ∑ x ∈ P.divisors, (P / x).totient := Finset.sum_le_sum_of_subset hsub
      _ = P := by rw [Nat.sum_div_divisors P Nat.totient, Nat.sum_totient]
  have hblocks : m * P.totient ≤ 2 * A * ∑ i ∈ s, (P / d i).totient := by
    refine dyadic_sum A P.totient hA (fun i ↦ (P / d i).totient) m ?_
    intro i hi
    have h := totient_mul_le (d i) (P / d i)
    rw [Nat.mul_div_cancel' (hd i (Finset.mem_range.mpr hi))] at h
    exact h
  have hbound : (L + 2) * P.totient ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos Nat.two_pos hA)
    rw [← Nat.mul_assoc]
    exact hblocks.trans (Nat.mul_le_mul_left _ hsum)
  rw [Nat.add_mul, two_mul] at hbound
  have ht := Nat.totient_pos.mpr hP
  refine ⟨P, by omega, ?_, by omega⟩
  intro n hn hnK
  refine Nat.coprime_prod_right_iff.mpr fun i _ ↦
    Nat.Coprime.of_dvd_left (Nat.dvd_factorial hn hnK) ?_
  exact (Nat.coprime_mul_left_add_right A 1 i).mpr (Nat.coprime_one_right A)

end ShortHankel

namespace ShortHankel

/-- A fixed integral vector occurs in the rational span of the two
overlapping rows of length four. -/
def hits (u : Fin 4 → ℤ) (a : Fin 5 → ℤ) : Prop :=
  ∃ d b c : ℤ, d ≠ 0 ∧ ∀ i, d * u i = b * front a i + c * back a i

def twisted {R : Type} [CommRing R] (u : Fin 4 → R) : Fin 3 → R :=
  ![u 0*u 2 - u 1^2, u 0*u 3 - u 1*u 2, u 1*u 3 - u 2^2]

/-- The two-row plane of a nonsingular Hankel matrix misses the
rational normal cubic, even over the rationals. -/
theorem off_curve {u : Fin 4 → ℤ} {a : Fin 5 → ℤ} (hu : u ≠ 0)
    (hn : detH a ≠ 0) (h : hits u a) : ∃ i, twisted u i ≠ 0 := by
  obtain ⟨d,b,c,hd,e⟩ := h
  by_contra hnone
  have hz (i : Fin 3) : twisted u i = 0 := not_not.mp (fun hh => hnone ⟨i,hh⟩)
  let v := fun i => b * front a i + c * back a i
  have ev : v = fun i => d * u i := funext (fun i => (e i).symm)
  have hh (i : Fin 3) : twisted v i = 0 := by
    rw [ev, ← mul_zero (d^2), ← hz i]
    fin_cases i <;> simp [twisted] <;> ring
  have eb : detH a * b^2 = a 4*twisted v 0 - a 3*twisted v 1 + a 2*twisted v 2 := by
    simp [v,detH,front,back,twisted]
    ring
  have ec : detH a * c^2 = a 2*twisted v 0 - a 1*twisted v 1 + a 0*twisted v 2 := by
    simp [v,detH,front,back,twisted]
    ring
  simp only [hh,mul_zero,sub_zero,add_zero] at eb ec
  have hb : b = 0 := by simpa [pow_two] using (mul_eq_zero.mp eb).resolve_left hn
  have hc : c = 0 := by simpa [pow_two] using (mul_eq_zero.mp ec).resolve_left hn
  apply hu
  funext i
  apply mul_left_cancel₀ hd
  rw [e i,hb,hc]
  simp

theorem wedge_hit {u x y : Fin 4 → ℤ} {d b c : ℤ} (hd : d ≠ 0)
    (e : ∀ i, d * u i = b * x i + c * y i) : containsVec u (wedge x y) := by
  have eq (i j l : Fin 4) :
      u i * (x j * y l - x l * y j) - u j * (x i * y l - x l * y i) +
      u l * (x i * y j - x j * y i) = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc d (u j), ← mul_assoc d (u l), e, e, e]
    ring
  exact ⟨eq 0 1 2,eq 0 1 3,eq 0 2 3,eq 1 2 3⟩

/-- Replacing the second row by its carries changes the row lattice.
The determinant of the lifted basis clears the new denominators. -/
theorem row_coefficients {u : Fin 4 → ℤ} {a : Fin 5 → ℤ} {m n : ℤ}
    {q : Fin 4 → ℤ} (hq : ∀ i, back a i = m * front a i + n * q i)
    (h : hits u a) :
    ∃ t w : ℤ, ∀ i, volume (front a) q q * u i = t * front a i + w * q i := by
  obtain ⟨d,b,c,hd,e⟩ := h
  let x := front a
  have he (i : Fin 4) : d * u i = (b+c*m) * x i + (c*n) * q i := by
    rw [e i, hq i]
    dsimp [x]
    ring
  refine ⟨volume u q q, volume x u q, ?_⟩
  intro i
  have h₁ : d * volume u q q = (b+c*m) * volume x q q := by
    unfold volume
    linear_combination (q 1*q 3-q 2*q 2) * he 0 + (q 2*q 1-q 0*q 3) * he 1 +
      (q 0*q 2-q 1*q 1) * he 2
  have h₂ : d * volume x u q = c*n * volume x q q := by
    unfold volume
    linear_combination (x 2*q 2-x 1*q 3) * he 0 + (x 0*q 3-x 2*q 1) * he 1 +
      (x 1*q 1-x 0*q 2) * he 2
  change volume x q q * u i = volume u q q * x i + volume x u q * q i
  apply mul_left_cancel₀ hd
  rw [mul_left_comm d, mul_add, ← mul_assoc d (volume u q q), ← mul_assoc d (volume x u q), h₁,h₂,he i]
  ring

end ShortHankel

namespace ShortHankel

def curve {R : Type} [CommRing R] (m : R) : Fin 4 → R := ![1,m,m^2,m^3]

theorem unit_coefficient {R : Type} [CommRing R] {k t w c m : R} {u y : Fin 4 → R}
    (hk : IsUnit k) (hΔ : ∃ i, IsUnit (twisted u i))
    (he : ∀ i, k*u i = t*(c*curve m i) + w*y i) : IsUnit w := by
  have step (i j s r : Fin 4)
      (eq : curve m i * curve m j = curve m s * curve m r) :
      w ∣ k^2 * (u i*u j - u s*u r) := by
    refine ⟨t*c*(curve m i*y j+curve m j*y i-curve m s*y r-curve m r*y s)
        + w*(y i*y j-y s*y r), ?_⟩
    rw [show k^2 * (u i*u j - u s*u r) =
        k*u i*(k*u j) - k*u s*(k*u r) by ring, he, he, he, he]
    linear_combination t^2*c^2 * eq
  obtain ⟨i,hi⟩ := hΔ
  apply isUnit_of_dvd_unit _ ((hk.pow 2).mul hi)
  fin_cases i
  · simpa [twisted,pow_two] using step 0 2 1 1 (by simp [curve,pow_two])
  · exact step 0 3 1 2 (by simp [curve]; ring)
  · simpa [twisted,pow_two] using step 1 3 2 2 (by simp [curve]; ring)

/-- With k and a suitable minor of u invertible, the six normalized
minors reduce to a single *unit* times a vector depending only on m and u. -/
theorem residue_line {R : Type} [CommRing R] {k t w c m : R} {u x y : Fin 4 → R}
    (hk : IsUnit k) (hc : IsUnit c) (hΔ : ∃ i, IsUnit (twisted u i))
    (hx : ∀ i, x i = c*curve m i)
    (he : ∀ i, k*u i = t*x i + w*y i) :
    ∃ s : Rˣ, ∀ i, wedge x y i = (s : R) * wedge (curve m) u i := by
  have hw := unit_coefficient (m := m) (t := t) (c := c) (w := w) (y := y)
    hk hΔ (fun i => by rw [← hx, he])
  refine ⟨hw.unit⁻¹ * hk.unit * hc.unit, ?_⟩
  have step (i j : Fin 4) : w * (x i*y j - x j*y i) =
      k*c*(curve m i*u j - curve m j*u i) := by
    rw [hx i,hx j]
    have ei := he i
    have ej := he j
    rw [hx i] at ei
    rw [hx j] at ej
    linear_combination c*curve m j*ei - c*curve m i*ej
  intro i
  apply hw.mul_left_cancel
  rw [Units.val_mul,Units.val_mul,hk.unit_spec,hc.unit_spec,← mul_assoc,
    ← mul_assoc, ← mul_assoc, show w * (↑hw.unit⁻¹ : R) = 1 by
      exact hw.unit.val_inv,one_mul]
  fin_cases i
  · exact step 0 1
  · exact step 0 2
  · exact step 0 3
  · exact step 1 2
  · exact step 1 3
  · exact step 2 3

end ShortHankel

namespace ShortHankel

private theorem pair_bounds {x y B : ℤ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x + y| ≤ 2 * B ∧ |x - y| ≤ 2 * B := by
  rw [abs_le] at hx hy
  rw [abs_le, abs_le]
  omega

private theorem product_bound {a : Fin 5 → ℤ} {M : ℤ}
    (ha : ∀ i, |a i| ≤ M) (i j : Fin 5) : |a i * a j| ≤ M ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (ha i) (ha j) (abs_nonneg _) ((abs_nonneg _).trans (ha i))

private theorem det_bound {a : Fin 5 → ℤ} {M : ℤ}
    (ha : ∀ i, |a i| ≤ M) : |detH a| ≤ 6 * M ^ 3 := by
  have triple (i j k : Fin 5) : |a i * a j * a k| ≤ M ^ 3 := by
    rw [abs_mul, pow_succ M 2]
    exact mul_le_mul (product_bound ha i j) (ha k) (abs_nonneg _) (sq_nonneg M)
  have h₀ := abs_le.mp (triple 0 2 4)
  have h₁ := abs_le.mp (triple 1 2 3)
  have h₂ := abs_le.mp (triple 2 2 2)
  have h₃ := abs_le.mp (triple 0 3 3)
  have h₄ := abs_le.mp (triple 4 1 1)
  rw [abs_le, show detH a = a 0 * a 2 * a 4 + 2 * (a 1 * a 2 * a 3) -
      a 2 * a 2 * a 2 - a 0 * a 3 * a 3 - a 4 * a 1 * a 1 by unfold detH; ring]
  omega

private theorem wedge_bound {a : Fin 5 → ℤ} {M : ℤ}
    (ha : ∀ i, |a i| ≤ M) (i : Fin 6) :
    |wedge (front a) (back a) i| ≤ 2 * M ^ 2 := by
  have minor (j k l m : Fin 5) : |a j * a k - a l * a m| ≤ 2 * M ^ 2 :=
    (pair_bounds (product_bound ha j k) (product_bound ha l m)).2
  fin_cases i
  · exact minor 0 2 1 1
  · exact minor 0 3 2 1
  · exact minor 0 4 3 1
  · exact minor 1 3 2 2
  · exact minor 1 4 3 2
  · exact minor 2 4 3 3

-- Cube the desired inequality before using the upper bound on N.
private theorem square_bound {C P N M : ℤ} (hc : 1 ≤ C) (hp : 0 ≤ P)
    (hn : 0 ≤ N) (hnp : N ≤ P ^ 3) (hm : 0 ≤ M) (hs : M ^ 3 ≤ C * N ^ 2) :
    M ^ 2 ≤ N * (C * P) := by
  have hcp := le_mul_of_one_le_left (pow_nonneg hp 3) hc
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0)
    (mul_nonneg hn (mul_nonneg (zero_le_one.trans hc) hp))
  calc
    (M ^ 2) ^ 3 = (M ^ 3) ^ 2 := by ring
    _ ≤ (C * N ^ 2) ^ 2 := pow_le_pow_left₀ (pow_nonneg hm 3) hs 2
    _ = (C ^ 2 * N ^ 3) * N := by ring
    _ ≤ (C ^ 2 * N ^ 3) * (C * P ^ 3) :=
      mul_le_mul_of_nonneg_left (hnp.trans hcp) (mul_nonneg (sq_nonneg C) (pow_nonneg hn 3))
    _ = (N * (C * P)) ^ 3 := by ring

theorem height_bounds {C P N : ℕ} (hc : 0 < C) (hp : 1 < P) (hn : 1 < N)
    (hnp : N ≤ P ^ 3) (a : Fin 5 → ℤ) (W : Fin 6 → ℤ) (k : ℤ)
    (hsize : ∀ i, |a i| ^ 3 ≤ (C : ℤ) * (N : ℤ) ^ 2)
    (hw : wedge (front a) (back a) = fun i => (N : ℤ) * W i)
    (hk : detH a = (N : ℤ) ^ 2 * k) :
    |k| ≤ ↑(6 * C : ℕ) ∧ ∀ t, |pack W t| ≤ (↑(4 * C : ℕ) : ℤ) * P := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
    Finset.univ_nonempty
  let M := |a j|
  have ha (i : Fin 5) : |a i| ≤ M := hj i (Finset.mem_univ i)
  have hN : 0 < (N : ℤ) := by omega
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos hN 2)
    calc
      (N : ℤ) ^ 2 * |k| = |detH a| := by
        rw [hk, abs_mul, abs_of_nonneg (sq_nonneg (N : ℤ))]
      _ ≤ 6 * M ^ 3 := det_bound ha
      _ ≤ 6 * ((C : ℤ) * N ^ 2) := mul_le_mul_of_nonneg_left (hsize j) (by decide)
      _ = (N : ℤ) ^ 2 * ↑(6 * C : ℕ) := by push_cast; ring
  · have hnp' : (N : ℤ) ≤ (P : ℤ) ^ 3 := by exact_mod_cast hnp
    have hm : M ^ 2 ≤ (N : ℤ) * (C * (P : ℤ)) :=
      square_bound (by omega) (by omega) hN.le hnp' (abs_nonneg _) (hsize j)
    have hW (i : Fin 6) : |W i| ≤ 2 * ((C : ℤ) * P) := by
      apply le_of_mul_le_mul_left _ hN
      calc
        (N : ℤ) * |W i| = |wedge (front a) (back a) i| := by
          rw [hw, abs_mul, abs_of_nonneg hN.le]
        _ ≤ 2 * M ^ 2 := wedge_bound ha i
        _ ≤ 2 * ((N : ℤ) * (C * (P : ℤ))) := mul_le_mul_of_nonneg_left hm (by decide)
        _ = (N : ℤ) * (2 * ((C : ℤ) * P)) := by ring
    intro t
    rw [show (↑(4 * C : ℕ) : ℤ) * P = 2 * (2 * ((C : ℤ) * P)) by push_cast; ring]
    fin_cases t
    · exact (pair_bounds (hW 0) (hW 5)).1
    · exact (pair_bounds (hW 1) (hW 4)).2
    · exact (pair_bounds (hW 2) (hW 3)).1

end ShortHankel

namespace ShortHankel

def pattern {P : ℕ} (u : Fin 4 → ℤ) (m : ZMod P) (s : (ZMod P)ˣ) : Fin 3 → ZMod P :=
  pack (fun i => (s : ZMod P) * wedge (curve m) (fun j => (u j : ZMod P)) i)

theorem unit_of_bound {P K : ℕ} (cop : ∀ n : ℕ, 0 < n → n ≤ K → Nat.Coprime n P)
    {z : ℤ} (hz : z ≠ 0) (h : z.natAbs ≤ K) : IsUnit (z : ZMod P) := by
  have e := (ZMod.isUnit_iff_coprime z.natAbs P).mpr (cop _ (by omega) h)
  rw [← Int.cast_natCast, Int.natCast_natAbs] at e
  rcases le_total 0 z with hpos|hneg
  · rwa [abs_of_nonneg hpos] at e
  · rw [abs_of_nonpos hneg, Int.cast_neg] at e
    simpa using e.neg

theorem mod_pattern {P N : ℕ} (hd : P ∣ N)
    (u : Fin 4 → ℤ) (a : Fin 5 → ℤ) (q : Fin 4 → ℤ) (m : ℤ)
    (hq : ∀ i, back a i = m * front a i + (N : ℤ)*q i)
    (hh : hits u a)
    (hk : IsUnit (volume (front a) q q : ZMod P))
    (hu : ∃ i, IsUnit ((twisted u i : ℤ) : ZMod P)) :
    ∃ s : (ZMod P)ˣ, ∀ i, ((pack (wedge (front a) q) i : ℤ) : ZMod P) = pattern u (m : ZMod P) s i := by
  let R := fun i => (front a i : ZMod P)
  let Q := fun i => (q i : ZMod P)
  let U := fun i => (u i : ZMod P)
  let c := (a 0 : ZMod P)
  let k := (volume (front a) q q : ZMod P)
  have hN : (N : ZMod P) = 0 := by
    obtain ⟨l,rfl⟩ := hd
    simp
  have hstep (i : Fin 4) : (back a i : ZMod P) = (m : ZMod P) * R i := by
    rw [hq]
    push_cast
    rw [hN,zero_mul,add_zero]
  have e0 := hstep 0
  have e1 := hstep 1
  have e2 := hstep 2
  simp [R,front,back] at e0 e1 e2
  have hr (i : Fin 4) : R i = c * curve (m : ZMod P) i := by
    fin_cases i <;> simp [R,c,front,curve,e2,e1,e0] <;> ring
  have hc : IsUnit c := by
    apply isUnit_of_dvd_unit _ hk
    refine ⟨(Q 1 - m*Q 0)*Q 3 - (Q 2 - (m:ZMod P)^2*Q 0)*Q 2 +
      ((m:ZMod P)*Q 2 - (m:ZMod P)^2*Q 1)*Q 1, ?_⟩
    simp [volume,front,Q,c,e1,e0]
    ring
  obtain ⟨t,w,hw⟩ := row_coefficients hq hh
  have he (i : Fin 4) : k * U i = (t : ZMod P)*R i + w*Q i := by
    simpa [k,U,R,Q] using congrArg (fun z : ℤ => (z : ZMod P)) (hw i)
  have hΔ : ∃ i, IsUnit (twisted U i) := by
    obtain ⟨i,hi⟩ := hu
    refine ⟨i, ?_⟩
    fin_cases i <;> simpa [U,twisted] using hi
  obtain ⟨s,hs⟩ := residue_line hk hc hΔ hr he
  have hW (i : Fin 6) : ((wedge (front a) q i : ℤ) : ZMod P) = (s : ZMod P) *
      wedge (curve (m : ZMod P)) U i := by
    rw [← hs]
    fin_cases i <;> simp [wedge,R,Q]
  refine ⟨s, fun i => ?_⟩
  fin_cases i <;> simp [pattern,pack,hW,U]

end ShortHankel

namespace ShortHankel

/-- On a fixed plane condition, the compressed coordinates and the
determinant multiplier suffice to recover the original modulus. -/
noncomputable def recover (u : Fin 4 → ℤ) (k : ℤ) (v : Fin 3 → ℤ) : ℤ := by
  classical
  exact if h : ∃ W, containsVec u W ∧ pack W = v then dual h.choose / k^2 else 0

theorem recover_spec {u : Fin 4 → ℤ} (hu : u ≠ 0) (W : Fin 6 → ℤ)
    (hw : containsVec u W) {k n : ℤ} (hk : k ≠ 0) (hn : dual W = n * k^2) :
    recover u k (pack W) = n := by
  have h : ∃ V, containsVec u V ∧ pack V = pack W := ⟨W,hw,rfl⟩
  unfold recover
  rw [dif_pos h,pack_injective hu h.choose_spec.1 hw h.choose_spec.2,hn]
  exact Int.mul_ediv_cancel _ (pow_ne_zero 2 hk)

def shortGP (C N : ℕ) (a : Fin 5 → ℤ) : Prop :=
  (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c * r^(i : ℕ)) ∧
    (∀ i, |a i|^3 ≤ (C : ℤ)*(N : ℤ)^2) ∧ detH a ≠ 0

theorem encode_hit {C P N K : ℕ} (hc : 0 < C) (hp : 1 < P) (hn : 1 < N)
    (hpn : P ∣ N) (hnp : N ≤ P^3)
    (cop : ∀ n : ℕ, 0 < n → n ≤ K → Nat.Coprime n P) (hb : 6*C ≤ K)
    {u : Fin 4 → ℤ} (hu : u ≠ 0) (hU : ∀ i, (twisted u i).natAbs ≤ K)
    {a : Fin 5 → ℤ} (ha : shortGP C N a) (hh : hits u a) :
    ∃ (k : ℤ) (v : Fin 3 → ℤ) (m : ZMod P) (s : (ZMod P)ˣ),
    |k| ≤ ↑(6*C : ℕ) ∧ (∀ t, |v t| ≤ (↑(4*C : ℕ) : ℤ)*P) ∧
    (∀ t, (v t : ZMod P) = pattern u m s t) ∧ recover u k v = (N : ℤ) := by
  obtain ⟨⟨c,r,hr⟩,hsize,hdet⟩ := ha
  obtain ⟨m,q,_,hq⟩ := int_carries a hr
  let k := volume (front a) q q
  let W := wedge (front a) q
  have he : detH a = (N:ℤ)^2*k := carry_det a q m N hq
  have hk : k ≠ 0 := fun h => hdet (by rw [he,h,mul_zero])
  obtain ⟨hsk,hsv⟩ := height_bounds hc hp hn hnp a W k hsize
    (carry_wedge a q m N hq) he
  have hue : ∃ j, IsUnit ((twisted u j : ℤ) : ZMod P) := by
    obtain ⟨j,hj⟩ := off_curve hu hdet hh
    exact ⟨j,unit_of_bound cop hj (hU j)⟩
  have hnat : k.natAbs ≤ 6*C := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact hsk
  have hke : IsUnit (k : ZMod P) := unit_of_bound cop hk (hnat.trans hb)
  obtain ⟨s,hs⟩ := mod_pattern hpn u a q m hq hh hke hue
  refine ⟨k,pack W,(m : ZMod P),s,hsk,hsv,hs,?_⟩
  have hw : containsVec u W := by
    obtain ⟨t,w,h⟩ := row_coefficients hq hh
    exact wedge_hit hk h
  exact recover_spec hu W hw hk (carry_dual a q m N (by omega) hq)

/-- No fixed finite family of nonzero rational directions can cover
the short progression problem. The unrestricted existence conjecture
remains open. -/
theorem escape_finite_planes {ι : Type} [Fintype ι] (U : ι → Fin 4 → ℤ)
    (hu : ∀ i, U i ≠ 0) (C M : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, M < N ∧ 1 < N ∧ ¬ N.Prime ∧
      ∀ a : Fin 5 → ℤ, shortGP C N a → ∀ i, ¬ hits (U i) a := by
  classical
  let B := fun i => Finset.univ.sup fun j => (twisted (U i) j).natAbs
  let K := max (max M (6*C)) (Finset.univ.sup B)
  let L := Fintype.card ι * (2*(6*C)+1) * (2*(4*C)+1)^3
  obtain ⟨P,hp,cop,hφ⟩ := sieve_modulus K (L+2)
  rw [Nat.add_mul,two_mul] at hφ
  have hcom : ¬ P.Prime := by
    intro h
    rw [Nat.totient_prime h] at hφ
    omega
  have hbig : K < P := by
    by_contra! h
    have hcp := cop P (by omega) h
    have hpp : P = 1 := by simpa [Nat.Coprime] using hcp
    omega
  have hlim : L * P.totient < P := by omega
  obtain ⟨j,hj,hjp,miss⟩ := count_bound (K := 6*C) (D := 4*C) hp hlim
    (fun i => pattern (U i)) (fun i => recover (U i))
  have hge : P ≤ P*j := by simpa using Nat.mul_le_mul_left P hj
  have htop : P*j ≤ P^3 := by
    calc P*j ≤ P*P^2 := Nat.mul_le_mul_left _ hjp
         _ = P^3 := by ring
  have hM : M ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨P*j,by omega,by omega,?_,?_⟩
  · intro hpr
    by_cases he : j = 1
    · rw [he,mul_one] at hpr
      exact hcom hpr
    exact Nat.not_prime_mul hp.ne' he hpr
  intro a ha i hh
  apply miss
  have hU (t : Fin 3) : (twisted (U i) t).natAbs ≤ K := by
    have e : (twisted (U i) t).natAbs ≤ B i :=
      Finset.le_sup (f := fun j => (twisted (U i) j).natAbs) (Finset.mem_univ t)
    exact e.trans ((Finset.le_sup (f := B) (Finset.mem_univ i)).trans (le_max_right _ _))
  have hb : 6*C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨k,v,m,s,hk,hv,hs,he⟩ := encode_hit hc hp (by omega : 1 < P*j)
    (dvd_mul_right P j) htop cop hb (hu i) hU ha hh
  exact ⟨i,k,v,m,s,hk,hv,hs,he.trans (Nat.cast_mul P j)⟩

end ShortHankel

namespace ShortHankel

/-- Coefficients of a linear combination of the three rows of the Hankel matrix. -/
def coeffX (a : Fin 5 → ℤ) (l : Fin 3 → ℤ) : ℤ :=
  (a 2*a 4 - a 3^2)*l 0 + (a 2*a 3-a 1*a 4)*l 1 + (a 1*a 3-a 2^2)*l 2

def coeffY (a : Fin 5 → ℤ) (l : Fin 3 → ℤ) : ℤ :=
  (a 2*a 3-a 1*a 4)*l 0 + (a 0*a 4-a 2^2)*l 1 + (a 1*a 2-a 0*a 3)*l 2

def relation (a : Fin 5 → ℤ) (l : Fin 3 → ℤ) : ℤ :=
  (a 1*a 3-a 2^2)*l 0 + (a 1*a 2-a 0*a 3)*l 1 + (a 0*a 2-a 1^2)*l 2

def lastCoord (a : Fin 5 → ℤ) (l : Fin 3 → ℤ) : ℤ :=
  coeffX a l * a 3 + coeffY a l * a 4

def tripleDet (x y z : Fin 4 → ℤ) (i j t : Fin 4) : ℤ :=
  (x i*y j-x j*y i)*z t + (x j*y t-x t*y j)*z i + (x t*y i-x i*y t)*z j

theorem triple_dvd (x y z q r : Fin 4 → ℤ) (m n : ℤ)
    (hy : ∀ i, y i = m * x i + n * q i) (hz : ∀ i, z i = m * y i + n * r i)
    (i j t : Fin 4) : n^2 ∣ tripleDet x y z i j t := by
  refine ⟨tripleDet x q r i j t,?_⟩
  simp only [tripleDet,hz,hy]
  ring

/-- Complete the five entries with one more term modulo n.
Its actual size drops out because its coefficient is the given zero relation. -/
theorem extend_dvd {a : Fin 5 → ℤ} {l : Fin 3 → ℤ} {m n : ℤ} {q : Fin 4 → ℤ}
    (hq : ∀ i, back a i = m * front a i + n*q i) (hl : relation a l = 0) :
    n^2 ∣ lastCoord a l := by
  let z : Fin 4 → ℤ := ![a 2,a 3,a 4,m*a 4]
  let r : Fin 4 → ℤ := ![q 1,q 2,q 3,0]
  have hz (i : Fin 4) : z i = m * back a i + n * r i := by
    fin_cases i
    · exact hq 1
    · exact hq 2
    · exact hq 3
    · simp [z,r,back]
  let T := tripleDet (front a) (back a) z
  have hv : lastCoord a l + relation a l * (m*a 4) =
      l 0*T 3 1 2 + l 1*T 0 3 2 + l 2*T 0 1 3 := by
    simp [T,z,lastCoord,coeffX,coeffY,relation,tripleDet,front,back]
    ring
  rw [hl,zero_mul,add_zero] at hv
  rw [hv]
  have hd := triple_dvd (front a) (back a) z q r m n hq hz
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hd 3 1 2) _)
    (dvd_mul_of_dvd_right (hd 0 3 2) _)) (dvd_mul_of_dvd_right (hd 0 1 3) _)

def extendVec (k h : ℤ) (l : Fin 3 → ℤ) : Fin 4 → ℤ := ![k*l 0,k*l 1,k*l 2,h]

theorem hits_extend {a : Fin 5 → ℤ} {l : Fin 3 → ℤ} {n k h : ℤ}
    (hn : n ≠ 0) (hk : detH a = n^2*k) (hh : lastCoord a l = n^2*h)
    (hl : relation a l = 0) : hits (extendVec k h l) a := by
  refine ⟨n^2, coeffX a l, coeffY a l, pow_ne_zero 2 hn, ?_⟩
  intro i
  have e (j : Fin 3) : n^2 * (k*l j) = detH a * l j := by rw [hk,mul_assoc]
  fin_cases i
  · change n^2*(k*l 0) = coeffX a l * a 0 + coeffY a l * a 1
    rw [e]
    unfold relation at hl
    unfold coeffX coeffY detH
    linear_combination a 2*hl
  · change n^2*(k*l 1) = coeffX a l * a 1 + coeffY a l * a 2
    rw [e]
    unfold relation at hl
    unfold coeffX coeffY detH
    linear_combination a 3*hl
  · change n^2*(k*l 2) = coeffX a l * a 2 + coeffY a l * a 3
    rw [e]
    unfold relation at hl
    unfold coeffX coeffY detH
    linear_combination a 4*hl
  · exact hh.symm

end ShortHankel

namespace ShortHankel

private theorem last_minor_bound {a : Fin 5 → ℤ} {M : ℤ} (ha : ∀ i, |a i| ≤ M)
    (i j k m : Fin 5) : |a i * a j - a k * a m| ≤ 2 * M ^ 2 := by
  have prod (s t : Fin 5) : |a s * a t| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (ha s) (ha t) (abs_nonneg _) ((abs_nonneg (a s)).trans (ha s))
  have h₀ := abs_le.mp (prod i j)
  have h₁ := abs_le.mp (prod k m)
  rw [abs_le]
  omega

private theorem last_row_bound {B : ℤ} (hb : 0 ≤ B) {a : Fin 5 → ℤ} {M : ℤ}
    (ha : ∀ i, |a i| ≤ M) {l : Fin 3 → ℤ} (hl : ∀ i, |l i| ≤ B)
    (i : Fin 5) {x y z : ℤ} (hx : |x| ≤ 2 * M ^ 2)
    (hy : |y| ≤ 2 * M ^ 2) (hz : |z| ≤ 2 * M ^ 2) :
    |(x * l 0 + y * l 1 + z * l 2) * a i| ≤ 6 * B * M ^ 3 := by
  have term {w : ℤ} (hw : |w| ≤ 2 * M ^ 2) (j : Fin 3) :
      |w * l j| ≤ B * (2 * M ^ 2) := by
    rw [abs_mul, mul_comm |w|]
    exact mul_le_mul (hl j) hw (abs_nonneg _) hb
  have hsum : |x * l 0 + y * l 1 + z * l 2| ≤ 3 * (B * (2 * M ^ 2)) := by
    have h₀ := abs_le.mp (term hx 0)
    have h₁ := abs_le.mp (term hy 1)
    have h₂ := abs_le.mp (term hz 2)
    rw [abs_le]
    omega
  rw [abs_mul]
  calc
    _ ≤ 3 * (B * (2 * M ^ 2)) * M :=
      mul_le_mul hsum (ha i) (abs_nonneg _) ((abs_nonneg _).trans hsum)
    _ = 6 * B * M ^ 3 := by ring

theorem last_bound {B : ℤ} (hb : 0 ≤ B) {a : Fin 5 → ℤ} {M : ℤ}
    (ha : ∀ i, |a i| ≤ M) {l : Fin 3 → ℤ} (hl : ∀ i, |l i| ≤ B) :
    |((a 2 * a 4 - a 3 ^ 2) * l 0 + (a 2 * a 3 - a 1 * a 4) * l 1 +
        (a 1 * a 3 - a 2 ^ 2) * l 2) * a 3 +
      ((a 2 * a 3 - a 1 * a 4) * l 0 + (a 0 * a 4 - a 2 ^ 2) * l 1 +
        (a 1 * a 2 - a 0 * a 3) * l 2) * a 4| ≤ 12 * B * M ^ 3 := by
  have h₀ := abs_le.mp (last_row_bound hb ha hl 3 (last_minor_bound ha 2 4 3 3)
    (last_minor_bound ha 2 3 1 4) (last_minor_bound ha 1 3 2 2))
  have h₁ := abs_le.mp (last_row_bound hb ha hl 4 (last_minor_bound ha 2 3 1 4)
    (last_minor_bound ha 0 4 2 2) (last_minor_bound ha 1 2 0 3))
  rw [abs_le, show 12 * B * M ^ 3 = 2 * (6 * B * M ^ 3) by ring]
  simp only [pow_two]
  omega

end ShortHankel

namespace ShortHankel

theorem escape_box (B : ℤ) (C M : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, M < N ∧ 1 < N ∧ ¬ N.Prime ∧
      ∀ a : Fin 5 → ℤ, shortGP C N a →
      ∀ u : Fin 4 → ℤ, u ≠ 0 → (∀ i, |u i| ≤ B) → ¬ hits u a := by
  classical
  let I := Fin 4 → ↥(Finset.Icc (-B) B)
  let val : I → Fin 4 → ℤ := fun t i => (t i).val
  let J := {t : I // val t ≠ 0}
  obtain ⟨N,hM,hn,hcomp,H⟩ := escape_finite_planes (ι := J)
    (fun j => val j.val) (fun j => j.property) C M hc
  refine ⟨N,hM,hn,hcomp,?_⟩
  intro a ha u hu h
  let t : I := fun i => ⟨u i,Finset.mem_Icc.mpr (abs_le.mp (h i))⟩
  exact H a ha ⟨t,hu⟩

theorem bounded_extension {N C B : ℕ} (hn : 1 < N) (hc : 0 < C)
    {a : Fin 5 → ℤ} (ha : shortGP C N a)
    {l : Fin 3 → ℤ} (hl : l ≠ 0) (hb : ∀ i, |l i| ≤ (B : ℤ)) (hr : relation a l = 0) :
    ∃ u : Fin 4 → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ 12*(B:ℤ)*C) ∧ hits u a := by
  obtain ⟨⟨c,r,hgp⟩,hsize,hdet⟩ := ha
  obtain ⟨m,q,_,hq⟩ := int_carries a hgp
  let k := volume (front a) q q
  have hk : detH a = (N : ℤ)^2*k := carry_det a q m N hq
  have hkn : k ≠ 0 := fun h => hdet (by rw [hk,h,mul_zero])
  have hNN : N ≤ N^3 := Nat.le_self_pow (by decide) N
  have hsk := (height_bounds hc hn hn hNN a _ k hsize (carry_wedge a q m N hq) hk).1
  obtain ⟨h,hh⟩ := extend_dvd hq hr
  refine ⟨extendVec k h l,?_,?_,hits_extend (by omega : (N:ℤ) ≠ 0) hk hh hr⟩
  · intro hz
    apply hl
    funext i
    apply mul_left_cancel₀ hkn
    rw [Pi.zero_apply, mul_zero]
    have eq := congrFun hz i.castSucc
    fin_cases i <;> exact eq
  · have hn' : 0 < (N : ℤ) := by omega
    have hB : 0 ≤ (B : ℤ) := by omega
    have hkl (j : Fin 3) : |k * l j| ≤ 12 * (B : ℤ) * C := by
      rw [abs_mul]
      have h12 : |k| ≤ 12 * (C : ℤ) := by omega
      exact (mul_le_mul h12 (hb j) (abs_nonneg _) (by omega)).trans_eq (by ring)
    intro i
    fin_cases i
    · exact hkl 0
    · exact hkl 1
    · exact hkl 2
    · change |h| ≤ _
      obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
        Finset.univ_nonempty
      have he : |lastCoord a l| ≤ 12 * (B:ℤ) * |a j|^3 :=
        last_bound hB (fun i => hj i (Finset.mem_univ i)) hb
      apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
      calc
        (N:ℤ)^2 * |h| = |lastCoord a l| := by
          rw [hh,abs_mul,abs_of_nonneg (sq_nonneg (N:ℤ))]
        _ ≤ 12 * (B:ℤ) * ((C:ℤ)*N^2) :=
          he.trans (mul_le_mul_of_nonneg_left (hsize j) (by omega))
        _ = (N:ℤ)^2 * (12 * (B:ℤ) * C) := by ring

/-- At arbitrarily large composite moduli, every admissible short
progression escapes every bounded relation on the three initial minors. -/
theorem escape_relations (B C M : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, M < N ∧ 1 < N ∧ ¬ N.Prime ∧
      ∀ a : Fin 5 → ℤ, shortGP C N a →
      ∀ l : Fin 3 → ℤ, l ≠ 0 → (∀ i, |l i| ≤ (B:ℤ)) → relation a l ≠ 0 := by
  obtain ⟨N,hM,hn,hcN,h⟩ := escape_box (12*(B:ℤ)*C) C M hc
  refine ⟨N,hM,hn,hcN,?_⟩
  intro a ha l hl hb hr
  obtain ⟨u,hu,hb',hh⟩ := bounded_extension hn hc ha hl hb hr
  exact h a ha u hu hb' hh

theorem no_exact_start (C M : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, M < N ∧ 1 < N ∧ ¬ N.Prime ∧
      ∀ a : Fin 5 → ℤ, shortGP C N a → a 0 * a 2 ≠ a 1^2 := by
  obtain ⟨N,hM,hn,hcN,h⟩ := escape_relations 1 C M hc
  refine ⟨N,hM,hn,hcN,?_⟩
  intro a ha he
  apply h a ha ![0,0,1] (by decide) (by intro i; fin_cases i <;> decide)
  simp [relation,he]

end ShortHankel

#print axioms ShortHankel.dual_wedge
#print axioms ShortHankel.dual_scale
#print axioms ShortHankel.carry_wedge
#print axioms ShortHankel.carry_det
#print axioms ShortHankel.carry_dual
#print axioms ShortHankel.int_carries
#print axioms ShortHankel.pack_injective
#print axioms ShortHankel.count_bound
#print axioms ShortHankel.sieve_modulus
#print axioms ShortHankel.off_curve
#print axioms ShortHankel.wedge_hit
#print axioms ShortHankel.row_coefficients
#print axioms ShortHankel.unit_coefficient
#print axioms ShortHankel.residue_line
#print axioms ShortHankel.height_bounds
#print axioms ShortHankel.unit_of_bound
#print axioms ShortHankel.mod_pattern
#print axioms ShortHankel.recover_spec
#print axioms ShortHankel.encode_hit
#print axioms ShortHankel.escape_finite_planes
#print axioms ShortHankel.triple_dvd
#print axioms ShortHankel.extend_dvd
#print axioms ShortHankel.hits_extend
#print axioms ShortHankel.last_bound
#print axioms ShortHankel.escape_box
#print axioms ShortHankel.bounded_extension
#print axioms ShortHankel.escape_relations
#print axioms ShortHankel.no_exact_start
