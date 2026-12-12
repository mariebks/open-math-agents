import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Digit-disjoint products in short intervals

For Jack Edward Tisdell's question, MathOverflow 504280.
A run forces both factors to resist sparse rational descriptions of their
terminal digits. The lower bound depends only on the length, even if the run
starts arbitrarily far out. Inspired by the suffix encoding in the desk notes
on the problem. All arguments here are independent of the proposed reductions.
-/

namespace Cute
open Finset

/-- The number of nonzero digits among the lowest k positions, padded on the left. -/
def weight (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => weight b k (x / b) + if x % b = 0 then 0 else 1

/-- Suffixes obtained using at most t nonzero positions.
We permit a zero in a paid position, so the union need not be disjoint. -/
def sparse (b : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => {0}
  | k+1, 0 => (sparse b k 0).image (b * ·)
  | k+1, t+1 => (sparse b k (t+1)).image (b * ·) ∪
      ((range b) ×ˢ (sparse b k t)).image (fun p => p.1 + b * p.2)

theorem mem_sparse {b k t x : ℕ} (hb : 1 < b) (h : weight b k x ≤ t) :
    x % b^k ∈ sparse b k t := by
  induction k generalizing t x with
  | zero => simp [sparse, Nat.mod_one]
  | succ k ih =>
    rw [pow_succ', Nat.mod_mul]
    rw [weight] at h
    by_cases hz : x % b = 0
    · simp only [hz, if_true, Nat.add_zero] at h
      rw [hz, zero_add]
      have hm := mem_image_of_mem (b * ·) (ih h)
      cases t with
      | zero => exact hm
      | succ t => rw [sparse]; exact mem_union_left _ hm
    · rw [if_neg hz] at h
      cases t with
      | zero => omega
      | succ t =>
        rw [sparse]
        exact mem_union_right _ (mem_image.mpr ⟨(x % b, x / b % b^k),
          mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x (by omega)), ih (by omega)⟩, rfl⟩)

/-- The integer generating function bound, with z an arbitrary positive weight. -/
theorem sparse_card (b k t z : ℕ) (hz : 0 < z) :
    (sparse b k t).card * z^k ≤ z^t * (z+b)^k := by
  induction k generalizing t with
  | zero =>
    simp only [sparse, card_singleton, pow_zero, mul_one]
    exact Nat.one_le_pow _ _ hz
  | succ k ih =>
    cases t with
    | zero =>
      rw [sparse, pow_succ, ← mul_assoc, pow_succ (z+b)]
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ card_image_le) le_rfl)
      simpa only [mul_assoc] using Nat.mul_le_mul (ih 0) (Nat.le_add_right z b)
    | succ t =>
      have hc : (sparse b (k+1) (t+1)).card ≤
          (sparse b k (t+1)).card + b * (sparse b k t).card := by
        rw [sparse]
        apply (card_union_le _ _).trans
        exact Nat.add_le_add card_image_le
          (card_image_le.trans (by rw [card_product, card_range]))
      refine (Nat.mul_le_mul_right _ hc).trans ?_
      calc
        _ = ((sparse b k (t+1)).card * z^k) * z +
              b * ((sparse b k t).card * z^k) * z := by ring
        _ ≤ z^(t+1) * (z+b)^k * z + b * (z^t * (z+b)^k) * z :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (ih _))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ih _)))
        _ = _ := by ring

/-- Padded suffixes in which the digit d is forbidden. -/
def avoid (b d : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (((range b).erase d) ×ˢ (avoid b d k)).image (fun p => p.1 + b * p.2)

theorem avoid_card {b d : ℕ} (hd : d < b) (k : ℕ) :
    (avoid b d k).card ≤ (b-1)^k := by
  induction k with
  | zero => simp [avoid]
  | succ k ih =>
    rw [avoid, pow_succ']
    apply card_image_le.trans
    rw [card_product, card_erase_of_mem (mem_range.mpr hd), card_range]
    exact Nat.mul_le_mul_left _ ih

theorem mem_avoid {b d y : ℕ} (hb : 1 < b) (hd : d ≠ 0)
    (hy : d ∉ Nat.digits b y) (k : ℕ) : y % b^k ∈ avoid b d k := by
  induction k generalizing y with
  | zero => simp [avoid, Nat.mod_one]
  | succ k ih =>
    have aux : d ≠ y % b ∧ d ∉ Nat.digits b (y / b) := by
      by_cases h : y = 0
      · simp [h, hd]
      · rw [Nat.digits_eq_cons_digits_div hb h, List.mem_cons, not_or] at hy
        exact hy
    rw [avoid, pow_succ', Nat.mod_mul]
    exact mem_image.mpr ⟨(y%b,y/b%b^k), mem_product.mpr
       ⟨mem_erase.mpr ⟨Ne.symm aux.1, mem_range.mpr (Nat.mod_lt y (by omega))⟩,
         ih aux.2⟩, rfl⟩


/-- A sparse linear congruence specifying the last k digits of x. -/
def compression (b k t x : ℕ) : Prop :=
  ∃ m u v : ℕ, b.Coprime m ∧ weight b k m ≤ t ∧ weight b k u ≤ t ∧
    weight b k v ≤ t ∧ m*x + u ≡ v [MOD b^k]

/-- Cute factorizations can be oriented so that the compressed factor is first. -/
def easy (b k t n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x*y = n ∧
    List.Disjoint (Nat.digits b x) (Nat.digits b y) ∧ compression b k t x

private noncomputable def decode (q m u v : ℕ) : ℕ := by
  classical
  exact if h : ∃ x : ℕ, m*x + u ≡ v [MOD q] then h.choose else 0

private theorem decode_eq {q m u v x : ℕ} (hc : q.Coprime m)
    (e : m*x + u ≡ v [MOD q]) :
    decode q (m%q) (u%q) (v%q) ≡ x [MOD q] := by
  have a (z : ℕ) : m%q*z + u%q ≡ m*z + u [MOD q] :=
    ((Nat.mod_modEq m q).mul_right z).add (Nat.mod_modEq u q)
  have h : ∃ z : ℕ, m%q*z + u%q ≡ v%q [MOD q] :=
    ⟨x, ((a x).trans e).trans (Nat.mod_modEq v q).symm⟩
  unfold decode
  rw [dif_pos h]
  apply Nat.ModEq.cancel_left_of_coprime hc
  apply Nat.ModEq.add_right_cancel' u
  exact ((a _).symm.trans h.choose_spec).trans ((Nat.mod_modEq v q).trans e.symm)

/-- A suffix bound for arbitrary compressed families. No bound on x, y or start. -/
theorem interval_count {b k t start : ℕ} (hb : 1 < b) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < b^k ∧ easy b k t (start+i)) :
    I.card ≤ (sparse b k t).card^3 * (b * (b-1)^k) := by
  let S := sparse b k t
  let T := (range b).biUnion (fun d => avoid b d k)
  have hT : T.card ≤ b * (b-1)^k := by
    simpa only [card_range] using
      card_biUnion_le_card_mul (range b) (fun d => avoid b d k) ((b-1)^k)
        (fun _ h => avoid_card (mem_range.mp h) _)
  let f : ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun ⟨m,u,v,y⟩ => (decode (b^k) m u v * y) % b^k
  let U := (S ×ˢ S ×ˢ S ×ˢ T).image f
  have hU : U.card ≤ S.card^3 * (b * (b-1)^k) := by
    apply card_image_le.trans
    simp only [card_product]
    calc
      _ = S.card^3 * T.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hT
  refine le_trans (card_le_card_of_injOn (fun i => (start+i) % b^k) ?_ ?_) hU
  · intro i hi
    obtain ⟨_, x, y, hx, _, e, hd, m, u, v, hc, hm, hu, hv, hxv⟩ := hI i hi
    have hx0 : x ≠ 0 := by omega
    let d := (Nat.digits b x).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx0)
    have hdx : d ∈ Nat.digits b x := List.getLast_mem _
    have hy : y%b^k ∈ T := mem_biUnion.mpr ⟨d,
      mem_range.mpr (Nat.digits_lt_base hb hdx),
      mem_avoid hb (Nat.getLast_digit_ne_zero b hx0) (hd hdx) k⟩
    refine mem_image.mpr ⟨(m%b^k,u%b^k,v%b^k,y%b^k), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_sparse hb hm, mem_product.mpr
        ⟨mem_sparse hb hu, mem_product.mpr ⟨mem_sparse hb hv, hy⟩⟩⟩
    · change _ = (start+i) % b^k
      rw [← e]
      exact (decode_eq (hc.pow_left k) hxv).mul (Nat.mod_modEq y (b^k))
  · intro i hi j hj e
    have h : i ≡ j [MOD b^k] := Nat.ModEq.add_left_cancel' start e
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hI i hi).1, Nat.mod_eq_of_lt (hI j hj).1]
      using h


/-- Each block of c places saves a factor of two. Integer Bernoulli inequality. -/
private theorem block {c r s : ℕ} (hc : 0 < c) (h : (c+1)*r ≤ c*s) :
    2*r^c ≤ s^c := by
  have h' (n : ℕ) : (c+n)*r^n ≤ c*s^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : r ≤ s := by
        apply Nat.le_of_mul_le_mul_left _ hc
        exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ c)) h
      calc
        _ = (c+n+1)*r*r^n := by ring
        _ ≤ (c+n)*s*r^n := Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left n e])
        _ = ((c+n)*r^n)*s := by ring
        _ ≤ c*s^n*s := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hc
  convert h' c using 1
  ring

private theorem ratio {b : ℕ} (hb : 1 < b) :
    (2*b+1) * ((8*b^2 + b)^3 * (b-1)) ≤ (2*b) * ((8*b^2)^3 * b) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring_nf
  gcongr <;> norm_num
  omega

/-- Any set of offsets covered by sparse rational suffixes has exponentially
small relative size as the number of digits grows. -/
theorem linear_bound {b k t n start : ℕ} (hb : 1 < b) (ht : b ≤ 2^t)
    (hn : 0 < n) (hk : k = 2*b*((10 + 7*t)*n)) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < b^k ∧ easy b k n (start+i)) :
    2^n * I.card ≤ b^k := by
  let z := 8*b^2
  let R := (z+b)^3*(b-1)
  let T := z^3*b
  have hz : 0 < z := by unfold z; positivity
  have hb' : b ≤ b^n := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hn
  have h0 : 2*(z^3*b) ≤ 2^(10+7*t) := by
    calc
      _ = 2^10 * b^7 := by unfold z; ring
      _ ≤ 2^10 * (2^t)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = _ := by rw [← pow_mul, mul_comm t, pow_add]
  have h1 : (2*(z^3*b))^n * R^k ≤ T^k := by
    have h2 : 2 * R^(2*b) ≤ T^(2*b) := block (by omega) (ratio hb)
    rw [hk, pow_mul R, pow_mul T]
    calc
      _ ≤ (2^(10+7*t))^n * (R^(2*b))^((10+7*t)*n) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h0 _)
      _ = (2 * R^(2*b))^((10+7*t)*n) := by rw [← pow_mul, mul_pow 2 (R^(2*b))]
      _ ≤ _ := Nat.pow_le_pow_left h2 _
  have h2 := sparse_card b k n z hz
  have h3 := interval_count hb I hI
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (z^k)^3 by positivity)
  calc
    _ ≤ (z^k)^3 * (2^n * ((sparse b k n).card^3 * (b * (b-1)^k))) := by gcongr
    _ = 2^n * ((sparse b k n).card * z^k)^3 * (b * (b-1)^k) := by ring
    _ ≤ 2^n * (z^n*(z+b)^k)^3 * (b^n * (b-1)^k) := by gcongr
    _ = (2*(z^3*b))^n * R^k := by
      unfold R
      rw [mul_pow ((z+b)^3) (b-1), ← pow_mul (z+b) 3, mul_comm 3 k]
      ring
    _ ≤ T^k := h1
    _ = _ := by unfold T; ring


private theorem weight_zero (b k : ℕ) : weight b k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [weight, ih]

theorem weight_power {b : ℕ} (hb : 1 < b) (k h : ℕ) :
    weight b k (b^h) ≤ 1 := by
  induction k generalizing h with
  | zero => simp [weight]
  | succ k ih =>
    cases h with
    | zero => simp [weight, Nat.div_eq_of_lt hb, weight_zero, Nat.mod_eq_of_lt hb]
    | succ h =>
      rw [weight, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < b), Nat.mul_mod_left]
      simpa using ih h

/-- The digit allowance is local to the suffix. Neither d nor h is bounded. -/
theorem cyclic {b k n d x h : ℕ} (hb : 1 < b) (hn : 0 < n) (hh : 0 < h)
    (he : d*x+1 = b^h) (hd : weight b k d ≤ n) : compression b k n x := by
  have hc : (b^h).Coprime d := by
    rw [← he, Nat.coprime_mul_left_add_left]
    simp
  have h1 := (weight_power hb k 0).trans hn
  refine ⟨d,1,b^h,hc.of_dvd_left (dvd_pow_self b (by omega)), hd, ?_,
    (weight_power hb k h).trans hn, ?_⟩
  · simpa using h1
  · rw [he]

/-- In any long run, both factors at some position evade every sparse linear
description modulo the length. This applies to every disjoint factorization there. -/
theorem forced_offset {b k t n : ℕ} (hb : 1 < b) (ht : b ≤ 2^t)
    (hn : 0 < n) (hk : k = 2*b*((10 + 7*t)*n)) (start : ℕ) :
    ∃ i < b^k, ∀ x y : ℕ, 1 < x → 1 < y → x*y = start+i →
      List.Disjoint (Nat.digits b x) (Nat.digits b y) →
        ¬ compression b k n x ∧ ¬ compression b k n y := by
  have he : ∃ i < b^k, ¬ easy b k n (start+i) := by
    by_contra! he
    have hh := linear_bound (start := start) hb ht hn hk (range (b^k))
      (fun i hi => ⟨mem_range.mp hi, he i (mem_range.mp hi)⟩)
    rw [card_range] at hh
    have h2 : 1 < 2^n := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
    exact (not_lt_of_ge hh)
      (by simpa using Nat.mul_lt_mul_of_pos_right h2 (show 0 < b^k by positivity))
  obtain ⟨i, hi, h⟩ := he
  refine ⟨i, hi, ?_⟩
  intro x y hx hy e disj
  exact ⟨fun hx' => h ⟨x,y,hx,hy,e,disj,hx'⟩,
         fun hy' => h ⟨y,x,hy,hx,(mul_comm y x).trans e,disj.symm,hy'⟩⟩

/-- Hence an arbitrary collection of cyclic quotients with sparse denominators
cannot explain a whole run, even using different exponents at every offset. -/
theorem cyclic_obstruction {b k t n : ℕ} (hb : 1 < b) (ht : b ≤ 2^t)
    (hn : 0 < n) (hk : k = 2*b*((10 + 7*t)*n)) (start : ℕ) :
    ∃ i < b^k, ∀ x y : ℕ, 1 < x → 1 < y → x*y = start+i →
      List.Disjoint (Nat.digits b x) (Nat.digits b y) →
      ∀ d h : ℕ, 0 < h → (d*x+1 = b^h ∨ d*y+1 = b^h) → n < weight b k d := by
  obtain ⟨i, hi, hu⟩ := forced_offset hb ht hn hk start
  refine ⟨i, hi, ?_⟩
  intro x y hx hy e disj d h hh hor
  obtain ⟨cx, cy⟩ := hu x y hx hy e disj
  by_contra! hsmall
  exact hor.elim (fun h => cx (cyclic hb hn hh h hsmall))
    (fun h => cy (cyclic hb hn hh h hsmall))

end Cute

#print axioms Cute.mem_sparse
#print axioms Cute.sparse_card
#print axioms Cute.avoid_card
#print axioms Cute.mem_avoid
#print axioms Cute.interval_count
#print axioms Cute.linear_bound
#print axioms Cute.weight_power
#print axioms Cute.cyclic
#print axioms Cute.forced_offset
#print axioms Cute.cyclic_obstruction
