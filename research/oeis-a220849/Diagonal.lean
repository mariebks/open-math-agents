import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# The one-coordinate inequality for A220849

On each pair of cofactor rows, increasing the length of a prime-power
chain from k to k+1 changes the triangular weights by a signed polynomial.
Its exact absolute sum comes from splitting at half the chain length.
-/

namespace Diagonal
open Finset

def slope (k i : ℕ) : ℚ :=
  (i : ℚ) * ((2 * (k : ℚ) + 1) * i - (k : ℚ) * (k + 1))

private lemma signed_sum (k m : ℕ) :
    6 * (∑ i ∈ range (m+1), slope k i) =
      (m : ℚ) * (m + 1 : ℚ) * ((2*(k : ℚ)+1)*(2*(m : ℚ)+1) - 3*k*(k+1 : ℚ)) := by
  induction m with
  | zero => simp [slope]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold slope
    push_cast
    ring

private lemma squares (m : ℕ) :
    6 * (∑ i ∈ range (m+1), (i : ℚ)^2) = (m : ℚ)*(m+1 : ℚ)*(2*(m : ℚ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem variation (k : ℕ) :
    4 * (∑ i ∈ range (k+1), |slope k i|) = (k : ℚ)^2*(k+1 : ℚ)^2 := by
  let m := k/2
  have hle : m+1 ≤ k+1 := by unfold m; omega
  have hlo : (∑ i ∈ range (m+1), |slope k i|) = -(∑ i ∈ range (m+1), slope k i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    apply abs_of_nonpos
    have h : 2 * (i : ℚ) ≤ k := by
      have hl := mem_range.mp hi
      unfold m at hl
      exact_mod_cast (show 2*i ≤ k by omega)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℚ) k]
  have hhi : (∑ i ∈ Ico (m+1) (k+1), |slope k i|) =
      ∑ i ∈ Ico (m+1) (k+1), slope k i := by
    apply sum_congr rfl
    intro i hi
    apply abs_of_nonneg
    have h : (k : ℚ) + 1 ≤ 2 * (i : ℚ) := by
      have hl := (mem_Ico.mp hi).1
      unfold m at hl
      exact_mod_cast (show k+1 ≤ 2*i by omega)
    apply mul_nonneg (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℚ) k]
  have ht := sum_range_add_sum_Ico (fun i => |slope k i|) hle
  rw [hlo, hhi] at ht
  have hh := sum_range_add_sum_Ico (slope k) hle
  have h : 6 * (∑ i ∈ range (k+1), |slope k i|) =
      (k : ℚ)*(k+1 : ℚ)*((2*(k : ℚ)+1)*(2*(k : ℚ)+1) - 3*k*(k+1 : ℚ)) -
      2 * ((m : ℚ) * (m + 1 : ℚ) * ((2*(k : ℚ)+1)*(2*(m : ℚ)+1) - 3*k*(k+1 : ℚ))) := by
    rw [← signed_sum k k, ← signed_sum k m]
    linarith
  have hor : k = 2*m ∨ k = 2*m+1 := by unfold m; omega
  rcases hor with he|he <;> rw [he] at h ⊢ <;> push_cast at h ⊢ <;> linarith

def row (k : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (k+1), (i : ℚ) * (k - (i : ℚ)) * f i

def denom (r : ℚ) (k : ℕ) : ℚ := k * ((k : ℚ)*r+1)

private lemma row_cross (k : ℕ) (r : ℚ) (f : ℕ → ℚ) :
    row (k+1) f * denom r k - row k f * denom r (k+1) =
      ∑ i ∈ range (k+1), (r*slope k i + (i : ℚ)^2) * f i := by
  unfold row
  rw [sum_range_succ]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold slope denom
  push_cast
  ring

theorem one_step {k : ℕ} (hk : 0 < k) {r : ℚ} (hr : 0 < r)
    {f : ℕ → ℚ} (hf : ∀ i, |f i| ≤ 2) :
    2*r * (row (k+1) f / denom r (k+1) - row k f / denom r k) ≤ 1 := by
  have h0 : 0 < denom r k := by unfold denom; positivity
  have h1 : 0 < denom r (k+1) := by unfold denom; positivity
  rw [div_sub_div _ _ h1.ne' h0.ne', ← mul_div_assoc, div_le_iff₀ (by positivity),
    one_mul, mul_comm (denom r (k+1)) (row k f), row_cross]
  have hle : (∑ i ∈ range (k+1), (r*slope k i + (i : ℚ)^2) * f i) ≤
      2 * (r * (∑ i ∈ range (k+1), |slope k i|) + ∑ i ∈ range (k+1), (i : ℚ)^2) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ |(r*slope k i + (i : ℚ)^2) * f i| := le_abs_self _
      _ ≤ (r * |slope k i| + (i : ℚ)^2) * 2 := by
        rw [abs_mul]
        refine mul_le_mul ?_ (hf i) (abs_nonneg _) (by positivity)
        refine le_trans (abs_add_le (r*slope k i) ((i : ℚ)^2)) ?_
        rw [abs_mul, abs_of_pos hr, abs_of_nonneg (sq_nonneg (i : ℚ))]
      _ = _ := mul_comm _ _
  apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity))
  unfold denom
  push_cast
  have hx : 0 ≤ (k : ℚ)*(k+1 : ℚ)*(2*(k : ℚ)+1)*r/3 + k*(k+1 : ℚ) := by positivity
  linear_combination r^2 * variation k + (2/3)*r*squares k + hx

def cmp (x y : ℕ) : ℚ := if y < x then 1 else if x < y then -1 else 0

private lemma cmp_flip (x y : ℕ) : cmp y x = -cmp x y := by
  rcases lt_trichotomy x y with h | h | h
  · simp [cmp, h, h.not_gt]
  · simp [cmp, h]
  · simp [cmp, h, h.not_gt]

private lemma cmp_le (x y : ℕ) : |cmp x y| ≤ 1 := by
  unfold cmp
  split_ifs <;> norm_num

private lemma cmp_sum {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (∑ y ∈ s, cmp x y) = 2 * ((s.filter (· < x)).card : ℚ) + 1 - s.card := by
  have h (y : ℕ) : cmp x y =
      2 * (if y < x then (1:ℚ) else 0) + (if y = x then (1:ℚ) else 0) - 1 := by
    rcases lt_trichotomy x y with h|h|h
    · simp [cmp, h, h.not_gt, h.ne']
    · simp [cmp, h]
    · norm_num [cmp, h, h.ne]
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_filter]
  simp [hx]

def B (n p : ℕ) : ℚ :=
    (∑ d ∈ n.divisors, (2 * (d.factorization p : ℚ) - n.factorization p) *
      (2 * ((n.divisors.filter (· < d)).card : ℚ) + 1 - n.divisors.card)) /
        ((n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ))

def pair (p d e : ℕ) : ℚ := ((d.factorization p : ℚ) - e.factorization p) * cmp d e

private lemma pair_formula (n p : ℕ) :
    B n p = (∑ d ∈ n.divisors, ∑ e ∈ n.divisors, pair p d e) /
      ((n.divisors.card : ℚ)*(n.divisors.card + 1 : ℚ)) := by
  let g (d e : ℕ) : ℚ := (2 * (d.factorization p : ℚ) - n.factorization p) * cmp d e
  have hx (d e : ℕ) : pair p d e = (g d e + g e d)/2 := by
    unfold pair g
    rw [cmp_flip d e]
    ring
  unfold B
  congr 1
  have heq : (∑ d ∈ n.divisors, ∑ e ∈ n.divisors, pair p d e) =
      ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, g d e := by
    simp_rw [hx, ← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun d e => g e d)]
    ring
  rw [heq]
  apply sum_congr rfl
  intro d hd
  unfold g
  rw [← mul_sum, cmp_sum hd]

private lemma row_succ (k : ℕ) (f : ℕ → ℚ) :
    row (k+1) f = row k f + ∑ i ∈ range (k+1), i * f i := by
  unfold row
  rw [sum_range_succ, ← sum_add_distrib]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

private lemma grid (F : ℕ → ℕ → ℚ) (f : ℕ → ℚ)
    (hs : ∀ j i, F (j+i) j + F j (j+i) = i * f i) (k : ℕ) :
    (∑ i ∈ range k, ∑ j ∈ range k, F i j) = row k f := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    have hdiag : F k k = 0 := by
      have h := hs k 0
      simp only [add_zero, Nat.cast_zero, zero_mul] at h
      linarith
    have he : ∀ i, (∑ j ∈ range (k+1), F i j) = (∑ j ∈ range k, F i j) + F i k :=
      fun i => sum_range_succ _ _
    rw [sum_range_succ]
    simp_rw [he]
    rw [sum_add_distrib, ih, row_succ, hdiag, add_zero, add_assoc, ← sum_add_distrib]
    congr 1
    rw [sum_range_succ' (fun i : ℕ => (i : ℚ) * f i), Nat.cast_zero, zero_mul, add_zero]
    rw [← sum_range_reflect (fun j => F j k + F k j) k]
    apply sum_congr rfl
    intro i hi
    have hii := mem_range.mp hi
    have h := hs (k-1-i) (i+1)
    rw [show k-1-i+(i+1) = k by omega, add_comm] at h
    exact h

private lemma primary {n p e : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (he : e ∈ (ordCompl[p] n).divisors) (j : ℕ) :
    (p^j * e).factorization p = j := by
  have hne : ¬ p ∣ e := fun h => Nat.not_dvd_ordCompl hp hn (dvd_trans h (Nat.mem_divisors.mp he).1)
  rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) (Nat.pos_of_mem_divisors he).ne',
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hne, add_zero]

private lemma count_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.divisors.card = (ordCompl[p] n).divisors.card * (n.factorization p + 1) := by
  have h := ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)).card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.divisors_prime_pow hp, card_map, card_range,
    mul_comm] at h
  exact h

private lemma sum_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (f : ℕ → ℚ) :
    (∑ d ∈ n.divisors, f d) =
      ∑ e ∈ (ordCompl[p] n).divisors, ∑ j ∈ range (n.factorization p + 1), f (p^j * e) := by
  let s := (ordCompl[p] n).divisors ×ˢ range (n.factorization p + 1)
  let g : ℕ × ℕ → ℕ := fun x => p^x.2 * x.1
  have hi : Set.InjOn g s := by
    intro x hx y hy he
    obtain ⟨hx1,hx2⟩ := mem_product.mp hx
    obtain ⟨hy1,hy2⟩ := mem_product.mp hy
    change p^x.2 * x.1 = p^y.2 * y.1 at he
    have hh := congrArg (fun z : ℕ => z.factorization p) he
    rw [primary hn hp hx1, primary hn hp hy1] at hh
    rw [hh] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he) hh
  have hs : s.image g = n.divisors := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx1,hx2⟩ := mem_product.mp hx
      have hj := Nat.le_of_lt_succ (mem_range.mp hx2)
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hn⟩
      have hm := mul_dvd_mul (pow_dvd_pow p hj) (Nat.mem_divisors.mp hx1).1
      rwa [Nat.ordProj_mul_ordCompl_eq_self] at hm
    · rw [count_split hn hp, card_image_of_injOn hi, show s = _ from rfl, card_product, card_range]
  simpa only [s, g, sum_product] using
    ((congrArg (fun t : Finset ℕ => ∑ d ∈ t, f d) hs.symm).trans (sum_image hi))


private lemma split_pow {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hd : ¬p ∣ r)
    (t : ℕ) (f : ℕ → ℚ) :
    (∑ d ∈ (p^t*r).divisors, f d) =
      ∑ e ∈ r.divisors, ∑ i ∈ range (t+1), f (p^i * e) := by
  have h := sum_split (mul_ne_zero (pow_ne_zero t hp.ne_zero) hr) hp f
  rw [Nat.ordCompl_pow_mul_of_not_dvd t hp hd,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr,
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hd, add_zero] at h
  exact h

def profile (p e b i : ℕ) : ℚ := cmp (p^i * e) b + cmp (p^i * b) e

private lemma profile_bound (p e b i : ℕ) : |profile p e b i| ≤ 2 := by
  unfold profile
  exact le_trans (abs_add_le _ _) (by linarith [cmp_le (p^i * e) b, cmp_le (p^i * b) e])

private lemma chain {p e b : ℕ} (hp : p.Prime)
    (he : e ≠ 0) (hb : b ≠ 0) (he' : ¬p ∣ e) (hb' : ¬p ∣ b) (j i : ℕ) :
    pair p (p^(j+i)*e) (p^j*b) = i * cmp (p^i*e) b := by
  have h (l : ℕ) (s : ℕ) (hs : s ≠ 0) (hs' : ¬p ∣ s) :
      (p^l*s).factorization p = l := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hs,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hs', add_zero]
  unfold pair
  rw [h _ _ he he', h _ _ hb hb', Nat.cast_add, add_sub_cancel_left, pow_add, mul_assoc]
  simp only [cmp, Nat.mul_lt_mul_left (pow_pos hp.pos j)]

private lemma grid_pair {p r : ℕ} (hp : p.Prime) (hd : ¬p ∣ r)
    {e b : ℕ} (he : e ∈ r.divisors) (hb : b ∈ r.divisors) (k : ℕ) :
    (∑ i ∈ range k, ∑ j ∈ range k, pair p (p^i*e) (p^j*b)) = row k (profile p e b) := by
  have he' : ¬p ∣ e := fun h => hd (h.trans (Nat.mem_divisors.mp he).1)
  have hb' : ¬p ∣ b := fun h => hd (h.trans (Nat.mem_divisors.mp hb).1)
  have hf (x y : ℕ) : pair p x y = pair p y x := by
    unfold pair
    rw [cmp_flip x y]
    ring
  refine grid (fun i j => pair p (p^i*e) (p^j*b)) _ ?_ k
  intro j i
  rw [hf (p^j*e), chain hp (Nat.pos_of_mem_divisors he).ne'
    (Nat.pos_of_mem_divisors hb).ne' he' hb', chain hp (Nat.pos_of_mem_divisors hb).ne'
    (Nat.pos_of_mem_divisors he).ne' hb' he', ← mul_add]
  rfl

private lemma expanded {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hd : ¬p ∣ r) (t : ℕ) :
    B (p^t*r) p = (∑ e ∈ r.divisors, ∑ b ∈ r.divisors,
        row (t+1) (profile p e b) / denom r.divisors.card (t+1)) / r.divisors.card := by
  have he : (p^t*r).divisors.card = (t+1)*r.divisors.card := by
    rw [((hp.coprime_iff_not_dvd.mpr hd).pow_left t).card_divisors_mul,
      Nat.divisors_prime_pow hp, card_map, card_range]
  rw [pair_formula, he, split_pow hr hp hd]
  have hsum (e : ℕ) (he' : e ∈ r.divisors) :
      (∑ i ∈ range (t+1), ∑ b ∈ (p^t*r).divisors, pair p (p^i*e) b) =
        ∑ b ∈ r.divisors, row (t+1) (profile p e b) := by
    simp_rw [split_pow hr hp hd t]
    rw [sum_comm]
    exact sum_congr rfl (fun b hb => grid_pair hp hd he' hb (t+1))
  rw [sum_congr rfl hsum]
  simp_rw [← sum_div]
  rw [div_div]
  congr 1
  unfold denom
  push_cast
  ring

theorem successor {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hd : ¬p ∣ r) (t : ℕ) :
    2 * (B (p^(t+1)*r) p - B (p^t*r) p) ≤ 1 := by
  let R : ℚ := r.divisors.card
  have hR : 0 < R := by
    unfold R
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hr⟩⟩
  rw [expanded hr hp hd, expanded hr hp hd, ← sub_div, ← mul_div_assoc,
    div_le_iff₀ hR, one_mul]
  apply le_of_mul_le_mul_left _ hR
  rw [← mul_assoc, mul_comm R (2:ℚ)]
  simp_rw [← sum_sub_distrib, mul_sum]
  have hcard : R * R = ∑ _e ∈ r.divisors, ∑ _b ∈ r.divisors, (1:ℚ) := by
    simp [R]
  rw [hcard]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro b _
  exact one_step (Nat.succ_pos t) hR (profile_bound p e b)

private lemma forward {p r i j : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hd : ¬p ∣ r)
    (h : i ≤ j) : 2 * (B (p^j*r) p - B (p^i*r) p) ≤ (j : ℚ) - i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    linarith [successor hr hp hd j]

/-- The first hypothesis of A220849.R2 follows with no minimum on either exponent. -/
theorem diagonal (p r i j : ℕ) (hp : p.Prime) (hr : r ≠ 0) (hd : ¬p ∣ r) :
    2 * ((j : ℚ) - i) * (B (p^j*r) p - B (p^i*r) p) ≤ ((j : ℚ) - i)^2 := by
  rcases le_total i j with h | h
  · have h0 : 0 ≤ (j : ℚ) - i := sub_nonneg.mpr (by exact_mod_cast h)
    linear_combination ((j : ℚ) - i) * forward hp hr hd h
  · have h0 : 0 ≤ (i : ℚ) - j := sub_nonneg.mpr (by exact_mod_cast h)
    linear_combination ((i : ℚ) - j) * forward hp hr hd h

theorem first_hypothesis :
  let B (n p : ℕ) : ℚ :=
    (∑ d ∈ n.divisors, (2 * (d.factorization p : ℚ) - n.factorization p) *
      (2 * ((n.divisors.filter (· < d)).card : ℚ) + 1 - n.divisors.card)) /
        ((n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ))
  ∀ p r i j : ℕ, p.Prime → r ≠ 0 → ¬p ∣ r → 2 ≤ i → 2 ≤ j →
    2 * ((j : ℚ) - i) * (B (p^j*r) p - B (p^i*r) p) ≤ ((j : ℚ) - i)^2 := by
  intro _ p r i j hp hr hd _ _
  exact diagonal p r i j hp hr hd

end Diagonal
#print axioms Diagonal.variation
#print axioms Diagonal.one_step
#print axioms Diagonal.successor
#print axioms Diagonal.diagonal
#print axioms Diagonal.first_hypothesis

