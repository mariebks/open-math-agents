import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Three distinct gains are necessary for a collision in OEIS A220849
https://oeis.org/A220849

For a pair with at most two increasing exponents, select a prime with
maximal proportional increase in its chain length. Bound the change in
its cofactor by going through the greatest common divisor. Bound the
change in the prime's own exponent by the absolute variation of the
triangular coefficients. Combine both estimates in the output valuation.


When a prime already divides a number, multiplying by that prime changes
the normalized average of a homogeneous kernel over divisor pairs
by at most the square root of the divisor count ratio minus one.
-/

namespace Diagonal
open Finset

def table (F : ℕ → ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ range k, ∑ j ∈ range k, F i j

def edge (F : ℕ → ℕ → ℚ) (i : ℕ) : ℚ :=
  if i = 0 then F 0 0 else F 0 i + F i 0

private lemma corner (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j) (k : ℕ) :
    table F (k+1) = table F k + ∑ i ∈ range (k+1), edge F i := by
  have he (i : ℕ) : (∑ j ∈ range (k+1), F i j) = (∑ j ∈ range k, F i (j+1)) + F i 0 :=
    sum_range_succ' _ _
  unfold table
  rw [sum_range_succ', sum_range_succ' (edge F)]
  simp only [he, hs, edge, Nat.succ_ne_zero, ↓reduceIte]
  rw [sum_add_distrib, sum_add_distrib]
  ring

private lemma triangles (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j) (k : ℕ) :
    table F k = ∑ i ∈ range (k+1), ((k : ℚ) - i) * edge F i := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [corner F hs k, ih, sum_range_succ _ (k+1), ← sum_add_distrib]
    simp only [sub_self, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    push_cast
    ring

def diff (k i : ℕ) : ℚ := (2*(k : ℚ)+1)*i - (k : ℚ)*(k+1 : ℚ)

private lemma diff_sum (k m : ℕ) :
    (∑ i ∈ range (m+1), 2 * diff k i) =
    (m + 1 : ℚ) * ((2*(k : ℚ)+1)*m - 2*k*(k+1 : ℚ)) := by
  induction m with
  | zero => simp [diff]; ring
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold diff
    push_cast
    ring

def bound (k : ℕ) : ℚ := ∑ i ∈ Ico (k/2+1) (k+1), 2 * diff k i

private lemma bound_formula (k : ℕ) :
    bound k = (k + 1 : ℚ) * ((2*(k : ℚ)+1)*k - 2*k*(k+1 : ℚ)) -
      (↑(k/2) + 1 : ℚ) * ((2*(k : ℚ)+1)*↑(k/2) - 2*k*(k+1 : ℚ)) := by
  have h := sum_range_add_sum_Ico (fun i => 2 * diff k i)
    (show k/2+1 ≤ k+1 by omega)
  rw [diff_sum, diff_sum] at h
  exact eq_sub_of_add_eq' h

private lemma positive_half (k i : ℕ) (hi : k/2 < i) : 0 ≤ diff k i := by
  have h : (k : ℚ)+1 ≤ 2*i := by exact_mod_cast (show k+1 ≤ 2*i by omega)
  unfold diff
  nlinarith [Nat.cast_nonneg (α := ℚ) k]

def rate (k : ℕ) : ℚ := bound k / ((k : ℚ)^2 * (k+1 : ℚ)^2)

theorem rate_sq {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ rate k ∧ (k : ℚ) * (1 + rate k)^2 ≤ k+1 := by
  have hpos : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  constructor
  · unfold rate bound
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun i hi => mul_nonneg (by norm_num)
      (positive_half k i ((mem_Ico.mp hi).1)))
  · unfold rate
    rw [bound_formula]
    let m := k/2 - 1
    have hm : k/2 = m+1 := by unfold m; omega
    have he : k = 2*(m+1) ∨ k = 2*(m+1)+1 := by omega
    rw [hm]
    rcases he with he|he <;> rw [he] <;> push_cast <;> field_simp <;>
      ring_nf <;> gcongr <;> norm_num

private lemma cross (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j)
    (k : ℕ) :
    (k : ℚ)^2 * table F (k+1) - (k+1 : ℚ)^2 * table F k =
    ∑ i ∈ range (k+1), diff k i * edge F i := by
  rw [corner F hs, triangles F hs k, mul_add, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold diff
  ring

private lemma cross_bound (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j)
    (hf : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) (k : ℕ) :
    (k : ℚ)^2 * table F (k+1) - (k+1 : ℚ)^2 * table F k ≤ bound k := by
  have he (i : ℕ) : 0 ≤ edge F i ∧ edge F i ≤ 2 := by
    unfold edge
    split <;> constructor <;> linarith [(hf 0 0).1, (hf 0 0).2, (hf 0 i).1,
      (hf 0 i).2, (hf i 0).1, (hf i 0).2]
  rw [cross F hs, ← sum_range_add_sum_Ico _ (show k/2+1 ≤ k+1 by omega)]
  apply add_le_of_nonpos_of_le
  · apply sum_nonpos
    intro i hi
    have h : 2 * (i : ℚ) ≤ k := by
      have h' := mem_range.mp hi
      exact_mod_cast (show 2*i ≤ k by omega)
    apply mul_nonpos_of_nonpos_of_nonneg _ (he i).1
    unfold diff
    nlinarith [Nat.cast_nonneg (α := ℚ) k]
  · unfold bound
    apply sum_le_sum
    intro i hi
    rw [mul_comm (diff k i)]
    exact mul_le_mul_of_nonneg_right (he i).2 (positive_half _ _ (mem_Ico.mp hi).1)

def mean (F : ℕ → ℕ → ℚ) (k : ℕ) : ℚ := table F k / (k : ℚ)^2

private lemma mean_upper (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j)
    (hf : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    mean F (k+1) - mean F k ≤ rate k := by
  have hpos : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  unfold mean rate
  rw [Nat.cast_succ, div_sub_div _ _ (by positivity) (by positivity),
    mul_comm (((k : ℚ)+1)^2) ((k : ℚ)^2), mul_comm (table _ _)]
  exact div_le_div_of_nonneg_right (cross_bound F hs hf k) (by positivity)

/-- A single step for any bounded kernel invariant under a common shift. -/
theorem mean_step (F : ℕ → ℕ → ℚ) (hs : ∀ i j, F (i+1) (j+1) = F i j)
    (hf : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    |mean F (k+1) - mean F k| ≤ rate k := by
  rw [abs_le]
  refine ⟨?_,mean_upper F hs hf hk⟩
  let G := fun i j => 1 - F i j
  have hs' (i j : ℕ) : G (i+1) (j+1) = G i j := by simp [G,hs]
  have hf' (i j : ℕ) : 0 ≤ G i j ∧ G i j ≤ 1 := by
    unfold G
    constructor <;> linarith [(hf i j).1, (hf i j).2]
  have h (m : ℕ) (hm : 0 < m) : mean G m = 1 - mean F m := by
    unfold mean table G
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hpos : 0 < (m : ℚ) := by exact_mod_cast hm
    field_simp
  have hx := mean_upper G hs' hf' hk
  rw [h _ (by omega), h _ (by omega)] at hx
  linarith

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

def mass (f : ℕ → ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ e ∈ r.divisors, ∑ b ∈ r.divisors, f e b

private lemma split_mass {u q : ℕ} (hu : u ≠ 0) (hq : q.Prime) (hd : ¬q ∣ u)
    (f : ℕ → ℕ → ℚ) (k : ℕ) :
    mass f (q^k*u) = ∑ e ∈ u.divisors, ∑ b ∈ u.divisors,
      table (fun i j => f (q^i*e) (q^j*b)) (k+1) := by
  unfold mass
  rw [split_pow hu hq hd]
  apply sum_congr rfl
  intro e _
  simp_rw [split_pow hu hq hd k]
  rw [sum_comm]
  rfl

private lemma card_pos' {u : ℕ} (hu : u ≠ 0) : 0 < (u.divisors.card : ℚ) := by
  exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hu⟩⟩


def avg (f : ℕ → ℕ → ℚ) (r : ℕ) : ℚ := mass f r / (r.divisors.card : ℚ)^2

private lemma prime_avg {u q : ℕ} (hu : u ≠ 0) (hq : q.Prime) (hd : ¬q ∣ u)
    (f : ℕ → ℕ → ℚ) (k : ℕ) :
    avg f (q^k*u) = (∑ e ∈ u.divisors, ∑ b ∈ u.divisors,
      mean (fun i j => f (q^i*e) (q^j*b)) (k+1)) / (u.divisors.card : ℚ)^2 := by
  unfold avg mean
  rw [split_mass hu hq hd, ((hq.coprime_iff_not_dvd.mpr hd).pow_left k).card_divisors_mul,
      Nat.divisors_prime_pow hq, card_map, card_range, Nat.cast_mul, mul_pow]
  simp_rw [← sum_div]
  rw [div_div]

private lemma prime_change (f : ℕ → ℕ → ℚ) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1)
    (hs : ∀ a x y, 0 < a → f (a*x) (a*y) = f x y)
    {u q : ℕ} (hu : u ≠ 0) (hq : q.Prime) (hd : ¬q ∣ u) (k : ℕ) (hk : 0 < k) :
    ((q^k*u).divisors.card : ℚ) * (1 + |avg f (q^(k+1)*u) - avg f (q^k*u)|)^2 ≤
      (q^(k+1)*u).divisors.card := by
  have hpos := card_pos' hu
  have hrate : |avg f (q^(k+1)*u) - avg f (q^k*u)| ≤ rate (k+1) := by
    rw [prime_avg hu hq hd, prime_avg hu hq hd, ← sub_div, abs_div,
      abs_of_nonneg (sq_nonneg (u.divisors.card : ℚ)), div_le_iff₀ (by positivity)]
    simp_rw [← sum_sub_distrib]
    have hcard : rate (k+1) * (u.divisors.card : ℚ)^2 =
        ∑ _e ∈ u.divisors, ∑ _b ∈ u.divisors, rate (k+1) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    rw [hcard]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun e _ => ?_))
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun b _ => ?_))
    apply mean_step _ _ _ (show 2 ≤ k+1 by omega)
    · intro i j
      simp only [pow_succ', mul_assoc]
      exact hs _ _ _ hq.pos
    · intro i j
      exact hf _ _
  have hcard (l : ℕ) : ((q^l*u).divisors.card : ℚ) =
      ((l+1 : ℕ) : ℚ)*u.divisors.card := by
    rw [((hq.coprime_iff_not_dvd.mpr hd).pow_left l).card_divisors_mul,
      Nat.divisors_prime_pow hq, card_map, card_range, Nat.cast_mul]
  rw [hcard, hcard, mul_right_comm, Nat.cast_succ (k+1)]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  apply le_trans _ (rate_sq (show 2 ≤ k+1 by omega)).2
  gcongr

private lemma compose_change {A B C x y z : ℚ} (hA : 0 ≤ A)
    (h1 : A*(1+|y-x|)^2 ≤ B) (h2 : B*(1+|z-y|)^2 ≤ C) :
    A*(1+|z-x|)^2 ≤ C := by
  have h : 1 + |z-x| ≤ (1+|y-x|)*(1+|z-y|) := by
    nlinarith [abs_sub_le z y x, mul_nonneg (abs_nonneg (y-x)) (abs_nonneg (z-y))]
  apply le_trans _ h2
  calc
    _ ≤ A*((1+|y-x|)*(1+|z-y|))^2 := by gcongr
    _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr

/-- This square-root bound holds for any two comparable positive inputs
with the same prime support, no matter how many exponents change. -/
theorem average_change (f : ℕ → ℕ → ℚ) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1)
    (hs : ∀ a x y, 0 < a → f (a*x) (a*y) = f x y)
    {r s : ℕ} (hr : r ≠ 0) (hd : s ∣ r) (hsupp : ∀ q, q.Prime → q ∣ r → q ∣ s) :
    (s.divisors.card : ℚ)*(1 + |avg f r - avg f s|)^2 ≤ r.divisors.card := by
  obtain ⟨b, rfl⟩ := hd
  induction b using induction_on_primes with
  | zero => simp at hr
  | one => simp
  | prime_mul q b hq ih =>
    rw [mul_left_comm] at hr hsupp ⊢
    have hb := right_ne_zero_of_mul hr
    have hbs : ∀ p, p.Prime → p ∣ s*b → p ∣ s :=
      fun p hp h => hsupp p hp (dvd_mul_of_dvd_right h _)
    have hq' := hsupp q hq (dvd_mul_right _ _)
    have hpos := hq.factorization_pos_of_dvd hb (dvd_mul_of_dvd_left hq' b)
    apply compose_change (by positivity) (ih hb hbs)
    have h := prime_change f hf hs (Nat.ordCompl_pos q hb).ne' hq
      (Nat.not_dvd_ordCompl hq hb) ((s*b).factorization q) hpos
    rw [pow_succ' q, mul_assoc q, Nat.ordProj_mul_ordCompl_eq_self] at h
    exact h

private lemma compare_averages {K L R S Z x y z : ℚ}
    (hK : 0 < K) (hKL : K ≤ L) (hZ : 0 < Z)
    (ht : K*R ≤ L*S) (hg : K*S ≤ L*Z)
    (hx : Z*(1+|x-z|)^2 ≤ R) (hy : Z*(1+|y-z|)^2 ≤ S) :
    2*K*(y-x) ≤ 3*(L-K) := by
  have hL := hK.trans_le hKL
  have hs : K*(1+|y-z|)^2 ≤ L := by
    apply le_of_mul_le_mul_left _ hZ
    linear_combination K * hy + hg
  have hr : (K*(1+|x-z|))^2 ≤ L^2 := by
    apply le_of_mul_le_mul_left _ hZ
    linear_combination K^2 * hx + K * ht + L * hg
  have hx' : K*(1+|x-z|) ≤ L := le_of_sq_le_sq hr hL.le
  have hy' : K*(1+2*|y-z|) ≤ L := by
    linear_combination hs + K * sq_nonneg |y-z|
  linear_combination 2 * hx' + hy' + 2 * K * (neg_le_abs (x-z)) + 2 * K * (le_abs_self (y-z))

private lemma card_quotient {r s q : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) (hq : q.Prime)
    (hg : r.factorization q ≤ s.factorization q)
    (hrest : ∀ l, l ≠ q → s.factorization l ≤ r.factorization l) :
    s.divisors.card * (r.factorization q + 1) =
      (r.gcd s).divisors.card * (s.factorization q + 1) := by
  have hz := ne_zero_of_dvd_ne_zero hr (Nat.gcd_dvd_left r s)
  have ho : ordCompl[q] (r.gcd s) = ordCompl[q] s := by
    apply Nat.eq_of_factorization_eq (Nat.ordCompl_pos q hz).ne' (Nat.ordCompl_pos q hs).ne'
    intro l
    rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl, Nat.factorization_gcd hr hs]
    rcases eq_or_ne l q with h|h
    · simp [h]
    · rw [Finsupp.erase_ne h, Finsupp.erase_ne h, Finsupp.inf_apply,
        inf_eq_right.mpr (hrest l h)]
  rw [count_split hs hq, count_split hz hq, ho,
    Nat.factorization_gcd hr hs, Finsupp.inf_apply, inf_eq_left.mpr hg]
  ring

theorem cofactor_change (f : ℕ → ℕ → ℚ) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1)
    (hh : ∀ a x y, 0 < a → f (a*x) (a*y) = f x y)
    {r s q k l : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) (hq : q.Prime)
    (hsupp : ∀ x, x.Prime → (x ∣ r ↔ x ∣ s))
    (hg : r.factorization q ≤ s.factorization q)
    (hrest : ∀ x, x ≠ q → s.factorization x ≤ r.factorization x)
    (hkl : k ≤ l)
    (ht : (k+1)*r.divisors.card ≤ (l+1)*s.divisors.card)
    (hpeak : (k+1)*(s.factorization q + 1) ≤ (l+1)*(r.factorization q + 1)) :
    2 * ((k : ℚ)+1) * (avg f s - avg f r) ≤ 3 * ((l : ℚ) - k) := by
  have hz := ne_zero_of_dvd_ne_zero hr (Nat.gcd_dvd_left r s)
  have hx := average_change f hf hh hr (Nat.gcd_dvd_left r s)
    (fun x hxp hd => Nat.dvd_gcd hd ((hsupp x hxp).mp hd))
  have hy := average_change f hf hh hs (Nat.gcd_dvd_right r s)
    (fun x hxp hd => Nat.dvd_gcd ((hsupp x hxp).mpr hd) hd)
  have hleft : (k+1)*s.divisors.card ≤ (l+1)*(r.gcd s).divisors.card := by
    apply le_of_mul_le_mul_right _ (Nat.succ_pos (r.factorization q))
    rw [mul_assoc, card_quotient hr hs hq hg hrest, mul_assoc]
    simpa only [mul_left_comm (r.gcd s).divisors.card, mul_assoc] using
      Nat.mul_le_mul_left (r.gcd s).divisors.card hpeak
  have h := compare_averages (K := (k : ℚ)+1) (L := (l : ℚ)+1) (by positivity)
    (by gcongr) (card_pos' hz) (by exact_mod_cast ht) (by exact_mod_cast hleft) hx hy
  rwa [add_sub_add_right_eq_sub] at h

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

def kernel (p k e b : ℕ) : ℚ := row k (profile p e b)

theorem kernel_bounds {p : ℕ} (hp : p.Prime) (k e b : ℕ) :
    0 ≤ kernel p k e b ∧ 2 * kernel p k e b ≤ (k : ℚ)^3 := by
  have h0 (i : ℕ) : 0 ≤ profile p e b i := by
    have hu : e ≤ p^i*e := Nat.le_mul_of_pos_left _ (pow_pos hp.pos i)
    have hv : b ≤ p^i*b := Nat.le_mul_of_pos_left _ (pow_pos hp.pos i)
    unfold profile cmp
    split_ifs <;> norm_num <;> omega
  have hc (i : ℕ) (hi : i ∈ range (k+1)) :
      0 ≤ (i : ℚ) * ((k : ℚ) - i) := by
    have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hik))
  unfold kernel row
  constructor
  · exact sum_nonneg (fun i hi => mul_nonneg (hc i hi) (h0 i))
  · have bound (i : ℕ) (hi : i ∈ range (k+1)) :
        2 * ((i : ℚ) * ((k : ℚ)-i) * profile p e b i) ≤
          if i = k then (0:ℚ) else (k : ℚ)^2 := by
      split
      · rename_i he
        rw [he, sub_self]
        simp
      · have hle := (le_abs_self _).trans (profile_bound p e b i)
        nlinarith [mul_le_mul_of_nonneg_left hle (hc i hi),
          sq_nonneg ((k : ℚ) - 2*i)]
    rw [mul_sum]
    apply le_trans (sum_le_sum bound)
    rw [sum_range_succ, if_pos rfl, add_zero]
    have hsum : (∑ i ∈ range k, if i = k then (0:ℚ) else (k : ℚ)^2) =
        ∑ _i ∈ range k, (k : ℚ)^2 :=
      sum_congr rfl (fun i hi => if_neg (mem_range.mp hi).ne)
    rw [hsum, sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)

private lemma homogeneous (p k a x y : ℕ) (ha : 0 < a) :
    kernel p k (a*x) (a*y) = kernel p k x y := by
  have h (i : ℕ) : profile p (a*x) (a*y) i = profile p x y i := by
    unfold profile
    rw [mul_left_comm (p^i) a x, mul_left_comm (p^i) a y]
    simp only [cmp, Nat.mul_lt_mul_left ha]
  unfold kernel row
  simp_rw [h]

private lemma B_mass {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hd : ¬p ∣ r) (i : ℕ) :
    B (p^i*r) p = mass (kernel p (i+1)) r / r.divisors.card /
      denom r.divisors.card (i+1) := by
  rw [expanded hr hp hd]
  simp_rw [← sum_div]
  unfold mass kernel
  rw [div_div, div_div, mul_comm (denom _ _)]

def a (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e

private lemma moments (k : ℕ) :
    (∑ j ∈ range k, (2 * (j : ℚ) + 1 - k)) = 0 ∧
    3 * (∑ j ∈ range k, (2 * (j : ℚ) + 1 - k)^2) = (k : ℚ) * (k^2 - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have aux (j : ℕ) : 2 * (j : ℚ) + 1 - (↑k + 1) = (2 * j + 1 - k) - 1 := by ring
    have sq (x : ℚ) : (x-1)^2 = x^2 - 2*x + 1 := by ring
    simp only [Nat.cast_succ, aux]
    constructor
    · rw [sum_range_succ, sum_sub_distrib, ih.1, sum_const, card_range, nsmul_eq_mul]
      ring
    · rw [sum_range_succ]
      simp_rw [sq]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ih.1, sum_const, card_range, nsmul_eq_mul]
      linarith [ih.2]

def earlier (s : Finset ℕ) (d : ℕ) := (s.filter (· < d)).card

private lemma rankImage (s : Finset ℕ) :
    s.image (earlier s) = range s.card ∧ Set.InjOn (earlier s) s := by
  have strict : StrictMonoOn (earlier s) (s : Set ℕ) := by
    intro x hx y hy h
    apply card_lt_card
    exact ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 h⟩,
      fun bad => lt_irrefl x (mem_filter.mp (bad (mem_filter.mpr ⟨hx,h⟩))).2⟩
  refine ⟨eq_of_subset_of_card_le ?_ ?_, strict.injOn⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    apply card_lt_card
    exact ⟨filter_subset _ _, fun bad => lt_irrefl y (mem_filter.mp (bad hy)).2⟩
  · rw [card_range, card_image_of_injOn strict.injOn]

def rank (n d : ℕ) : ℚ := 2 * (earlier n.divisors d : ℚ) + 1 - n.divisors.card

theorem rankVariance (n : ℕ) :
    (∑ d ∈ n.divisors, rank n d) = 0 ∧
    3 * (∑ d ∈ n.divisors, rank n d ^ 2) =
      (n.divisors.card : ℚ) * ((n.divisors.card : ℚ)^2 - 1) := by
  have h := moments n.divisors.card
  obtain ⟨he, hi⟩ := rankImage n.divisors
  rw [← he, sum_image hi, sum_image hi] at h
  exact h

def coord (n p d : ℕ) : ℚ := 2 * (d.factorization p : ℚ) - n.factorization p

theorem coordVariance {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑ d ∈ n.divisors, coord n p d) = 0 ∧
    3 * (∑ d ∈ n.divisors, coord n p d ^ 2) =
      (n.divisors.card : ℚ) * n.factorization p * ((n.factorization p : ℚ) + 2) := by
  have h := moments (n.factorization p + 1)
  simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
  rw [sum_split hn hp, sum_split hn hp, count_split hn hp]
  constructor
  · apply sum_eq_zero
    intro e he
    simp_rw [coord, primary hn hp he]
    exact h.1
  · rw [mul_sum]
    have hsq (e : ℕ) (he : e ∈ (ordCompl[p] n).divisors) :
        3 * (∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) ^ 2) =
        ((n.factorization p : ℚ) + 1) * (((n.factorization p : ℚ) + 1)^2 - 1) := by
      simp_rw [coord, primary hn hp he]
      exact h.2
    rw [sum_congr rfl hsq, sum_const, nsmul_eq_mul]
    push_cast
    ring

def gap (n p : ℕ) : ℚ :=
  (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) * n.factorization p -
    4 * (a n).factorization p

private lemma sum_val (n p : ℕ) :
    ((a n).factorization p : ℚ) =
      ∑ e ∈ n.divisors, ((n.divisors.filter (e ≤ ·)).card : ℚ) * e.factorization p := by
  have hnz (d : ℕ) (e : ℕ) (he : e ∈ n.divisors.filter (· ≤ d)) :
      e ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp he).1).ne'
  unfold a
  rw [Nat.factorization_prod_apply (fun d _ => prod_ne_zero_iff.mpr (hnz d))]
  simp_rw [Nat.factorization_prod_apply (hnz _), sum_filter]
  rw [sum_comm]
  simp only [← sum_filter, sum_const, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]

theorem gap_eq (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) :
    gap n p = ∑ d ∈ n.divisors, coord n p d * rank n d := by
  have sup (d : ℕ) :
      4 * (((n.divisors.filter (d ≤ ·)).card : ℚ) * d.factorization p) =
        (n.divisors.card + 1 : ℚ) * n.factorization p +
        (n.divisors.card + 1 : ℚ) * coord n p d -
        (n.factorization p : ℚ) * rank n d - coord n p d * rank n d := by
    have eq : (n.divisors.filter (d ≤ ·)).card + earlier n.divisors d = n.divisors.card := by
      simpa [earlier, not_le] using card_filter_add_card_filter_not (s := n.divisors) (d ≤ ·)
    have eq' : ((n.divisors.filter (d ≤ ·)).card : ℚ) + earlier n.divisors d = n.divisors.card := by
      exact_mod_cast eq
    rw [eq_sub_of_add_eq eq']
    unfold rank coord
    ring
  unfold gap
  rw [sum_val, mul_sum]
  simp_rw [sup]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, (coordVariance hn hp).1, (rankVariance n).1]
  ring


private lemma normalized {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n.factorization p : ℚ) - B n p = 4 * ((a n).factorization p : ℚ) /
      ((n.divisors.card : ℚ)*(n.divisors.card + 1 : ℚ)) := by
  have hgap : B n p = gap n p / ((n.divisors.card : ℚ)*(n.divisors.card + 1 : ℚ)) := by
    rw [gap_eq n p hn hp]
    rfl
  have hpos := card_pos' hn
  rw [hgap]
  unfold gap
  field_simp
  ring

def raw (p r i : ℕ) : ℚ :=
  mass (kernel p (i+1)) r / ((r.divisors.card : ℚ)^2 * (i+1 : ℚ)^2)

private lemma row_bound (p k e b : ℕ) :
    3 * kernel p k e b ≤ (k : ℚ)^3 := by
  have hstep (i : ℕ) (hi : i ∈ range (k+1)) :
      (i : ℚ)*((k : ℚ)-i)*profile p e b i ≤
        2*((k : ℚ)*i - (i : ℚ)^2) := by
    have hle := (le_abs_self _).trans (profile_bound p e b i)
    have hi' : (i : ℚ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hy : 0 ≤ (i : ℚ)*((k : ℚ)-i) := mul_nonneg (by positivity) (sub_nonneg.mpr hi')
    linear_combination ((i : ℚ)*((k : ℚ)-i)) * hle
  have hm : 2 * (∑ i ∈ range (k+1), (i : ℚ)) = (k : ℚ)*(k+1 : ℚ) := by
    have h := (moments (k+1)).1
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ] at h
    linarith
  unfold kernel row
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hstep) (by norm_num : (0:ℚ) ≤ 3))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  linear_combination 3 * (k : ℚ) * hm - squares k + Nat.cast_nonneg (α := ℚ) k

private lemma raw_diag {k : ℕ} (hk : 0 < k) {f : ℕ → ℚ} (hf : ∀ i, |f i| ≤ 2) :
    2 * (row (k+1) f / ((k+1 : ℚ)^2) - row k f / (k : ℚ)^2) ≤ 1 := by
  have hpos : 0 < (k : ℚ) := by exact_mod_cast hk
  have hid : row (k+1) f * (k : ℚ)^2 - ((k : ℚ)+1)^2 * row k f =
      ∑ i ∈ range (k+1), slope k i * f i := by
    unfold row
    rw [sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold slope
    push_cast
    ring
  rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc,
      div_le_iff₀ (by positivity), one_mul, hid, mul_comm (((k : ℚ)+1)^2), ← variation k]
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have hl : slope k i * f i ≤ |slope k i| * 2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    gcongr
    exact hf i
  linarith

private lemma raw_step {r : ℕ} (hr : r ≠ 0) (p i : ℕ) :
    2 * (raw p r (i+1) - raw p r i) ≤ 1 := by
  have hpos := card_pos' hr
  unfold raw mass kernel
  rw [mul_comm ((r.divisors.card : ℚ)^2), mul_comm ((r.divisors.card : ℚ)^2),
    ← div_div, ← div_div, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  simp_rw [sum_div, ← sum_sub_distrib, mul_sum]
  have hcard : (r.divisors.card : ℚ)^2 = ∑ _e ∈ r.divisors, ∑ _b ∈ r.divisors, (1:ℚ) := by
    simp [sq]
  rw [hcard]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro b _
  simpa only [Nat.cast_succ] using raw_diag (Nat.succ_pos i) (profile_bound p e b)

private lemma raw_forward {r i j : ℕ} (hr : r ≠ 0) (p : ℕ)
    (h : i ≤ j) : 2 * (raw p r j - raw p r i) ≤ (j : ℚ) - i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    rw [Nat.cast_succ]
    linarith [raw_step hr p i]

def test (p i e b : ℕ) : ℚ := 3 * kernel p (i+1) e b / ((i+1 : ℚ)^3)

private lemma test_bound {p : ℕ} (hp : p.Prime) (i e b : ℕ) :
    0 ≤ test p i e b ∧ test p i e b ≤ 1 := by
  have h := (kernel_bounds hp (i+1) e b).1
  unfold test
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  simpa only [Nat.cast_succ] using row_bound p (i+1) e b

private lemma test_scale (p i a x y : ℕ) (ha : 0 < a) :
    test p i (a*x) (a*y) = test p i x y := by
  unfold test
  rw [homogeneous p _ _ _ _ ha]

private lemma raw_average (p i r : ℕ) :
    3 * raw p r i = ((i : ℚ)+1) * avg (test p i) r := by
  unfold raw avg mass test
  simp_rw [← sum_div, ← mul_sum]
  have hi : 0 < (i : ℚ)+1 := by positivity
  rw [← div_div]
  field_simp

private lemma raw_upper {p i r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hi : 0 < i) :
    raw p r i ≤ i := by
  have h : avg (test p i) r ≤ 1 := by
    unfold avg mass
    have hpos := card_pos' hr
    apply (div_le_one (by positivity)).mpr
    have hcard : (r.divisors.card : ℚ)^2 = ∑ _e ∈ r.divisors, ∑ _b ∈ r.divisors, (1:ℚ) := by
      simp [sq]
    rw [hcard]
    exact sum_le_sum fun e _ => sum_le_sum fun b _ => (test_bound hp i e b).2
  have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hb := raw_average p i r
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (i : ℚ) + 1 by positivity)]

theorem raw_valuation {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hd : ¬p ∣ r) (i : ℕ) :
    let D : ℚ := (p^i*r).divisors.card
    4 * ((a (p^i*r)).factorization p : ℚ) =
       D^2 * ((i : ℚ) - raw p r i) + D*i := by
  intro D
  have hn := mul_ne_zero (pow_ne_zero i hp.ne_zero) hr
  have hpos : 0 < D := card_pos' hn
  have h : (i : ℚ) - B (p^i*r) p = 4 * ((a (p^i*r)).factorization p : ℚ) / (D*(D+1)) := by
    have h := normalized hn hp
    rw [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hr,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hd, add_zero] at h
    exact h
  rw [eq_div_iff (by positivity)] at h
  have hD : D = ((i : ℚ)+1) * r.divisors.card := by
    unfold D
    rw [((hp.coprime_iff_not_dvd.mpr hd).pow_left i).card_divisors_mul,
      Nat.divisors_prime_pow hp, card_map, card_range]
    push_cast
    rfl
  have hF : B (p^i*r) p * (D*(D+1)) = D^2 * raw p r i := by
    rw [B_mass hp hr hd, hD]
    unfold denom raw
    push_cast
    have hr' := card_pos' hr
    field_simp
  linear_combination -h - hF

private lemma double_aux {p q r s i j : ℕ} (hp : p.Prime)
    (hr : r ≠ 0) (hs : s ≠ 0) (hpr : ¬p ∣ r) (hps : ¬p ∣ s) (hq : q.Prime)
    (hsupp : ∀ x, x.Prime → (x ∣ r ↔ x ∣ s))
    (hg : r.factorization q ≤ s.factorization q)
    (hrest : ∀ x, x ≠ q → s.factorization x ≤ r.factorization x)
    (hi : 0 < i) (hij : i < j)
    (ht : (p^i*r).divisors.card ≤ (p^j*s).divisors.card)
    (hpeak : (i+1)*(s.factorization q + 1) ≤ (j+1)*(r.factorization q + 1)) :
    (a (p^i*r)).factorization p < (a (p^j*s)).factorization p := by
  have hc : (i+1)*r.divisors.card ≤ (j+1)*s.divisors.card := by
    rw [((hp.coprime_iff_not_dvd.mpr hpr).pow_left i).card_divisors_mul,
      ((hp.coprime_iff_not_dvd.mpr hps).pow_left j).card_divisors_mul,
      Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp, card_map, card_map,
      card_range, card_range] at ht
    exact ht
  have h := cofactor_change (test p i) (test_bound hp i) (test_scale p i)
    hr hs hq hsupp hg hrest hij.le hc hpeak
  have hF : (i : ℚ) - raw p r i ≤ (j : ℚ) - raw p s j := by
    have h1 := raw_average p i r
    have h2 := raw_average p i s
    have h3 := raw_forward hs p hij.le
    linarith
  let U : ℚ := (p^i*r).divisors.card
  let D : ℚ := (p^j*s).divisors.card
  have hUD : U ≤ D := by unfold U D; exact_mod_cast ht
  have hU : 0 < U := card_pos' (mul_ne_zero (pow_ne_zero i hp.ne_zero) hr)
  have hle : U^2 * ((i : ℚ) - raw p r i) ≤ D^2 * ((j : ℚ) - raw p s j) := by
    have hu0 := sub_nonneg.mpr (raw_upper hp hr hi)
    gcongr
  have hlt : U*i < D*j := by
    have h1 : (i : ℚ) < j := by exact_mod_cast hij
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hU)
      (mul_le_mul_of_nonneg_right hUD (by positivity))
  have hv := add_lt_add_of_le_of_lt hle hlt
  have hh : 4 * ((a (p^i*r)).factorization p : ℚ) <
      4 * ((a (p^j*s)).factorization p : ℚ) := by
    rw [raw_valuation hp hr hpr, raw_valuation hp hs hps]
    exact hv
  exact_mod_cast (lt_of_mul_lt_mul_left hh (by norm_num : (0:ℚ) ≤ 4))

private lemma ord_supp {n p x : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hx : x.Prime) :
    x ∣ ordCompl[p] n ↔ x ∣ n ∧ x ≠ p := by
  constructor
  · intro h
    refine ⟨h.trans (Nat.ordCompl_dvd n p),?_⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl hp hn h
  · rintro ⟨h,hne⟩
    exact Nat.dvd_ordCompl_of_dvd_not_dvd h (fun hpx =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hx).mp hpx).symm)

theorem double_gain {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsupp : ∀ x, x.Prime → (x ∣ m ↔ x ∣ n))
    (ht : m.divisors.card ≤ n.divisors.card)
    (hi : m.factorization p < n.factorization p)
    (hg : m.factorization q ≤ n.factorization q)
    (hrest : ∀ x, x ≠ p → x ≠ q → n.factorization x ≤ m.factorization x)
    (hpeak : (m.factorization p+1)*(n.factorization q+1) ≤
             (n.factorization p+1)*(m.factorization q+1)) :
    (a m).factorization p < (a n).factorization p := by
  have hpos : 0 < m.factorization p := by
    apply hp.factorization_pos_of_dvd hm
    apply (hsupp p hp).mpr
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hi
    omega
  have ho (x : ℕ) (hx : x.Prime) : x ∣ ordCompl[p] m ↔ x ∣ ordCompl[p] n := by
    rw [ord_supp hm hp hx, ord_supp hn hp hx, hsupp x hx]
  have hle : (ordCompl[p] m).factorization q ≤ (ordCompl[p] n).factorization q := by
    simpa only [Nat.factorization_ordCompl, Finsupp.erase_ne hne.symm] using hg
  have hrest' (x : ℕ) (hx : x ≠ q) :
      (ordCompl[p] n).factorization x ≤ (ordCompl[p] m).factorization x := by
    rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl]
    rcases eq_or_ne x p with h|h
    · simp [h]
    · rw [Finsupp.erase_ne h, Finsupp.erase_ne h]
      exact hrest x h hx
  have h := double_aux hp (Nat.ordCompl_pos p hm).ne' (Nat.ordCompl_pos p hn).ne'
    (Nat.not_dvd_ordCompl hp hm) (Nat.not_dvd_ordCompl hp hn) hq ho hle hrest'
    hpos hi (by rwa [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self])
    (by simpa only [Nat.factorization_ordCompl, Finsupp.erase_ne hne.symm] using hpeak)
  rwa [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self] at h

private lemma output_pos {n p : ℕ} (hp : p.Prime) :
    0 < ((a n).factorization p : ℚ) ↔ p ∈ n.primeFactors := by
  rw [sum_val]
  constructor
  · intro h
    by_contra hn
    have hz : ∀ d ∈ n.divisors, d.factorization p = 0 := by
      intro d hd
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpd
      exact hn (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.mem_divisors.mp hd).1,
        (Nat.mem_divisors.mp hd).2⟩)
    exact h.ne' (sum_eq_zero (fun d hd => by rw [hz d hd]; simp))
  · intro h
    obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp h
    have hself := Nat.mem_divisors_self n hn
    refine sum_pos' (fun i _ => by positivity) ⟨n,hself,?_⟩
    have hh : 0 < (n.divisors.filter (n ≤ ·)).card :=
      card_pos.mpr ⟨n,mem_filter.mpr ⟨hself,le_rfl⟩⟩
    exact mul_pos (by exact_mod_cast hh) (by exact_mod_cast hp.factorization_pos_of_dvd hn hd)


private lemma support {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (he : a m = a n) (x : ℕ) (hx : x.Prime) : x ∣ m ↔ x ∣ n := by
  have h : x ∈ m.primeFactors ↔ x ∈ n.primeFactors := by
    rw [← output_pos hx, ← output_pos hx, he]
  simpa [Nat.mem_primeFactors, hm, hn, hx] using h

/-- For a collision with equal or increasing divisor count, at least three
distinct primes must strictly increase their exponents. No bounds on
the original exponents, the primes, or the number of losses are needed. -/
theorem three_gains {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hne : m ≠ n) (ht : m.divisors.card ≤ n.divisors.card) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      m.factorization p < n.factorization p ∧ m.factorization q < n.factorization q ∧
      m.factorization r < n.factorization r := by
  have hnd : ¬n ∣ m := by
    intro h
    have hsame := eq_of_subset_of_card_le (Nat.divisors_subset_of_dvd hm h) ht
    exact hne (Nat.divisors_injective hsame.symm)
  have hx : ∃ p, m.factorization p < n.factorization p := by
    by_contra! h
    exact hnd ((Nat.factorization_le_iff_dvd hn hm).mp h)
  obtain ⟨p,hp⟩ := hx
  have prime (q : ℕ) (hq : m.factorization q < n.factorization q) : q.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hq
    omega
  have supp := support hm hn he
  have hy : ∃ q, q ≠ p ∧ m.factorization q < n.factorization q := by
    by_contra! h
    obtain ⟨q,hbig,hq⟩ := Nat.exists_infinite_primes (m+n+p+1)
    have hqm : m.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h
        omega)
    have hqn : n.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
        omega)
    have hh := double_gain hm hn (prime p hp) hq (by omega) supp ht hp
      (by omega) (fun x hxp _ => h x hxp) (by rw [hqn,hqm]; simpa using hp.le)
    rw [he] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨q,hqp,hq⟩ := hy
  have hz : ∃ r, r ≠ p ∧ r ≠ q ∧ m.factorization r < n.factorization r := by
    by_contra! h
    rcases le_total ((m.factorization p+1)*(n.factorization q+1))
      ((n.factorization p+1)*(m.factorization q+1)) with hle|hle
    · have hh := double_gain hm hn (prime p hp) (prime q hq) hqp.symm supp ht hp hq.le h hle
      rw [he] at hh
      exact (lt_irrefl _ hh)
    · have hh := double_gain hm hn (prime q hq) (prime p hp) hqp supp ht hq hp.le
        (fun x hxq hxp => h x hxp hxq) (by rwa [mul_comm, mul_comm (n.factorization q + 1)])
      rw [he] at hh
      exact (lt_irrefl _ hh)
  obtain ⟨r,hrp,hrq,hr⟩ := hz
  exact ⟨p,q,r,prime p hp,prime q hq,prime r hr,hqp.symm,hrp.symm,hrq.symm,hp,hq,hr⟩

/-! ## Recovering the repeated prime divisors by the rank projection bound -/

theorem orthogonal {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hne : p ≠ q) :
    (∑ d ∈ n.divisors, coord n p d * coord n q d) = 0 := by
  rw [sum_split hn hp]
  apply sum_eq_zero
  intro e he
  have hc (j : ℕ) : coord n q (p^j * e) = coord n q e := by
    simp [coord, Nat.factorization_mul (pow_ne_zero j hp.ne_zero)
      (Nat.pos_of_mem_divisors he).ne', hp.factorization_pow, hne]
  simp_rw [hc]
  rw [← sum_mul]
  have h := (moments (n.factorization p + 1)).1
  simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
  simp_rw [coord, primary hn hp he, h, zero_mul]

private def weight (n p : ℕ) : ℚ :=
  3 * gap n p / ((n.factorization p : ℚ) * (n.factorization p + 2 : ℚ))

private def proj (n d : ℕ) : ℚ := ∑ p ∈ n.primeFactors, weight n p * coord n p d

private lemma pairing (n : ℕ) (f : ℕ → ℚ) :
    (∑ d ∈ n.divisors, proj n d * f d) =
    ∑ p ∈ n.primeFactors, weight n p * ∑ d ∈ n.divisors, coord n p d * f d := by
  simp only [proj, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]

private lemma complete {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ d ∈ n.divisors, proj n d * coord n p d) = n.divisors.card * gap n p := by
  rw [pairing, sum_eq_single_of_mem p hp]
  · obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos : 0 < (n.factorization p : ℚ) := by
      exact_mod_cast hp'.factorization_pos_of_dvd hn hd
    have h := (coordVariance hn hp').2
    simp_rw [sq] at h
    unfold weight
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination gap n p * h
  · intro q hq hne
    rw [orthogonal hn (Nat.prime_of_mem_primeFactors hq) hne, mul_zero]

/-- The whole valuation vector of A220849 lies in an explicit ellipsoid.
The common radius depends only on the divisor count. -/
theorem simultaneous {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, 9 * gap n p ^ 2 /
      ((n.factorization p : ℚ) * (n.factorization p + 2 : ℚ))) ≤
      (n.divisors.card : ℚ)^2 * ((n.divisors.card : ℚ)^2 - 1) := by
  let D : ℚ := n.divisors.card
  have hpos : 0 < D := by
    have hm : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩
    unfold D
    exact_mod_cast card_pos.mpr ⟨1, hm⟩
  let S : ℚ := ∑ p ∈ n.primeFactors, weight n p * gap n p
  have cross : (∑ d ∈ n.divisors, proj n d * rank n d) = S := by
    rw [pairing]
    exact sum_congr rfl fun p hp => by rw [← gap_eq n p hn (Nat.prime_of_mem_primeFactors hp)]
  have norm : (∑ d ∈ n.divisors, proj n d ^ 2) = D * S := by
    simp only [sq]
    rw [pairing]
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    simp_rw [mul_comm (coord n p _), complete hn hp]
    unfold D
    ring
  have h : 0 ≤ ∑ d ∈ n.divisors, (D * rank n d - proj n d)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have ex (d : ℕ) : (D * rank n d - proj n d)^2 =
      D^2 * (rank n d)^2 - (2*D) * (proj n d * rank n d) + (proj n d)^2 := by ring
  simp_rw [ex] at h
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, cross, norm] at h
  have v : 3 * (∑ d ∈ n.divisors, rank n d^2) = D * (D^2 - 1) := (rankVariance n).2
  have hs : 3 * S ≤ D^2 * (D^2 - 1) := by
    apply le_of_mul_le_mul_left _ hpos
    linear_combination 3 * h + D^2 * v
  refine le_trans (le_of_eq ?_) hs
  unfold S
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold weight
  ring

private lemma monotone_rank (n : ℕ) : Monotone (rank n) := by
  intro x y h
  have hle : earlier n.divisors x ≤ earlier n.divisors y := by
    apply card_le_card
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, lt_of_lt_of_le (mem_filter.mp hd).2 h⟩
  unfold rank
  gcongr

theorem gap_nonneg {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) : 0 ≤ gap n p := by
  rw [gap_eq n p hn hp, sum_split hn hp]
  apply sum_nonneg
  intro e he
  let m := n.factorization p / 2
  let b := rank n (p^m * e)
  have hv : ∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) = 0 := by
    have h := (moments (n.factorization p + 1)).1
    simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
    simp_rw [coord, primary hn hp he]
    exact h
  have hmono : Monotone (fun j : ℕ => rank n (p^j * e)) := by
    intro i j h
    exact monotone_rank n (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos h))
  calc
    0 = ∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) * b := by
      rw [← sum_mul, hv, zero_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases hj : j ≤ m
      · apply mul_le_mul_of_nonpos_left (hmono hj)
        rw [coord, primary hn hp he, sub_nonpos]
        unfold m at hj
        exact_mod_cast (show 2*j ≤ n.factorization p by omega)
      · apply mul_le_mul_of_nonneg_left (hmono (le_of_not_ge hj))
        rw [coord, primary hn hp he, sub_nonneg]
        unfold m at hj
        exact_mod_cast (show n.factorization p ≤ 2*j by omega)

private lemma triangular (s : Finset ℕ) :
    2 * (∑ d ∈ s, ((s.filter (d ≤ ·)).card : ℚ)) = (s.card : ℚ) * (s.card + 1 : ℚ) := by
  have hh (d : ℕ) : ((s.filter (d ≤ ·)).card : ℚ) = s.card - (earlier s d : ℚ) := by
    apply eq_sub_of_add_eq
    have h : (s.filter (d ≤ ·)).card + earlier s d = s.card := by
      simpa [earlier, not_le] using card_filter_add_card_filter_not (s := s) (d ≤ ·)
    exact_mod_cast h
  have h := (moments s.card).1
  obtain ⟨he, hi⟩ := rankImage s
  rw [← he, sum_image hi, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  simp_rw [hh]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

private def level (n p j : ℕ) := n.divisors.filter (fun d => j ≤ d.factorization p)

private lemma level_size {n p j : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hj : j ≤ n.factorization p) :
    ((level n p j).card : ℚ) =
      ((ordCompl[p] n).divisors.card : ℚ) * ((n.factorization p : ℚ) + 1 - j) := by
  have hu : ((level n p j).card : ℚ) =
      ∑ d ∈ n.divisors, if j ≤ d.factorization p then (1 : ℚ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hu, sum_split hn hp]
  have hc : (range (n.factorization p + 1)).filter (j ≤ ·) = Ico j (n.factorization p + 1) := by
    ext i
    simp [and_comm]
  have hw (e : ℕ) (he : e ∈ (ordCompl[p] n).divisors) :
      (∑ i ∈ range (n.factorization p + 1),
        if j ≤ (p^i * e).factorization p then (1 : ℚ) else 0) =
      (n.factorization p : ℚ) + 1 - j := by
    simp_rw [primary hn hp he]
    rw [← sum_filter, hc, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]

private lemma level_cost (n p j : ℕ) :
    ((level n p j).card : ℚ) * ((level n p j).card + 1 : ℚ) ≤
      2 * ∑ d ∈ n.divisors, if j ≤ d.factorization p then
          ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0 := by
  rw [← triangular, ← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro d hd
  exact_mod_cast card_le_card (filter_subset_filter (d ≤ ·)
    (show level n p j ⊆ n.divisors from filter_subset _ _))

/-- The first two nontrivial levels give a uniform lower bound whenever p² divides n. -/
theorem square_cost {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (he : 2 ≤ n.factorization p) :
    10 * (n.divisors.card : ℚ)^2 + 18 * n.divisors.card ≤ 36 * ((a n).factorization p : ℚ) := by
  have h12 : (∑ d ∈ n.divisors, if 1 ≤ d.factorization p then
      ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0) +
      (∑ d ∈ n.divisors, if 2 ≤ d.factorization p then
      ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0) ≤ ((a n).factorization p : ℚ) := by
    rw [← sum_add_distrib, sum_val]
    apply sum_le_sum
    intro d _
    split_ifs with h1 h2 h3
    · have h : 2 ≤ (d.factorization p : ℚ) := by exact_mod_cast h2
      rw [← mul_two]
      gcongr
    · rw [add_zero]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h1)
    · omega
    · rw [add_zero]
      positivity
  have hl : 2 * (n.divisors.card : ℚ) ≤ 3 * (level n p 1).card := by
    rw [level_size hn hp (by omega), count_split hn hp]
    push_cast
    have h : (2 : ℚ) ≤ n.factorization p := by exact_mod_cast he
    linear_combination ((ordCompl[p] n).divisors.card : ℚ) * h
  have hr : (n.divisors.card : ℚ) ≤ 3 * (level n p 2).card := by
    rw [level_size hn hp he, count_split hn hp]
    push_cast
    have h : (2 : ℚ) ≤ n.factorization p := by exact_mod_cast he
    linear_combination 2 * ((ordCompl[p] n).divisors.card : ℚ) * h
  have hl2 := pow_le_pow_left₀ (by positivity) hl 2
  have hr2 := pow_le_pow_left₀ (by positivity) hr 2
  linear_combination 36 * h12 + 18 * level_cost n p 1 + 18 * level_cost n p 2 +
    2 * hl2 + 2 * hr2 + 6 * hl + 6 * hr

private lemma share_bound (D x y g : ℚ) (hx : 1 < x) (hy : 0 ≤ y)
    (hg : D^2 * (x + 8*y) ≤ 10*g) :
    D^4 * ((72/25) * (y / x)) ≤ 9 * g^2 / ((x-1)*(x+1)) := by
  have hx0 : 0 < x := by linarith
  have hge : 0 ≤ D^2 * (x+8*y) := by positivity
  have hsq := pow_le_pow_left₀ hge hg 2
  have haux : 32 * D^4 * x * y ≤ 100 * g^2 := by
    linear_combination hsq + D^4 * sq_nonneg (x-8*y)
  have hden : 0 < (x-1)*(x+1) := by
    have : 0 < x-1 := by linarith
    positivity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hx0 hden]
  have hnon : 0 ≤ D^4 * y := by positivity
  linear_combination (9/100) * x * haux + (72/25) * hnon

private def gains (m n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => m.factorization p < n.factorization p)

private def loss (m n p : ℕ) : ℚ :=
  ((n.factorization p : ℚ) - m.factorization p) / ((n.factorization p : ℚ) + 1)

theorem total_change {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (ht : 10 * (m.divisors.card : ℚ) * (m.divisors.card + 1 : ℚ) ≤
        9 * (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ)) :
    (∑ p ∈ gains m n, loss m n p) < 25/72 := by
  let D : ℚ := n.divisors.card
  let U : ℚ := m.divisors.card
  have hpos : 0 < D := by
    unfold D
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  have h1 : D^4 * ((72/25) * ∑ p ∈ gains m n, loss m n p) < D^4 := by
    rw [mul_sum, mul_sum]
    refine lt_of_le_of_lt (le_trans ?_ (simultaneous hn)) ?_
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show gains m n ⊆ n.primeFactors from filter_subset _ _) (fun p _ _ => by positivity))
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',ha⟩ := mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hp'
      have ha' : (m.factorization p : ℚ) + 1 ≤ n.factorization p := by exact_mod_cast ha
      have hleft : 10 * U * (U+1) * m.factorization p ≤
          9 * D * (D+1) * m.factorization p :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      have hr : 0 ≤ U * (U+1) * (m.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ) := by
        rw [← he]
        exact gap_nonneg hm hpp
      have hh : D^2 * ((n.factorization p + 1 : ℚ) +
          8 * ((n.factorization p : ℚ) - m.factorization p)) ≤ 10 * gap n p := by
        change _ ≤ 10 * (D * (D+1) * (n.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ))
        have hx : 0 ≤ D * (n.factorization p : ℚ) := by positivity
        linear_combination hleft + 10 * hr + (D^2 + 9 * D) * ha' + hx + 9 * hpos.le
      have hs := share_bound D ((n.factorization p : ℚ)+1)
        ((n.factorization p : ℚ) - m.factorization p) (gap n p)
        (by linarith [Nat.cast_nonneg (α := ℚ) (m.factorization p)]) (by linarith) hh
      rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at hs
      exact hs
    · change D^2 * (D^2 - 1) < D^4
      nlinarith [sq_pos_of_pos hpos]
  have h2 := lt_of_mul_lt_mul_left (h1.trans_eq (mul_one (D^4)).symm) (by positivity)
  linarith

private def ratio (m n p : ℕ) : ℚ :=
  ((m.factorization p : ℚ) + 1) / ((n.factorization p : ℚ) + 1)

private lemma prod_count {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ) (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, ((n.factorization p : ℚ) + 1)) = (n.divisors.card : ℚ) := by
  rw [Nat.card_divisors hn]
  push_cast
  symm
  apply prod_subset hs
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [hp]

private lemma prod_lower (m n : ℕ) (s : Finset ℕ) (hs : s ⊆ gains m n) :
    1 - ∑ p ∈ s, loss m n p ≤ ∏ p ∈ s, ratio m n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hg := (mem_filter.mp (hs (mem_insert_self _ _))).2
    have hlt : (m.factorization p : ℚ) < n.factorization p := by exact_mod_cast hg
    have hs' : s ⊆ gains m n := (subset_insert p s).trans hs
    have hsum : 0 ≤ ∑ q ∈ s, loss m n q := by
      apply sum_nonneg
      intro q hq
      have hq' := (mem_filter.mp (hs' hq)).2
      have hq'' : (m.factorization q : ℚ) < n.factorization q := by exact_mod_cast hq'
      exact div_nonneg (sub_nonneg.mpr hq''.le) (by positivity)
    have hpos : 0 ≤ loss m n p := div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
    have hx : 0 ≤ ratio m n p := by unfold ratio; positivity
    have hid : ratio m n p = 1 - loss m n p := by
      unfold ratio loss
      field_simp
      ring
    rw [sum_insert hp, prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs') hx)
    rw [hid]
    nlinarith [mul_nonneg hpos hsum]

private lemma count_ratio {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : 2 ≤ m.factorization p) (hq : n.factorization p ≤ 1)
    (hc : (∑ q ∈ gains m n, loss m n q) < 25/72) :
    47 * (n.divisors.card : ℚ) < 48 * (m.divisors.card : ℚ) := by
  let s := insert p (m.primeFactors ∪ n.primeFactors)
  have hl : insert p (gains m n) ⊆ s := by
    apply insert_subset_insert
    exact (filter_subset _ _).trans subset_union_right
  have hle : (∏ q ∈ insert p (gains m n), ratio m n q) ≤
      ∏ q ∈ s, ratio m n q := by
    apply prod_le_prod_of_subset_of_one_le hl
    · intro q _
      unfold ratio
      positivity
    · intro q _ hq'
      unfold ratio
      apply (one_le_div (by positivity)).mpr
      suffices h : n.factorization q ≤ m.factorization q by gcongr
      by_contra! hb
      have hin : q ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      exact hq' (mem_insert_of_mem (mem_filter.mpr ⟨hin, hb⟩))
  have hnot : p ∉ gains m n := fun h => by
    have h' := (mem_filter.mp h).2
    omega
  have hp' : (2 : ℚ) ≤ m.factorization p := by exact_mod_cast hp
  have hq' : (n.factorization p : ℚ) ≤ 1 := by exact_mod_cast hq
  have hpr : 3/2 ≤ ratio m n p := by
    unfold ratio
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod : 47/72 < ∏ q ∈ gains m n, ratio m n q :=
    lt_of_lt_of_le (by linarith) (prod_lower m n _ (Subset.rfl))
  rw [prod_insert hnot] at hle
  have hr : 47/48 < ∏ q ∈ s, ratio m n q := by
    apply lt_of_lt_of_le _ hle
    nlinarith
  unfold ratio at hr
  rw [prod_div_distrib, prod_count hm s (subset_union_left.trans (subset_insert _ _)),
    prod_count hn s (subset_union_right.trans (subset_insert _ _))] at hr
  have hD : 0 < (n.divisors.card : ℚ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  rw [lt_div_iff₀ hD] at hr
  linarith

private lemma square_transfer {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hp : p.Prime) (h : 2 ≤ m.factorization p) : 2 ≤ n.factorization p := by
  by_contra! hnot
  have hq : n.factorization p ≤ 1 := by omega
  have hc := square_cost hm hp h
  rw [he] at hc
  have hg := gap_nonneg hn hp
  unfold gap at hg
  have hq' : (n.factorization p : ℚ) ≤ 1 := by exact_mod_cast hq
  have hu := mul_le_mul_of_nonneg_left hq'
    (show 0 ≤ (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) by positivity)
  have hD : 0 < (n.divisors.card : ℚ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  have ht : 10 * (m.divisors.card : ℚ) * (m.divisors.card + 1 : ℚ) ≤
      9 * (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) := by
    linarith [Nat.cast_nonneg (α := ℚ) m.divisors.card]
  have hr := count_ratio hm hn h hq (total_change hm hn he ht)
  have hs := pow_le_pow_left₀ (by positivity) hr.le 2
  nlinarith [sq_pos_of_pos hD]

/-- The output determines exactly which primes divide the input at least twice.
No bound is imposed on the other valuations or the size of the prime support. -/
theorem same_square_support {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    {p : ℕ} (hp : p.Prime) : 2 ≤ m.factorization p ↔ 2 ≤ n.factorization p :=
  ⟨square_transfer hm hn he hp, square_transfer hn hm he.symm hp⟩


def repeated (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)

private lemma repeated_same {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n) :
    repeated m = repeated n := by
  ext p
  by_cases hp : p.Prime
  · simp only [repeated, mem_filter, Nat.mem_primeFactors_of_ne_zero hm,
      Nat.mem_primeFactors_of_ne_zero hn, support hm hn he p hp, same_square_support hm hn he hp]
  · simp [repeated, Nat.mem_primeFactors, hp]

private lemma gain_repeated {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hp : p.Prime) (hg : m.factorization p < n.factorization p) : p ∈ repeated m := by
  have hd : p ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hg
    omega
  have hd' := (support hm hn he p hp).mpr hd
  have hpos := hp.factorization_pos_of_dvd hm hd'
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',hm⟩,
    (same_square_support hm hn he hp).mpr (by omega)⟩

private lemma a_strict {m n p : ℕ} (_hm : m ≠ 0) (hn : n ≠ 0) (hd : m ∣ n)
    (hg : m.factorization p < n.factorization p) : a m ≠ a n := by
  have hsub := Nat.divisors_subset_of_dvd hn hd
  have hnm : n ∉ m.divisors := by
    intro h
    have he := Nat.dvd_antisymm hd (Nat.mem_divisors.mp h).1
    rw [he] at hg
    exact lt_irrefl _ hg
  let cost (k e : ℕ) : ℚ := ((k.divisors.filter (e ≤ ·)).card : ℚ) * e.factorization p
  have hpos : 0 < cost n n := by
    have hc : 0 < (n.divisors.filter (n ≤ ·)).card :=
      card_pos.mpr ⟨n,mem_filter.mpr ⟨Nat.mem_divisors_self n hn, le_rfl⟩⟩
    have hv : 0 < n.factorization p := Nat.zero_lt_of_lt hg
    unfold cost
    positivity
  have hcmp : (∑ e ∈ m.divisors, cost m e) < ∑ e ∈ n.divisors, cost n e := by
    calc
      _ ≤ ∑ e ∈ m.divisors, cost n e := by
        apply sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast card_le_card (filter_subset_filter (e ≤ ·) hsub)) (by positivity)
      _ < ∑ e ∈ insert n m.divisors, cost n e := by rw [sum_insert hnm]; linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (insert_subset (Nat.mem_divisors_self n hn) hsub)
        (fun e _ _ => by unfold cost; positivity)
  have hlt : ((a m).factorization p : ℚ) < (a n).factorization p := by
    rw [sum_val,sum_val]
    exact hcmp
  intro h
  rw [h] at hlt
  exact lt_irrefl _ hlt

private lemma four_needed {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hne : m ≠ n) (ht : m.divisors.card ≤ n.divisors.card) :
    4 ≤ (repeated m).card := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,h1,h2,h3⟩ := three_gains hm hn he hne ht
  have hx : ∃ x, n.factorization x < m.factorization x := by
    by_contra! h
    exact a_strict hm hn ((Nat.factorization_le_iff_dvd hm hn).mp h) h1 he
  obtain ⟨x,hx⟩ := hx
  have hxp : x.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime m h] at hx
    omega
  have hx' : x ∈ repeated m := by
    rw [repeated_same hm hn he]
    exact gain_repeated hn hm he.symm hxp hx
  have hpx : p ≠ x := by rintro rfl; omega
  have hqx : q ≠ x := by rintro rfl; omega
  have hrx : r ≠ x := by rintro rfl; omega
  have hsub : ({p,q,r,x} : Finset ℕ) ⊆ repeated m :=
    insert_subset (gain_repeated hm hn he hp h1)
      (insert_subset (gain_repeated hm hn he hq h2)
      (insert_subset (gain_repeated hm hn he hr h3) (singleton_subset_iff.mpr hx')))
  have hc := card_le_card hsub
  simpa [hpq,hpr,hpx,hqr,hqx,hrx] using hc

/-- Full injectivity for any positive input with at most three distinct
repeated prime divisors. The other input is completely unrestricted. -/
theorem at_most_three_repeated {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : (repeated m).card ≤ 3) (he : a m = a n) : m = n := by
  by_contra hne
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · have := four_needed hm hn he hne ht
    omega
  · have := four_needed hn hm he.symm (Ne.symm hne) ht
    rw [repeated_same hm hn he] at hc
    omega

private def up (m n : ℕ) :=
  (repeated m).filter (fun p => m.factorization p < n.factorization p)

private lemma up_card {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hne : m ≠ n) (ht : m.divisors.card ≤ n.divisors.card) : 3 ≤ (up m n).card := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,h1,h2,h3⟩ := three_gains hm hn he hne ht
  have hsub : ({p,q,r} : Finset ℕ) ⊆ up m n :=
    insert_subset (mem_filter.mpr ⟨gain_repeated hm hn he hp h1,h1⟩)
      (insert_subset (mem_filter.mpr ⟨gain_repeated hm hn he hq h2,h2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨gain_repeated hm hn he hr h3,h3⟩)))
  simpa [hpq,hpr,hqr] using card_le_card hsub

/-- If the input divisor counts agree, five repeated primes are allowed. -/
theorem equal_counts_five {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : (repeated m).card ≤ 5) (ht : m.divisors.card = n.divisors.card)
    (he : a m = a n) : m = n := by
  by_contra hne
  have ha := up_card hm hn he hne ht.le
  have hb := up_card hn hm he.symm (Ne.symm hne) ht.ge
  have hd : Disjoint (up m n) (up n m) := by
    apply disjoint_left.mpr
    intro p hmp hnp
    exact (mem_filter.mp hmp).2.not_ge (mem_filter.mp hnp).2.le
  have hs : up m n ∪ up n m ⊆ repeated m := by
    apply union_subset (filter_subset _ _)
    rw [repeated_same hm hn he]
    exact filter_subset _ _
  have h := card_le_card hs
  rw [card_union_of_disjoint hd] at h
  omega

end Diagonal
#print axioms Diagonal.cofactor_change
#print axioms Diagonal.raw_valuation
#print axioms Diagonal.double_gain
#print axioms Diagonal.three_gains
#print axioms Diagonal.same_square_support
#print axioms Diagonal.at_most_three_repeated
#print axioms Diagonal.equal_counts_five

