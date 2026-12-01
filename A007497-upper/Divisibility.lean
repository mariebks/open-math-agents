import Mathlib

/-! An exact prime-factor criterion for divisibility of a divisor sum by nine. -/
namespace IteratedSigma.Divisibility
open Finset Function

/-- The exponent of 3 truncated at 2, as read from a residue modulo 9. -/
def score (x : ZMod 9) : ℕ := if x=0 then 2 else if x=3 ∨ x=6 then 1 else 0

/-- The contribution of a prime power. Its second argument is the exponent modulo 18. -/
def contribution (x : ZMod 9) (j : ℕ) : ℕ :=
  if x=0 ∨ x=3 ∨ x=6 then 0
  else if x=1 ∨ x=4 ∨ x=7 then
    if (j+1)%9=0 then 2 else if (j+1)%3=0 then 1 else 0
  else if j%2=0 then 0 else if x=8 ∨ (j+1)%3=0 then 2 else 1

private def step (x y : ZMod 9) : ZMod 9 := x*y+1
private def geometric (x : ZMod 9) (e : ℕ) : ZMod 9 := (step x)^[e] 1

private theorem geometric_eq_sum (x : ZMod 9) (e : ℕ) :
    geometric x e = ∑ i ∈ range (e+1), x^i := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change (step x)^[e+1] 1 = _
    rw [iterate_succ_apply',geom_sum_succ]
    change x * geometric x e + 1 = _
    rw [ih]

private theorem geometric_score (x : ZMod 9) (e : ℕ) :
    score (geometric x e) = contribution x (e%18) := by
  have table : ∀ u : ZMod 9, ∀ j : Fin 18,
      score (geometric u j.val) = contribution u j.val := by decide +kernel
  by_cases hnon : x=0 ∨ x=3 ∨ x=6
  · have hzero : ∀ u y : ZMod 9, u=0 ∨ u=3 ∨ u=6 → score (step u y) = 0 := by decide +kernel
    simp only [contribution,if_pos hnon]
    cases e with
    | zero => change score 1 = 0; decide
    | succ e =>
      unfold geometric
      rw [iterate_succ_apply']
      exact hzero _ _ hnon
  · have hall : ∀ u y : ZMod 9, ¬ (u=0 ∨ u=3 ∨ u=6) → (step u)^[18] y = y := by decide +kernel
    have per : (step x)^[18] = id := funext fun y => hall x y hnon
    have hsplit : 18*(e/18) + e%18 = e := by omega
    have eq : geometric x e = geometric x (e%18) := by
      unfold geometric
      conv_lhs => rw [← hsplit,iterate_add_apply,iterate_mul,per,iterate_id,id_eq]
    exact eq ▸ table x ⟨e%18,by omega⟩

private theorem score_product {α : Type*} (s : Finset α) (f : α → ZMod 9) :
    score (∏ x ∈ s, f x) = min 2 (∑ x ∈ s, score (f x)) := by
  classical
  have hm : ∀ x y : ZMod 9, score (x*y) = min 2 (score x + score y) := by decide +kernel
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; decide
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,hm,ih]
    omega

/-- The factorization of n determines exactly when its divisor sum is divisible by nine. -/
theorem nine_dvd_sigma_iff (n : ℕ) (hn : n ≠ 0) :
    9 ∣ ArithmeticFunction.sigma 1 n ↔
    2 ≤ ∑ p ∈ n.primeFactors, contribution (p : ZMod 9) (n.factorization p % 18) := by
  let s := ArithmeticFunction.sigma 1 n
  have hs : ((s : ℕ) : ZMod 9) = ∏ p ∈ n.primeFactors, geometric (p : ZMod 9) (n.factorization p) := by
    dsimp [s]
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [mul_one,Nat.cast_prod,Nat.cast_sum,Nat.cast_pow,geometric_eq_sum]
  have hz : ∀ x : ZMod 9, score x = 2 ↔ x=0 := by decide +kernel
  change 9 ∣ s ↔ _
  rw [← ZMod.natCast_eq_zero_iff,← hz,hs,score_product]
  simp_rw [geometric_score]
  omega

/-- For any positive base, the sum of divisors of its eighteenth power is coprime to 3. -/
theorem three_not_dvd_sigma_eighteenth (n : ℕ) (hn : n ≠ 0) :
    ¬ 3 ∣ ArithmeticFunction.sigma 1 (n^18) := by
  have hzero (x : ZMod 9) : contribution x 0 = 0 := by
    revert x
    decide +kernel
  let m := n^18
  have hm : m ≠ 0 := pow_ne_zero _ hn
  have he (p : ℕ) : m.factorization p % 18 = 0 := by
    simp [m,Nat.factorization_pow]
  have hs : ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 9) =
      ∏ p ∈ m.primeFactors, geometric (p : ZMod 9) (m.factorization p) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    simp only [mul_one,Nat.cast_prod,Nat.cast_sum,Nat.cast_pow,geometric_eq_sum]
  have hscore : score ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 9) = 0 := by
    rw [hs,score_product]
    simp only [geometric_score,he,hzero,Finset.sum_const_zero,Nat.min_zero]
  rintro ⟨k,hk⟩
  change ArithmeticFunction.sigma 1 m = 3*k at hk
  rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hscore
  have hnot : ∀ x : ZMod 9, score (3*x) ≠ 0 := by decide +kernel
  exact hnot (k:ZMod 9) hscore

/-- No fixed divisor of an input is sufficient to force the next divisor sum to be divisible by 3. -/
theorem arbitrarily_large_multiples (d : ℕ) (hd : 0 < d) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ d ∣ n ∧ ¬ 3 ∣ ArithmeticFunction.sigma 1 n := by
  let m := d*(B+1)
  have hlarge : B < m := by dsimp [m]; nlinarith
  refine ⟨m^18,?_,?_,three_not_dvd_sigma_eighteenth _ (by omega)⟩
  · exact hlarge.trans_le (Nat.le_self_pow (by decide : 18 ≠ 0) _)
  · exact (dvd_mul_right d (B+1)).trans (dvd_pow_self _ (by decide : 18 ≠ 0))

#print axioms nine_dvd_sigma_iff
#print axioms arbitrarily_large_multiples
end IteratedSigma.Divisibility
