import OMAStatements.S_oeis_a007497

/-! A necessary condition for the lower ratio conjecture in A007497. -/
namespace IteratedSigma.Support
open Finset Real OMA.S_oeis_a007497

private noncomputable def factor (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-1)

/-- For j different odd integers at least 3, the square of their Euler-factor product is at most 2j+1. -/
private theorem odd_product (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ s, factor p)^2 ≤ 2*(s.card:ℝ)+1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp := hs p (mem_insert_self _ _)
    have hsub (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hnot : p ∉ s := fun h => (hmax p h).false
    have hmap : Set.MapsTo (fun q : ℕ => (q-3)/2) (s:Set ℕ) (range ((p-3)/2):Set ℕ) := by
      intro q hq
      apply mem_range.mpr
      change (q-3)/2 < (p-3)/2
      have hq' := hsub q hq
      have hlt := hmax q hq
      obtain ⟨a,ha⟩ := hq'.2
      obtain ⟨b,hb⟩ := hp.2
      omega
    have hinj : Set.InjOn (fun q : ℕ => (q-3)/2) (s:Set ℕ) := by
      intro q hq r hr heq
      have hq' := hsub q hq
      have hr' := hsub r hr
      obtain ⟨a,ha⟩ := hq'.2
      obtain ⟨b,hb⟩ := hr'.2
      dsimp at heq
      omega
    have hcard := Finset.card_le_card_of_injOn _ hmap hinj
    rw [card_range] at hcard
    have ord : 2*(s.card:ℝ)+3 ≤ (p:ℝ) := by exact_mod_cast (by omega : 2*s.card+3 ≤ p)
    let k : ℝ := s.card
    have kp : 0 ≤ k := Nat.cast_nonneg _
    have ord' : 2*k+3 ≤ (p:ℝ) := ord
    have pp : 0 < (p:ℝ)-1 := by linarith
    have kk : 0 < 2*k+2 := by linarith
    have rpos : 0 ≤ factor p := div_nonneg (Nat.cast_nonneg _) pp.le
    have le : factor p ≤ (2*k+3)/(2*k+2) := by
      unfold factor
      apply (div_le_div_iff₀ pp kk).2
      nlinarith only [ord']
    have hfac : (factor p)^2*(2*k+1) ≤ 2*k+3 := by
      have h1 := pow_le_pow_left₀ rpos le 2
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2*k+1)
      apply hm.trans
      rw [div_pow,div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos kk)).2
      nlinarith only [kp]
    rw [prod_insert hnot,card_insert_of_notMem hnot,mul_pow]
    have main := (mul_le_mul_of_nonneg_left (ih hsub) (sq_nonneg (factor p))).trans hfac
    push_cast
    dsimp [k] at main
    linarith only [main]

private theorem ratio_le_product (m : ℕ) (hm : m ≠ 0) :
    (ArithmeticFunction.sigma 1 m : ℝ) / m ≤ ∏ p ∈ m.primeFactors, factor p := by
  have term (p e : ℕ) (hp : p.Prime) :
      (∑ i ∈ range (e+1), (p:ℝ)^i) ≤ (p:ℝ)^e * factor p := by
    have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    rw [factor,← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr pp)).2
    rw [geom_sum_mul,pow_succ]
    linarith
  have hprod := Finset.prod_le_prod (s:=m.primeFactors)
    (f:=fun p => ∑ i ∈ range (m.factorization p+1), (p:ℝ)^i)
    (g:=fun p => (p:ℝ)^(m.factorization p) * factor p)
    (by intros; positivity) (fun p hp => term p _ (Nat.prime_of_mem_primeFactors hp))
  have val : (∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p)) = m := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
  rw [Finset.prod_mul_distrib,val] at hprod
  apply (div_le_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hm))).2
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  simp only [mul_one,Nat.cast_prod,Nat.cast_sum,Nat.cast_pow]
  linarith only [hprod]

/-- A quantitative square-root bound in terms of the number of distinct odd prime divisors. -/
theorem ratio_square_le (m : ℕ) (hm : m ≠ 0) :
    ((ArithmeticFunction.sigma 1 m : ℝ)/m)^2 ≤
    4*(2*((m.primeFactors.erase 2).card:ℝ)+1) := by
  let s := m.primeFactors.erase 2
  have oddp (p : ℕ) (hp : p ∈ s) : 3 ≤ p ∧ Odd p := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors hmem
    have := prime.two_le
    exact ⟨by omega,prime.odd_of_ne_two hne⟩
  have pos : 0 ≤ ∏ p ∈ s, factor p :=
    Finset.prod_nonneg (fun p hp => div_nonneg (Nat.cast_nonneg _) (by
      have h : (3:ℝ) ≤ p := by exact_mod_cast (oddp p hp).1
      linarith))
  have whole : (∏ p ∈ m.primeFactors, factor p) ≤ 2 * ∏ p ∈ s, factor p := by
    by_cases h : 2 ∈ m.primeFactors
    · rw [← Finset.mul_prod_erase m.primeFactors factor h]
      norm_num [factor,s]
    · have he : s = m.primeFactors := Finset.erase_eq_of_notMem h
      rw [← he]
      linarith
  have hratio := (ratio_le_product m hm).trans whole
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (ArithmeticFunction.sigma 1 m:ℝ)/m) hratio 2
  have hodd := odd_product s oddp
  change _ ≤ 4*(2*(s.card:ℝ)+1)
  nlinarith only [hpow,hodd]

/-- Every index satisfying Cloitre's lower bound needs this many distinct odd prime factors. -/
theorem lower_forces_odd_factors {n : ℕ} (hn : 2 ≤ n)
    (lower : (1/2:ℝ)*log n < (a (n+1):ℝ)/a n) :
    (log (n:ℝ))^2 < 16*(2*((a n).primeFactors.erase 2).card+1:ℝ) := by
  have ha : a n ≠ 0 := by
    intro hz
    rw [hz,Nat.cast_zero,div_zero] at lower
    have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hnext : a (n+1) = ArithmeticFunction.sigma 1 (a n) := by
    cases n with
    | zero => omega
    | succ i => rfl
  rw [hnext] at lower
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h := ratio_square_le (a n) ha
  nlinarith only [h, mul_pos (sub_pos.mpr lower) (by linarith only [lower,hlog] :
    0 < (ArithmeticFunction.sigma 1 (a n):ℝ)/(a n) + (1/2:ℝ)*log n)]

#print axioms lower_forces_odd_factors
end IteratedSigma.Support
