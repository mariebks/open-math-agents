import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace OMA.S_oeis_a370047

/-- `sopfr k`: the sum of the primes dividing `k`, with repetition (A001414). -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
    1 < Nat.gcd (sopfr k) (sopfr (l.getD 0 0))}

/-- The first `k + 2` terms of A370047, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370047(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a370047

/-!
# Recurrence of a pair of prime divisors for A370047

The sequence is due to Scott R. Shannon, with definitions formalized by
Sudharsan Rajendiran. A pair (p,q) records a divisor of a term and a
divisor of its prime-factor sum with multiplicity.
-/

namespace SharedSums
open OMA.S_oeis_a370047 Finset

theorem S_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    sopfr (u*v) = sopfr u + sopfr v := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hu.ne' hv.ne').sum_eq,List.sum_append]

theorem S_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

theorem S_pow {u : ℕ} (hu : 0 < u) (e : ℕ) :
    sopfr (u^e) = e * sopfr u := by
  induction e with
  | zero => simp [sopfr]
  | succ e ih =>
    rw [pow_succ,S_mul (by positivity) hu,ih,Nat.succ_mul]

theorem S_ge {u : ℕ} (hu : 2 ≤ u) : 2 ≤ sopfr u := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  exact hp.two_le.trans (List.le_sum_of_mem
    ((Nat.mem_primeFactorsList_iff_dvd (by omega) hp).mpr hd))

theorem S_le (u : ℕ) : sopfr u ≤ u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h : 2 ≤ u
    · by_cases hp : u.Prime
      · exact (S_prime hp).le
      obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq h).mp hp
      have la : 2 ≤ a := by
        by_contra! h0
        interval_cases a <;> simp at e <;> omega
      have lb : 2 ≤ b := by
        by_contra! h0
        interval_cases b <;> simp at e <;> omega
      have h1 : sopfr u ≤ a+b := by
        rw [← e,S_mul (by omega) (by omega)]
        exact Nat.add_le_add (ih a ha) (ih b hb)
      nlinarith
    · interval_cases u <;> simp [sopfr]

theorem gcd_ok {p x y : ℕ} (hx0 : 0 < x) (hp : 2 ≤ p) (hx : p ∣ x) (hy : p ∣ y) :
    1 < Nat.gcd x y :=
  hp.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx0) (Nat.dvd_gcd hx hy))

noncomputable def v (i : ℕ) := (terms i).getD 0 0

theorem length_terms (i : ℕ) : (terms i).length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms,ih]

theorem v_eq (i : ℕ) : a (i+2) = v i := by
  unfold a
  rw [if_neg (by omega), show i+2-1 = i+1 by omega,
     List.getD_reverse (l := terms (i+2)) (i+1) (by rw [length_terms]; omega),length_terms,
     show (i+2+2)-1-(i+1)=2 by omega]
  rfl

theorem a_one : a 1 = 1 := by
  unfold a
  rw [if_neg (by decide),List.getD_reverse (l := terms 1) (1-1) (by rw [length_terms]; omega),
    length_terms]
  rfl

theorem history (i y : ℕ) : y ∈ terms i ↔ y = 1 ∨ ∃ j ≤ i, v j = y := by
  induction i with
  | zero => simp [terms,v,eq_comm,or_comm]
  | succ i ih =>
    rw [terms, List.mem_cons, ih]
    change y = v (i+1) ∨ _ ↔ _
    constructor
    · rintro (rfl | e | ⟨j,h,e⟩)
      · exact Or.inr ⟨_,le_rfl,rfl⟩
      · exact Or.inl e
      · exact Or.inr ⟨j,by omega,e⟩
    · rintro (e|⟨j,h,e⟩)
      · exact Or.inr (Or.inl e)
      rcases eq_or_lt_of_le h with rfl|h'
      · exact Or.inl e.symm
      · exact Or.inr (Or.inr ⟨j,by omega,e⟩)

def Related (x y : ℕ) : Prop :=
  1 < Nat.gcd y x ∧ 1 < Nat.gcd (sopfr y) (sopfr x)

theorem admissible {x : ℕ} (hx : 2 ≤ x) (B : ℕ) :
    ∃ y, B < y ∧ Related x y := by
  let k := B+1
  have hk : 0 < k := by omega
  have xp : 0 < x := by omega
  have sp := S_ge hx
  have up : B < x^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx B)
    |>.trans_le (Nat.pow_le_pow_right xp (show B ≤ k by omega))
  refine ⟨x^k,up,gcd_ok (by omega) hx (dvd_pow_self _ hk.ne') (dvd_refl _),?_⟩
  rw [S_pow xp]
  exact gcd_ok (by have := Nat.mul_pos hk (by omega : 0 < sopfr x);omega) sp
    (dvd_mul_left _ _) (dvd_refl _)

theorem valid (i : ℕ) :
    2 ≤ v i ∧ 0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ Related (v i) (v (i+1)) := by
  have step (i : ℕ) (h : 2 ≤ v i) :
      0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ Related (v i) (v (i+1)) := by
    obtain ⟨m,hm,e⟩ := admissible h (terms i).sum
    have he : {u : ℕ | 0 < u ∧ u ∉ terms i ∧ Related (v i) u}.Nonempty :=
      ⟨m, by omega, fun h => hm.not_ge (List.le_sum_of_mem h), e⟩
    exact Nat.sInf_mem he
  induction i with
  | zero => exact ⟨le_rfl,step 0 le_rfl⟩
  | succ i ih =>
    have h : 2 ≤ Nat.gcd (v (i+1)) (v i) := ih.2.2.2.1
    have hl := h.trans (Nat.le_of_dvd ih.2.1 (Nat.gcd_dvd_left _ _))
    exact ⟨hl,step _ hl⟩

theorem v_injective : Function.Injective v := by
  have ne {i j : ℕ} (h : i < j) (e : v i = v j) : False := by
    cases j with
    | zero => omega
    | succ j =>
      exact (valid j).2.2.1 ((history j _).mpr (Or.inr ⟨i, by omega, e⟩))
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (ne h' h).elim
  · exact h'
  · exact (ne h' h.symm).elim

theorem chosen_le {i y : ℕ} (hy : 0 < y) (hn : y ∉ terms i)
    (hd : Related (v i) y) : v (i+1) ≤ y :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ terms i ∧ Related (v i) u}) ⟨hy, hn, hd⟩

theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < v i := by
  induction B with
  | zero => exact ⟨0,fun i _ => by have := (valid i).1; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j, v j = B+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro i hi
      have hi' := hN i (by omega)
      have hn : v i ≠ v j := fun he => (show i ≠ j by omega) (v_injective he)
      omega
    · push Not at h
      exact ⟨N,fun i hi => by have := hN i hi; have := h i; omega⟩


def Recurrent (p q : ℕ) : Prop :=
  ∀ B : ℕ, ∃ i, B < v i ∧ p ∣ v i ∧ q ∣ sopfr (v i)

theorem shared {x y p q : ℕ} (hy : 2 ≤ y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpx : p ∣ x) (hqx : q ∣ sopfr x) (hpy : p ∣ y) (hqy : q ∣ sopfr y) :
    Related x y :=
  ⟨gcd_ok (by omega) hp hpy hpx, gcd_ok (by have := S_ge hy; omega) hq hqy hqx⟩

theorem force {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Recurrent p q)
    {y : ℕ} (hy : 2 ≤ y) (hpy : p ∣ y) (hqy : q ∣ sopfr y) :
    ∃ i, v i = y := by
  obtain ⟨N,hN⟩ := escapes y
  obtain ⟨i,hi,hp',hq'⟩ := h (terms N).sum
  have hni : N < i := by
    by_contra! le
    exact hi.not_ge (List.le_sum_of_mem ((history N _).mpr (Or.inr ⟨i,le,rfl⟩)))
  have hm : y ∈ terms i := by
    by_contra hn
    exact (hN (i+1) (by omega)).not_ge
      (chosen_le (by omega) hn (shared hy hp hq hp' hq' hpy hqy))
  obtain ⟨j,_,e⟩ := ((history i _).mp hm).resolve_left (by omega)
  exact ⟨j,e⟩

/-- Simultaneously impose two arbitrary pairs of divisibility conditions. -/
theorem spread {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Recurrent p q)
    {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) : Recurrent d e := by
  intro B
  let k := (q*e)*(B+1)
  have kp : 0 < k := by
    unfold k
    have qp : 0 < q := by omega
    have ep : 0 < e := by omega
    positivity
  have pk : B < k :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (by omega) (by omega)))
  have hl : 2 ≤ p*d := hp.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hu : k < (p*d)^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl k)
  have ht : 2 ≤ (p*d)^k := by omega
  have hmul : p*d ∣ (p*d)^k := dvd_pow_self _ kp.ne'
  have hsum : q*e ∣ sopfr ((p*d)^k) := by
    rw [S_pow (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨i,hi⟩ := force hp hq h ht ((dvd_mul_right p d).trans hmul)
    ((dvd_mul_right q e).trans hsum)
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨pk.trans hu,(dvd_mul_left d p).trans hmul,(dvd_mul_left e q).trans hsum⟩

theorem pos_index {n : ℕ} (hn : 1 ≤ n) :
    (n = 1 ∧ a n = 1) ∨ ∃ i, n = i+2 ∧ a n = v i := by
  rcases n with _|(_|i)
  · omega
  · exact Or.inl ⟨rfl,a_one⟩
  · exact Or.inr ⟨i,rfl,v_eq i⟩

/-- One recurring pair already implies the full bijection. -/
theorem pair_recurrence {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Recurrent p q) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change 1 ≤ a i
    rcases pos_index hi with ⟨_,e⟩ | ⟨j,_,e⟩
    · omega
    · have := (valid j).1;omega
  · intro i hi j hj e
    rcases pos_index hi with ⟨_,e1⟩ | ⟨r,hr,e1⟩ <;>
      rcases pos_index hj with ⟨_,e2⟩ | ⟨s,hs,e2⟩
    · omega
    · have := (valid s).1; omega
    · have := (valid r).1; omega
    · have := v_injective (show v r = v s by rw [← e1,← e2,e])
      omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases me : m = 1
    · exact ⟨1,show 1 ≤ (1 : ℕ) from le_rfl,a_one.trans me.symm⟩
    have h2 : 2 ≤ m := by omega
    obtain ⟨i,hi⟩ := force h2 (S_ge h2) (spread hp hq h h2 (S_ge h2)) h2
      (dvd_refl _) (dvd_refl _)
    exact ⟨i+2,show 1 ≤ i+2 by omega, (v_eq i).trans hi⟩

end SharedSums

#print axioms SharedSums.S_mul
#print axioms SharedSums.S_pow
#print axioms SharedSums.S_ge
#print axioms SharedSums.S_le
#print axioms SharedSums.v_eq
#print axioms SharedSums.a_one
#print axioms SharedSums.valid
#print axioms SharedSums.v_injective
#print axioms SharedSums.chosen_le
#print axioms SharedSums.escapes
#print axioms SharedSums.force
#print axioms SharedSums.spread
#print axioms SharedSums.pair_recurrence
