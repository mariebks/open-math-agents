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


theorem factor_le_S {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n) :
    p ≤ sopfr n :=
  List.le_sum_of_mem ((Nat.mem_primeFactorsList_iff_dvd (by omega) hp).mpr hd)

theorem first_le_S {n : ℕ} (hn : 2 ≤ n) : n.minFac ≤ sopfr n :=
  factor_le_S hn (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)

theorem div_pair {x y : ℕ} (h : Related x y) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ x ∧ p ∣ y ∧ q ∣ sopfr x ∧ q ∣ sopfr y := by
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.1)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.2)
  exact ⟨p,q,hp,hq,pd.trans (Nat.gcd_dvd_right _ _),pd.trans (Nat.gcd_dvd_left _ _),
    qd.trans (Nat.gcd_dvd_right _ _),qd.trans (Nat.gcd_dvd_left _ _)⟩

/-- The only required estimate is for products of primes in one residue class of
    the sum of the factors. The constant can absorb any finite exceptional set. -/
def Cheap : Prop :=
  ∃ C : ℕ, ∀ p q : ℕ, p.Prime → q.Prime →
    ∃ k : ℕ, 0 < k ∧ 2 ∣ k ∧ 2 ∣ (p+sopfr k) ∧ q ∣ (p+sopfr k) ∧ 100*k ≤ q^2+C

def StepCost (C x y : ℕ) : Prop :=
  C ≤ sopfr x ∧ 100*y ≤ x.minFac*((sopfr x).minFac^2+C) ∧
    (2 ∣ sopfr x → y ≤ 3*x.minFac)

def NoPair : Prop := ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ Recurrent p q

theorem finite_pairs (h : NoPair) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, B < (v i).minFac ∨ B < (sopfr (v i)).minFac := by
  have he : ∀ᶠ i in Filter.atTop, ∀ p ∈ Icc 2 B, ∀ q ∈ Icc 2 B,
      ¬ (p ∣ v i ∧ q ∣ sopfr (v i)) := by
    apply (Filter.eventually_all_finset _).mpr
    intro p hp
    apply (Filter.eventually_all_finset _).mpr
    intro q hq
    have ha := h p q (mem_Icc.mp hp).1 (mem_Icc.mp hq).1
    unfold Recurrent at ha
    push Not at ha
    obtain ⟨b,hb⟩ := ha
    obtain ⟨N,hN⟩ := escapes b
    exact Filter.eventually_atTop.mpr ⟨N,fun i hi hd => hb i (hN i hi) hd.1 hd.2⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N,?_⟩
  intro i hi
  have hv := (valid i).1
  have hs := S_ge hv
  by_contra! hh
  exact hN i hi _ (mem_Icc.mpr ⟨(Nat.minFac_prime (by omega)).two_le,hh.1⟩)
    _ (mem_Icc.mpr ⟨(Nat.minFac_prime (by omega)).two_le,hh.2⟩)
    ⟨Nat.minFac_dvd _,Nat.minFac_dvd _⟩

theorem no_more {p : ℕ} (h : NoPair) (hp : 2 ≤ p) :
    ∃ B : ℕ, ∀ y > B, p ∣ y → 2 ∣ sopfr y → ∀ i, y ∉ terms i := by
  have he := h p 2 hp le_rfl
  unfold Recurrent at he
  push Not at he
  obtain ⟨B,hB⟩ := he
  refine ⟨B+1,?_⟩
  intro y hy pdy sdy i hm
  obtain ⟨j,_,e⟩ := ((history i _).mp hm).resolve_left (by omega)
  subst y
  exact hB j (by omega) pdy sdy

theorem tail_cost (h : NoPair) (hc : Cheap) :
    ∃ C N : ℕ, ∀ i ≥ N, StepCost C (v i) (v (i+1)) := by
  obtain ⟨C,cost⟩ := hc
  obtain ⟨A,hA⟩ := no_more h (show 2 ≤ 2 by decide)
  obtain ⟨D,hD⟩ := no_more h (show 2 ≤ 3 by decide)
  obtain ⟨N,hN⟩ := finite_pairs h (A+D+C+2)
  refine ⟨C,N,?_⟩
  intro i hi
  let p := (v i).minFac
  let q := (sopfr (v i)).minFac
  have hv := (valid i).1
  have hs := S_ge hv
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have pp := hp.two_le
  have qp := hq.two_le
  have pd : p ∣ v i := Nat.minFac_dvd _
  have qd : q ∣ sopfr (v i) := Nat.minFac_dvd _
  have alt : A+D+C+2 < p ∨ A+D+C+2 < q := hN i hi
  refine ⟨?_,?_,?_⟩
  · have : p ≤ sopfr (v i) := first_le_S hv
    have : q ≤ sopfr (v i) := Nat.minFac_le (by omega)
    omega
  · obtain ⟨k,hk,ke,se,sq,ck⟩ := cost p q hp hq
    have ps : sopfr (p*k) = p+sopfr k := by rw [S_mul hp.pos hk,S_prime hp]
    have ppk : p ≤ p*k := Nat.le_mul_of_pos_right _ hk
    have qpk : q ≤ p*k := by
      have b := Nat.le_of_dvd (show 0 < p+sopfr k by omega) sq
      have := S_le (p*k)
      omega
    rw [← ps] at se sq
    have hn := hA (p*k) (by omega) (dvd_mul_of_dvd_right ke p) se i
    have hh := chosen_le (by omega) hn
      (shared (by omega) pp qp pd qd (dvd_mul_right _ _) sq)
    change 100*v (i+1) ≤ p*(q^2+C)
    calc
      _ ≤ 100*(p*k) := Nat.mul_le_mul_left _ hh
      _ = p*(100*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ck
  · intro se
    have qe : q = 2 := (Nat.minFac_eq_two_iff _).mpr se
    have lp : 2 < p := by omega
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    have ps : sopfr (3*p) = 3+p := by
      rw [S_mul (by decide) hp.pos, S_prime hp,S_prime (by decide : Nat.Prime 3)]
    have ev : 2 ∣ sopfr (3*p) := by omega
    exact chosen_le (by omega) (hD (3*p) (by omega) (dvd_mul_right _ _) ev i)
      (shared (by omega) pp (by decide : 2 ≤ 2) pd se (dvd_mul_left _ _) ev)


/-- Bounds propagated as a group. The fourth is only needed at odd sums. -/
def Trapped (M x : ℕ) : Prop :=
  x ≤ M^3 ∧ 2*sopfr x ≤ M^2 ∧
    (∀ b : ℕ, b.Prime → b ∣ sopfr x → b ≤ M) ∧
    (¬ 2 ∣ sopfr x → ∀ p : ℕ, p.Prime → p ∣ x → x.minFac*p ≤ M^2)

theorem enter {M x : ℕ} (hm : 10 ≤ M) (hx : 2 ≤ x) (hle : x ≤ M) :
    Trapped M x := by
  have ht := S_le x
  refine ⟨hle.trans (by nlinarith [Nat.mul_le_mul_left (M^2) (show 1 ≤ M by omega)]),by nlinarith,?_,?_⟩
  · intro b _ hb
    exact (Nat.le_of_dvd (by have := S_ge hx;omega) hb).trans (by omega)
  · intro _ p _ hp
    rw [sq]
    exact Nat.mul_le_mul ((Nat.minFac_le (by omega : 0 < x)).trans hle)
      ((Nat.le_of_dvd (by omega) hp).trans hle)

theorem step_values {M C x y p k : ℕ} (hm : 10 ≤ M) (hc : C ≤ M)
    (hx : 2 ≤ x) (hypos : 2 ≤ y) (hp : p.Prime) (hd : p ∣ x) (hy : y = p*k)
    (t : Trapped M x) (sc : StepCost C x y) :
    50*y ≤ x.minFac*M^2 ∧ 50*k ≤ M^2 ∧ y ≤ M^3 ∧ 2*sopfr y ≤ M^2 := by
  have up := Nat.minFac_le_of_dvd hp.two_le hd
  have hs := S_ge hx
  have ht := t.2.1
  have hp' := hp.pos
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  have sp : sopfr y = p+sopfr k := by rw [hy,S_mul hp.pos hk',S_prime hp]
  have le : (sopfr x).minFac ≤ M :=
    t.2.2.1 _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have cost := sc.2.1
  have h50 : 50*y ≤ x.minFac*M^2 := by
    have h1 : (sopfr x).minFac^2+C ≤ 2*M^2 := by nlinarith
    have := Nat.mul_le_mul_left x.minFac h1
    nlinarith
  have hk50 : 50*k ≤ M^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    have e := Nat.mul_le_mul_right (M^2) up
    rw [hy] at h50
    nlinarith
  refine ⟨h50,hk50,?_⟩
  by_cases prime : (sopfr x).Prime
  · have small := t.2.2.1 _ prime (dvd_refl _)
    have pl := factor_le_S hx hp hd
    have kl := S_le k
    constructor
    · have eu := Nat.mul_le_mul_right (M^2) (up.trans (pl.trans small))
      nlinarith
    · nlinarith
  · obtain ⟨r,hr⟩ := hd
    have lr : 2 ≤ r := by
      by_contra! h
      interval_cases r
      · simp at hr;omega
      · rw [mul_one] at hr
        exact prime (by rw [hr,S_prime hp]; exact hp)
    have ur := first_le_S lr
    have xsr : x.minFac ≤ sopfr r :=
      (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
        ((Nat.minFac_dvd _).trans (show r ∣ x by rw [hr]; exact dvd_mul_left _ _))).trans ur
    have sx : sopfr x = p+sopfr r := by rw [hr,S_mul hp.pos (by omega),S_prime hp]
    have weak : (sopfr x).minFac^2+C ≤ 2*sopfr x :=
      by have := Nat.minFac_sq_le_self (by omega : 0 < sopfr x) prime; have := sc.1; omega
    have h0 : x.minFac*sopfr x ≤ 2*(p*sopfr r) := by
      rw [sx]
      nlinarith [Nat.mul_le_mul_right p xsr,Nat.mul_le_mul_right (sopfr r) up]
    have h1 : y ≤ p*sopfr r := by
      have := Nat.mul_le_mul_left x.minFac weak
      nlinarith
    have h2 : k ≤ sopfr r := Nat.le_of_mul_le_mul_left (by rw [←hy]; exact h1) hp'
    have le' : y ≤ x := h1.trans (by rw [hr];exact Nat.mul_le_mul_left p (S_le r))
    have h3 := S_le k
    exact ⟨le'.trans t.1, by omega⟩


theorem prime_tail {M x y : ℕ} (t : Trapped M x) (h : Related x y)
    (hy : y.Prime) : y ≤ M := by
  obtain ⟨p,q,_,hq,_,_,qx,qy⟩ := div_pair h
  rw [S_prime hy] at qy
  exact ((hy.dvd_iff_eq hq.ne_one).mp qy).le.trans (t.2.2.1 q hq qx)

theorem product_min {n d p : ℕ} (hd : d ∣ n) (hp : p.Prime) (hpd : p ∣ d)
    (pos : 0 < d) (hc : ¬ d.Prime) : n.minFac*p ≤ d := by
  obtain ⟨r,hr⟩ := hpd
  have hr2 : 2 ≤ r := by
    by_contra! h
    interval_cases r
    · simp at hr; omega
    · simp at hr; exact hc (hr.symm ▸ hp)
  have hd' : r ∣ d := by rw [hr];exact dvd_mul_left _ _
  rw [hr,mul_comm p]
  exact Nat.mul_le_mul_right _ (Nat.minFac_le_of_dvd hr2 (hd'.trans hd))

theorem odd_bound {M C x y p k : ℕ} (hm : 10 ≤ M) (hc : C ≤ M)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (t : Trapped M x) (sc : StepCost C x y)
    (h : Related x y) (hp : p.Prime) (hd : p ∣ x) (e : y = p*k)
    (ho : ¬ 2 ∣ sopfr y) (a : ℕ) (ha : a.Prime) (hay : a ∣ y) :
    y.minFac*a ≤ M^2 := by
  obtain ⟨cost,kl,yl,sl⟩ := step_values hm hc hx hy hp hd e t sc
  have kp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  have al := factor_le_S hy ha hay
  have py : p ∣ y := by rw [e];exact dvd_mul_right _ _
  by_cases one : k = 1
  · rw [one,mul_one] at e
    have pl := prime_tail t h (by rw [e];exact hp)
    exact (enter hm hy pl).2.2.2 ho a ha hay
  by_cases prime : k.Prime
  · have min2 : y.minFac ≤ 2 := by
      apply Nat.minFac_le_of_dvd le_rfl
      rw [e]
      have es : sopfr y = p+k := by rw [e,S_mul hp.pos kp,S_prime hp,S_prime prime]
      rcases hp.eq_two_or_odd with rfl|po
      · exact dvd_mul_right _ _
      rcases prime.eq_two_or_odd with rfl|ko
      · exact dvd_mul_left _ _
      omega
    nlinarith
  by_cases ap : a = p
  · subst a
    by_cases ev : 2 ∣ sopfr x
    · have small := (sc.2.2 ev).trans (Nat.mul_le_mul_left 3 (Nat.minFac_le_of_dvd hp.two_le hd))
      have k3 : k ≤ 3 := Nat.le_of_mul_le_mul_left (by rw [← e,mul_comm];exact small) hp.pos
      have k2 : 2 ≤ k := by omega
      have d := Nat.minFac_le_of_dvd k2 (show k ∣ y by rw [e];exact dvd_mul_left _ _)
      exfalso
      interval_cases k <;> exact prime (by decide)
    · have cap := t.2.2.2 ev p hp hd
      have sk : y.minFac^2 ≤ k := by
        have mk : y.minFac ≤ k.minFac :=
          Nat.minFac_le_of_dvd (Nat.minFac_prime one).two_le
            ((Nat.minFac_dvd k).trans (by rw [e]; exact dvd_mul_left _ _))
        exact (Nat.pow_le_pow_left mk 2).trans (Nat.minFac_sq_le_self kp prime)
      have h1 : p*k ≤ x.minFac*M^2 := by rw [←e]; omega
      have le : (y.minFac*p)^2 ≤ (M^2)^2 := by
        calc
          _ = p*(p*y.minFac^2) := by ring
          _ ≤ p*(p*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sk)
          _ ≤ p*(x.minFac*M^2) := Nat.mul_le_mul_left _ h1
          _ = (x.minFac*p)*M^2 := by ring
          _ ≤ _ := by rw [sq (M^2)]; exact Nat.mul_le_mul_right _ cap
      nlinarith
  · have ak : a ∣ k := (ha.dvd_mul.mp (e ▸ hay)).resolve_left
      (fun d => ap ((hp.dvd_iff_eq ha.ne_one).mp d).symm)
    exact (product_min (show k ∣ y by rw [e];exact dvd_mul_left _ _) ha ak kp prime).trans
      (by omega)


/-- Once all small pairs are avoided, the constant in the cost estimate is
    harmless at any transition to a composite. -/
theorem cut_constant {C x y p q k : ℕ} (hy : 2 ≤ y) (comp : ¬ y.Prime)
    (hp : p.Prime) (hq : q.Prime) (px : p ∣ x) (e : y = p*k)
    (qx : q ∣ sopfr x) (qy : q ∣ sopfr y) (sc : StepCost C x y)
    (big : C < y.minFac ∨ C < (sopfr y).minFac) :
    50*y ≤ x.minFac*q^2 ∧ 50*k ≤ q^2 := by
  have lp := hp.pos
  have up := Nat.minFac_le_of_dvd hp.two_le px
  have vq := Nat.minFac_le_of_dvd hq.two_le qx
  have wq := Nat.minFac_le_of_dvd hq.two_le qy
  have cost : 100*y ≤ x.minFac*(q^2+C) :=
    sc.2.1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left vq 2) _))
  have hk : 100*k ≤ q^2+C := by
    apply Nat.le_of_mul_le_mul_left _ lp
    rw [e] at cost
    nlinarith only [cost, Nat.mul_le_mul_right (q^2+C) up]
  have ck : C ≤ q^2 := by
    by_contra! h
    have lk : 2 ≤ k := by
      by_contra! hh
      interval_cases k
      · simp at e; omega
      · simp at e; exact comp (by rw [e];exact hp)
    have ul := Nat.minFac_le_of_dvd lk (show k ∣ y by rw [e];exact dvd_mul_left _ _)
    have : q ≤ q^2 := by nlinarith [hq.two_le]
    omega
  exact ⟨by nlinarith only [cost,Nat.mul_le_mul_left x.minFac ck],by omega⟩

theorem odd_prime_step {M C x y p q k : ℕ} (hy : 2 ≤ y) (hp : p.Prime)
    (hq : q.Prime) (px : p ∣ x) (e : y = p*k) (qx : q ∣ sopfr x)
    (qy : q ∣ sopfr y) (sc : StepCost C x y)
    (big : C < y.minFac ∨ C < (sopfr y).minFac)
    (t : Trapped M x) (odd : ¬ 2 ∣ sopfr x)
    (R : ℕ) (hr : R.Prime) (ry : R ∣ sopfr y) : R ≤ M := by
  by_contra! high
  have small := t.2.2.1 q hq qx
  have dy := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes hq hr).mpr (by omega)) qy ry
  have mul := Nat.le_of_dvd (show 0 < sopfr y by have := S_ge hy;omega) dy
  have kp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  have sp : sopfr y = p+sopfr k := by rw [e,S_mul hp.pos kp,S_prime hp]
  have comp : ¬ y.Prime := by
    intro prime
    have := (prime.dvd_iff_eq hq.ne_one).mp (show q ∣ y by rwa [S_prime prime] at qy)
    have := (prime.dvd_iff_eq hr.ne_one).mp (show R ∣ y by rwa [S_prime prime] at ry)
    omega
  obtain ⟨cost,kl⟩ := cut_constant hy comp hp hq px e qx qy sc big
  have cap := t.2.2.2 odd p hp px
  have sqb : 50*p^2 ≤ (q*M)^2 := by
    calc
      _ = p*(50*p) := by ring
      _ ≤ p*(50*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
        rw [e]; exact Nat.le_mul_of_pos_right _ kp))
      _ ≤ p*(x.minFac*q^2) := Nat.mul_le_mul_left _ cost
      _ = (x.minFac*p)*q^2 := by ring
      _ ≤ M^2*q^2 := Nat.mul_le_mul_right _ cap
      _ = _ := by ring
  have pl : 2*p ≤ q*M := by
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    nlinarith only [this,sqb,sq_nonneg p]
  have less : q*M < q*R := Nat.mul_lt_mul_of_pos_left high hq.pos
  have kq : 50*k ≤ q*M := kl.trans (by rw [sq];exact Nat.mul_le_mul_left _ small)
  have := S_le k
  omega


/-- A new large prime after an even sum can persist for only one step.
    In that case the next cost is linear in M. -/
theorem even_return {M C x y z p q k R : ℕ} (hm : 10 ≤ M) (hc : C ≤ M)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : p.Prime) (hq : q.Prime)
    (px : p ∣ x) (e : y = p*k) (qx : q ∣ sopfr x) (qy : q ∣ sopfr y)
    (sc : StepCost C x y) (sc' : StepCost C y z) (t : Trapped M x)
    (even : 2 ∣ sopfr x) (hr : R.Prime) (ry : R ∣ sopfr y) (high : M < R) :
    z ≤ M := by
  have low := t.2.2.1 q hq qx
  have small := sc.2.2 even
  have high2 : 2 < sopfr x := by
    have := Nat.le_of_dvd (show 0 < sopfr y by have := S_ge hy;omega) ry
    by_contra! h
    have := first_le_S hx
    have := S_le y
    omega
  have comp : ¬ x.Prime := by
    intro h
    rw [S_prime h] at high2 even
    have := (h.dvd_iff_eq (by decide : 2 ≠ 1)).mp even
    omega
  have ys : y^2 ≤ 9*M^3 := by
    calc
      _ ≤ (3*x.minFac)^2 := Nat.pow_le_pow_left small _
      _ = 9*x.minFac^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.minFac_sq_le_self (by omega) comp).trans t.1)
  have sy := S_ge hy
  obtain ⟨d,ed⟩ := ry
  have ld : 2 ≤ d := by
    by_contra! h
    interval_cases d
    · simp at ed;omega
    · rw [mul_one] at ed
      rw [ed] at qy
      have := (hr.dvd_iff_eq hq.ne_one).mp qy
      omega
  have ds : d^2 ≤ 9*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < M^2 by
      have : 0 < M := by omega
      positivity)
    calc
      _ = (M*d)^2 := by ring
      _ ≤ (R*d)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right d high.le) _
      _ ≤ y^2 := Nat.pow_le_pow_left (by rw [← ed];exact S_le _) _
      _ ≤ 9*M^3 := ys
      _ = _ := by ring
  have sl : (sopfr y).minFac^2 ≤ 9*M :=
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd ld
      (show d ∣ sopfr y by rw [ed];exact dvd_mul_left _ _)) 2).trans ds
  have kp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  have lk : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega,mul_one] at e
    rw [e,S_prime hp] at ed
    have := (hp.dvd_iff_eq hr.ne_one).mp (show R ∣ p by rw [ed];exact dvd_mul_right _ _)
    nlinarith [Nat.mul_le_mul_left R ld]
  have k3 : k ≤ 3 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← e,mul_comm]
    exact small.trans (Nat.mul_le_mul_left 3 (Nat.minFac_le_of_dvd hp.two_le px))
  have u := (Nat.minFac_le_of_dvd lk
    (show k ∣ y by rw [e];exact dvd_mul_left _ _)).trans k3
  have hz := sc'.2.1.trans (Nat.mul_le_mul u (Nat.add_le_add sl hc))
  omega


theorem advance {M C i : ℕ} (hm : 10 ≤ M) (hc : C ≤ M)
    (t : Trapped M (v i)) (sc : StepCost C (v i) (v (i+1)))
    (sc' : StepCost C (v (i+1)) (v (i+2)))
    (big : C < (v (i+1)).minFac ∨ C < (sopfr (v (i+1))).minFac) :
    Trapped M (v (i+1)) ∨ Trapped M (v (i+2)) := by
  have h := (valid i).2.2.2
  have hx := (valid i).1
  have hy := (valid (i+1)).1
  obtain ⟨p,q,hp,hq,px,⟨k,e⟩,qx,qy⟩ := div_pair h
  by_cases cap : ∀ b : ℕ, b.Prime → b ∣ sopfr (v (i+1)) → b ≤ M
  · obtain ⟨_,_,yl,sl⟩ := step_values hm hc hx hy hp px e t sc
    exact Or.inl ⟨yl,sl,cap,odd_bound hm hc hx hy t sc h hp px e⟩
  push Not at cap
  obtain ⟨R,hr,ry,high⟩ := cap
  by_cases ev : 2 ∣ sopfr (v i)
  · exact Or.inr (enter hm (valid (i+2)).1
      (even_return hm hc hx hy hp hq px e qx qy sc sc' t ev hr ry high))
  · exact (high.not_ge (odd_prime_step hy hp hq px e qx qy sc big t ev R hr ry)).elim

theorem some_pair (h : Cheap) : ¬ NoPair := by
  intro none
  obtain ⟨C,N,step⟩ := tail_cost none h
  obtain ⟨J,large⟩ := finite_pairs none C
  let L := N+J
  let M := 10+C+v L
  have hm : 10 ≤ M := by unfold M;omega
  have hc : C ≤ M := by unfold M;omega
  have bdd : ∀ j : ℕ, ∃ i, j+L ≤ i ∧ Trapped M (v i) := by
    intro j
    induction j with
    | zero =>
      exact ⟨L,by omega,enter hm (valid L).1 (by unfold M;omega)⟩
    | succ j ih =>
      obtain ⟨i,li,t⟩ := ih
      have l0 : N ≤ i := by unfold L at li;omega
      have l1 : J ≤ i := by unfold L at li;omega
      rcases advance hm hc t (step i l0) (step (i+1) (by omega))
        (large (i+1) (by omega)) with t' | t'
      · exact ⟨i+1,by omega,t'⟩
      · exact ⟨i+2,by omega,t'⟩
  obtain ⟨K,esc⟩ := escapes (M^3)
  obtain ⟨i,li,t⟩ := bdd K
  exact (esc i (by omega)).not_ge t.1

theorem of_cheap (h : Cheap) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have witness := some_pair h
  unfold NoPair at witness
  push Not at witness
  obtain ⟨p,q,hp,hq,occur⟩ := witness
  exact pair_recurrence hp hq occur


/-- Represent any integer at least two by primes with a small product.
    Only the asymptotic range matters because C can be arbitrary. -/
def SplitBound : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, 0 < t ∧ sopfr t = n ∧ 2000*t ≤ n^2+C

theorem cheap_of_split (h : SplitBound) : Cheap := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro p q _ hq
  let r := (p+4)%(2*q)
  let n := 2*q - r + 2
  have qp := hq.two_le
  have lr : r < 2*q := Nat.mod_lt _ (by omega)
  have ln : 2 ≤ n := by unfold n;omega
  have un : n ≤ 3*q := by unfold n;omega
  have eq : r+2*q*((p+4)/(2*q)) = p+4 := Nat.mod_add_div _ _
  obtain ⟨t,ht,st,ct⟩ := hC n ln
  have es : sopfr (2*t) = 2+n := by
    rw [S_mul (by decide) ht,S_prime Nat.prime_two,st]
  have dvd : 2*q ∣ p+sopfr (2*t) := by
    refine ⟨(p+4)/(2*q)+1,?_⟩
    rw [es,mul_add,mul_one]
    unfold n
    omega
  refine ⟨2*t,by omega,dvd_mul_right _ _,(dvd_mul_right _ _).trans dvd,
    (dvd_mul_left _ _).trans dvd,?_⟩
  nlinarith only [ct,Nat.pow_le_pow_left un 2,Nat.zero_le C,sq_nonneg q]

/-- No analytic estimate about the sequence itself is needed. -/
theorem of_split (h : SplitBound) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  of_cheap (cheap_of_split h)


/-- This follows from the count in the last paragraph of the proof of
    Baker, Harman and Pintz, The difference between consecutive primes II. -/
def IntervalCount : Prop :=
  ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ, m^30 ≤ n → n < (m+1)^30 →
    m^15 ≤ ((Icc 4 (m^16)).filter (fun r => (n-r).Prime)).card

/-- This follows from the mean square theorem of Stadlmann, taking g to
    be the next prime. The formulation only requires some larger prime. -/
def GapMoment : Prop :=
  ∃ g : ℕ → ℕ, (∀ p : ℕ, p.Prime → p < g p ∧ (g p).Prime) ∧
    ∃ N : ℕ, ∀ m ≥ N, (∑ p ∈ (Icc 2 (m^16)).filter Nat.Prime, (g p - p)^2) < m^21

/-- Charge the residual r to the gap immediately to the left of r−2.
    A gap of size d receives at most d charges, each of size at most d. -/
theorem bad_charge (g : ℕ → ℕ) (hg : ∀ p : ℕ, p.Prime → p < g p ∧ (g p).Prime)
    (B K : ℕ) (A : Finset ℕ) (sub : A ⊆ Icc 4 B)
    (bad : ∀ r ∈ A, ∀ p : ℕ, p.Prime → p+2 ≤ r → K < r-p) :
    K*A.card ≤ ∑ p ∈ (Icc 2 B).filter Nat.Prime, (g p-p)^2 := by
  let P := (Icc 2 B).filter Nat.Prime
  let F := fun p : ℕ => (Icc (p+2) (g p+1)).filter (fun r => K < r-p)
  have cover : A ⊆ P.biUnion F := by
    intro r ha
    obtain ⟨lr,ur⟩ := mem_Icc.mp (sub ha)
    let p := Nat.findGreatest Nat.Prime (r-2)
    have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ r-2) Nat.prime_two
    have pl : p ≤ r-2 := Nat.findGreatest_le _
    obtain ⟨pg,pr⟩ := hg p hp
    have rg : r-2 < g p := by
      by_contra! h
      have le : g p ≤ p := Nat.le_findGreatest h pr
      omega
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,by omega⟩,hp⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,bad r ha p hp (by omega)⟩⟩
  have bound : ∀ p ∈ P, K*(F p).card ≤ (g p-p)^2 := by
    intro p hp
    by_cases h : K ≤ g p-p
    · have size : (F p).card ≤ g p-p := by
        refine (card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      rw [sq]
      exact Nat.mul_le_mul h size
    · have e : F p = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨h1,h2⟩ := mem_filter.mp hr
        obtain ⟨_,h3⟩ := mem_Icc.mp h1
        omega
      simp [e]
  calc
    _ ≤ K*(P.biUnion F).card := Nat.mul_le_mul_left _ (card_le_card cover)
    _ ≤ K*∑ p ∈ P, (F p).card := Nat.mul_le_mul_left K card_biUnion_le
    _ = ∑ p ∈ P, K*(F p).card := Finset.mul_sum _ _ _
    _ ≤ _ := sum_le_sum bound

theorem split_primes (h1 : IntervalCount) (h2 : GapMoment) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ, m^30 ≤ n → n < (m+1)^30 →
      ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ 2 ≤ k ∧ k ≤ m^6 ∧ q ≤ m^16 ∧ n = p+q+k := by
  obtain ⟨N,hN⟩ := h1
  obtain ⟨g,hg,J,hJ⟩ := h2
  refine ⟨N+J+2,?_⟩
  intro m lm n ln un
  let A := (Icc 4 (m^16)).filter (fun r => (n-r).Prime)
  have size : m^15 ≤ A.card := hN m (by omega) n ln un
  have sub : A ⊆ Icc 4 (m^16) := filter_subset _ _
  by_contra! fail
  have bad : ∀ r ∈ A, ∀ p : ℕ, p.Prime → p+2 ≤ r → m^6 < r-p := by
    intro r hr p hp le
    have hn := (mem_filter.mp hr).2
    have ru := (mem_Icc.mp (sub hr)).2
    have rn : r ≤ n := ru.trans ((Nat.pow_le_pow_right (by omega : 0 < m)
      (by decide : 16 ≤ 30)).trans ln)
    by_contra! h
    exact fail (n-r) p (r-p) hn hp (by omega) h (by omega) (by omega)
  have cost := bad_charge g hg (m^16) (m^6) A sub bad
  have high := Nat.mul_le_mul_left (m^6) size
  rw [←pow_add] at high
  exact (hJ m (by omega)).not_ge (high.trans cost)


theorem any_sum (n : ℕ) (ln : 2 ≤ n) :
    ∃ t : ℕ, 0 < t ∧ sopfr t = n ∧ t ≤ 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases l : n ≤ 3
    · interval_cases n
      · exact ⟨2,by decide,S_prime Nat.prime_two,by decide⟩
      · exact ⟨3,by decide,S_prime (by decide : Nat.Prime 3),by decide⟩
    obtain ⟨t,ht,st,tu⟩ := ih (n-2) (by omega) (by omega)
    refine ⟨2*t,by omega,?_,?_⟩
    · rw [S_mul (by decide) ht,S_prime Nat.prime_two,st]
      omega
    · calc
        _ ≤ 2*2^(n-2) := Nat.mul_le_mul_left _ tu
        _ = 2^(n-2+1) := by rw [pow_succ,mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem power_box {B n : ℕ} (h : B^30 ≤ n) :
    ∃ m : ℕ, B ≤ m ∧ m^30 ≤ n ∧ n < (m+1)^30 := by
  have basic (a : ℕ) : a ≤ a^30 := by
    by_cases hx : 0 < a
    · exact (pow_one a).symm.le.trans (Nat.pow_le_pow_right hx (by decide))
    · simp [show a = 0 by omega]
  let m := Nat.findGreatest (fun a => a^30 ≤ n) n
  have le := (basic B).trans h
  refine ⟨m,Nat.le_findGreatest le h,Nat.findGreatest_spec (P := fun a => a^30 ≤ n) le h,?_⟩
  by_contra! e
  have : m+1 ≤ m := Nat.le_findGreatest ((basic (m+1)).trans e) e
  omega

theorem build_product {n p q k t m D L : ℕ}
    (hp : p.Prime) (hq : q.Prime) (eq : n = p+q+k)
    (lk : k ≤ m^6) (lq : q ≤ m^16) (ln : m^30 ≤ n)
    (lt : 0 < t) (st : sopfr t = k) (ut : t ≤ D*k^2) (hl : L ≤ m^2) :
    ∃ z : ℕ, 0 < z ∧ sopfr z = n ∧ L*z ≤ D*n^2 := by
  refine ⟨p*q*t,Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) lt,?_,?_⟩
  · rw [S_mul (Nat.mul_pos hp.pos hq.pos) lt,S_mul hp.pos hq.pos,S_prime hp,
      S_prime hq,st,eq]
  · calc
      _ ≤ m^2 * (n*m^16*(D*(m^6)^2)) :=
        Nat.mul_le_mul hl (Nat.mul_le_mul (Nat.mul_le_mul (by omega) lq)
          (ut.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left lk 2))))
      _ = D*n*m^30 := by ring
      _ ≤ D*n*n := Nat.mul_le_mul_left _ ln
      _ = D*n^2 := by ring

theorem quadratic (h1 : IntervalCount) (h2 : GapMoment) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ t : ℕ, 0 < t ∧ sopfr t = n ∧ t ≤ D*n^2 := by
  obtain ⟨N,hN⟩ := split_primes h1 h2
  let D := 2^((N+1)^30)
  refine ⟨D,by unfold D;positivity,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ln
    by_cases large : (N+1)^30 ≤ n
    · obtain ⟨m,lm,lo,hi⟩ := power_box large
      obtain ⟨p,q,k,hp,hq,k2,ku,qu,e⟩ := hN m (by omega) n lo hi
      obtain ⟨t,ht,st,ut⟩ := ih k (by have := hp.pos;omega) k2
      have mp : 0 < m := by omega
      have mp2 : 1 ≤ m^2 := Nat.pow_pos mp
      have form := build_product (D := D) (L := 1) hp hq e ku qu lo ht st ut mp2
      simpa only [one_mul] using form
    · obtain ⟨t,ht,st,tu⟩ := any_sum n ln
      have np : 0 < n := by omega
      have td : t ≤ D := tu.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨t,ht,st,td.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩

theorem product_estimate (h1 : IntervalCount) (h2 : GapMoment) : SplitBound := by
  obtain ⟨D,dp,hD⟩ := quadratic h1 h2
  obtain ⟨N,hN⟩ := split_primes h1 h2
  let B := N+2000*D
  refine ⟨2000*2^(B^30),?_⟩
  intro n ln
  by_cases large : B^30 ≤ n
  · obtain ⟨m,lm,lo,hi⟩ := power_box large
    unfold B at lm
    obtain ⟨p,q,k,hp,hq,k2,ku,qu,e⟩ := hN m (by omega) n lo hi
    obtain ⟨t,ht,st,ut⟩ := hD k k2
    have hl : 2000*D ≤ m^2 := by nlinarith
    obtain ⟨z,hz,sz,uz⟩ := build_product hp hq e ku qu lo ht st ut hl
    have small : 2000*z ≤ n^2 := Nat.le_of_mul_le_mul_left (by
      rw [show D*(2000*z) = 2000*D*z by ring];exact uz) dp
    exact ⟨z,hz,sz,by omega⟩
  · obtain ⟨t,ht,st,tu⟩ := any_sum n ln
    have : t ≤ 2^(B^30) := tu.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨t,ht,st,by omega⟩

theorem of_prime_estimates (h1 : IntervalCount) (h2 : GapMoment) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  of_split (product_estimate h1 h2)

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
#print axioms SharedSums.factor_le_S
#print axioms SharedSums.first_le_S
#print axioms SharedSums.div_pair
#print axioms SharedSums.finite_pairs
#print axioms SharedSums.no_more
#print axioms SharedSums.tail_cost
#print axioms SharedSums.enter
#print axioms SharedSums.step_values
#print axioms SharedSums.prime_tail
#print axioms SharedSums.product_min
#print axioms SharedSums.odd_bound
#print axioms SharedSums.cut_constant
#print axioms SharedSums.odd_prime_step
#print axioms SharedSums.even_return
#print axioms SharedSums.advance
#print axioms SharedSums.some_pair
#print axioms SharedSums.of_cheap
#print axioms SharedSums.cheap_of_split
#print axioms SharedSums.of_split
#print axioms SharedSums.bad_charge
#print axioms SharedSums.split_primes
#print axioms SharedSums.any_sum
#print axioms SharedSums.power_box
#print axioms SharedSums.build_product
#print axioms SharedSums.quadratic
#print axioms SharedSums.product_estimate
#print axioms SharedSums.of_prime_estimates
