import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace OMA.S_oeis_a365059

/-- A008472: the sum of the distinct primes dividing `m`. -/
def sopf (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, p

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ sopf (l.headD 0) ∣ m}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A365059(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a365059

/-!
# On the permutation conjecture for OEIS A365059

Scott R. Shannon, OEIS A365059. The definitions above are from the upstream
statement by Sudharsan Rajendiran. We work with the state D at time i, the sum
of the distinct prime divisors of the current value v. Time i corresponds to
sequence index i+1.

This file verifies the full implication from ThreePrimes, asking only for
L^(1999/1000) increasing triples of prime summands for large odd L. See pages 1–2 of
D. M. Kane, An Asymptotic for the Number of Solutions to Linear Equations in
Prime Numbers from Specified Chebotarev Classes, Theorem 1 (Vinogradov).
The analytic input remains a hypothesis in Lean.
-/

namespace Shannon
open OMA.S_oeis_a365059 Finset

theorem sum_prime {p : ℕ} (hp : p.Prime) : sopf p = p := by
  simp [sopf, hp.primeFactors]

theorem sum_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sopf (p^e) = p := by
  simp [sopf, Nat.primeFactors_pow p he.ne', hp.primeFactors]

theorem sum_coprime {u v : ℕ} (hc : u.Coprime v) :
    sopf (u*v) = sopf u + sopf v := by
  unfold sopf
  rw [hc.primeFactors_mul, sum_union hc.disjoint_primeFactors]

theorem sum_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    sopf (u*v) ≤ sopf u + sopf v := by
  unfold sopf
  rw [Nat.primeFactors_mul hu.ne' hv.ne', ← sum_union_inter]
  omega

theorem sum_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ sopf m := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hm
  exact (Nat.prime_of_mem_primeFactors hp).two_le.trans
    (single_le_sum (f := fun n : ℕ => n) (by intros; omega) hp)

theorem sum_upper (m : ℕ) : sopf m ≤ m ∧
    (2 ≤ m → ¬m.Prime → 2*sopf m ≤ m+4) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 2 ≤ m
    · by_cases hp : m.Prime
      · simp [sum_prime hp, hp]
      obtain ⟨u,v,hu,hv,e⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp hp
      have lu : 2 ≤ u := by
        by_contra! h
        interval_cases u <;> simp at e <;> omega
      have lv : 2 ≤ v := by
        by_contra! h
        interval_cases v <;> simp at e <;> omega
      have h1 : sopf m ≤ u+v := by
        rw [← e]
        exact (sum_mul (by omega) (by omega)).trans (Nat.add_le_add (ih u hu).1 (ih v hv).1)
      have h2 : 2*(u+v) ≤ m+4 := by nlinarith
      have h3 : 4 ≤ m := by nlinarith
      omega
    · interval_cases m <;> simp [sopf]

noncomputable def v (i : ℕ) := (terms i).headD 0
noncomputable def D (i : ℕ) := sopf (v i)

theorem length_terms (i : ℕ) : (terms i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms,ih]

theorem v_eq (i : ℕ) : a (i+1) = v i := by
  unfold a
  rw [Nat.add_sub_cancel, List.getD_reverse (l := terms (i+1)) i
    (by rw [length_terms]; omega), length_terms, show (i+1+1)-1-i=1 by omega]
  cases i <;> rfl

theorem history (i y : ℕ) : y ∈ terms i ↔ ∃ j ≤ i, v j = y := by
  induction i with
  | zero => simp [terms, v, eq_comm]
  | succ i ih =>
    rw [terms, List.mem_cons, ih]
    change y = v (i+1) ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨j,h,e⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases eq_or_lt_of_le h with rfl|h'
      · exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩

theorem valid (i : ℕ) : 2 ≤ v i ∧ 0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ D i ∣ v (i+1) := by
  have step (i : ℕ) (h : 2 ≤ v i) :
      0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ D i ∣ v (i+1) := by
    let m := (terms i).sum + 1
    have hd : 0 < D i := lt_of_lt_of_le (by decide : 0 < 2) (sum_two h)
    have gt : (terms i).sum < D i * m :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left m hd)
    have he : {u : ℕ | 0 < u ∧ u ∉ terms i ∧ D i ∣ u}.Nonempty :=
      ⟨D i*m, by omega, fun h => gt.not_ge (List.le_sum_of_mem h), dvd_mul_right _ _⟩
    exact Nat.sInf_mem he
  induction i with
  | zero => exact ⟨le_rfl, step 0 le_rfl⟩
  | succ i ih =>
    have hl : 2 ≤ v (i+1) := (sum_two ih.1).trans (Nat.le_of_dvd ih.2.1 ih.2.2.2)
    exact ⟨hl,step _ hl⟩

theorem D_two (i : ℕ) : 2 ≤ D i := sum_two (valid i).1

theorem v_injective : Function.Injective v := by
  have ne {i j : ℕ} (h : i < j) (e : v i = v j) : False := by
    cases j with
    | zero => omega
    | succ j =>
      exact (valid j).2.2.1 ((history j _).mpr ⟨i, by omega, e⟩)
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (ne h' h).elim
  · exact h'
  · exact (ne h' h.symm).elim

theorem chosen_le {i y : ℕ} (hy : 0 < y) (hn : y ∉ terms i)
    (hd : D i ∣ y) : v (i+1) ≤ y :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ terms i ∧ D i ∣ u}) ⟨hy, hn, hd⟩

theorem earlier {i y : ℕ} (hy : 0 < y) (h : y < v (i+1)) (hd : D i ∣ y) :
    ∃ j ≤ i, v j = y := by
  rw [← history]
  by_contra hn
  exact h.not_ge (chosen_le hy hn hd)


/-- A multiplication block requires no order of occurrence. -/
def Block (d K : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ K → ∃ i : ℕ, v i = d*j

theorem state_term {i : ℕ} : ∃ j : ℕ, v j = D i := by
  have h := Nat.le_of_dvd (valid i).2.1 (valid i).2.2.2
  rcases h.eq_or_lt with e|e
  · exact ⟨i+1,e.symm⟩
  · obtain ⟨j,_,h⟩ := earlier (by have := D_two i;omega) e (dvd_refl _)
    exact ⟨j,h⟩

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

theorem missing_bound {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (h : ¬∃ i : ℕ, v i = d*t) {i : ℕ} (e : D i = d) : v (i+1) < d*t := by
  have hn : d*t ∉ terms i := fun hh =>
    h (let ⟨j,_,eq⟩ := (history i _).mp hh; ⟨j,eq⟩)
  exact lt_of_le_of_ne (chosen_le (by positivity) hn (e.symm ▸ dvd_mul_right d t))
    (fun eq => h ⟨i+1,eq⟩)

theorem block_of_hits {b d K : ℕ} (hb : 0 < b) (hd : 0 < d)
    (J : Finset ℕ) (hJ : K ≤ J.card)
    (hh : ∀ j ∈ J, ∃ i, v i = b*j ∧ D i = d) :
    Block d K := by
  classical
  intro t ht htK
  by_contra h
  choose! f hf eg using hh
  have hf' : Set.InjOn f J := by
    intro x hx y hy e
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← hf x hx, ← hf y hy, e]
  have hmul (j : ℕ) (hj : j ∈ J) : ∃ k : ℕ, k < t-1 ∧ v (f j+1) = d*(k+1) := by
    have hlt := missing_bound hd ht h (eg j hj)
    have hdv := (valid (f j)).2.2.2
    rw [eg j hj] at hdv
    obtain ⟨k,hk⟩ := hdv
    have vp := (valid (f j)).2.1
    rw [hk] at hlt vp
    have hkt := Nat.lt_of_mul_lt_mul_left hlt
    cases k with
    | zero => simp at vp
    | succ k => exact ⟨k, by omega,hk⟩
  choose! g hg eq using hmul
  have bound : J.card ≤ (range (t-1)).card := by
    apply card_le_card_of_injOn g (fun j hj => mem_range.mpr (hg j hj))
    intro x hx y hy e
    apply hf' hx hy
    apply Nat.succ.inj
    apply v_injective
    rw [eq x hx, eq y hy, e]
  rw [card_range] at bound
  omega

/-- A state with arbitrarily large input terms supplies all its multiples. -/
theorem covers {d : ℕ} (hd : 0 < d)
    (h : ∀ B : ℕ, ∃ i, B < v i ∧ D i = d) (t : ℕ) (ht : 0 < t) :
    ∃ i, v i = d*t := by
  by_contra hmiss
  obtain ⟨N,hN⟩ := escapes (d*t)
  obtain ⟨i,hi,e⟩ := h (terms N).sum
  have hni : N < i := by
    by_contra! le
    exact hi.not_ge (List.le_sum_of_mem ((history N _).mpr ⟨i,le,rfl⟩))
  exact (missing_bound hd ht hmiss e).not_ge (hN (i+1) (by omega)).le

/-- Potential is constant from the lower to the upper end of any sufficiently
large twin prime pair. The factor two distinguishes a prime from a composite. -/
def W (d : ℕ) : ℕ :=
  if d.Prime then 2*(d + (if (d+2).Prime then 2 else 0))^16 else d^16

theorem W_bounds (d : ℕ) : d^16 ≤ W d ∧ W d ≤ 2*(d+2)^16 := by
  have h : d^16 ≤ (d+2)^16 := Nat.pow_le_pow_left (by omega) _
  unfold W
  split_ifs <;> (try simp only [add_zero]) <;> omega

theorem W_prime {p : ℕ} (hp : p.Prime) : 2*p^16 ≤ W p := by
  rw [W, if_pos hp]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)

theorem W_factor {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : p ∣ q) :
    2*p^16 ≤ W q := by
  by_cases h : q=p
  · rw [h]
    exact W_prime hp
  obtain ⟨a, e⟩ := hd
  have ha : 2 ≤ a := by
    by_contra! l
    interval_cases a <;> simp at e <;> omega
  apply le_trans _ (W_bounds q).1
  rw [e,mul_pow]
  have h2 : 2 ≤ a^16 := ha.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 1 ≤ 16))
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

private theorem bernoulli (x u n : ℕ) :
    (x+u)^n * (x+u) ≤ x^n * (x+u) + n*u*(x+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((x+u)^n * (x+u)) * (x+u) := by rw [pow_succ]
      _ ≤ (x^n * (x+u) + n*u*(x+u)^n) * (x+u) :=
        Nat.mul_le_mul_right _ ih
      _ = x^(n+1)*(x+u) + n*u*(x+u)^(n+1) + x^n*(u*(x+u)) := by ring
      _ ≤ x^(n+1)*(x+u) + n*u*(x+u)^(n+1) + (x+u)^n*(u*(x+u)) := by gcongr; omega
      _ = _ := by ring

theorem small_growth {K p : ℕ} (hK : 1 ≤ K) (h : 10000*K < p) :
    100 * (p+K+2)^16 ≤ 101*p^16 := by
  let u := K+2
  have h1 := Nat.mul_le_mul_left 101 (bernoulli p u 16)
  have h2 : 101*16*u ≤ p+u := by dsimp [u]; omega
  have h3 := Nat.mul_le_mul_right ((p+u)^16) h2
  rw [add_assoc p K 2]
  change 100*(p+u)^16 ≤ 101*p^16
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p+u by omega)
  nlinarith only [h1, h3]

theorem composite_fall {K d k : ℕ} (h : 10000*K < d) (hk : 0 < k) (hle : k ≤ K)
    (hn : ¬d.Prime) : W (sopf (d*k)) ≤ W d := by
  have h1 := (sum_upper d).2 (by omega) hn
  have h2 := (sum_mul (show 0 < d by omega) hk).trans (Nat.add_le_add_left (sum_upper k).1 _)
  have h3 : 3*(sopf (d*k)+2) ≤ 2*d := by omega
  have hb := Nat.pow_le_pow_left h3 16
  rw [mul_pow, mul_pow 2] at hb
  exact (W_bounds _).2.trans (le_trans (by omega) (W_bounds _).1)

theorem twin {p : ℕ} (hp : p.Prime) (h : 3 < p) (ht : (p+2).Prime) :
    W (p+2) = W p := by
  have h0 : ¬ 3 ∣ p := fun hd => (Nat.not_prime_of_dvd_of_lt hd (by decide) h) hp
  have h1 : ¬ 3 ∣ p+2 := fun hd => (Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)) ht
  have h2 : 3 ∣ p+2+2 := by omega
  have h3 := Nat.not_prime_of_dvd_of_lt h2 (by decide : 2 ≤ 3) (by omega)
  simp [W, hp, ht, h3]

theorem prime_step {K p k : ℕ} (hp : p.Prime) (h : 10000*K < p) (hk : 0 < k)
    (hle : k ≤ K) : sopf (p*k) = p+sopf k := by
  have hn : ¬p ∣ k := fun hd => (show k < p by omega).not_ge (Nat.le_of_dvd hk hd)
  rw [sum_coprime (hp.coprime_iff_not_dvd.mpr hn), sum_prime hp]

theorem prime_increase {K p k : ℕ} (hp : p.Prime) (h : 10000*K < p)
    (hk : 0 < k) (hle : k ≤ K) (inc : W p < W (sopf (p*k))) :
    3 ≤ k ∧ 100 * (W (sopf (p*k)) - W p) ≤ 2*p^16 := by
  have hh := small_growth (by omega) h
  have hs := prime_step hp h hk hle
  have lo := W_prime hp
  constructor
  · by_contra! l
    interval_cases k
    · simp [sum_prime hp] at inc
    · rw [hs, sum_prime Nat.prime_two] at inc
      by_cases ht : (p+2).Prime
      · rw [twin hp (by omega) ht] at inc
        omega
      · rw [show W (p+2) = (p+2)^16 from by simp [W,ht]] at inc
        have hq : (p+2)^16 ≤ (p+K+2)^16 := Nat.pow_le_pow_left (by omega) _
        omega
  · have hmax : W (sopf (p*k)) ≤ 2 * (p+K+2)^16 := by
      have hsk := (sum_upper k).1
      exact (W_bounds _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    omega


/-- Group nine consecutive multiplier indices. Each group shares an earlier
pair of multipliers t and 3t with opposite parities of the prime sum. -/
def partner (k j : ℕ) : Prop :=
  j = 3*((k-3)/9)+1 ∨ j = 3*(3*((k-3)/9)+1)

theorem find_partner {k : ℕ} (h : 3 ≤ k) :
    ∃ j, partner k j ∧ 0 < j ∧ j ≤ k ∧ sopf j % 2 = 1 := by
  let t := 3*((k-3)/9)+1
  have hp : Nat.Prime 3 := by decide
  have hc : Nat.Coprime 3 t := hp.coprime_iff_not_dvd.mpr (by dsimp [t]; omega)
  have h3 : sopf (3*t) = 3+sopf t := by rw [sum_coprime hc, sum_prime hp]
  by_cases he : sopf t % 2 = 1
  · exact ⟨t,Or.inl rfl,by dsimp [t]; omega,by dsimp [t]; omega,he⟩
  · exact ⟨3*t,Or.inr rfl,by dsimp [t]; omega,by dsimp [t]; omega,by omega⟩

theorem same_partner {j k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : partner k j) (h' : partner l j) (he : k%9 = l%9) : k = l := by
  unfold partner at *
  omega

theorem transfer_loss {K p j r : ℕ} (hp : p.Prime) (h : 10000*K < p)
    (hj : 0 < j) (hle : j ≤ K) (ho : sopf j % 2 = 1)
    (hr : 0 < r) (hpr : p ∣ r) :
    90*p^16 ≤ 100*(W r - W (sopf (p*j))) := by
  have hpp := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hy := prime_step hp h hj hle
  have hc : ¬(p+sopf j).Prime := Nat.not_prime_of_dvd_of_lt
    (by omega : 2 ∣ p+sopf j) le_rfl (by omega)
  rw [hy, show W (p+sopf j) = (p+sopf j)^16 from by simp [W,hc]]
  have hl := W_factor hp hr hpr
  have hu := small_growth (by omega) h
  have hj' := (sum_upper j).1
  have hn : (p+sopf j)^16 ≤ (p+K+2)^16 := Nat.pow_le_pow_left (by omega) _
  omega

noncomputable def mult (i : ℕ) := v (i+1) / D i

theorem mul_mult (i : ℕ) : D i * mult i = v (i+1) :=
  Nat.mul_div_cancel' (valid i).2.2.2

theorem mult_pos (i : ℕ) : 0 < mult i := by
  have h := (valid i).2.1
  rw [← mul_mult] at h
  exact Nat.pos_of_mul_pos_left h

theorem advance (i : ℕ) : D (i+1) = sopf (D i * mult i) := by rw [mul_mult]; rfl

noncomputable def gain (i : ℕ) := W (D (i+1)) - W (D i)
noncomputable def loss (i : ℕ) := W (D i) - W (D (i+1))

/-- A large upward step can be assigned to a downward step within the
same prefix. The slot mult i mod 9 suffices to make this assignment injective. -/
theorem charged {n K i : ℕ} (hm : ∀ u < n, mult u ≤ K) (hi : i < n)
    (hl : 10000*K < D i) (hr : W (D i) < W (D (i+1))) :
    ∃ t j, t < n ∧ 0 < j ∧ j ≤ K ∧ partner (mult i) j ∧
      (D i).Prime ∧ 3 ≤ mult i ∧ v (t+1) = D i*j ∧ 9*gain i ≤ loss t := by
  have hk := mult_pos i
  have hK := hm i hi
  rw [advance] at hr
  have hp : (D i).Prime := by
    by_contra h
    exact hr.not_ge (composite_fall hl hk hK h)
  obtain ⟨hk3, hgi⟩ := prime_increase hp hl hk hK hr
  obtain ⟨j, hj, hjp, hjl, hjo⟩ := find_partner hk3
  have hD := D_two i
  have hjv : D i*j ≤ v (i+1) := (Nat.mul_le_mul_left _ hjl).trans_eq (mul_mult i)
  have hpre : ∃ t < n, v (t+1) = D i*j := by
    rcases hjv.eq_or_lt with e|e
    · exact ⟨i,hi,e.symm⟩
    obtain ⟨t, htn, he⟩ :=
      earlier (show 0 < D i*j by positivity) e (dvd_mul_right _ _)
    cases t with
    | zero =>
      have hz : v 0 = 2 := rfl
      have hle := Nat.le_mul_of_pos_right (D i) hjp
      omega
    | succ t => exact ⟨t, by omega, he⟩
  obtain ⟨t, ht, he⟩ := hpre
  have hpv : D i ∣ D t * mult t := by rw [mul_mult, he]; exact dvd_mul_right _ _
  have hpt : D i ∣ D t := (hp.dvd_mul.mp hpv).resolve_right
     (fun hd => (Nat.le_of_dvd (mult_pos t) hd).not_gt (by have := hm t ht; omega))
  have hd := transfer_loss hp hl hjp (hjl.trans hK) hjo
    (by have := D_two t; omega : 0 < D t) hpt
  refine ⟨t,j,ht,hjp,hjl.trans hK,hj,hp,hk3,he,?_⟩
  have ht' : D (t+1) = sopf (D i*j) := congrArg sopf he
  unfold gain loss
  rw [advance i, ht']
  omega

theorem high_cost {n K : ℕ} (hm : ∀ i < n, mult i ≤ K) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n ∧ 10000*K < D i ∧ W (D i) < W (D (i+1))) :
    ∑ i ∈ I, gain i ≤ ∑ i ∈ range n, loss i := by
  classical
  choose! t j ht hpj hkj hb hp hk he hcost using
    fun i (hi : i ∈ I) => charged hm (hI i hi).1 (hI i hi).2.1 (hI i hi).2.2
  let f := fun i => (t i, mult i % 9)
  have hf : Set.InjOn f I := by
    intro x hx y hy h
    have h1 : t x = t y := congrArg Prod.fst h
    have h2 : mult x % 9 = mult y % 9 := congrArg Prod.snd h
    have e : D x * j x = D y * j y := by rw [← he x hx, ← he y hy, h1]
    have hd : D x ∣ D y * j y := by rw [← e]; exact dvd_mul_right _ _
    have hn : ¬D x ∣ j y := fun h' =>
      (Nat.le_of_dvd (hpj y hy) h').not_gt
        (by have := (hI x hx).2.1; have := hkj y hy; omega)
    have ed : D x = D y := ((hp y hy).eq_one_or_self_of_dvd _
      (((hp x hx).dvd_mul.mp hd).resolve_right hn)).resolve_left (hp x hx).ne_one
    have ej : j x = j y := Nat.eq_of_mul_eq_mul_left (hp y hy).pos (ed ▸ e)
    have em := same_partner (hk x hx) (hk y hy) (hb x hx)
      (by rw [ej]; exact hb y hy) h2
    apply Nat.succ.inj
    apply v_injective
    rw [← mul_mult, ← mul_mult, ed, em]
  have hsub : I.image f ⊆ range n ×ˢ range 9 := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (ht i hi),mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9)
  calc
    _ = ∑ i ∈ I, 9*gain i := mul_sum _ _ _
    _ ≤ ∑ i ∈ I, loss (t i) := sum_le_sum hcost
    _ = ∑ z ∈ I.image f, loss z.1 := by rw [sum_image hf]
    _ ≤ ∑ z ∈ range n ×ˢ range 9, loss z.1 := sum_le_sum_of_subset hsub
    _ = _ := by rw [sum_product]; simp [mul_sum]


theorem low_cost {n K : ℕ} (_hK : 0 < K) (hm : ∀ i < n, mult i ≤ K)
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n ∧ D i ≤ 10000*K) :
    ∑ i ∈ I, gain i ≤ (10000*(2*10003^16))*K^18 := by
  have hc : I.card ≤ 10000*K^2 := by
    rw [← card_range (10000*K^2)]
    apply card_le_card_of_injOn (fun i => v (i+1) - 1)
    · intro i hi
      have hl := Nat.mul_le_mul (hI i hi).2 (hm i (hI i hi).1)
      rw [mul_mult, mul_assoc, ← sq] at hl
      have hv := (valid i).2.1
      exact mem_range.mpr (show v (i+1)-1 < 10000*K^2 by omega)
    · intro x _ y _ e
      have hx := (valid x).2.1
      have hy := (valid y).2.1
      change v (x+1)-1 = v (y+1)-1 at e
      have ev : v (x+1) = v (y+1) := by omega
      exact Nat.succ.inj (v_injective ev)
  have hg (i : ℕ) (hi : i ∈ I) : gain i ≤ 2*(10003*K)^16 := by
    have hD := D_two i
    have h1 := sum_mul (show 0 < D i by omega) (mult_pos i)
    have h2 := (sum_upper (D i)).1
    have h3 := (sum_upper (mult i)).1
    have h4 := hI i hi
    have h5 := hm i h4.1
    have h6 : D (i+1) + 2 ≤ 10003*K := by rw [advance]; omega
    exact (Nat.sub_le _ _).trans ((W_bounds _).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 _)))
  calc
    _ ≤ ∑ _i ∈ I, 2*(10003*K)^16 := sum_le_sum hg
    _ = I.card * (2*(10003*K)^16) := by simp
    _ ≤ (10000*K^2) * (2*(10003*K)^16) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem ledger (n : ℕ) :
    W (D n) + ∑ i ∈ range n, loss i = W (D 0) + ∑ i ∈ range n, gain i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h : W (D (n+1)) + loss n = W (D n) + gain n := by unfold gain loss; omega
    omega

/-- Uniform state bound before the first multiplier greater than K. -/
theorem state_bound {n K : ℕ} (hK : 0 < K) (hm : ∀ i < n, mult i ≤ K) :
    (D n)^16 ≤ (W (D 0) + 10000*(2*10003^16))*K^18 := by
  classical
  let I := (range n).filter (fun i => D i ≤ 10000*K)
  let J := (range n).filter (fun i => 10000*K < D i ∧ W (D i) < W (D (i+1)))
  have hI := low_cost hK hm I
    (fun _ hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have hJ := high_cost hm J
    (fun _ hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have hs : ∑ i ∈ range n, gain i ≤ (∑ i ∈ I, gain i) + ∑ i ∈ J, gain i := by
    unfold I J
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold gain
    split_ifs <;> omega
  have h0 := Nat.le_mul_of_pos_right (W (D 0)) (show 0 < K^18 by positivity)
  have he := ledger n
  have hd := (W_bounds (D n)).1
  rw [add_mul]
  omega

theorem first_block {K : ℕ} (hK : 0 < K) :
    ∃ d, 2 ≤ d ∧ d^16 ≤ (W (D 0) + 10000*(2*10003^16))*K^18 ∧ Block d K := by
  classical
  let B := (W (D 0) + 10000*(2*10003^16))*K^18
  have he : ∃ n, K < mult n := by
    by_contra! he
    obtain ⟨N,hN⟩ := escapes (B*K)
    have hpow : D N ≤ (D N)^16 := by
      simpa using Nat.pow_le_pow_right (by have := D_two N; omega : 0 < D N)
        (by decide : 1 ≤ 16)
    have hcap : D N ≤ B := hpow.trans (state_bound hK fun i _ => he i)
    have hle := Nat.mul_le_mul hcap (he N)
    rw [mul_mult] at hle
    exact (hN (N+1) (by omega)).not_ge hle
  let n := Nat.find he
  have hn : K < mult n := Nat.find_spec he
  have hm : ∀ i < n, mult i ≤ K := fun i hi => le_of_not_gt (Nat.find_min he hi)
  refine ⟨D n, D_two n, state_bound hK hm, ?_⟩
  intro j hj hle
  have hd : 0 < D n := by have := D_two n; omega
  have hlt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hle hn) hd
  rw [mul_mult] at hlt
  obtain ⟨i,_,e⟩ := earlier (show 0 < D n * j by positivity) hlt (dvd_mul_right _ _)
  exact ⟨i,e⟩
/-- A short interval of attainable offsets. The factors are obtained as
m-r and m+r, with the parity of r adjustable. -/
theorem square_shift {X A w Q : ℕ} (hX : 10000000 ≤ X)
    (hw : 0 < w) (hwQ : w ≤ Q) (hq : Q < 4*w) (ha : A ≤ X^Q) :
    ∃ L, X^w ≤ 2*L ∧ L ≤ X^w ∧ L%2 = 1 ∧ sopf (A+L) ≤ X^(Q/2+1) := by
  let Y := X^w
  let T := A+Y
  let m := T.sqrt + 1
  let z := m^2 - T
  let r := z.sqrt
  have hx : 0 < X := by omega
  have hY : 16 ≤ Y := by
    have h : X ≤ Y := by simpa [Y] using Nat.pow_le_pow_right hx hw
    omega
  have hT : T ≤ 2 * X^Q := by
    have h := Nat.pow_le_pow_right hx hwQ
    dsimp [T,Y]
    omega
  have hs : T < m^2 := Nat.lt_succ_sqrt' T
  have hsz : m^2 = T+z := by unfold z; omega
  have hz : z ≤ 2*m := by
    have h := Nat.sqrt_le' T
    unfold z m
    have : (T.sqrt+1)^2 ≤ T + 2*(T.sqrt+1) := by nlinarith
    omega
  have hm : m^2 ≤ 4*T := by
    have ht : 1 ≤ T := by dsimp [T]; omega
    have h := Nat.sqrt_le' T
    have h' : T.sqrt ≤ T := Nat.sqrt_le_self T
    unfold m
    nlinarith
  have hr := Nat.sqrt_le' z
  have hr1 := Nat.lt_succ_sqrt' z
  change r^2 ≤ z at hr
  change z < (r+1)^2 at hr1
  have hsmall : 16*r ≤ Y := by
    have h4 : (16*r)^4 ≤ Y^4 := by
      have hle := Nat.pow_le_pow_left (hr.trans hz) 2
      calc
        _ = 16^4 * (r^2)^2 := by ring
        _ ≤ 16^4 * (2*m)^2 := Nat.mul_le_mul_left _ hle
        _ = 262144*m^2 := by ring
        _ ≤ 10000000*X^Q := by omega
        _ ≤ X*X^Q := Nat.mul_le_mul_right _ hX
        _ = X^(Q+1) := (pow_succ' _ _).symm
        _ ≤ X^(w*4) := Nat.pow_le_pow_right hx (by omega)
        _ = Y^4 := by rw [pow_mul]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  have hpar : ∃ u : ℕ, z ≤ u^2 ∧ u^2 ≤ z + 4*r+4 ∧ (Y+z-u^2)%2=1 := by
    have e1 : (r+1)^2 = r^2+2*r+1 := by ring
    have e2 : (r+2)^2 = r^2+4*r+4 := by ring
    by_cases he : (Y+z-(r+1)^2)%2=1
    · exact ⟨r+1,by omega,by omega,he⟩
    · exact ⟨r+2,by omega,by omega,by omega⟩
  obtain ⟨u,hu,hu',he⟩ := hpar
  let L := Y+z-u^2
  have hl : Y ≤ 2*L := by unfold L; omega
  have heq : m^2 = A+L+u^2 := by dsimp [T] at hsz; dsimp [L]; omega
  have hu0 : u < m := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    omega
  have hprod : A+L = (m-u)*(m+u) := by
    rw [Nat.sub_mul]
    have e : m*(m+u) = A+L+u*(m+u) := by nlinarith
    omega
  refine ⟨L,hl,show L ≤ Y by dsimp [L]; omega,he,?_⟩
  rw [hprod]
  have hv := sum_mul (show 0 < m-u by omega) (show 0 < m+u by omega)
  have hb : 2*m ≤ X^(Q/2+1) := by
    have hpow : (2*m)^2 ≤ (X^(Q/2+1))^2 := by
      calc
        _ = 4*m^2 := by ring
        _ ≤ 10000000*X^Q := by omega
        _ ≤ X*X^Q := Nat.mul_le_mul_right _ hX
        _ = X^(Q+1) := (pow_succ' _ _).symm
        _ ≤ X^((Q/2+1)*2) := Nat.pow_le_pow_right hx (by omega)
        _ = _ := pow_mul _ _ _
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow
  have h1 := (sum_upper (m-u)).1
  have h2 := (sum_upper (m+u)).1
  omega


/-- The analytic input for one scale. The exponent w ranges over a fixed
finite set in the proof. Section 3 of the manuscript obtains this by counting
products of three distinct primes outside the support of d. -/
def Supply (X : ℕ) : Prop :=
  ∀ w : ℕ, 20 ≤ w → w ≤ 200 →
    ∀ d : ℕ, 0 < d → d ≤ X^700 →
      ∀ L : ℕ, X^w ≤ 10*L → L ≤ X^w → L%2=1 →
        ∃ J : Finset ℕ, X^(2*w-1) ≤ J.card ∧
          ∀ j ∈ J, 0 < j ∧ j ≤ X^(3*w) ∧ sopf (d*j) = sopf d + L

def Stage (X P Q : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ X^700 ∧ sopf d ≤ X^Q ∧ Block d (X^P)

theorem stage_step {X P Q w : ℕ} (hX : 10000000 ≤ X) (hs : Supply X)
    (hi : Stage X P Q) (hw : 20 ≤ w) (hx : w ≤ 200) (ht : 3*w ≤ P)
    (hwQ : w ≤ Q) (hq : Q < 4*w) (hQ : Q < 700) :
    Stage X (2*w-1) (Q/2+1) := by
  obtain ⟨d,hd,hb,ha,bl⟩ := hi
  have pos : 0 < X := by omega
  obtain ⟨L,hl,hl',ho,hnew⟩ := square_shift hX (by omega) hwQ hq ha
  obtain ⟨J,hJ,hits⟩ := hs w hw hx d hd hb L (by omega) hl' ho
  have hL : 0 < L := by omega
  have hcap : sopf d + L ≤ X^700 := by
    calc
      _ ≤ X^Q + X^Q := Nat.add_le_add ha (hl'.trans (Nat.pow_le_pow_right pos hwQ))
      _ ≤ X*X^Q := by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)
      _ = X^(Q+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right pos hQ
  refine ⟨sopf d + L,by omega,hcap,hnew,block_of_hits hd (by omega) J hJ ?_⟩
  intro j hj
  obtain ⟨hj0,hj1,hj2⟩ := hits j hj
  obtain ⟨i,hi⟩ := bl j hj0 (hj1.trans (Nat.pow_le_pow_right pos ht))
  exact ⟨i,hi,(congrArg sopf hi).trans hj2⟩

theorem five_steps {X : ℕ} (hX : 10000000 ≤ X) (hs : Supply X)
    (h : Stage X 600 676) : Stage X 75 23 := by
  have a := stage_step (w := 200) hX hs h (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have b := stage_step (w := 133) hX hs a (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have c := stage_step (w := 88) hX hs b (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have e := stage_step (w := 58) hX hs c (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact stage_step (w := 38) hX hs e (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


/-- A single sparsely occupied prime-sum level is sufficient once its
multipliers range far enough. -/
theorem supply_state {X w d L : ℕ} (hX : 0 < X) (hs : Supply X)
    (hw : 20 ≤ w) (hx : w ≤ 200) (hd : 0 < d) (hc : d ≤ X^700)
    (hl : X^w ≤ 10*L) (hu : L ≤ X^w) (ho : L%2=1)
    (b : Block d (X^(3*w))) : ∃ i, v i = sopf d + L := by
  obtain ⟨J,hJ,hits⟩ := hs w hw hx d hd hc L hl hu ho
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hJ)
  obtain ⟨hj0,hj1,hj2⟩ := hits j hj
  obtain ⟨i,hi⟩ := b j hj0 hj1
  have h : D i = sopf d + L := (congrArg sopf hi).trans hj2
  exact h ▸ state_term (i := i)

/-- The only arithmetic needed for the terminal choice of parity. -/
theorem powers_parity (A : ℕ) :
    ∃ p : ℕ, (p=2 ∨ p=3) ∧ ∀ e : ℕ, 0 < e → (p^e)%2 ≠ A%2 := by
  by_cases h : A%2 = 0
  · refine ⟨3, Or.inr rfl, ?_⟩
    intro e _
    have he : (3^e)%2 = 1 := by
      rw [Nat.pow_mod 3]
      norm_num
    omega
  · refine ⟨2, Or.inl rfl, ?_⟩
    intro e he
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 he.ne')]
    omega

theorem small_return {X : ℕ} (hX : 10000000 ≤ X) (hs : Supply X)
    (h : Stage X 75 23) : ∃ i, X < v i ∧ (D i = 2 ∨ D i = 3) := by
  obtain ⟨d,hd,hb,ha,bl⟩ := h
  obtain ⟨p,hp,hpar⟩ := powers_parity (sopf d)
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hx : 0 < X := by omega
  let Y := X^25
  let e := Nat.log p Y
  have hY : 10*X^23 ≤ Y := by
    have hu : 10 ≤ X^2 := by nlinarith
    calc
      _ ≤ X^2*X^23 := Nat.mul_le_mul_right _ hu
      _ = Y := (pow_add X 2 23).symm
  have h1 : X ≤ X^23 := by
    simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 23)
  have h2 : 0 < e := Nat.le_log_of_pow_le pp.one_lt (by rw [pow_one];omega)
  have h3 : p^e ≤ Y := Nat.pow_log_le_self p (by omega)
  have h4 : Y < p^e*p := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self pp.one_lt _
  have h5 : Y < 3*p^e := by
    have ht : p ≤ 3 := by omega
    nlinarith
  have hpw := hpar e h2
  let L := p^e - sopf d
  have hL : Y ≤ 10*L := by dsimp [L]; omega
  have hu : L ≤ Y := by dsimp [L]; omega
  have ho : L%2=1 := by dsimp [L]; omega
  obtain ⟨i,hi⟩ := supply_state (w := 25) hx hs (by decide) (by decide) hd hb hL hu ho bl
  have he : v i = p^e := by dsimp [L] at hi; omega
  refine ⟨i,by omega,?_⟩
  unfold D
  rw [he, sum_prime_power pp h2]
  exact hp


/-- Infinitely many large inputs to state two or three force one fixed
state to supply every multiple. -/
theorem recurrent_small
    (hr : ∀ B : ℕ, ∃ i, B < v i ∧ (D i = 2 ∨ D i = 3)) :
    ∃ p : ℕ, (p=2 ∨ p=3) ∧ ∀ t : ℕ, 0 < t → ∃ i, v i = p*t := by
  by_cases h : ∀ B : ℕ, ∃ i, B < v i ∧ D i = 2
  · exact ⟨2,Or.inl rfl,covers (by decide) h⟩
  push Not at h
  obtain ⟨N,hN⟩ := h
  refine ⟨3,Or.inr rfl,covers (by decide) ?_⟩
  intro B
  obtain ⟨i,hi,he⟩ := hr (N+B)
  exact ⟨i,by omega,he.resolve_left (hN i (by omega))⟩

/-- Multiply by 5 only if it is necessary for the odd offset. -/
theorem parity_choice {p : ℕ} (hp : p=2 ∨ p=3) (Y : ℕ) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ 15 ∧ p ∣ d ∧ sopf d % 2 ≠ Y % 2 := by
  by_cases h : sopf p % 2 = Y%2
  · have hc : Nat.Coprime p 5 := by rcases hp with rfl|rfl <;> decide
    refine ⟨p*5,by omega,by omega,dvd_mul_right _ _,?_⟩
    rw [sum_coprime hc, sum_prime (by decide : Nat.Prime 5)]
    omega
  · exact ⟨p,by omega,by omega,dvd_refl p,h⟩

theorem all_prime_states {C p : ℕ} (hs : ∀ X ≥ C, Supply X)
    (hp : p=2 ∨ p=3) (hall : ∀ t : ℕ, 0 < t → ∃ i, v i = p*t)
    {q : ℕ} (hq : q.Prime) (B : ℕ) : ∃ i, B < v i ∧ D i = q := by
  let e := B+C+100
  let X := q^e
  have hl : e < X := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hq.two_le e)
  have hx : 0 < X := by omega
  have hxy : X ≤ X^25 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 25)
  obtain ⟨d,hd,h15,hpd,hpar⟩ := parity_choice hp (X^25)
  have hc : d ≤ X^700 := by
    have hx' : X ≤ X^700 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 700)
    dsimp [e] at hl
    omega
  have hu := (sum_upper d).1
  have he : B+C+100 < X := hl
  have b : Block d (X^(3*25)) := by
    obtain ⟨j,hj⟩ := hpd
    have hjp : 0 < j := Nat.pos_of_mul_pos_left (show 0 < p*j by omega)
    intro t ht _
    rw [hj, mul_assoc]
    exact hall _ (by positivity)
  let L := X^25 - sopf d
  have hL : X^25 ≤ 10*L := by unfold L; omega
  have hL' : L ≤ X^25 := Nat.sub_le _ _
  have ho : L%2=1 := by unfold L; omega
  obtain ⟨i,hi⟩ := supply_state hx (hs X (by omega)) (by decide) (by decide)
    (by omega) hc hL hL' ho b
  have hv : v i = X^25 := by dsimp [L] at hi; omega
  refine ⟨i,by omega,?_⟩
  rw [D, hv]
  unfold X
  rw [← pow_mul]
  exact sum_prime_power hq (by unfold e; positivity)

theorem conclude {C : ℕ} (hs : ∀ X ≥ C, Supply X)
    (hr : ∀ B : ℕ, ∃ i, B < v i ∧ (D i = 2 ∨ D i = 3)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  obtain ⟨p,hp,hall⟩ := recurrent_small hr
  refine ⟨?_,?_,?_⟩
  · rintro (_|n) hn
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    change 2 ≤ a (n+1)
    rw [v_eq]
    exact (valid n).1
  · rintro (_|n) hn (_|m) hm e
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hm)
    · rw [v_eq,v_eq] at e
      exact congrArg Nat.succ (v_injective e)
  · intro m hm
    change 2 ≤ m at hm
    obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (show 0 < q*t by omega)
    obtain ⟨i,hi⟩ := covers hq.pos (all_prime_states hs hp hall hq) t ht0
    exact ⟨i+1, Nat.succ_pos i, (v_eq i).trans (hi.trans ht.symm)⟩

theorem initial {X : ℕ} (hx : 0 < X)
    (hbig : W (D 0) + 10000*(2*10003^16) ≤ X) :
    Stage X 600 676 := by
  obtain ⟨d,hd,he,b⟩ := first_block (show 0 < X^600 by positivity)
  have hx' : d^16 ≤ (X^676)^16 := by
    calc
      _ ≤ X * (X^600)^18 := he.trans (Nat.mul_le_mul_right _ hbig)
      _ = X^(600*18+1) := by rw [pow_succ' X (600*18),pow_mul]
      _ ≤ X^(676*16) := Nat.pow_le_pow_right hx (by decide)
      _ = _ := pow_mul _ _ _
  have hd' := le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity) hx'
  exact ⟨d,by omega,hd'.trans (Nat.pow_le_pow_right hx (by decide)),(sum_upper d).1.trans hd',b⟩

theorem from_supply (hs : ∃ C : ℕ, ∀ X ≥ C, Supply X) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  obtain ⟨C,h⟩ := hs
  apply conclude h
  intro B
  have pick (c : ℕ) : ∃ X : ℕ, C ≤ X ∧ B ≤ X ∧ 10000000 ≤ X ∧ c ≤ X :=
    ⟨C+B+10000000+c, by omega,by omega,by omega,by omega⟩
  obtain ⟨X,hC,hB,hx,hcap⟩ := pick (W (D 0) + 10000*(2*10003^16))
  have hsup := h X hC
  have hstart : Stage X 600 676 := initial (by omega) hcap
  obtain ⟨i,hi,e⟩ := small_return hx hsup (five_steps hx hsup hstart)
  exact ⟨i, lt_of_le_of_lt hB hi, e⟩
/-- A weak quantitative instance of the classical three-primes theorem.
Equivalently one asks for at least L^(2-1/1000) strictly increasing triples.
The statement mentions neither the sequence nor prime-factor sums. -/
def ThreePrimes : Prop :=
  ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L%2=1 →
    ∃ T : Finset (ℕ × ℕ × ℕ), L^1999 ≤ T.card^1000 ∧
      ∀ z ∈ T, z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
        z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.1 + z.2.1 + z.2.2 = L

theorem triple_scale {L X w c : ℕ} (hX : 10000000 ≤ X)
    (hw : 20 ≤ w) (hw' : w ≤ 200) (hL : X^w ≤ 10*L) (hc : L^1999 ≤ c^1000) :
    2*X^(2*w-1) ≤ c := by
  have hx : 0 < X := by omega
  have h1 : 10^1999 * 2^1000 ≤ X^500 := by
    calc
      _ ≤ 10^(2*1000) * 2^1000 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide))
      _ = ((10^2 * 2)^2)^500 := by
        rw [pow_mul 10 2 1000, ← mul_pow, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num; omega) 500
  apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) (Nat.zero_le c)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 10^1999 by positivity)
  calc
    _ = 10^1999*2^1000*X^((2*w-1)*1000) := by
      rw [mul_pow 2, ← pow_mul, mul_assoc]
    _ ≤ X^500 * X^((2*w-1)*1000) := Nat.mul_le_mul_right _ h1
    _ = X^(500 + (2*w-1)*1000) := (pow_add _ _ _).symm
    _ ≤ X^(w*1999) := Nat.pow_le_pow_right hx (by omega)
    _ = (X^w)^1999 := pow_mul _ _ _
    _ ≤ (10*L)^1999 := Nat.pow_le_pow_left hL _
    _ = 10^1999*L^1999 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hc

theorem prime_support {d X : ℕ} (hd : 0 < d) (h : d ≤ X^700) :
    d.primeFactors.card ≤ X*700 := by
  have he : 2^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    simpa using prod_le_prod' (s := d.primeFactors) (f := fun _ => 2)
       (g := fun p => p) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  have hb := he.trans ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans h)
  have hh := hb.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := X)).le 700)
  rw [← pow_mul] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

private theorem first_le {p q r a b c : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (he : p*(q*r) = a*(b*c)) : a ≤ p := by
  have h : p ∣ a*(b*c) := he ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp h with h|h
  · have := (ha.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    omega
  rcases hp.dvd_mul.mp h with h|h
  · have := (hb.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    omega
  · have := (hc.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
    omega

private theorem second_le {q r b c : ℕ} (hq : q.Prime)
    (hb : b.Prime) (hc : c.Prime) (hbc : b < c) (he : q*r = b*c) : b ≤ q := by
  have h : q ∣ b*c := he ▸ dvd_mul_right _ _
  rcases hq.dvd_mul.mp h with h|h
  · have := (hb.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
    omega
  · have := (hc.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
    omega

theorem sorted_inj {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hpq : p < q) (hqr : q < r) (hab : a < b) (hbc : b < c)
    (he : p*(q*r) = a*(b*c)) : (p,q,r) = (a,b,c) := by
  have e := le_antisymm (first_le ha hp hq hr hpq hqr he.symm)
    (first_le hp ha hb hc hab hbc he)
  subst a
  have e2 := Nat.eq_of_mul_eq_mul_left hp.pos he
  have e3 := le_antisymm (second_le hb hq hr hqr e2.symm)
    (second_le hq hb hc hbc e2)
  subst b
  have e4 := Nat.eq_of_mul_eq_mul_left hq.pos e2
  rw [e4]


/-- Remove every triple meeting the forbidden prime support. Each prime in
each position costs at most L+1 triples. -/
theorem remove_support {d L : ℕ} (hd : 0 < d) (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ z ∈ T, z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
        z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.1 + z.2.1 + z.2.2 = L) :
    ∃ J : Finset ℕ, T.card ≤ J.card + 3*(d.primeFactors.card*(L+1)) ∧
        ∀ j ∈ J, 0 < j ∧ j ≤ L^3 ∧ sopf (d*j) = sopf d + L := by
  let R := d.primeFactors ×ˢ range (L+1)
  let U := R.image (fun z => (z.1,z.2,L-z.1-z.2)) ∪
           R.image (fun z => (z.2,z.1,L-z.1-z.2)) ∪
           R.image (fun z => (z.2,L-z.1-z.2,z.1))
  have hu : U.card ≤ 3*(d.primeFactors.card*(L+1)) := by
    have he : R.card = d.primeFactors.card*(L+1) := by unfold R; rw [card_product,card_range]
    unfold U
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le).trans
    omega
  let f := fun z : ℕ × ℕ × ℕ => z.1*(z.2.1*z.2.2)
  have hf : Set.InjOn f (T \ U : Finset (ℕ × ℕ × ℕ)) := by
    rintro ⟨p,q,r⟩ hx ⟨a,b,c⟩ hy he
    obtain ⟨hp,hq,hr,hpq,hqr,_⟩ := hT _ (mem_sdiff.mp hx).1
    obtain ⟨ha,hb,hc,hab,hbc,_⟩ := hT _ (mem_sdiff.mp hy).1
    exact sorted_inj hp hq hr ha hb hc hpq hqr hab hbc he
  refine ⟨(T \ U).image f, ?_, ?_⟩
  · rw [card_image_of_injOn hf]
    have hc := card_le_card (show T ⊆ (T \ U) ∪ U by
      intro z hz
      by_cases h : z ∈ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩))
    exact (hc.trans (card_union_le _ _)).trans (Nat.add_le_add_left hu _)
  intro j hj
  obtain ⟨⟨p,q,r⟩, hz, rfl⟩ := mem_image.mp hj
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
  obtain ⟨hp,hq,hr,hpq,hqr,hs⟩ := hT _ ht
  change p.Prime at hp
  change q.Prime at hq
  change r.Prime at hr
  change p < q at hpq
  change q < r at hqr
  change p+q+r = L at hs
  have hpc : ¬p ∣ d := by
    intro h
    have hh : (p,q) ∈ R := mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩,mem_range.mpr (by change q < L+1; omega)⟩
    apply hn
    refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(p,q),hh,?_⟩))
    change (p,q,L-p-q)=(p,q,r)
    rw [show L-p-q=r by omega]
  have hqc : ¬q ∣ d := by
    intro h
    have hh : (q,p) ∈ R := mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,h,hd.ne'⟩,mem_range.mpr (by change p < L+1; omega)⟩
    apply hn
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(q,p),hh,?_⟩))
    change (p,q,L-q-p)=(p,q,r)
    rw [show L-q-p=r by omega]
  have hrc : ¬r ∣ d := by
    intro h
    have hh : (r,p) ∈ R := mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,h,hd.ne'⟩,mem_range.mpr (by change p < L+1; omega)⟩
    apply hn
    refine mem_union_right _ (mem_image.mpr ⟨(r,p),hh,?_⟩)
    change (p,L-r-p,r)=(p,q,r)
    rw [show L-r-p=q by omega]
  change 0 < p*(q*r) ∧ p*(q*r) ≤ L^3 ∧ sopf (d*(p*(q*r))) = sopf d + L
  refine ⟨Nat.mul_pos hp.pos (Nat.mul_pos hq.pos hr.pos), ?_, ?_⟩
  · rw [show L^3 = L*(L*L) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have hc := ((hp.coprime_iff_not_dvd.mpr hpc).symm).mul_right
    (((hq.coprime_iff_not_dvd.mpr hqc).symm).mul_right (hr.coprime_iff_not_dvd.mpr hrc).symm)
  have h1 := Nat.coprime_primes hp hq |>.mpr hpq.ne
  have h2 := Nat.coprime_primes hp hr |>.mpr (by omega)
  have h3 := Nat.coprime_primes hq hr |>.mpr hqr.ne
  rw [sum_coprime hc, sum_coprime (h1.mul_right h2), sum_coprime h3,
    sum_prime hp, sum_prime hq, sum_prime hr]
  omega

theorem supply_from_three (h : ThreePrimes) : ∃ C : ℕ, ∀ X ≥ C, Supply X := by
  obtain ⟨N,hN⟩ := h
  refine ⟨10000000+N,?_⟩
  intro X hX w hw hw' d hd hd' L hL hL' ho
  have hx : 0 < X := by omega
  have h1 : X ≤ X^w := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ w by omega)
  have h2 : 10*X ≤ X^w := by
    calc
      _ ≤ X*X := Nat.mul_le_mul_right X (by omega)
      _ = X^2 := (sq X).symm
      _ ≤ _ := Nat.pow_le_pow_right hx (by omega)
  obtain ⟨T,hc,ht⟩ := hN L (by omega) ho
  have hct := triple_scale (by omega) hw hw' hL hc
  obtain ⟨J,hJ,hj⟩ := remove_support hd T ht
  have herr : 3*(d.primeFactors.card*(L+1)) ≤ X^(2*w-1) := by
    calc
      _ ≤ 3*((X*700)*(2*X^w)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (prime_support hd hd') (by omega))
      _ = 4200*X*X^w := by ring
      _ ≤ X*X*X^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = X^(2+w) := by rw [pow_add,sq]
      _ ≤ _ := Nat.pow_le_pow_right hx (by omega)
  refine ⟨J,by omega,?_⟩
  intro j hmem
  obtain ⟨h1,h2,h3⟩ := hj j hmem
  refine ⟨h1,h2.trans ?_,h3⟩
  rw [mul_comm 3 w, pow_mul]
  exact Nat.pow_le_pow_left hL' 3

/-- Exact A365059 permutation conclusion from a quantitative ternary Goldbach bound. -/
theorem from_vinogradov (h : ThreePrimes) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} :=
  from_supply (supply_from_three h)

end Shannon

#print axioms Shannon.sum_coprime
#print axioms Shannon.sum_upper
#print axioms Shannon.v_eq
#print axioms Shannon.valid
#print axioms Shannon.v_injective
#print axioms Shannon.earlier
#print axioms Shannon.state_term
#print axioms Shannon.escapes
#print axioms Shannon.block_of_hits
#print axioms Shannon.covers
#print axioms Shannon.W_bounds
#print axioms Shannon.W_prime
#print axioms Shannon.W_factor
#print axioms Shannon.small_growth
#print axioms Shannon.composite_fall
#print axioms Shannon.twin
#print axioms Shannon.prime_step
#print axioms Shannon.prime_increase
#print axioms Shannon.find_partner
#print axioms Shannon.same_partner
#print axioms Shannon.transfer_loss
#print axioms Shannon.charged
#print axioms Shannon.high_cost
#print axioms Shannon.ledger
#print axioms Shannon.low_cost
#print axioms Shannon.state_bound
#print axioms Shannon.first_block
#print axioms Shannon.square_shift
#print axioms Shannon.stage_step
#print axioms Shannon.five_steps
#print axioms Shannon.supply_state
#print axioms Shannon.powers_parity
#print axioms Shannon.small_return
#print axioms Shannon.recurrent_small
#print axioms Shannon.parity_choice
#print axioms Shannon.all_prime_states
#print axioms Shannon.conclude
#print axioms Shannon.initial
#print axioms Shannon.from_supply
#print axioms Shannon.triple_scale
#print axioms Shannon.prime_support
#print axioms Shannon.sorted_inj
#print axioms Shannon.remove_support
#print axioms Shannon.supply_from_three
#print axioms Shannon.from_vinogradov
