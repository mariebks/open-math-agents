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


theorem low_cost {n K : ℕ} (hK : 0 < K) (hm : ∀ i < n, mult i ≤ K)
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
