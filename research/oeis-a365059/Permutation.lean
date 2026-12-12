import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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
# The permutation conjecture for OEIS A365059

Scott R. Shannon, https://oeis.org/A365059 . The statement and definitions
are by Sudharsan Rajendiran. We use the multiplication block and recurrence
observations in the earlier reduction by jh005479-sudo (PR 205829), and a
pairing idea suggested in the desk notes by wzwzwz9394.

At time i the value v i is term i+1 of the sequence. The state D i is its
sum of distinct prime divisors. A block of length K at d means that each of
the first K positive multiples of d occurs, in any order.

* A potential bound gives a block of length K with base O(K^(9/8)).
* Subset sums of a small number of primes contain a long interval even
  after excluding all prime divisors of a prescribed base.
* We count representations along an arc of differences of squares. The
  Fourier estimate uses only geometric sums, averaging translates and
  the finite orthogonality identity. Prime counts come from the central
  binomial coefficient.
* A popular difference of squares becomes the new state. Both factors
  are small, so its own prime sum grows more slowly than the available
  block length. Induction at successively larger input scales amplifies
  this gain. The resulting blocks reach large powers of every prime,
  forcing the occurrence of all their positive multiples.

The proof is elementary and does not assume a theorem about sums of primes.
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
same initial segment. The residue mult i mod 9 suffices to make this assignment injective. -/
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

end Shannon

/-!
## Short products with prescribed sums of prime divisors

All scale and counting estimates here are elementary. We obtain the needed
prime counts directly from the central binomial coefficient.
-/
namespace Shannon
open Finset Filter

theorem scale_growth (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, n ^ k ≤ 2 ^ n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,fun n hn => ?_⟩
  have he := hN n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^k),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n),one_mul] at he
  exact_mod_cast he

theorem binary_primes {n : ℕ} (hn : 3 ≤ n) :
    2^n ≤ n * ((2^n).primesLE.card + 1) := by
  let m := 2 ^ (n-1)
  have hm : 4 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-1 by omega)
  have hd : 2*m = 2^n := by
    unfold m
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2 : 0 < 2*m := by omega
  have hf : m.centralBinom ≤ (2*m)^(2*m).primesLE.card := by
    have eq : m.centralBinom =
        ∏ p ∈ (2*m).primesLE, p ^ m.centralBinom.factorization p := by
      nth_rw 1 [← Nat.prod_pow_factorization_centralBinom m]
      rw [Nat.primesLE_eq_filter_range]
      symm
      refine Finset.prod_subset (filter_subset Nat.Prime (range (2*m+1))) ?_
      intro p hp h
      have hnp : ¬p.Prime := fun hh => h (mem_filter.mpr ⟨hp,hh⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    calc
      _ = _ := eq
      _ ≤ ∏ _p ∈ (2*m).primesLE, 2*m := by
        apply prod_le_prod'
        exact fun p _ => Nat.pow_factorization_choose_le h2
      _ = _ := by simp
  have he : 2^(2*m) ≤ 2^(n*((2^n).primesLE.card + 1)) := by
    calc
      _ = 4^m := by rw [pow_mul]; rfl
      _ ≤ m*m.centralBinom := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ 2*m * (2*m)^(2*m).primesLE.card := Nat.mul_le_mul (by omega) hf
      _ = _ := by rw [hd, pow_mul, pow_succ']
  rw [hd] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem primes_outside {n : ℕ} (hn : 3 ≤ n) (F : Finset ℕ) :
    2^n ≤ n * ((((2^n).primesLE) \ F).card + F.card + 1) :=
  (binary_primes hn).trans <| Nat.mul_le_mul_left n <| Nat.succ_le_succ <| by
    have h := card_sdiff_add_card_inter (2^n).primesLE F
    have g := card_le_card (inter_subset_right (s₁ := (2^n).primesLE) (s₂ := F))
    omega

/-- The subset may depend on the prescribed sum. -/
def Attains (S : Finset ℕ) (a : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ t ∈ T, t = a

def Strip (S : Finset ℕ) (b g L : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ L → Attains S (b + g*t)

theorem Attains.enlarge {S T : Finset ℕ} {a : ℕ} (h : Attains S a) (ht : S ⊆ T) :
    Attains T a := by
  obtain ⟨A,ha,e⟩ := h
  exact ⟨A,ha.trans ht,e⟩

theorem Attains.add_mem {S T : Finset ℕ} {a p : ℕ} (h : Attains S a)
    (ht : S ⊆ T) (hp : p ∈ T) (hf : p ∉ S) :
    Attains T (a+p) := by
  obtain ⟨A,ha,e⟩ := h
  have hn : p ∉ A := fun h => hf (ha h)
  refine ⟨insert p A,insert_subset hp (ha.trans ht),?_⟩
  rw [sum_insert hn,e,add_comm]

theorem Attains.bound {S : Finset ℕ} {a Z : ℕ} (h : Attains S a)
    (hz : ∀ p ∈ S, p ≤ Z) : a ≤ S.card * Z := by
  obtain ⟨A,hA,rfl⟩ := h
  calc
    _ ≤ ∑ _ ∈ A, Z := sum_le_sum fun p hp => hz p (hA hp)
    _ = A.card*Z := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hA)

theorem Strip.pair {S : Finset ℕ} {b g L p q d : ℕ} (h : Strip S b g L)
    (hp : p ∉ S) (hq : q ∉ S) (e : q = p + g*d) (hd : d ≤ L+1) :
    Strip (insert p (insert q S)) (b+p) g (L+d) := by
  have sub : S ⊆ insert p (insert q S) :=
    (subset_insert _ _).trans (subset_insert _ _)
  intro t ht
  by_cases l : t ≤ L
  · rw [add_right_comm b p]
    exact (h t l).add_mem sub (mem_insert_self _ _) hp
  · have he : b+p+g*t = b+g*(t-d)+q := by
      rw [e, ← show g*(t-d) + g*d = g*t by rw [← mul_add,Nat.sub_add_cancel (by omega)]]
      ac_rfl
    rw [he]
    exact (h (t-d) (by omega)).add_mem sub (mem_insert_of_mem (mem_insert_self _ _)) hq

/-- Repeatedly use a fresh pair. The rule can inspect the previously used set. -/
theorem grow_pairs {S U : Finset ℕ} {b g L D W k : ℕ}
    (sub : S ⊆ U) (h : Strip S b g L) (hW : W ≤ L+1)
    (fresh : ∀ A : Finset ℕ, A.card ≤ S.card+2*k →
      ∃ p ∈ U \ A, ∃ q ∈ U \ A, ∃ d : ℕ, D ≤ d ∧ d ≤ W ∧ q=p+g*d) :
    ∃ T ⊆ U, T.card ≤ S.card+2*k ∧ ∃ c, Strip T c g (L+k*D) := by
  induction k with
  | zero => exact ⟨S,sub,by simp,b,by simpa using h⟩
  | succ k ih =>
    obtain ⟨A,sa,ca,c,ha⟩ := ih (fun A h => fresh A (by omega))
    obtain ⟨p,hp,q,hq,d,hd,hw,e⟩ := fresh A (by omega)
    obtain ⟨hpu,hpa⟩ := mem_sdiff.mp hp
    obtain ⟨hqu,hqa⟩ := mem_sdiff.mp hq
    have hn := ha.pair hpa hqa e (by omega)
    refine ⟨_,insert_subset hpu (insert_subset hqu sa),?_,c+p,?_⟩
    · have h1 := card_insert_le p (insert q A)
      have h2 := card_insert_le q A
      omega
    · intro t ht
      rw [Nat.succ_mul] at ht
      exact hn t (by omega)

/-- A quotient and a residue give a pair with a prescribed range of gaps. -/
theorem dense_pair {U : Finset ℕ} {Z B a : ℕ} (hu : ∀ u ∈ U, u ≤ Z)
    (hb : 0 < B) (ha : 0 < a) (hz : B*a ≤ Z) (hc : 2*Z < U.card*B) :
    ∃ p ∈ U, ∃ q ∈ U, ∃ t : ℕ, 0 < t ∧ t ≤ B ∧ q=p+a*t := by
  let bins := range (Z / (B*a) + 1) ×ˢ range a
  let f := fun p : ℕ => (p/(B*a),p%a)
  have hmap : Set.MapsTo f U bins := by
    intro u h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hu u h))),
      mem_range.mpr (Nat.mod_lt u ha)⟩
  have hlt : bins.card < U.card := by
    suffices hh : bins.card * B < U.card * B from Nat.lt_of_mul_lt_mul_right hh
    unfold bins
    rw [card_product,card_range,card_range,mul_assoc,mul_comm a,add_mul,one_mul]
    have := Nat.div_mul_le_self Z (B*a)
    omega
  obtain ⟨x,hx,y,hy,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  suffices h : ∀ p ∈ U, ∀ q ∈ U, p < q → f p = f q →
      ∃ t : ℕ, 0 < t ∧ t ≤ B ∧ q=p+a*t by
    rcases ne.lt_or_gt with l|l
    · exact ⟨x,hx,y,hy,h x hx y hy l he⟩
    · exact ⟨y,hy,x,hx,h y hy x hx l he.symm⟩
  intro p _ q _ hpq he
  have eq : p/(B*a)=q/(B*a) := congrArg Prod.fst he
  have hm : p ≡ q [MOD a] := congrArg Prod.snd he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hpq.le).mp hm
  have hq : q < (p/(B*a)+1)*(B*a) := by
    rw [eq]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < B*a)).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hq
  have := Nat.div_mul_le_self p (B*a)
  refine ⟨t,?_,?_,by omega⟩
  · by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht
    omega
  · apply Nat.le_of_mul_le_mul_left _ ha
    rw [mul_comm a B]
    omega

/-- A reservoir with plenty of close pairs even after discarding C items. -/
def Pairs (U : Finset ℕ) (B C Z : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card ≤ C → ∀ a : ℕ, 0 < a → B*a ≤ Z →
    ∃ p ∈ U \ A, ∃ q ∈ U \ A, ∃ t : ℕ, 0 < t ∧ t ≤ B ∧ q=p+a*t

theorem seed_strip {U : Finset ℕ} {B C Z : ℕ} (h : Pairs U B C Z)
    (_hB : 0 < B) (hz : B ≤ Z) (hc : (B+1)*(2*B) ≤ C) :
    ∃ g : ℕ, 0 < g ∧ g ≤ B ∧ ∃ S ⊆ U, S.card ≤ 2*B ∧ ∃ b, Strip S b g B := by
  classical
  have claim : ∃ g : ℕ, 0 < g ∧ g ≤ B ∧
      ∀ A : Finset ℕ, A.card ≤ 2*B → ∃ p ∈ U \ A, ∃ q ∈ U \ A, q=p+g := by
    by_contra! bad
    have obs : ∀ g ∈ range (B+1), ∃ A : Finset ℕ, A.card ≤ 2*B ∧
        (0 < g → ∀ p ∈ U \ A, ∀ q ∈ U \ A, q ≠ p+g) := by
      intro g hg
      by_cases hg0 : 0 < g
      · obtain ⟨A,hA,ha⟩ := bad g hg0 (by have := mem_range.mp hg;omega)
        exact ⟨A,hA,fun _ => ha⟩
      · exact ⟨∅,by simp,fun a => (hg0 a).elim⟩
    choose! f cf ef using obs
    let A := (range (B+1)).biUnion f
    have ca : A.card ≤ C := by
      calc
        _ ≤ ∑ g ∈ range (B+1), (f g).card := card_biUnion_le
        _ ≤ ∑ _ ∈ range (B+1), 2*B := sum_le_sum cf
        _ = (B+1)*(2*B) := by simp
        _ ≤ _ := hc
    obtain ⟨p,hp,q,hq,t,ht,ht',e⟩ := h A ca 1 (by decide) (by simpa using hz)
    have mt : t ∈ range (B+1) := mem_range.mpr (by omega)
    have sub : U \ A ⊆ U \ f t := by
      intro x hx
      obtain ⟨hu,ha⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hu,fun he => ha (mem_biUnion.mpr ⟨t,mt,he⟩)⟩
    exact ef t mt ht p (sub hp) q (sub hq) (by simpa using e)
  obtain ⟨g,hg,hg',f⟩ := claim
  refine ⟨g,hg,hg',?_⟩
  have emp : Strip ∅ 0 g 0 := by
    intro t ht
    exact ⟨∅,Subset.rfl, by simp [show t=0 by omega]⟩
  have hh := grow_pairs (k := B) (W := 1) (D := 1) (empty_subset U) emp
    (by decide) (by
     intro A ca
     obtain ⟨p,hp,q,hq,e⟩ := f A (by simpa using ca)
     exact ⟨p,hp,q,hq,1,le_rfl,le_rfl,by simpa using e⟩)
  simpa only [card_empty,zero_add,mul_one] using hh

theorem amplify_strip {U : Finset ℕ} {B C Z k : ℕ} (h : Pairs U B C Z)
    (hB : 0 < B) (hc : (B+1)*(2*B) ≤ C)
    (ht : (k+1)*(2*B) ≤ C) (hz : B*(B*2^k) ≤ Z) :
    ∃ g : ℕ, 0 < g ∧ g ≤ B ∧ ∃ S ⊆ U, S.card ≤ (k+1)*(2*B) ∧
      ∃ b, Strip S b g (B*2^k) := by
  induction k with
  | zero =>
    have hl : 0 < B*2^0 := by positivity
    simpa only [pow_zero,mul_one,zero_add,one_mul] using
      seed_strip h hB ((Nat.le_mul_of_pos_right B hl).trans hz) hc
  | succ k ih =>
    have le : B*(B*2^k) ≤ Z := by
      apply le_trans _ hz
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [add_mul (k+1) 1,one_mul] at ht
    obtain ⟨g,hg,hg',S,hS,cs,b,sh⟩ := ih (by omega) le
    have fresh : ∀ A : Finset ℕ, A.card ≤ S.card+2*B →
        ∃ p ∈ U \ A, ∃ q ∈ U \ A, ∃ d : ℕ, 2^k ≤ d ∧ d ≤ B*2^k ∧ q=p+g*d := by
      intro A ca
      obtain ⟨p,hp,q,hq,t,ht',htB,e⟩ := h A (by omega) (g*2^k)
        (by positivity) ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg')).trans le)
      refine ⟨p,hp,q,hq,t*2^k,Nat.le_mul_of_pos_left _ ht',Nat.mul_le_mul_right _ htB,?_⟩
      rw [e]
      ac_rfl
    obtain ⟨T,hT,ct,c,hh⟩ := grow_pairs hS sh (Nat.le_succ _) fresh
    rw [add_mul (k+1) 1, one_mul]
    refine ⟨g,hg,hg',T,hT,by omega,c,?_⟩
    rw [pow_succ,← mul_assoc, mul_two]
    exact hh

theorem residue_choices {g p : ℕ} (hg : 0 < g) (hp : g.Coprime p) (a : ℕ) :
    ∃ i < g, i*p ≡ a [MOD g] := by
  let f := fun i : ℕ => i*p%g
  have inj : Set.InjOn f (range g) := by
    intro i hi j hj he
    have e : i ≡ j [MOD g] := Nat.ModEq.cancel_right_of_coprime hp he
    change i%g = j%g at e
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at e
  have eq : (range g).image f = range g := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hg)
    · exact (card_image_of_injOn inj).ge
  have mem : a%g ∈ (range g).image f := eq.symm ▸ mem_range.mpr (Nat.mod_lt _ hg)
  obtain ⟨i,hi,e⟩ := mem_image.mp mem
  exact ⟨i,mem_range.mp hi,e⟩

theorem sum_same_residue {g p : ℕ} (T : Finset ℕ) (h : ∀ y ∈ T, y ≡ p [MOD g]) :
    (∑ y ∈ T, y) ≡ T.card*p [MOD g] := by
  induction T using Finset.induction_on with
  | empty => simp; rfl
  | @insert y T hy ih =>
    rw [sum_insert hy,card_insert_of_notMem hy,add_mul,one_mul,add_comm (T.card*p)]
    exact (h y (mem_insert_self _ _)).add (ih fun z hz => h z (mem_insert_of_mem hz))

theorem get_residues {g : ℕ} {V : Finset ℕ} (hg : 0 < g) (hc : g*g < V.card)
    (hu : ∀ v ∈ V, g.Coprime v) :
    ∃ W ⊆ V, W.card = g ∧ ∀ a : ℕ, ∃ T ⊆ W, (∑ y ∈ T, y) ≡ a [MOD g] := by
  classical
  have large : ∃ r ∈ range g, g < (V.filter fun v => v%g=r).card := by
    by_contra! no
    apply hc.not_ge
    calc
      V.card = ∑ r ∈ range g, (V.filter fun v => v%g=r).card :=
        card_eq_sum_card_fiberwise (f := fun v => v%g) (fun v _ => mem_range.mpr (Nat.mod_lt _ hg))
      _ ≤ ∑ _ ∈ range g, g := sum_le_sum no
      _ = g*g := by simp
  obtain ⟨r,_,hr⟩ := large
  obtain ⟨W,hW,cW⟩ := exists_subset_card_eq hr.le
  have sw : W ⊆ V := hW.trans (filter_subset _ _)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < W.card by omega)
  refine ⟨W,sw,cW,?_⟩
  intro a
  obtain ⟨i,hi,he⟩ := residue_choices hg (hu p (sw hp)) a
  obtain ⟨T,hT,e⟩ := exists_subset_card_eq (show i ≤ W.card by omega)
  have hm := sum_same_residue (g := g) (p := p) T (fun y hy =>
    (mem_filter.mp (hW (hT hy))).2.trans (mem_filter.mp (hW hp)).2.symm)
  rw [e] at hm
  exact ⟨T,hT,hm.trans he⟩

theorem fill_residues {S V : Finset ℕ} {b g L Z H : ℕ} (hs : Strip S b g L)
    (hg : 0 < g) (hc : g*g < V.card) (hu : ∀ v ∈ V, g.Coprime v)
    (hz : ∀ v ∈ V, v ≤ Z) (hd : Disjoint S V) (hl : g*Z+H ≤ g*L) :
    ∃ W ⊆ V, W.card = g ∧ Strip (S ∪ W) (b+g*Z) 1 H := by
  obtain ⟨W,hw,cw,h⟩ := get_residues hg hc hu
  refine ⟨W,hw,cw,?_⟩
  intro t ht
  obtain ⟨T,st,eq⟩ := h (g*Z+t)
  have bound : (∑ v ∈ T, v) ≤ g*Z := by
    rw [← cw]
    exact Attains.bound (S := W) ⟨T,st,rfl⟩ (fun x hx => hz x (hw hx))
  obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : (∑ v ∈ T, v) ≤ g*Z+t)).mp eq
  have hu' : u ≤ L := Nat.le_of_mul_le_mul_left (by omega) hg
  obtain ⟨A,ha,ea⟩ := hs u hu'
  have da : Disjoint A T := hd.mono ha (st.trans hw)
  refine ⟨A ∪ T, union_subset_union ha st, ?_⟩
  rw [sum_union da,ea,one_mul]
  omega

theorem Strip.insert {S : Finset ℕ} {b L p : ℕ} (h : Strip S b 1 L)
    (hp : p ∉ S) (hl : p ≤ L+1) : Strip (insert p S) b 1 (L+p) := by
  intro t ht
  by_cases l : t ≤ L
  · exact (h t l).enlarge (subset_insert p S)
  · have e : b+1*t = b+1*(t-p)+p := by omega
    rw [e]
    exact (h (t-p) (by omega)).add_mem (subset_insert p S) (mem_insert_self _ _) hp

theorem double_interval {U S : Finset ℕ} {b L B : ℕ} (hs : S ⊆ U)
    (h : Strip S b 1 L) (hb : 0 < B)
    (fresh : ∀ A : Finset ℕ, A.card ≤ S.card + B →
      ∃ p ∈ U \ A, p ≤ L ∧ L ≤ B*p) :
    ∃ T ⊆ U, T.card ≤ S.card+B ∧ Strip T b 1 (L*2) := by
  have more (i : ℕ) (hi : i ≤ B) :
      ∃ T ⊆ U, T.card ≤ S.card+i ∧ ∃ z, i*L ≤ B*z ∧ Strip T b 1 (L+z) := by
    induction i with
    | zero => exact ⟨S,hs,by simp,0,by simp,by simpa using h⟩
    | succ i ih =>
      obtain ⟨T,sT,cT,z,hz,ht⟩ := ih (by omega)
      obtain ⟨p,hp,pl,bp⟩ := fresh T (by omega)
      obtain ⟨pu,pt⟩ := mem_sdiff.mp hp
      refine ⟨insert p T,insert_subset pu sT,?_,z+p,?_,?_⟩
      · have := card_insert_le p T
        omega
      · rw [Nat.succ_mul,mul_add]
        omega
      · rw [← add_assoc]
        exact ht.insert pt (by omega)
  obtain ⟨T,hT,ct,z,hz,et⟩ := more B le_rfl
  have hl := Nat.le_of_mul_le_mul_left hz hb
  exact ⟨T,hT,ct,fun t ht => et t (by omega)⟩

theorem extend_interval {U S : Finset ℕ} {b s k B : ℕ} (hs : S ⊆ U)
    (h : Strip S b 1 (2^s)) (hb : 0 < B)
    (fresh : ∀ v : ℕ, s ≤ v → v ≤ s+k → ∀ A : Finset ℕ, A.card ≤ S.card+k*B →
      ∃ p ∈ U \ A, p ≤ 2^v ∧ 2^v ≤ B*p) :
    ∃ T ⊆ U, T.card ≤ S.card+k*B ∧ Strip T b 1 (2^(s+k)) := by
  induction k with
  | zero => exact ⟨S,hs,by simp,by simpa using h⟩
  | succ k ih =>
    rw [Nat.succ_mul] at fresh ⊢
    obtain ⟨T,st,ct,ht⟩ := ih (fun v h1 h2 A ca => fresh v h1 (by omega) A (by omega))
    obtain ⟨P,sp,cp,hp⟩ := double_interval st ht hb
      (fun A ac => fresh (s+k) (by omega) (by omega) A (by omega))
    rw [show s+k.succ = (s+k)+1 by omega,pow_succ]
    exact ⟨P,sp,by omega,hp⟩

theorem spare_primes {m v : ℕ} {F : Finset ℕ}
    (hm : 100 ≤ m) (hv : 3*m ≤ v) (hu : v ≤ 12*m)
    (hf : F.card ≤ 4*2^m) :
    2*2^v < ((2^v).primesLE \ F).card * m^3 := by
  let c := ((2^v).primesLE \ F).card
  have ht : 4*v*(F.card+1) ≤ 2^v := by
    have hm' : 240 ≤ (2:ℕ)^m :=
      (show 240 ≤ (2:ℕ)^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have lt : m ≤ 2^m := Nat.lt_two_pow_self.le
    calc
      _ ≤ 4*(12*m)*(5*2^m) := Nat.mul_le_mul (by omega) (by omega)
      _ = 240*m*2^m := by ring
      _ ≤ 2^m*2^m*2^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm' lt)
      _ = 2^(3*m) := by rw [mul_comm 3 m,pow_mul,pow_succ,sq]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hv
  have hc : 2^v ≤ v * (c + F.card + 1) := primes_outside (by omega) F
  have h : 4*v ≤ m^3 := by
    have q : 48 ≤ m*m := by nlinarith
    rw [pow_succ, sq]
    exact le_trans (show 4*v ≤ 48*m by omega) (Nat.mul_le_mul_right _ q)
  have hs : 0 < 2^v := by positivity
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left c h)
  nlinarith [ht,hc]

theorem high_prime {m v : ℕ} {F : Finset ℕ}
    (hm : 100 ≤ m) (hv : 3*m ≤ v) (hu : v ≤ 12*m)
    (hf : F.card ≤ 4*2^m) :
    ∃ p ∈ (2^v).primesLE \ F, 2^v ≤ m^3*p := by
  have big := spare_primes hm hv hu hf
  let S := (2^v).primesLE \ F
  have ne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right
    (lt_of_le_of_lt (Nat.zero_le _) big))
  have ss : S ⊆ range (S.max' ne + 1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hp))
  have le := card_le_card ss
  rw [card_range] at le
  refine ⟨_,max'_mem S ne,?_⟩
  have lm : m^3 ≤ 2^v := by
    calc
      _ ≤ (2^m)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(3*m) := by rw [mul_comm 3 m, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hv
  change 2*2^v < S.card * m^3 at big
  nlinarith [Nat.mul_le_mul_right (m^3) le]

/-- The set of possible choices survives the loss of a polynomial number of primes. -/
theorem pairs_primes {m : ℕ} {F : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) :
    Pairs ((2^(8*m)).primesLE \ F) (m^3) (m^10) (2^(8*m)) := by
  intro A ca a ha al
  have eq : ((2^(8*m)).primesLE \ F) \ A = (2^(8*m)).primesLE \ (F ∪ A) := by
    refine Finset.ext fun p => ?_
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hp,hf⟩ := Finset.mem_sdiff.mp h1
      exact Finset.mem_sdiff.mpr ⟨hp,fun e => (Finset.mem_union.mp e).elim hf h2⟩
    · intro h
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,fun e => hn (mem_union_left _ e)⟩,
        fun e => hn (mem_union_right _ e)⟩
  rw [eq]
  have cf : (F ∪ A).card ≤ 4*2^m := by
    have := card_union_le F A
    omega
  exact dense_pair (fun p hp => Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)
    (by positivity) ha al (spare_primes hm (by omega) (by omega) cf)

theorem cost_estimates {m : ℕ} (hm : 100 ≤ m) :
    (m^3+1)*(2*m^3) ≤ m^10 ∧
    (5*m+1)*(2*m^3)+m^3+8*m*m^3 ≤ m^10 := by
  have h3 : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
  have h4 : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : m^4 ≤ m^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h7 : 30*m^6 ≤ m^10 := by
    calc
      _ ≤ m*m^6 := Nat.mul_le_mul_right _ (by omega)
      _ = m^7 := (pow_succ' m 6).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  constructor <;> nlinarith

theorem initial_strip {m : ℕ} {F : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) :
    ∃ g : ℕ, 0 < g ∧ g ≤ m^3 ∧ ∃ S ⊆ (2^(8*m)).primesLE \ F,
      S.card ≤ (5*m+1)*(2*m^3) ∧ ∃ b, Strip S b g (m^3*2^(5*m)) := by
  obtain ⟨hc,ht⟩ := cost_estimates hm
  apply amplify_strip (pairs_primes hm hex hf) (by positivity) hc (by omega)
  calc
    _ = m^6 * 2^(5*m) := by rw [← mul_assoc,← pow_add]
    _ ≤ 2^m * 2^(5*m) :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 10)).trans hex)
    _ = 2^(m + 5*m) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem residue_supply {m g : ℕ} {F S : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) (hs : S.card ≤ m^10) (hg : 0 < g)
    (hg' : g ≤ m^3) :
    ∃ V ⊆ (2^(3*m)).primesLE \ F, Disjoint S V ∧ g*g < V.card ∧
      ∀ v ∈ V, g.Coprime v := by
  let Q := F ∪ S ∪ range (g+1)
  let V := (2^(3*m)).primesLE \ Q
  have h3 : m^3 ≤ 2^m := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 10)).trans hex
  have hq : Q.card ≤ 4*2^m := by
    have ha := card_union_le F S
    have hb := card_union_le (F ∪ S) (range (g+1))
    rw [card_range] at hb
    unfold Q
    have mp : 0 < 2^m := by positivity
    omega
  have hv : 2*2^(3*m) < V.card*m^3 := spare_primes hm le_rfl (by omega) hq
  refine ⟨V,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hm,hp⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hm,fun h => hp (mem_union_left _ (mem_union_left _ h))⟩
  · exact disjoint_left.mpr fun p hp hv =>
      (mem_sdiff.mp hv).2 (mem_union_left _ (mem_union_right _ hp))
  · suffices h : g*g*m^3 ≤ 2^(3*m) by
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (h.trans (by omega)) hv)
    calc
      _ ≤ 2^m * 2^m * 2^m := Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (by omega)) h3
      _ = _ := by rw [mul_comm 3 m,pow_mul,pow_succ,sq]
  · intro v h
    obtain ⟨hp,hq⟩ := mem_sdiff.mp h
    have hv' : g < v := by
      by_contra! he
      exact hq (mem_union_right _ (mem_range.mpr (by omega)))
    exact ((Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd.mpr
      (fun e => hv'.not_ge (Nat.le_of_dvd hg e))).symm

theorem consecutive_strip {m : ℕ} {F : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) :
    ∃ T ⊆ (2^(12*m)).primesLE \ F, T.card + 8*m*m^3 ≤ m^10 ∧
      ∃ a ≤ 2^(10*m), Strip T a 1 (2^(4*m)) := by
  obtain ⟨g,hg,hg',S,ss,cs,b,h⟩ := initial_strip hm hex hf
  have cc := (cost_estimates hm).2
  have sl : S.card ≤ m^10 := by omega
  obtain ⟨V,sv,hd,cv,hv⟩ := residue_supply hm hex hf sl hg hg'
  have vz : ∀ v ∈ V, v ≤ 2^(3*m) :=
    fun v he => Nat.le_of_mem_primesLE (mem_sdiff.mp (sv he)).1
  have h1 : 1 ≤ m^3 := by omega
  have gex : g ≤ 2^m :=
    hg'.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 10)).trans hex)
  have hl : g*2^(3*m)+2^(4*m) ≤ g*(m^3*2^(5*m)) := by
    have le : g*2^(3*m) ≤ 2^(4*m) := by
      calc
        _ ≤ 2^m*2^(3*m) := Nat.mul_le_mul_right _ gex
        _ = _ := by rw [← pow_add,show m+3*m=4*m by omega]
    calc
      _ ≤ 2*2^(4*m) := by omega
      _ = 2^(4*m+1) := (pow_succ' _ _).symm
      _ ≤ 2^(5*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_left _ hg)
  obtain ⟨W,sw,cw,hw⟩ := fill_residues h hg cv hv vz hd hl
  have sub {k : ℕ} (hk : k ≤ 8*m) : (2^k).primesLE \ F ⊆ (2^(8*m)).primesLE \ F :=
    sdiff_subset_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) hk)) Subset.rfl
  have sb : S ∪ W ⊆ (2^(8*m)).primesLE \ F :=
    union_subset ss (sw.trans (sv.trans (sub (by omega))))
  have cb : (S ∪ W).card + 8*m*m^3 ≤ m^10 := by
    have := card_union_le S W
    omega
  refine ⟨S ∪ W,sb.trans ?_,cb,b+g*2^(3*m),?_,hw⟩
  · exact sdiff_subset_sdiff (Nat.primesLE_mono
      (Nat.pow_le_pow_right (by decide) (by omega))) Subset.rfl
  · have att : Attains (S ∪ W) (b+g*2^(3*m)) := by simpa using hw 0 (Nat.zero_le _)
    calc
      _ ≤ (S ∪ W).card * 2^(8*m) := att.bound fun p hp =>
        Nat.le_of_mem_primesLE (mem_sdiff.mp (sb hp)).1
      _ ≤ 2^m*2^(8*m) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(m+8*m) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- A short list of distinct primes outside an arbitrary forbidden set
realizes a very long interval of subset sums at a controlled offset. -/
theorem digit_interval {m : ℕ} {F : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) :
    ∃ S ⊆ (2^(12*m)).primesLE \ F, S.card ≤ m^10 ∧
      ∃ a ≤ 2^(10*m), Strip S a 1 (2^(12*m)) := by
  obtain ⟨T,st,ct,b,hb,h⟩ := consecutive_strip hm hex hf
  have add : 4*m+8*m=12*m := by omega
  have fresh : ∀ v : ℕ, 4*m ≤ v → v ≤ 4*m+8*m →
      ∀ A : Finset ℕ, A.card ≤ T.card+8*m*m^3 →
      ∃ p ∈ ((2^(12*m)).primesLE \ F) \ A, p ≤ 2^v ∧ 2^v ≤ m^3*p := by
    intro v hl hu A ca
    have cf : (F ∪ A).card ≤ 4*2^m := by
      have := card_union_le F A
      omega
    obtain ⟨p,hp,he⟩ := high_prime (v := v) hm (by omega) (by omega) cf
    obtain ⟨pp,pf⟩ := mem_sdiff.mp hp
    have hs : (2^v).primesLE ⊆ (2^(12*m)).primesLE :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs pp, fun hf => pf (mem_union_left _ hf)⟩,
      fun ha => pf (mem_union_right _ ha)⟩,Nat.le_of_mem_primesLE pp, he⟩
  obtain ⟨S,ss,cs,hs⟩ := extend_interval st h (by positivity) fresh
  rw [add] at hs
  exact ⟨S,ss,cs.trans ct,b,hb,hs⟩

end Shannon

namespace Shannon
open OMA.S_oeis_a365059 Finset

theorem support_size {d N : ℕ} (hd : 0 < d) (hle : d ≤ 2^N) :
    d.primeFactors.card ≤ N := by
  have h : 2^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    simpa using prod_le_prod' (s := d.primeFactors) (f := fun _ => 2)
       (g := fun p => p) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans hle))

theorem support_prod {P : Finset ℕ} {z : ℕ} (hp : P ⊆ z.primesLE) :
    0 < (∏ p ∈ P, p) ∧ (∏ p ∈ P, p) ≤ z^P.card ∧
    (∏ p ∈ P, p).primeFactors = P := by
  have h : ∀ p ∈ P, Nat.Prime p := fun _ e => Nat.prime_of_mem_primesLE (hp e)
  refine ⟨prod_pos (fun p e => (h p e).pos),?_,Nat.primeFactors_prod h⟩
  calc
    _ ≤ ∏ _p ∈ P, z := prod_le_prod' fun p e => Nat.le_of_mem_primesLE (hp e)
    _ = _ := by simp

theorem sum_extra {d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (h : Disjoint d.primeFactors j.primeFactors) :
    sopf (d*j) = sopf d + sopf j := by
  unfold sopf
  rw [Nat.primeFactors_mul hd.ne' hj.ne',sum_union h]

/-- A supply of independent shifts, with both their costs and their
available prime supports controlled. -/
theorem digit_products {m : ℕ} {F : Finset ℕ} (hm : 100 ≤ m)
    (hex : m^10 ≤ 2^m) (hf : F.card ≤ 2^m) :
    ∃ S ⊆ (2^(12*m)).primesLE \ F, S.card ≤ m^10 ∧
      ∃ b ≤ 2^(10*m), ∀ u ≤ 2^(12*m), ∃ j : ℕ,
        0 < j ∧ j ≤ 2^(12*m*m^10) ∧ j.primeFactors ⊆ S ∧ sopf j = b+u := by
  obtain ⟨S,ss,cs,b,hb,h⟩ := digit_interval hm hex hf
  refine ⟨S,ss,cs,b,hb,?_⟩
  intro u hu
  obtain ⟨P,hP,e⟩ := h u hu
  have sp : P ⊆ (2^(12*m)).primesLE := fun _ hp => (mem_sdiff.mp (ss (hP hp))).1
  obtain ⟨hp,hz,he⟩ := support_prod sp
  refine ⟨∏ p ∈ P, p,hp,?_,by rwa [he],?_⟩
  · rw [pow_mul 2 (12*m)]
    exact hz.trans (Nat.pow_le_pow_right (by positivity) ((card_le_card hP).trans cs))
  · unfold sopf
    rw [he,e,one_mul]

/-- Blocks of this size hit every large value in an interval. -/
theorem terminal_interval {d m : ℕ} (hm : 100 ≤ m) (hex : m^10 ≤ 2^m)
    (hd : 0 < d) (hle : d ≤ 2^m) (bl : Block d (2^(12*m*m^10)))
    (y : ℕ) (hy : 2^(11*m) ≤ y) (hy' : y ≤ 2^(12*m)) :
    ∃ i : ℕ, v i = y := by
  have hs := support_size hd hle
  obtain ⟨S,ss,_,b,hb,h⟩ := digit_products hm hex (hs.trans Nat.lt_two_pow_self.le)
  have small : sopf d+b ≤ y := by
    calc
      _ ≤ 2^(10*m)+2^(10*m) := Nat.add_le_add
        ((sum_upper d).1.trans (hle.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hb
      _ = 2^(10*m+1) := by rw [pow_succ',two_mul]
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) (by omega)).trans hy
  obtain ⟨j,hj,hb',hjS,e⟩ := h (y-(sopf d+b)) ((Nat.sub_le _ _).trans hy')
  have dis : Disjoint d.primeFactors j.primeFactors := disjoint_left.mpr
    fun p hp hq => (mem_sdiff.mp (ss (hjS hq))).2 hp
  obtain ⟨i,hi⟩ := bl j hj hb'
  have hD : D i = y := by
    unfold D
    rw [hi,sum_extra hd hj dis,e]
    omega
  exact hD ▸ state_term (i := i)

theorem terminal_prime {d m q : ℕ} (hm : 100 ≤ m) (hex : m^10 ≤ 2^m)
    (hd : 0 < d) (hle : d ≤ 2^m) (bl : Block d (2^(12*m*m^10)))
    (hq : q.Prime) (hq' : q ≤ 2^m) : ∃ i : ℕ, m < v i ∧ D i = q := by
  let e := Nat.log q (2^(12*m))
  have h2 : m < 2^(11*m) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have le : q^e ≤ 2^(12*m) := Nat.pow_log_le_self _ (by positivity)
  have ge : 2^(11*m) ≤ q^e := by
    have ht : 2^(12*m) < q^e*q := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self hq.one_lt _
    by_contra! h
    have hh := Nat.mul_le_mul h.le hq'
    rw [← pow_add,show 11*m+m=12*m by omega] at hh
    omega
  have he : 0 < e := by
    by_contra! hn
    rw [show e=0 by omega,pow_zero] at ge
    omega
  obtain ⟨i,hi⟩ := terminal_interval hm hex hd hle bl _ ge le
  refine ⟨i,by omega,?_⟩
  rw [D,hi,sum_prime_power hq he]

/-- The invariant at scale n with r additional groups of ten exponents. -/
def Level (n r : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ (2^n)^2100 ∧ sopf d ≤ (2^n)^1000 ∧
    Block d ((2^n)^(880+10*r))

theorem enough_room {n : ℕ} (hn : 12 * 2100^11 ≤ n) (hn' : 0 < n) :
    2^(12*(2100*n)*(2100*n)^10) ≤ (2^n)^(880+10*n^14) := by
  rw [← pow_mul 2 n]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 12*2100^11*n^11 := by ring
    _ ≤ n*n^11 := Nat.mul_le_mul_right _ hn
    _ ≤ n*n^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by decide))
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A sufficiently amplified supply of blocks yields every large prime power
needed to make every prime state recur. -/
theorem level_return (h : ∃ N : ℕ, ∀ n ≥ N, Level n (n^14))
    {q : ℕ} (hq : q.Prime) (B : ℕ) : ∃ i, B < v i ∧ D i = q := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := scale_growth 10
  let n := N + M + q + B + 100 + 12 * 2100^11
  have hN' : N ≤ n := by unfold n; omega
  have hM' : M ≤ 2100*n := by unfold n; omega
  have hm : 100 ≤ 2100*n := by unfold n; omega
  have hq' : q ≤ 2^(2100*n) :=
    le_trans (show q ≤ 2100*n by unfold n;omega) Nat.lt_two_pow_self.le
  obtain ⟨d,hd,hb,_,bl⟩ := hN n hN'
  rw [← pow_mul, mul_comm n] at hb
  have room := enough_room (n := n) (by unfold n; omega) (by unfold n; omega)
  obtain ⟨i,hi,e⟩ := terminal_prime hm (hM _ hM') hd hb
    (fun j hj hj' => bl j hj (hj'.trans room)) hq hq'
  exact ⟨i,lt_of_le_of_lt (by unfold n; omega) hi,e⟩

theorem permutation_of_levels (h : ∃ N : ℕ, ∀ n ≥ N, Level n (n^14)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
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
    obtain ⟨i,hi⟩ := covers hq.pos (level_return h hq) t ht0
    exact ⟨i+1, Nat.succ_pos i, (v_eq i).trans (hi.trans ht.symm)⟩

/-- The exact compression sufficient for the iteration, measured in units of n. -/
def NextLevel (n r : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ (2^n)^1001 ∧ sopf d ≤ (2^n)^501 ∧
    Block d ((2^n)^(458+9*r))

theorem next_level_renormalize {n r k : ℕ} (hl : 198*n ≤ 100*k)
    (hu : 100*k ≤ 199*n) (h : NextLevel k r) :
    Level n (r+1) := by
  obtain ⟨d,hd,hb,hs,bl⟩ := h
  refine ⟨d,hd,hb.trans ?_,hs.trans ?_,fun j hj he => bl j hj (he.trans ?_)⟩
  · rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_right r hl]

theorem level_zero {n : ℕ} (hn : W (D 0) + 10000*(2*10003^16) ≤ n) :
    Level n 0 := by
  have hx : 0 < (2:ℕ)^n := by positivity
  obtain ⟨d,hd,hc,bl⟩ := first_block (show 0 < (2^n)^880 by positivity)
  have hb : d^16 ≤ ((2^n)^1000)^16 := by
    calc
      _ ≤ 2^n*((2^n)^880)^18 := hc.trans (Nat.mul_le_mul_right _ (hn.trans Nat.lt_two_pow_self.le))
      _ = (2^n)^(880*18+1) := by rw [pow_succ' (2^n) (880*18),pow_mul (2^n) 880]
      _ ≤ (2^n)^(1000*16) := Nat.pow_le_pow_right hx (by decide)
      _ = _ := pow_mul _ _ _
  have le := le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity) hb
  exact ⟨d,by omega,le.trans (Nat.pow_le_pow_right hx (by decide)),(sum_upper d).1.trans le,bl⟩

theorem permutation_of_compression
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ r ≤ n^14, Level n r → NextLevel n r) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  obtain ⟨N,hN⟩ := h
  let M := N + (W (D 0) + 10000*(2*10003^16)) + 100
  have all_levels (r : ℕ) : ∀ n ≥ M, r ≤ n^14 → Level n r := by
    induction r with
    | zero =>
      intro n hn _
      exact level_zero ((Nat.le_add_left _ N).trans ((Nat.le_add_right _ 100).trans hn))
    | succ r ih =>
      intro n hn hr
      let k := 199*n/100
      have kn : n ≤ k := by unfold k; omega
      have kr : r ≤ k^14 := (Nat.le_of_succ_le hr).trans (Nat.pow_le_pow_left kn _)
      have ng : 100 ≤ n := (Nat.le_add_left 100 _).trans hn
      have nM : N ≤ M := (Nat.le_add_right N _).trans (Nat.le_add_right _ 100)
      have sk := hN k (nM.trans (hn.trans kn)) r kr (ih k (hn.trans kn) kr)
      exact next_level_renormalize (by unfold k; omega) (by unfold k; omega) sk
  exact permutation_of_levels ⟨M,fun n hn => all_levels _ n hn le_rfl⟩

end Shannon

/-!
## A smoothed quadratic sequence

We only need elementary estimates for finite exponential sums. All phases
are measured in turns. The proofs use no limiting estimate for primes.
-/

namespace Shannon
open Finset
open scoped Real ComplexConjugate

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem phase_nat (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem phase_integer (n : ℕ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem phase_sub_norm (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x-y) - 1‖ := by
  calc
    _ = ‖(phase (x-y) - 1)*phase y‖ := by
      rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
    _ = _ := by rw [norm_mul,phase_norm,mul_one]

theorem phase_gap_upper (x : ℝ) : ‖phase x - 1‖ ≤ 16*|x| := by
  let z : ℂ := (↑(2 * Real.pi * x) : ℂ) * Complex.I
  have hb : ‖z‖ ≤ 8*|x| := by
    have hp := Real.pi_div_two_le_two
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (by linarith)
  · have hu := norm_sub_le (phase x) 1
    rw [phase_norm, norm_one] at hu
    linarith

theorem phase_crude (x : ℝ) (n : ℕ) :
    ‖∑ i ∈ range n, phase x ^ i‖ ≤ n := by
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,phase_norm]

theorem phase_gap_lower {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) :
    x ≤ ‖phase x - 1‖ := by
  let n := ⌈1/(4*x)⌉₊
  have h1 : 1 ≤ (n : ℝ)*(4*x) :=
    (div_le_iff₀ (by positivity : 0 < 4*x)).mp (Nat.le_ceil _)
  have h2 : (n : ℝ)-1 < 1/(4*x) := by
    have h : (n : ℝ) < 1/(4*x) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h3 := (lt_div_iff₀ (by positivity : 0 < 4*x)).mp h2
  have h4 : (n : ℝ)*x ≤ 3/4 := by nlinarith
  have hc : (phase (n*x)).re ≤ 0 := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]
  have h5 : 1 ≤ ‖phase (n*x) - 1‖ := by
    rw [norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.one_re]
    linarith
  rw [phase_nat, ← geom_sum_mul, norm_mul] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_right (phase_crude x n) (norm_nonneg _))
  calc
    _ ≤ x * (n * ‖phase x - 1‖) := le_mul_of_one_le_right hx.le h6
    _ = (n*x) * ‖phase x - 1‖ := by ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem phase_geometric {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1)
    (n : ℕ) (b : ℝ) :
    ‖∑ i ∈ range n, phase (b+i*x)‖ * x ≤ 2 := by
  simp_rw [phase_add,phase_nat]
  rw [← mul_sum,norm_mul,phase_norm,one_mul]
  calc
    _ ≤ ‖∑ i ∈ range n, phase x ^ i‖ * ‖phase x - 1‖ :=
      mul_le_mul_of_nonneg_left (phase_gap_lower hx hx') (norm_nonneg _)
    _ = ‖phase (n*x) - 1‖ := by rw [← norm_mul,geom_sum_mul,phase_nat]
    _ ≤ 2 := by
      have he := norm_sub_le (phase (n*x)) 1
      rw [phase_norm, norm_one] at he
      linarith

def arc (a i : ℕ) : ℕ := 2*a*i + i^2

noncomputable def wave (a : ℕ) (x : ℝ) (i : ℕ) : ℂ :=
  phase (x * (arc a i : ℝ))

theorem wave_norm (a : ℕ) (x : ℝ) (i : ℕ) : ‖wave a x i‖ = 1 := phase_norm _

theorem wave_step {x : ℝ} (a : ℕ) {i L : ℕ} (hx : 0 < x) (hi : i < L) :
    ‖wave a x i * phase (x*(2*a+L)) - wave a x (i+1)‖ ≤ 16*(x*L) := by
  unfold wave
  rw [← phase_add,phase_sub_norm]
  apply le_trans (phase_gap_upper _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (i : ℝ)+1 ≤ L := by exact_mod_cast hi
  have h0 : (0:ℝ) ≤ i := by positivity
  have hl : (0:ℝ) ≤ L := by positivity
  unfold arc
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith

theorem sum_next {f : ℕ → ℂ} {L : ℕ} (h : f L = f 0) :
    ∑ i ∈ range L, f (i+1) = ∑ i ∈ range L, f i := by
  have h1 := sum_range_succ f L
  have h2 := sum_range_succ' f L
  rw [h] at h1
  exact add_right_cancel (h2.symm.trans h1)

/-- Low modes cancel on the full interval. Compare each successive
increment to the mean increment and telescope. -/
theorem wave_low {a L : ℕ} {x : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hs : 2*(x*(2*a+L)) ≤ 1) (he : phase (x*arc a L) = 1) :
    ‖∑ i ∈ range L, wave a x i‖ * (2*a+L) ≤ 16*(L:ℝ)^2 := by
  let t : ℝ := x*(2*a+L)
  let S := ∑ i ∈ range L, wave a x i
  have eq : S*(phase t-1) =
      ∑ i ∈ range L, (wave a x i * phase t - wave a x (i+1)) := by
    have endpt : wave a x L = wave a x 0 := by
      unfold wave
      rw [he]
      simp [arc]
    unfold S
    rw [mul_sub,mul_one,sum_sub_distrib,sum_next endpt,Finset.sum_mul]
  have hb : ‖S*(phase t-1)‖ ≤ L*(16*(x*L)) := by
    rw [eq]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _ ∈ range L, 16*(x*L) := sum_le_sum fun i hi => wave_step a hx (mem_range.mp hi)
      _ = _ := by simp
  have ht : 0 < t := by unfold t; positivity
  have hg : t ≤ ‖phase t-1‖ := phase_gap_lower ht hs
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = ‖S‖*t := by unfold S t; ring
    _ ≤ ‖S‖*‖phase t-1‖ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ ≤ _ := by rw [← norm_mul]; convert hb using 1; ring

theorem sum_unit {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ ≤ n := by
  apply le_trans (norm_sum_le _ _)
  simp [unit]

theorem translate_error {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1)
    (n a : ℕ) : ‖(∑ i ∈ range n, f (i+a)) - ∑ i ∈ range n, f i‖ ≤ 2*a := by
  have e : (∑ i ∈ range n, f (i+a)) - ∑ i ∈ range n, f i =
      (∑ i ∈ range a, f (n+i)) - ∑ i ∈ range a, f i := by
    have e1 := sum_range_add f n a
    have e2 := sum_range_add f a n
    rw [add_comm a n] at e2
    simp_rw [add_comm _ a]
    have h := e1.symm.trans e2
    linear_combination -h
  rw [e]
  apply le_trans (norm_sub_le _ _)
  have h1 := sum_unit (f := fun i => f (n+i)) (fun _ => unit _) a
  have h2 := sum_unit unit a
  linarith

noncomputable def corr (f : ℕ → ℂ) (L j k : ℕ) : ℂ :=
  ∑ i ∈ range L, f (i+j) * conj (f (i+k))

theorem corr_symm (f : ℕ → ℂ) (L j k : ℕ) : ‖corr f L j k‖ = ‖corr f L k j‖ := by
  have he : corr f L j k = conj (corr f L k j) := by
    unfold corr
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,starRingEnd_self_apply,mul_comm]
  rw [he,Complex.norm_conj]

theorem corr_diagonal {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (L j : ℕ) :
    ‖corr f L j j‖ ≤ L := by
  apply sum_unit
  intro i
  rw [norm_mul,Complex.norm_conj,unit,one_mul]

theorem energy_identity (f : ℕ → ℂ) (L T h : ℕ) :
    ∑ i ∈ range L, ‖∑ j ∈ range T, f (i+h*j)‖^2 =
      ∑ j ∈ range T, ∑ k ∈ range T, (corr f L (h*j) (h*k)).re := by
  have aux (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ i ∈ range L, ∑ j ∈ range T, ∑ k ∈ range T,
        (f (i+h*j)*conj (f (i+h*k))).re := by
      apply sum_congr rfl
      intro i _
      rw [aux,map_sum,Finset.sum_mul,Complex.re_sum]
      exact sum_congr rfl fun j _ => by rw [mul_sum,Complex.re_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [corr,Complex.re_sum]

theorem energy_bound {f : ℕ → ℂ} {L T h : ℕ} (unit : ∀ i, ‖f i‖ = 1) (ht : 0 < T)
    (off : ∀ j < T, ∀ k < j, ‖corr f L (h*j) (h*k)‖ * T ≤ L) :
    ∑ i ∈ range L, ‖∑ j ∈ range T, f (i+h*j)‖^2 ≤ 2*T*(L:ℝ) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have each (j : ℕ) (hj : j ∈ range T) (k : ℕ) (hk : k ∈ range T) :
      (corr f L (h*j) (h*k)).re ≤ (if k=j then (L:ℝ) else 0) + L/(T:ℝ) := by
    apply le_trans (Complex.re_le_norm _)
    by_cases eq : k=j
    · rw [if_pos eq,eq]
      exact (corr_diagonal unit _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg eq,zero_add,le_div_iff₀ ht']
    rcases lt_or_gt_of_ne eq with l|l
    · exact off j (mem_range.mp hj) k l
    · rw [corr_symm]
      exact off k (mem_range.mp hk) j l
  rw [energy_identity]
  calc
    _ ≤ ∑ j ∈ range T, (L+L:ℝ) := by
      apply sum_le_sum
      intro j hj
      apply le_trans (sum_le_sum (each j hj))
      rw [sum_add_distrib,sum_ite_eq',if_pos hj,sum_const,card_range,nsmul_eq_mul,
        mul_div_cancel₀ _ ht'.ne']
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem complex_cauchy (g : ℕ → ℂ) (L : ℕ) :
    ‖∑ i ∈ range L, g i‖^2 ≤ L * ∑ i ∈ range L, ‖g i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

theorem average_error {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (L T h : ℕ) :
    T * ‖∑ i ∈ range L, f i‖ ≤
      ‖∑ i ∈ range L, ∑ j ∈ range T, f (i+h*j)‖ + T*(2*((h:ℝ)*T)) := by
  let S := ∑ i ∈ range L, f i
  let G := ∑ i ∈ range L, ∑ j ∈ range T, f (i+h*j)
  have er : ‖G - T*S‖ ≤ T*(2*((h:ℝ)*T)) := by
    have e : G - T*S = ∑ j ∈ range T, ((∑ i ∈ range L, f (i+h*j)) - S) := by
      unfold G
      rw [sum_comm,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [e]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _j ∈ range T, 2*((h:ℝ)*T) := by
        apply sum_le_sum
        intro j hj
        refine (translate_error unit _ _).trans ?_
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (mem_range.mp hj).le)
      _ = _ := by simp
  have hu := norm_sub_le G (G-T*S)
  rw [sub_sub_cancel,norm_mul,Complex.norm_natCast] at hu
  exact hu.trans (add_le_add le_rfl er)

/-- Differencing with equally spaced translates. -/
theorem differencing {f : ℕ → ℂ} {L T h : ℕ} {E : ℝ} (unit : ∀ i, ‖f i‖ = 1)
    (ht : 0 < T) (hp : 0 < E) (hb : 8*E^2 ≤ T) (he : 4*E*h*T ≤ L)
    (off : ∀ j < T, ∀ k < j, ‖corr f L (h*j) (h*k)‖ * T ≤ L) :
    E * ‖∑ i ∈ range L, f i‖ ≤ L := by
  let g := fun i => ∑ j ∈ range T, f (i+h*j)
  have hT : (0:ℝ) < T := by positivity
  have sqb : ‖∑ i ∈ range L, g i‖^2 ≤ L*(2*T*(L:ℝ)) :=
    (complex_cauchy _ _).trans (mul_le_mul_of_nonneg_left
      (energy_bound unit ht off) (by positivity))
  have half : 2*E*‖∑ i ∈ range L, g i‖ ≤ T*(L:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (2*E)^2*(L*(2*T*(L:ℝ))) := mul_le_mul_of_nonneg_left sqb (sq_nonneg _)
      _ = 8*E^2*(T*(L:ℝ)^2) := by ring
      _ ≤ (T:ℝ)*(T*(L:ℝ)^2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hh := average_error unit L T h
  have h1 := mul_le_mul_of_nonneg_left hh hp.le
  have h2 := mul_le_mul_of_nonneg_left he hT.le
  apply le_of_mul_le_mul_left _ hT
  unfold g at half
  linarith

theorem wave_corr {a L T h : ℕ} {x : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hs : 4*x*h*T ≤ 1) (ht : (T:ℝ) ≤ x*h*L)
    (j : ℕ) (hj : j < T) (k : ℕ) (hk : k < j) :
    ‖corr (wave a x) L (h*j) (h*k)‖ * T ≤ L := by
  let y := 2*x*h*((j:ℝ)-k)
  let b := x*((arc a (h*j):ℝ) - arc a (h*k))
  have hy : 2*x*h ≤ y := by
    have he : (1:ℝ) ≤ j-(k:ℝ) := by
      have h1 : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
      linarith
    exact le_mul_of_one_le_right (by positivity) he
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hy' : 2*y ≤ 1 := by
    have hl : (j:ℝ)-k ≤ T :=
      (sub_le_self _ (by positivity)).trans (by exact_mod_cast hj.le)
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*x*h)]
  have eq : corr (wave a x) L (h*j) (h*k) =
      ∑ i ∈ range L, phase (b+i*y) := by
    apply sum_congr rfl
    intro i _
    unfold wave
    rw [← phase_neg,← phase_add]
    congr 1
    unfold b y arc
    push_cast
    ring
  rw [eq]
  have he := phase_geometric yp hy' L b
  apply le_of_mul_le_mul_right _ yp
  calc
    _ = ‖∑ i ∈ range L, phase (b+i*y)‖ * y * T := by ring
    _ ≤ 2*T := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ L)]

theorem wave_middle {a L T h : ℕ} {x E : ℝ} (hx : 0 < x) (hh : 0 < h)
    (ht : 0 < T) (hp : 0 < E) (hb : 8*E^2 ≤ T) (he : 4*E*h*T ≤ L)
    (hs : 4*x*h*T ≤ 1) (hl : (T:ℝ) ≤ x*h*L) :
    E * ‖∑ i ∈ range L, wave a x i‖ ≤ L :=
  differencing (wave_norm _ _) ht hp hb he (wave_corr hx hh hs hl)

/-- The spacing is chosen after seeing the frequency. -/
theorem spacing {x D E L T : ℝ} (hx : 0 < x) (_hd : 0 < D) (he : 0 < E)
    (hl : 0 < L) (ht : 0 < T)
    (hlo : 1 ≤ 2*x*D) (hhi : 8*x*T ≤ 1)
    (hl1 : 8*T^2 ≤ L) (hl2 : 8*E*T ≤ L) (hl3 : 16*E*D*T^2 ≤ L^2) :
    ∃ h : ℕ, 0 < h ∧ 4*E*h*T ≤ L ∧ 4*x*h*T ≤ 1 ∧ T ≤ x*h*L := by
  let h := ⌈T/(x*L)⌉₊
  have a : T ≤ h*(x*L) := (div_le_iff₀ (by positivity : 0 < x*L)).mp (Nat.le_ceil _)
  have b : (h : ℝ)-1 < T/(x*L) := by
    have c : (h : ℝ) < T/(x*L)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have b' := (lt_div_iff₀ (by positivity : 0 < x*L)).mp b
  have hp : 0 < h := by
    by_contra! h0
    rw [show h=0 by omega] at a
    norm_num at a
    linarith
  refine ⟨h,hp,?_,?_,by linarith⟩
  · have hu : h*L ≤ 2*D*T+L := by
      apply le_of_mul_le_mul_left _ hx
      linarith [mul_le_mul_of_nonneg_right hlo ht.le]
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*E*T),
      mul_le_mul_of_nonneg_right hl2 hl.le]
  · apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_right hhi hl.le,
      mul_le_mul_of_nonneg_right b'.le ht.le]

noncomputable def smoothSum (a L H : ℕ) (x : ℝ) : ℂ :=
  (∑ i ∈ range L, wave a x i) * ∑ u ∈ range H, phase (x*u)

/-- All conditions on the lengths are independent of frequency. -/
def Parameters (a L H T : ℕ) (E : ℝ) : Prop :=
  0 < L ∧ 0 < T ∧ 0 < E ∧ 8*E^2 ≤ T ∧
    8*(T:ℝ)^2 ≤ L ∧ 8*E*T ≤ L ∧
    16*E*(2*a+L)*(T:ℝ)^2 ≤ (L:ℝ)^2 ∧
    16*E*L ≤ 2*a+L ∧ 16*E*T ≤ H

theorem smooth_bound {a L H T : ℕ} {x E : ℝ} (params : Parameters a L H T E)
    (hx : 0 < x) (hx' : 2*x ≤ 1) (hfull : phase (x*arc a L) = 1) :
    E * ‖smoothSum a L H x‖ ≤ (L:ℝ)*H := by
  obtain ⟨hl,ht,hp,hb,h1,h2,h3,h4,h5⟩ := params
  have hl' : (0:ℝ) < L := by positivity
  have ht' : (0:ℝ) < T := by positivity
  have hd : (0:ℝ) < 2*a+L := by positivity
  unfold smoothSum
  rw [norm_mul]
  by_cases high : 1 ≤ 8*x*T
  · have es : E*‖∑ u ∈ range H, phase (x*u)‖ ≤ H := by
      have g := phase_geometric hx hx' H 0
      simp_rw [zero_add,mul_comm _ x] at g
      calc
        _ ≤ E*‖∑ u ∈ range H, phase (x*u)‖ * (8*x*T) :=
          le_mul_of_one_le_right (by positivity) high
        _ ≤ 16*E*T := by
          linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 8*E*T)]
        _ ≤ _ := h5
    rw [mul_left_comm]
    exact mul_le_mul (sum_unit (wave_norm a x) L) es (by positivity) hl'.le
  have small : E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
    by_cases low : 2*(x*(2*a+L)) ≤ 1
    · have hh := wave_low hx hl low hfull
      apply le_of_mul_le_mul_right _ hd
      linarith [mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_right h4 hl'.le]
    · obtain ⟨h,hp',ha,hs,he⟩ := spacing hx hd hp hl' ht' (by linarith)
        (by linarith) h1 h2 h3
      exact wave_middle hx hp' ht hp hb ha hs he
  rw [← mul_assoc]
  exact mul_le_mul small (sum_unit (f := fun u => phase (x*u)) (fun _ => phase_norm _) H)
    (by positivity) hl'.le

/-- Character of an integer modulo N indexed by k. -/
noncomputable def chi (N k m : ℕ) : ℂ := phase ((k:ℝ)/N*m)

theorem chi_norm (N k m : ℕ) : ‖chi N k m‖ = 1 := phase_norm _

theorem chi_symm (N k m : ℕ) : chi N k m = chi N m k := by
  unfold chi
  congr 1
  ring

theorem chi_add (N k m l : ℕ) : chi N k (m+l) = chi N k m * chi N k l := by
  unfold chi
  rw [Nat.cast_add,mul_add,phase_add]

theorem chi_period {N : ℕ} (hN : 0 < N) (k : ℕ) : chi N k N = 1 := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  unfold chi
  rw [div_mul_cancel₀ _ hp,phase_integer]

theorem chi_reflect {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (m : ℕ) :
    chi N (N-k) m = conj (chi N k m) := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  unfold chi
  rw [Nat.cast_sub hk,sub_div,div_self hp,sub_mul,one_mul,sub_eq_add_neg,
    phase_add,phase_neg,phase_integer,one_mul]

theorem chi_nontrivial {N k : ℕ} (hk : 0 < k) (hl : k < N) :
    phase ((k:ℝ)/N) ≠ 1 := by
  have hn : 0 < N := by omega
  have hp : (N:ℝ) ≠ 0 := by positivity
  have small (m : ℕ) (hm : 0 < m) (hle : 2*m ≤ N) :
      phase ((m:ℝ)/N) ≠ 1 := by
    have h : (0:ℝ) < m/(N:ℝ) := by positivity
    have hs : 2*((m:ℝ)/N) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < N), one_mul]
      exact_mod_cast hle
    intro h1
    have h2 := phase_gap_lower h hs
    rw [h1,sub_self,norm_zero] at h2
    exact h.not_ge h2
  by_cases h : 2*k ≤ N
  · exact small k hk h
  intro e
  apply small (N-k) (by omega) (by omega)
  rw [Nat.cast_sub hl.le,sub_div,div_self hp,sub_eq_add_neg,phase_add,phase_neg,e]
  simpa using phase_integer 1

theorem chi_sum_zero {N m : ℕ} (hm : 0 < m) (hl : m < N) :
    ∑ k ∈ range N, chi N k m = 0 := by
  let z := phase ((m:ℝ)/N)
  have hz : z ≠ 1 := chi_nontrivial hm hl
  have hn : z^N = 1 := by
    have hp : 0 < N := hm.trans hl
    unfold z
    rw [← phase_nat,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),phase_integer]
  have eq : ∀ k : ℕ, chi N k m = z^k := by
    intro k
    rw [chi_symm]
    unfold chi z
    rw [mul_comm,phase_nat]
  simp_rw [eq]
  exact (mul_eq_zero.mp (show (∑ i ∈ range N, z^i)*(z-1)=0 by
    rw [geom_sum_mul,hn,sub_self])).resolve_right (sub_ne_zero.mpr hz)

theorem chi_cancel (N k m : ℕ) : chi N k m * conj (chi N k m) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chi_norm]
  norm_num

/-- Orthogonality in a range small enough for no wraparound. -/
theorem orthogonal {N y z : ℕ} (hy : y < z+N) (hz : z < y+N) :
    ∑ k ∈ range N, chi N k y * conj (chi N k z) = if y=z then (N:ℂ) else 0 := by
  have step (p q : ℕ) (h : p < q) (h' : q < p+N) :
      ∑ k ∈ range N, chi N k q * conj (chi N k p) = 0 := by
    rw [← chi_sum_zero (show 0 < q-p by omega) (show q-p < N by omega)]
    apply sum_congr rfl
    intro k _
    calc
      _ = chi N k (q-p+p) * conj (chi N k p) := by rw [Nat.sub_add_cancel h.le]
      _ = _ := by rw [chi_add,mul_assoc,chi_cancel,mul_one]
  by_cases e : y=z
  · rw [if_pos e,e]
    simp [chi_cancel]
  rw [if_neg e]
  rcases lt_or_gt_of_ne e with l|l
  · have hh := congrArg (starRingEnd ℂ) (step y z l hz)
    rw [map_sum,map_zero] at hh
    simp_rw [map_mul,starRingEnd_self_apply,mul_comm _ (chi N _ y)] at hh
    exact hh
  · exact step z y l hy

noncomputable def modeSum (N k : ℕ) (S : Finset ℕ) : ℂ :=
  ∑ i ∈ S, chi N k i

noncomputable def arcSum (N a L H k : ℕ) : ℂ :=
  (∑ i ∈ range L, chi N k (arc a i)) * modeSum N k (range H)

theorem arc_reflect {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (a L H : ℕ) :
    arcSum N a L H (N-k) = conj (arcSum N a L H k) := by
  unfold arcSum modeSum
  rw [map_mul,map_sum,map_sum]
  simp only [chi_reflect hN hk]

theorem arc_bound {N k a L H T : ℕ} {E : ℝ} (hN : N = arc a L)
    (params : Parameters a L H T E) (hk : 0 < k) (hl : k < N) :
    E*‖arcSum N a L H k‖ ≤ (L:ℝ)*H := by
  have hn : 0 < N := by omega
  have small (j : ℕ) (hj : 0 < j) (h : 2*j ≤ N) :
      E*‖arcSum N a L H j‖ ≤ (L:ℝ)*H := by
    have hh : 2*((j:ℝ)/N) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
      exact_mod_cast h
    have he : phase ((j:ℝ)/N*arc a L) = 1 := by
      change chi N j (arc a L) = 1
      rw [← hN,chi_period hn]
    exact smooth_bound params (by positivity) hh he
  by_cases h : 2*k ≤ N
  · exact small k hk h
  have sh := small (N-k) (by omega) (by omega)
  rwa [arc_reflect hn hl.le,Complex.norm_conj] at sh

theorem mode_energy {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p < N) :
    ∑ k ∈ range N, ‖modeSum N k P‖^2 = N*(P.card:ℝ) := by
  have aux (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  calc
    _ = ∑ k ∈ range N, ∑ p ∈ P, ∑ q ∈ P,
        (chi N k p * conj (chi N k q)).re := by
      apply sum_congr rfl
      intro k _
      unfold modeSum
      rw [aux,map_sum,Finset.sum_mul,Complex.re_sum]
      exact sum_congr rfl fun p _ => by rw [mul_sum,Complex.re_sum]
    _ = ∑ _p ∈ P, (N:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p h
      rw [sum_comm]
      calc
        _ = ∑ q ∈ P, if p=q then (N:ℝ) else 0 := by
          apply sum_congr rfl
          intro q hq
          have hp' := hp p h
          have hq' := hp q hq
          rw [← Complex.re_sum,orthogonal (by omega) (by omega)]
          split <;> simp
        _ = N := by simp [h]
    _ = _ := by simp [mul_comm]

/-- Coordinates of a representation are the shift index, smoothing
parameter and two primes. At this point P and Q are arbitrary sets. -/
def choices (L H : ℕ) (P Q : Finset ℕ) :=
  (range L ×ˢ range H) ×ˢ (P ×ˢ Q)

def value (a : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (arc a z.1.1 + z.1.2) + (z.2.1 + z.2.2)

def reps (a L H y : ℕ) (P Q : Finset ℕ) :=
  (choices L H P Q).filter (fun z => value a z = y)

noncomputable def contribution (N a L H y : ℕ) (P Q : Finset ℕ) (k : ℕ) : ℂ :=
  arcSum N a L H k * (modeSum N k P * modeSum N k Q) * conj (chi N k y)

theorem chi_product {α β : Type} (N k : ℕ) (S : Finset α) (T : Finset β)
    (f : α → ℕ) (g : β → ℕ) :
    ∑ z ∈ S ×ˢ T, chi N k (f z.1 + g z.2) =
      (∑ x ∈ S, chi N k (f x)) * ∑ y ∈ T, chi N k (g y) := by
  rw [sum_product,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by rw [mul_sum];simp only [chi_add]

theorem expand_contribution (N a L H y : ℕ) (P Q : Finset ℕ) (k : ℕ) :
    contribution N a L H y P Q k =
      ∑ z ∈ choices L H P Q, chi N k (value a z) * conj (chi N k y) := by
  unfold contribution choices value arcSum modeSum
  rw [← Finset.sum_mul,chi_product N k _ _
    (fun z : ℕ × ℕ => arc a z.1 + z.2) (fun z : ℕ × ℕ => z.1 + z.2),
    chi_product N k _ _ (arc a) (fun u : ℕ => u),
    chi_product N k _ _ (fun p : ℕ => p) (fun q : ℕ => q)]

theorem total_contribution {N a L H y : ℕ} {P Q : Finset ℕ}
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N) :
    ∑ k ∈ range N, contribution N a L H y P Q k =
      (reps a L H y P Q).card * (N:ℂ) := by
  simp_rw [expand_contribution]
  rw [sum_comm]
  calc
    _ = ∑ z ∈ choices L H P Q, if value a z = y then (N:ℂ) else 0 := by
      exact sum_congr rfl fun z hz => orthogonal (safe z hz).1 (safe z hz).2
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem zero_contribution (N a L H y : ℕ) (P Q : Finset ℕ) :
    (contribution N a L H y P Q 0).re = L*H*((P.card:ℝ)*Q.card) := by
  simp [contribution,arcSum,modeSum,chi]

theorem other_contribution {N a L H y T k : ℕ} {P Q : Finset ℕ} {E : ℝ}
    (params : Parameters a L H T E) (he : N = arc a L) (hk : 0 < k) (hl : k < N) :
    -(E * (contribution N a L H y P Q k).re) ≤
      L*(H:ℝ)*(‖modeSum N k P‖^2 + ‖modeSum N k Q‖^2) := by
  have hp : 0 < E := params.2.2.1
  calc
    _ ≤ E * ‖contribution N a L H y P Q k‖ := by
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ = E*‖arcSum N a L H k‖ * (‖modeSum N k P‖*‖modeSum N k Q‖) := by
      unfold contribution
      rw [norm_mul,Complex.norm_conj,chi_norm,mul_one,norm_mul,norm_mul,mul_assoc E]
    _ ≤ _ := by
      apply mul_le_mul (arc_bound he params hk hl) _ (by positivity) (by positivity)
      nlinarith [sq_nonneg (‖modeSum N k P‖ - ‖modeSum N k Q‖)]

/-- Incorporate the main term and use the exact energies on both prime sets. -/
theorem count_estimate {N a L H y T : ℕ} {P Q : Finset ℕ} {E : ℝ}
    (params : Parameters a L H T E) (he : N = arc a L) (hN : 0 < N)
    (hp : ∀ p ∈ P, p < N) (hq : ∀ q ∈ Q, q < N)
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N) :
    E * (L*H*((P.card:ℝ)*Q.card)) ≤
      E * ((reps a L H y P Q).card * (N:ℝ)) +
        L*(H:ℝ)*(N*(P.card:ℝ)+N*(Q.card:ℝ)) := by
  let C := contribution N a L H y P Q
  have single (k : ℕ) (hk : k ∈ range N) :
      (if k=0 then E * (L*H*((P.card:ℝ)*Q.card)) else 0) ≤
        E * (C k).re + L*(H:ℝ)*(‖modeSum N k P‖^2 + ‖modeSum N k Q‖^2) := by
    split
    · next eq =>
      rw [eq]
      unfold C
      rw [zero_contribution]
      exact le_add_of_nonneg_right (by positivity)
    · next ne =>
      have h := other_contribution (P := P) (Q := Q) (y := y)
        params he (Nat.pos_of_ne_zero ne) (mem_range.mp hk)
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp h
  have tot : ∑ k ∈ range N, (C k).re = (reps a L H y P Q).card * (N:ℝ) := by
    unfold C
    rw [← Complex.re_sum,total_contribution safe]
    simp
  have h := sum_le_sum single
  rw [sum_ite_eq',if_pos (mem_range.mpr hN),sum_add_distrib,← mul_sum,tot,← mul_sum,
      sum_add_distrib,mode_energy hp,mode_energy hq] at h
  exact h

theorem enough_reps {N a L H y T K E : ℕ} {P Q : Finset ℕ}
    (params : Parameters a L H T E) (he : N = arc a L) (hN : 0 < N)
    (hp : ∀ p ∈ P, p < N) (hq : ∀ q ∈ Q, q < N)
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N)
    (dense : 2*N*(P.card+Q.card) ≤ E*(P.card*Q.card))
    (main : 2*N*K ≤ H*(P.card*Q.card)) :
    L*K ≤ (reps a L H y P Q).card := by
  have ht := count_estimate params he hN hp hq safe
  have e : 0 < E := by exact_mod_cast params.2.2.1
  have h : E * (L*H*(P.card*Q.card)) ≤ E * ((reps a L H y P Q).card*N) +
      L*H*(N*P.card+N*Q.card) := by exact_mod_cast ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*E*N by positivity)
  have h1 := Nat.mul_le_mul_left (L*H) dense
  have h2 := Nat.mul_le_mul_left (E*L) main
  linarith

theorem power_room {x c i j : ℕ} (hx : 0 < x) (hc : c ≤ x) (h : i < j) :
    c*x^i ≤ x^j := by
  calc
    _ ≤ x*x^i := Nat.mul_le_mul_right _ hc
    _ = x^(i+1) := (pow_succ' x i).symm
    _ ≤ x^j := Nat.pow_le_pow_right hx h

theorem arc_limits {x a : ℕ} (hx : 100 ≤ x) (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251) :
    4*x^149 ≤ x^251 ∧ 8*x^400 ≤ arc a (4*x^149) ∧ arc a (4*x^149) ≤ 20*x^400 := by
  have hl : 4*x^149 ≤ x^251 := power_room (by omega) (by omega) (by decide)
  have eq : arc a (4*x^149) = (2*a+4*x^149)*(4*x^149) := by unfold arc; ring
  refine ⟨hl,?_,?_⟩
  · calc
      8*x^400 = 2*x^251*(4*x^149) := by ring
      _ ≤ _ := by rw [eq];exact Nat.mul_le_mul_right _ (by omega)
  · calc
      _ ≤ 5*x^251*(4*x^149) := by rw [eq];exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem admissible {x n a : ℕ} (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251) :
    Parameters a (4*x^149) (n^60) (n^16) (↑(n^6:ℕ)) := by
  have pos : 0 < n := by omega
  have power {k : ℕ} (hk : k ≤ 100) : n^k ≤ x := (Nat.pow_le_pow_right pos hk).trans hx
  have nx : n ≤ x := by simpa using power (by decide : 1 ≤ 100)
  have px : 0 < x := by omega
  have hl := (arc_limits (by omega : 100 ≤ x) ha ha').1
  have h6 := power (by decide : 6 ≤ 100)
  have h16 := power (by decide : 16 ≤ 100)
  have h1 : 8*(n^6)^2 ≤ n^16 := by
    rw [← pow_mul]
    exact power_room pos (by omega) (by decide)
  have h2 : 8*(n^16)^2 ≤ 4*x^149 := by
    calc
      _ = 8*n^(16*2) := by rw [pow_mul]
      _ ≤ n^100 := power_room pos (by omega) (by decide)
      _ ≤ x^149 := hx.trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 149))
      _ ≤ _ := by omega
  have h3 : 8*n^6*n^16 ≤ 4*x^149 := by
    calc
      _ = 8*n^(6+16) := by rw [pow_add,mul_assoc]
      _ ≤ n^100 := power_room pos (by omega) (by decide)
      _ ≤ x^149 := hx.trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 149))
      _ ≤ _ := by omega
  have h4 : 16*n^6*(2*a+4*x^149)*(n^16)^2 ≤ (4*x^149)^2 := by
    calc
      _ ≤ 16*x*(5*x^251)*x^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) (by omega)) (Nat.pow_le_pow_left h16 _)
      _ = 80*x^254 := by ring
      _ ≤ x^298 := power_room px (by omega) (by decide)
      _ ≤ _ := by rw [mul_pow,← pow_mul]; norm_num; omega
  have h5 : 16*n^6*(4*x^149) ≤ 2*a+4*x^149 := by
    calc
      _ ≤ 16*x*(4*x^149) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
      _ = 64*x^150 := by ring
      _ ≤ x^251 := power_room px (by omega) (by decide)
      _ ≤ _ := by omega
  have h7 : 16*n^6*n^16 ≤ n^60 := by
    rw [mul_assoc,← pow_add]
    exact power_room pos (by omega) (by decide)
  exact ⟨by positivity,by positivity,by positivity,by exact_mod_cast h1,
    by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4,
    by exact_mod_cast h5,by exact_mod_cast h7⟩

theorem arc_increasing {i L : ℕ} (a : ℕ) (h : i < L) : arc a i < arc a L := by
  unfold arc
  have hi := Nat.mul_le_mul_left (2*a) h.le
  have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  omega

theorem no_wrap {N a L H y Y : ℕ} {P Q : Finset ℕ}
    (he : N = arc a L) (hN : 8*Y ≤ N) (hH : H ≤ Y)
    (hu : 3*Y ≤ y) (hv : y ≤ 5*Y)
    (hp : ∀ p ∈ P, p ≤ Y) (hq : ∀ q ∈ Q, q ≤ Y) (z : (ℕ × ℕ) × (ℕ × ℕ))
    (hz : z ∈ choices L H P Q) : value a z < y+N ∧ y < value a z+N := by
  obtain ⟨hiu,hpq⟩ := mem_product.mp hz
  obtain ⟨hi,hu'⟩ := mem_product.mp hiu
  obtain ⟨hp',hq'⟩ := mem_product.mp hpq
  have hl := arc_increasing a (mem_range.mp hi)
  have ho := mem_range.mp hu'
  have h1 := hp _ hp'
  have h2 := hq _ hq'
  unfold value
  omega

theorem pool_sizes {n N x p q : ℕ} (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (hN : N ≤ 20*x^400)
    (hp : x^400 ≤ n^2*p) (hq : x^400 ≤ n^2*q) :
    2*N*(p+q) ≤ n^6*(p*q) ∧ 2*N*x^395 ≤ n^60*(p*q) := by
  have pos : 0 < n := by omega
  have h2 : n^2 ≤ x := (Nat.pow_le_pow_right pos (by decide : 2 ≤ 100)).trans hx
  have px : 0 < x := by have := Nat.one_le_pow 2 n (by omega);omega
  have h1 : 2*N ≤ 40*n^2*p := by rw [mul_assoc];omega
  have h2' : 2*N ≤ 40*n^2*q := by rw [mul_assoc];omega
  have e : 80*n^2 ≤ n^6 := power_room pos (by omega) (by decide)
  have eq : 40*n^2 ≤ n^60 := power_room pos (by omega) (by decide)
  have lb : x^395 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ ≤ x*x^395 := Nat.mul_le_mul_right _ h2
      _ = x^396 := (pow_succ' _ _).symm
      _ ≤ x^400 := Nat.pow_le_pow_right px (by decide)
      _ ≤ _ := hq
  constructor
  · apply le_trans _ (Nat.mul_le_mul_right (p*q) e)
    linarith [Nat.mul_le_mul_right q h1,Nat.mul_le_mul_right p h2']
  · calc
      _ ≤ n^60*p*q := Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_right p eq)) lb
      _ = _ := mul_assoc _ _ _

/-- For each prescribed y the two large primes, the adjustment and the
quadratic index together give enough solutions for the next block. -/
theorem many_reps {n a x y : ℕ} {P Q : Finset ℕ} (hn : 100 ≤ n)
    (hx : n^100 ≤ x) (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251)
    (hy : 3*x^400 ≤ y) (hy' : y ≤ 5*x^400)
    (hp : ∀ p ∈ P, p ≤ x^400) (hq : ∀ q ∈ Q, q ≤ x^400)
    (cp : x^400 ≤ n^2*P.card) (cq : x^400 ≤ n^2*Q.card) :
    4*x^149*x^395 ≤ (reps a (4*x^149) (n^60) y P Q).card := by
  have pos : 0 < n := by omega
  have nx : n ≤ x := by
    simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 100)).trans hx
  have px : 0 < x := by omega
  have py : 0 < x^400 := by positivity
  have hH : n^60 ≤ x^400 := by
    apply le_trans ((Nat.pow_le_pow_right pos (by decide : 60 ≤ 100)).trans hx)
    simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)
  obtain ⟨_,l,u⟩ := arc_limits (by omega : 100 ≤ x) ha ha'
  obtain ⟨dense,main⟩ := pool_sizes hn hx u cp cq
  exact enough_reps (admissible hn hx ha ha') rfl (by omega)
    (fun p h => by have := hp p h; omega) (fun q h => by have := hq q h; omega)
    (no_wrap rfl l hH hy hy' hp hq) dense main

end Shannon

namespace Shannon
open OMA.S_oeis_a365059 Finset

/-- Conditions ensuring the adjustable interval is long enough but
each product realizing an adjustment is inexpensive. -/
def Scale (n m : ℕ) : Prop :=
  100 ≤ m ∧ m^10 ≤ 2^m ∧ 2100*n ≤ 2^m ∧ n^60 ≤ 2^(12*m) ∧ 12*m*m^10 ≤ n

theorem scales : ∃ N : ℕ, ∀ n ≥ N, ∃ m, Scale n m := by
  obtain ⟨M,hM⟩ := scale_growth 10
  obtain ⟨K,hK⟩ := scale_growth 12
  refine ⟨2^(M+K+100000+12*16^11),?_⟩
  intro n hn
  let s := Nat.log 2 n
  have ls : M+K+100000+12*16^11 ≤ s := Nat.le_log_of_pow_le (by decide) hn
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have sn : 2^s ≤ n := Nat.pow_log_le_self _ np.ne'
  have ns : n < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  let m := 8*(s+1)
  have ls' : s ≤ m := by unfold m; omega
  have sp : s ≤ n := (Nat.lt_two_pow_self.trans_le sn).le
  have np8 : n^8 ≤ 2^m := by
    unfold m
    rw [mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left ns.le _
  refine ⟨m,by omega,hM _ (by omega),?_,?_,?_⟩
  · apply le_trans _ np8
    simpa using power_room np (show 2100 ≤ n by omega) (by decide : 1 < 8)
  · calc
      _ ≤ (n^8)^12 := by rw [← pow_mul]; exact Nat.pow_le_pow_right np (by decide)
      _ ≤ (2^m)^12 := Nat.pow_le_pow_left np8 _
      _ = _ := by rw [← pow_mul,mul_comm m]
  · have sm : m ≤ 16*s := by unfold m; omega
    calc
      _ = 12*m^11 := by ring
      _ ≤ 12*(16*s)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm _)
      _ = 12*16^11*s^11 := by rw [mul_pow,mul_assoc]
      _ ≤ s*s^11 := Nat.mul_le_mul_right _ (by omega)
      _ = s^12 := (pow_succ' s 11).symm
      _ ≤ _ := (hK _ (by omega)).trans sn

def Adjust (n x b : ℕ) (S : Finset ℕ) (B : ℕ → Finset ℕ) : Prop :=
  ∀ u < n^60, B u ⊆ S ∧ (∏ t ∈ B u, t) ≤ x ∧ (∑ t ∈ B u, t) = b+u

theorem make_adjustments {d x n m : ℕ} (eq : x = 2^n)
    (hs : Scale n m) (hd : d.primeFactors.card ≤ 2100*n) :
    ∃ S ⊆ x.primesLE \ d.primeFactors, S.card ≤ x ∧
      ∃ b ≤ x, ∃ B, Adjust n x b S B := by
  classical
  obtain ⟨hm,hex,hf,hhu,hle⟩ := hs
  have hm1 : 1 ≤ m^10 := Nat.one_le_pow _ _ (by omega)
  have hm2 : 12*m ≤ n := (Nat.le_mul_of_pos_right _ hm1).trans hle
  have hl : 2^(12*m) ≤ x := by rw [eq];exact Nat.pow_le_pow_right (by decide) hm2
  obtain ⟨S,ss,cs,b,hb,h⟩ := digit_interval hm hex (hd.trans hf)
  have reps : ∀ u < n^60, ∃ A ⊆ S, (∏ t ∈ A, t) ≤ x ∧ (∑ t ∈ A, t) = b+u := by
    intro u hu
    obtain ⟨A,sa,e⟩ := h u (hu.le.trans hhu)
    rw [one_mul] at e
    refine ⟨A,sa,?_,e⟩
    calc
      _ ≤ ∏ _ ∈ A, 2^(12*m) := prod_le_prod' fun t ht =>
          Nat.le_of_mem_primesLE (mem_sdiff.mp (ss (sa ht))).1
      _ = 2^(12*m*A.card) := by rw [pow_mul 2 (12*m)];simp
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left _ ((card_le_card sa).trans cs)).trans hle)
      _ = x := eq.symm
  choose! B sb cB eB using reps
  refine ⟨S,ss.trans (sdiff_subset_sdiff (Nat.primesLE_mono hl) Subset.rfl),?_,b,?_,B,?_⟩
  · exact cs.trans (hex.trans ((Nat.pow_le_pow_right (by decide) (by omega : m ≤ 12*m)).trans hl))
  · exact hb.trans ((Nat.pow_le_pow_right (by decide) (by omega : 10*m ≤ 12*m)).trans hl)
  · exact fun u hu => ⟨sb u hu,cB u hu,eB u hu⟩

/-- Pick a narrow arc of differences of squares at the desired offsets.
Only the elementary rounding inequalities for the two square roots enter. -/
theorem place_arc {A b R Y V : ℕ} (_hv : 0 < V) (hr : 0 < R)
    (ha : A ≤ V^2) (hb : b ≤ Y) (h1 : 4*R ≤ Y)
    (h2 : 6*Y ≤ V) (h3 : 6*V ≤ R^2) (_h4 : R ≤ V) :
    ∃ M a C : ℕ, M ≤ 2*V ∧ R ≤ a ∧ a ≤ 2*R ∧
      4*Y ≤ C ∧ C ≤ 5*Y ∧ M^2=A+b+a^2+C := by
  let T := A+b+R^2+4*Y
  let M := T.sqrt + 1
  have tv : T < (2*V)^2 := by
    unfold T
    nlinarith
  have mv : M ≤ 2*V := by
    have lt : T.sqrt^2 < (2*V)^2 := (Nat.sqrt_le' T).trans_lt tv
    unfold M
    by_contra! h
    exact lt.not_ge (Nat.pow_le_pow_left (by omega) 2)
  have tm : T < M^2 := Nat.lt_succ_sqrt' T
  have mu : M^2 ≤ T+2*M := by
    unfold M
    nlinarith [Nat.sqrt_le' T]
  let W := M^2 - (A+b+4*Y)
  have ew : M^2=A+b+4*Y+W := by unfold W;unfold T at tm;omega
  let a := W.sqrt
  have low : R ≤ a := Nat.le_sqrt'.mpr (by unfold T at tm;omega)
  have bound : W ≤ R^2+2*M := by unfold T at mu;omega
  have wa : a^2 ≤ W := Nat.sqrt_le' W
  have upper : a ≤ 2*R := by nlinarith
  have aw : W ≤ a^2+2*a := by
    have he : W < (a+1)^2 := Nat.lt_succ_sqrt' W
    nlinarith
  exact ⟨M,a,4*Y+(W-a^2),mv,low,upper,by omega,by omega,by omega⟩

theorem choose_arc {A b x : ℕ} (hx : 100 ≤ x) (ha : A ≤ x^1000) (hb : b ≤ x) :
    ∃ M a C : ℕ, M ≤ 2*x^500 ∧ x^251 ≤ a ∧ a ≤ 2*x^251 ∧
      4*x^400 ≤ C ∧ C ≤ 5*x^400 ∧ M^2=A+b+a^2+C := by
  have pos : 0 < x := by omega
  have h1 : 4*x^251 ≤ x^400 := power_room pos (by omega) (by decide)
  have h2 : 6*x^400 ≤ x^500 := power_room pos (by omega) (by decide)
  have h3 : 6*x^500 ≤ (x^251)^2 := by
    rw [← pow_mul]
    exact power_room pos (by omega) (by decide)
  have h4 : x^251 ≤ x^500 := Nat.pow_le_pow_right pos (by decide)
  have aa : A ≤ (x^500)^2 := by rw [← pow_mul]; exact ha
  have bb : b ≤ x^400 := hb.trans (by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 400))
  exact place_arc (by positivity) (by positivity) aa bb h1 h2 h3 h4

theorem state_on_arc {x a i M y : ℕ} (hx : 100 ≤ x) (hm : M ≤ 2*x^500)
    (hy : 0 < y) (eq : M^2=a^2+arc a i+y) :
    y ≤ x^1001 ∧ sopf y ≤ x^501 := by
  have ha : a^2+arc a i = (a+i)^2 := by unfold arc;ring
  rw [ha] at eq
  have lt : a+i < M := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have e : y = (M-(a+i))*(M+(a+i)) := by
    have es := Nat.sub_add_cancel lt.le
    nlinarith [congrArg (fun t : ℕ => t^2) es]
  constructor
  · calc
      _ ≤ M^2 := by omega
      _ ≤ (2*x^500)^2 := Nat.pow_le_pow_left hm _
      _ = 4*x^1000 := by ring
      _ ≤ _ := power_room (by omega) (by omega) (by decide)
  · calc
      _ ≤ (M-(a+i))+(M+(a+i)) := by
        rw [e]
        exact (sum_mul (by omega) (by omega)).trans
          (Nat.add_le_add (sum_upper _).1 (sum_upper _).1)
      _ ≤ 4*x^500 := by omega
      _ ≤ _ := power_room (by omega) (by omega) (by decide)

/-- A coarse lower bound that allows removing all primes used by earlier pools. -/
theorem outside_count {n x b : ℕ} {F : Finset ℕ} (hn : 100000 ≤ n) (eq : x = 2^n)
    (hb : 10 ≤ b) (hb' : b ≤ 400) (hf : F.card ≤ 4*x^(b-2)) :
    4*x^b ≤ n^2 * ((x^b).primesLE \ F).card := by
  let c := ((x^b).primesLE \ F).card
  have nx : n ≤ x := eq ▸ Nat.lt_two_pow_self.le
  have px : 0 < x := by omega
  have bn : n*b ≤ 400*n := by nlinarith
  have le : x^b ≤ n*b*(c+F.card+1) := by
    have big : 3 ≤ n*b :=
      (show 3 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have he : 2^(n*b) = x^b := by rw [pow_mul,eq]
    have hc := primes_outside big F
    rw [he] at hc
    exact hc
  have rem : 2*(n*b)*(F.card+1) ≤ x^b := by
    have h : 0 < x^(b-2) := by positivity
    calc
      _ ≤ 2*(400*x)*(5*x^(b-2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4000*x*x^(b-2) := by ring
      _ ≤ (x*x)*x^(b-2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right x (by omega))
      _ = _ := by rw [← sq,← pow_add,show 2+(b-2)=b by omega]
  have hbig : 8*(n*b) ≤ n^2 := by nlinarith
  change 4*x^b ≤ n^2*c
  apply le_trans _ (Nat.mul_le_mul_right c hbig)
  linarith

theorem split_stock {V : Finset ℕ} {Y N : ℕ} (hn : 0 < N) (hy : N ≤ Y)
    (h : 4*Y ≤ N*V.card) :
    ∃ P ⊆ V, ∃ Q ⊆ V, Disjoint P Q ∧ Y ≤ N*P.card ∧ Y ≤ N*Q.card := by
  obtain ⟨P,hP,cP⟩ := exists_subset_card_eq
    (show V.card/2 ≤ V.card from Nat.div_le_self _ _)
  refine ⟨P,hP,V \ P,sdiff_subset,disjoint_sdiff_self_right,?_,?_⟩
  · have g := Nat.mul_le_mul_left N (show V.card ≤ P.card+P.card+1 by omega)
    rw [mul_add,mul_add,mul_one] at g
    omega
  · rw [card_sdiff_of_subset hP]
    have g := Nat.mul_le_mul_left N (show V.card ≤ V.card-P.card+(V.card-P.card) by omega)
    rw [mul_add] at g
    omega

theorem choose_lower {N R B : ℕ} (hb : R*B+R ≤ N) : B^R ≤ N.choose R := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos R)
  calc
    _ ≤ R^R * B^R := Nat.mul_le_mul_right _ (Nat.factorial_le_pow R)
    _ = (R*B)^R := (mul_pow _ _ _).symm
    _ ≤ (N+1-R)^R := Nat.pow_le_pow_left (by omega) _
    _ ≤ N.descFactorial R := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

theorem stock_size {n x r : ℕ} {U : Finset ℕ} (hn : 100000 ≤ n)
    (hx : n^100 ≤ x) (hr : r ≤ n^14) (hu : 4*x^10 ≤ n^2*U.card) :
    x^(9*(r+7)) ≤ (U.powersetCard (r+7)).card := by
  have np : 0 < n := by omega
  have rn : r+7 ≤ n^15 := by
    have hp : 0 < n^14 := by positivity
    rw [pow_succ]
    nlinarith
  have a : n^2*(r+7) ≤ x := by
    calc
      _ ≤ n^2*n^15 := Nat.mul_le_mul_left _ rn
      _ = n^17 := (pow_add n 2 15).symm
      _ ≤ _ := (Nat.pow_le_pow_right np (by decide : 17 ≤ 100)).trans hx
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have ax : x ≤ x^10 := by simpa using Nat.pow_le_pow_right xp (by decide : 1 ≤ 10)
  rw [card_powersetCard,pow_mul]
  apply choose_lower
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  rw [mul_add, ← mul_assoc]
  have b := Nat.mul_le_mul_right (x^9) a
  rw [← pow_succ', show (9:ℕ) + 1 = 10 by rfl] at b
  omega

/-- Prime sets for the offset adjustment, padding and two long sums.
The sets are kept disjoint so that factorization remembers each choice. -/
structure Pools (n x d : ℕ) (S U P Q : Finset ℕ) : Prop where
  small : S ⊆ x.primesLE \ d.primeFactors
  pad : U ⊆ (x^10).primesLE \ (d.primeFactors ∪ S)
  left : P ⊆ (x^400).primesLE \ (d.primeFactors ∪ S ∪ U)
  right : Q ⊆ (x^400).primesLE \ (d.primeFactors ∪ S ∪ U)
  separate : Disjoint P Q
  countU : 4*x^10 ≤ n^2*U.card
  countP : x^400 ≤ n^2*P.card
  countQ : x^400 ≤ n^2*Q.card

theorem get_pools {n x d : ℕ} {S : Finset ℕ} (hn : 100000 ≤ n)
    (hx : n^100 ≤ x) (eq : x = 2^n) (hd : d.primeFactors.card ≤ x)
    (hs : S ⊆ x.primesLE \ d.primeFactors) (cs : S.card ≤ x) :
    ∃ U P Q : Finset ℕ, Pools n x d S U P Q := by
  let F := d.primeFactors ∪ S
  let U := (x^10).primesLE \ F
  have cf : F.card ≤ 2*x := by
    have := card_union_le d.primeFactors S
    unfold F
    omega
  have nx : n ≤ x := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 100)).trans hx
  have px : 0 < x := by omega
  have xpow {k : ℕ} (hk : 1 ≤ k) : x ≤ x^k := by simpa using Nat.pow_le_pow_right px hk
  have big : 4*x^10 ≤ n^2*U.card :=
    outside_count hn eq (by decide) (by decide) (by have := xpow (by decide : 1 ≤ 10-2);omega)
  have cu : U.card ≤ x^10+1 := by
    have sub : U ⊆ range (x^10+1) := fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1))
    simpa using card_le_card sub
  have high : (F ∪ U).card ≤ 4*x^(400-2) := by
    have := card_union_le F U
    have hl := xpow (by decide : 1 ≤ 10)
    have hm := Nat.pow_le_pow_right px (by decide : 10 ≤ 400-2)
    omega
  have hh := outside_count hn eq (by decide) (by decide) high
  have hn2 : n^2 ≤ x^400 := ((Nat.pow_le_pow_right (by omega : 0 < n)
      (by decide : 2 ≤ 100)).trans hx).trans (xpow (by decide))
  obtain ⟨P,hp,Q,hq,dis,cp,cq⟩ := split_stock (by positivity) hn2 hh
  exact ⟨U,P,Q,hs,Subset.rfl,hp,hq,dis,big,cp,cq⟩

theorem padding_size {n x r : ℕ} (hn : 100000 ≤ n)
    (hx : n^100 ≤ x) (hr : r ≤ n^14) : r+7 ≤ x := by
  have np : 0 < n := by omega
  have hp : 0 < n^14 := by positivity
  apply le_trans _ ((Nat.pow_le_pow_right np (by decide : 15 ≤ 100)).trans hx)
  rw [pow_succ]
  nlinarith

theorem padding_sum {n x r d : ℕ} {S U P Q A : Finset ℕ} (hn : 100000 ≤ n)
    (hx : n^100 ≤ x) (hr : r ≤ n^14) (hu : Pools n x d S U P Q)
    (hA : A ∈ U.powersetCard (r+7)) : (∑ p ∈ A, p) ≤ x^400 := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
  have pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  calc
    _ ≤ ∑ _p ∈ A, x^10 :=
      sum_le_sum fun p hp => Nat.le_of_mem_primesLE (mem_sdiff.mp (hu.pad (sa hp))).1
    _ = (r+7)*x^10 := by simp [ca]
    _ ≤ x^400 := power_room pos (padding_size hn hx hr) (by decide)

/-- The primes in P and Q are supplemented by any padding subset
of the given size. Retain the index to be selected by averaging. -/
abbrev Representation := Finset ℕ × ((ℕ × ℕ) × (ℕ × ℕ))

def candidates (r a L H C : ℕ) (U P Q : Finset ℕ) : Finset Representation :=
  (U.powersetCard (r+7) ×ˢ choices L H P Q).filter
    (fun z => value a z.2 = C - ∑ t ∈ z.1, t)

theorem candidates_size (r a L H C : ℕ) (U P Q : Finset ℕ) :
    (candidates r a L H C U P Q).card =
      ∑ A ∈ U.powersetCard (r+7), (reps a L H (C - ∑ t ∈ A, t) P Q).card := by
  unfold candidates reps
  rw [card_filter,sum_product]
  simp only [card_filter]

theorem pick_index {α : Type} (R : Finset α) (f : α → ℕ) {L K : ℕ}
    (hl : 0 < L) (hf : ∀ t ∈ R, f t < L) (hc : L*K ≤ R.card) :
    ∃ i < L, K ≤ (R.filter fun t => f t=i).card := by
  by_contra! no
  apply (not_lt_of_ge hc)
  calc
    _ = ∑ i ∈ range L, (R.filter fun t => f t=i).card :=
      card_eq_sum_card_fiberwise (f := f) (fun t ht => mem_range.mpr (hf t ht))
    _ < ∑ _ ∈ range L, K := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne')
        (fun i hi => no i (mem_range.mp hi))
    _ = _ := by simp

def Fits (n x r a C i : ℕ) (U P Q : Finset ℕ) (z : Representation) : Prop :=
  z.1 ∈ U.powersetCard (r+7) ∧ z.2.1.1=i ∧ z.2.1.2 < n^60 ∧
  z.2.2.1 ∈ P ∧ z.2.2.2 ∈ Q ∧
  arc a i + z.2.1.2 + (z.2.2.1 + z.2.2.2) + (∑ t ∈ z.1, t) = C ∧
  i < 4*x^149

theorem select_many {n x r d a C : ℕ} {S U P Q : Finset ℕ}
    (hn : 100000 ≤ n) (hx : n^100 ≤ x) (hr : r ≤ n^14)
    (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251) (hl : 4*x^400 ≤ C)
    (hu : C ≤ 5*x^400) (pool : Pools n x d S U P Q) :
    ∃ i < 4*x^149, ∃ R : Finset Representation, x^(458+9*r) ≤ R.card ∧
      ∀ z ∈ R, Fits n x r a C i U P Q z := by
  let L := 4*x^149
  let R := candidates r a L (n^60) C U P Q
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have cp := pool.countP
  have cq := pool.countQ
  have hp : ∀ p ∈ P, p ≤ x^400 :=
    fun p h => Nat.le_of_mem_primesLE (mem_sdiff.mp (pool.left h)).1
  have hq : ∀ q ∈ Q, q ≤ x^400 :=
    fun q h => Nat.le_of_mem_primesLE (mem_sdiff.mp (pool.right h)).1
  have bound : L*x^(458+9*r) ≤ R.card := by
    calc
      _ = x^(9*(r+7)) * (L*x^395) := by
        rw [show 458+9*r=9*(r+7)+395 by omega,pow_add]
        ac_rfl
      _ ≤ (U.powersetCard (r+7)).card * (L*x^395) :=
        Nat.mul_le_mul_right _ (stock_size hn hx hr pool.countU)
      _ = ∑ _A ∈ U.powersetCard (r+7), L*x^395 := by simp
      _ ≤ _ := by
        unfold R
        rw [candidates_size]
        apply sum_le_sum
        intro A hA
        have hs := padding_sum hn hx hr pool hA
        exact many_reps (by omega) hx ha ha' (by omega) (by omega) hp hq cp cq
  have index (z : Representation) (hz : z ∈ R) : z.2.1.1 < L := by
    obtain ⟨hm,_⟩ := mem_filter.mp hz
    have ch := (mem_product.mp hm).2
    exact mem_range.mp (mem_product.mp (mem_product.mp ch).1).1
  obtain ⟨i,hi,hc⟩ := pick_index R (fun z => z.2.1.1) (by unfold L;positivity) index bound
  refine ⟨i,hi,_,hc,?_⟩
  intro z hz
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  obtain ⟨hs,ev⟩ := mem_filter.mp hm
  obtain ⟨hA,hch⟩ := mem_product.mp hs
  obtain ⟨hiu,hpq⟩ := mem_product.mp hch
  have hsum := padding_sum hn hx hr pool hA
  refine ⟨hA,he,mem_range.mp (mem_product.mp hiu).2,
    (mem_product.mp hpq).1,(mem_product.mp hpq).2,?_,hi⟩
  unfold value at ev
  rw [he] at ev
  omega

/-- A support remembers the choices from the two prime pools and
the padding set. The last subset contributes the smooth shift. -/
def bundle (A B : Finset ℕ) (p q : ℕ) : Finset ℕ := insert p (insert q (A ∪ B))

def multiplier (A B : Finset ℕ) (p q : ℕ) : ℕ := ∏ t ∈ bundle A B p q, t

variable {n x d : ℕ} {S U P Q : Finset ℕ}

theorem Pools.pad_fresh (h : Pools n x d S U P Q) {t : ℕ} (ht : t ∈ U) :
    t ∉ d.primeFactors ∧ t ∉ S := by
  have hn := (mem_sdiff.mp (h.pad ht)).2
  exact ⟨fun e => hn (mem_union_left _ e),fun e => hn (mem_union_right _ e)⟩

theorem Pools.extra_fresh (h : Pools n x d S U P Q) {t : ℕ} (ht : t ∈ P ∨ t ∈ Q) :
    t ∉ d.primeFactors ∧ t ∉ S ∧ t ∉ U := by
  have hn := (mem_sdiff.mp (ht.elim (@h.left t) (@h.right t))).2
  exact ⟨fun e => hn (mem_union_left _ (mem_union_left _ e)),
    fun e => hn (mem_union_left _ (mem_union_right _ e)),fun e => hn (mem_union_right _ e)⟩

theorem Pools.bundle_primes (h : Pools n x d S U P Q) {p q : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ U) (hb : B ⊆ S) (hp : p ∈ P) (hq : q ∈ Q) :
    (∀ t ∈ bundle A B p q, t.Prime) ∧ Disjoint d.primeFactors (bundle A B p q) := by
  have f (t : ℕ) (ht : t ∈ bundle A B p q) : t.Prime ∧ t ∉ d.primeFactors := by
    simp only [bundle,mem_insert,mem_union] at ht
    rcases ht with rfl|rfl|ht|ht
    · exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.left hp)).1,
        (h.extra_fresh (Or.inl hp)).1⟩
    · exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.right hq)).1,
        (h.extra_fresh (Or.inr hq)).1⟩
    · exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.pad (ha ht))).1,
        (h.pad_fresh (ha ht)).1⟩
    · exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.small (hb ht))).1,
        (mem_sdiff.mp (h.small (hb ht))).2⟩
  exact ⟨fun t ht => (f t ht).1,disjoint_left.mpr fun t h1 h2 => (f t h2).2 h1⟩

theorem Pools.bundle_equalities (h : Pools n x d S U P Q) {p q : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ U) (hb : B ⊆ S) (hp : p ∈ P) (hq : q ∈ Q) :
    multiplier A B p q = p*(q*((∏ t ∈ A, t)*(∏ t ∈ B, t))) ∧
    (∑ t ∈ bundle A B p q, t) = p+(q+((∑ t ∈ A, t)+(∑ t ∈ B, t))) := by
  have dis : Disjoint A B :=
    disjoint_left.mpr fun t ht he => (h.pad_fresh (ha ht)).2 (hb he)
  have out (t : ℕ) (ht : t ∈ P ∨ t ∈ Q) : t ∉ A ∪ B := by
    have c := (h.extra_fresh ht).2
    intro e
    exact (mem_union.mp e).elim (fun e => c.2 (ha e)) (fun e => c.1 (hb e))
  have hnq := out q (Or.inr hq)
  have hnp : p ∉ insert q (A ∪ B) := by
    intro e
    rcases mem_insert.mp e with rfl|he
    · exact disjoint_left.mp h.separate hp hq
    · exact out p (Or.inl hp) he
  unfold multiplier bundle
  rw [prod_insert hnp,prod_insert hnq,prod_union dis,sum_insert hnp,sum_insert hnq,sum_union dis]
  exact ⟨rfl,rfl⟩

theorem Pools.decode (h : Pools n x d S U P Q) {p q p' q' : ℕ} {A B A' B' : Finset ℕ}
    (ha : A ⊆ U) (hb : B ⊆ S) (hp : p ∈ P) (hq : q ∈ Q)
    (ha' : A' ⊆ U) (hb' : B' ⊆ S) (hp' : p' ∈ P) (hq' : q' ∈ Q)
    (e : multiplier A B p q = multiplier A' B' p' q') :
    A=A' ∧ p=p' ∧ q=q' := by
  have he : bundle A B p q = bundle A' B' p' q' := by
    have hh := congrArg Nat.primeFactors e
    unfold multiplier at hh
    rwa [Nat.primeFactors_prod (h.bundle_primes ha hb hp hq).1,
      Nat.primeFactors_prod (h.bundle_primes ha' hb' hp' hq').1] at hh
  have aux {C D : Finset ℕ} {u v : ℕ} (sc : C ⊆ U) (sd : D ⊆ S)
      (hu : u ∈ P) (hv : v ∈ Q) : bundle C D u v ∩ U = C := by
    refine Finset.ext fun t => ?_
    have hnu := (h.extra_fresh (Or.inl hu)).2.2
    have hnv := (h.extra_fresh (Or.inr hv)).2.2
    simp only [bundle,mem_inter,mem_insert,mem_union]
    constructor
    · rintro ⟨rfl|rfl|hc|hd,ht⟩
      · exact (hnu ht).elim
      · exact (hnv ht).elim
      · exact hc
      · exact ((h.pad_fresh ht).2 (sd hd)).elim
    · exact fun hc => ⟨Or.inr (Or.inr (Or.inl hc)),sc hc⟩
  have sub (t : ℕ) (ht : t ∈ P ∨ t ∈ Q) (hm : t ∈ bundle A B p q) :
      t=p' ∨ t=q' := by
    rw [he] at hm
    have hn := (h.extra_fresh ht).2
    simp only [bundle,mem_insert,mem_union] at hm
    rcases hm with a|b|c|d
    · exact Or.inl a
    · exact Or.inr b
    · exact (hn.2 (ha' c)).elim
    · exact (hn.1 (hb' d)).elim
  refine ⟨?_,?_,?_⟩
  · rw [← aux ha hb hp hq,he,aux ha' hb' hp' hq']
  · exact (sub p (Or.inl hp) (mem_insert_self _ _)).resolve_right
      (fun eq => disjoint_left.mp h.separate hp (eq.symm ▸ hq'))
  · exact (sub q (Or.inr hq) (mem_insert_of_mem (mem_insert_self _ _))).resolve_left
      (fun eq => disjoint_left.mp h.separate (eq.symm ▸ hp') hq)

/-- Multiply the chosen prime subsets. The dimensions of the intermediate
pools were chosen with a little room left at this step. -/
theorem Pools.multiplier_bound {r : ℕ} (h : Pools n x d S U P Q) (xp : 0 < x)
    {p q : ℕ} {A B : Finset ℕ} (ha : A ∈ U.powersetCard (r+7)) (hb : B ⊆ S)
    (hp : p ∈ P) (hq : q ∈ Q) (cost : (∏ t ∈ B, t) ≤ x) :
    0 < multiplier A B p q ∧ multiplier A B p q ≤ x^(880+10*r) := by
  obtain ⟨hA,cA⟩ := mem_powersetCard.mp ha
  have left := Nat.le_of_mem_primesLE (mem_sdiff.mp (h.left hp)).1
  have right := Nat.le_of_mem_primesLE (mem_sdiff.mp (h.right hq)).1
  have a : (∏ t ∈ A, t) ≤ (x^10)^(r+7) := by
    calc
      _ ≤ ∏ _ ∈ A, x^10 :=
        prod_le_prod' fun t ht => Nat.le_of_mem_primesLE (mem_sdiff.mp (h.pad (hA ht))).1
      _ = _ := by simp [cA]
  have hi := (h.bundle_primes hA hb hp hq).1
  refine ⟨prod_pos (fun t ht => (hi t ht).pos),?_⟩
  rw [(h.bundle_equalities hA hb hp hq).1]
  calc
    _ ≤ x^400*(x^400*((x^10)^(r+7)*x)) :=
      Nat.mul_le_mul left (Nat.mul_le_mul right (Nat.mul_le_mul a cost))
    _ = x^(400+(400+(10*(r+7)+1))) := by
      rw [pow_add x 400,pow_add x 400,pow_succ x (10*(r+7)),pow_mul x 10]
    _ ≤ _ := Nat.pow_le_pow_right xp (by omega)

theorem Pools.multiplier_sum (h : Pools n x d S U P Q) (hd : 0 < d)
    {p q : ℕ} {A B : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ S)
    (hp : p ∈ P) (hq : q ∈ Q) :
    sopf (d * multiplier A B p q) =
      sopf d + (p+(q+((∑ t ∈ A, t)+(∑ t ∈ B, t)))) := by
  obtain ⟨pri,dis⟩ := h.bundle_primes ha hb hp hq
  have pos : 0 < multiplier A B p q := prod_pos (fun t ht => (pri t ht).pos)
  have eq : (multiplier A B p q).primeFactors = bundle A B p q :=
    Nat.primeFactors_prod pri
  have fresh : Disjoint d.primeFactors (multiplier A B p q).primeFactors := eq.symm ▸ dis
  rw [sum_extra hd pos fresh]
  unfold sopf
  rw [eq,(h.bundle_equalities ha hb hp hq).2]

end Shannon

namespace Shannon

open OMA.S_oeis_a365059 Finset

/-- Decode the integer given by each Fourier representation. -/
def encode (B : ℕ → Finset ℕ) (z : Representation) : ℕ :=
  multiplier z.1 (B z.2.1.2) z.2.2.1 z.2.2.2

theorem encode_injective {n x b d a C i r : ℕ} {S U P Q : Finset ℕ}
    {B : ℕ → Finset ℕ} (pool : Pools n x d S U P Q) (adj : Adjust n x b S B)
    {R : Finset Representation} (f : ∀ z ∈ R, Fits n x r a C i U P Q z) :
    Set.InjOn (encode B) R := by
  rintro ⟨A,⟨i₁,u⟩,p,q⟩ hz ⟨A',⟨i₂,u'⟩,p',q'⟩ hw e
  obtain ⟨hA,hi,hu,hp,hq,he,_⟩ := f _ hz
  obtain ⟨hA',hi',hu',hp',hq',he',_⟩ := f _ hw
  obtain ⟨eqA,eqp,eqq⟩ := pool.decode (mem_powersetCard.mp hA).1 (adj _ hu).1 hp hq
    (mem_powersetCard.mp hA').1 (adj _ hu').1 hp' hq' e
  change A=A' at eqA
  change p=p' at eqp
  change q=q' at eqq
  change i₁=i at hi
  change i₂=i at hi'
  subst A' p' q' i₁ i₂
  have eq : u=u' := by
    change arc a i + u + (p+q) + (∑ t ∈ A,t) = C at he
    change arc a i + u' + (p+q) + (∑ t ∈ A,t) = C at he'
    omega
  subst u'
  rfl

theorem encoded_term {n x b d a C i r : ℕ} {S U P Q : Finset ℕ}
    {B : ℕ → Finset ℕ} (xp : 0 < x) (hd : 0 < d)
    (pool : Pools n x d S U P Q) (adj : Adjust n x b S B)
    (bl : Block d (x^(880+10*r))) (z : Representation)
    (f : Fits n x r a C i U P Q z) :
    ∃ t : ℕ, v t = d * encode B z ∧ D t = sopf d + b + (C - arc a i) := by
  obtain ⟨hA,_,hu,hp,hq,he,_⟩ := f
  obtain ⟨hs,hcost,hb⟩ := adj _ hu
  obtain ⟨hj,hj'⟩ := pool.multiplier_bound xp hA hs hp hq hcost
  obtain ⟨t,ht⟩ := bl _ hj hj'
  refine ⟨t,ht,?_⟩
  rw [D,ht,pool.multiplier_sum hd (mem_powersetCard.mp hA).1 hs hp hq,hb]
  omega

theorem compress_level {n r m : ℕ} (hn : 100000 ≤ n) (hx : n^100 ≤ 2^n)
    (hr : r ≤ n^14) (hs : Scale n m) (old : Level n r) : NextLevel n r := by
  classical
  let x := 2^n
  have eq : x=2^n := rfl
  have px : 0 < x := by unfold x;positivity
  have nx : n ≤ x := Nat.lt_two_pow_self.le
  have xx : 100 ≤ x := by omega
  obtain ⟨d,hd,hd',ha,bl⟩ := old
  rw [← pow_mul,mul_comm n] at hd'
  have nd := support_size hd hd'
  obtain ⟨S,ss,cs,b,hb,B,adj⟩ := make_adjustments eq hs nd
  have dl : d.primeFactors.card ≤ x := by
    obtain ⟨hm,_,hh,_,ht⟩ := hs
    have mp : 0 < m^10 := by positivity
    have ml := (Nat.le_mul_of_pos_right (12*m) mp).trans ht
    exact (nd.trans hh).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨U,P,Q,pool⟩ := get_pools hn hx eq dl ss cs
  obtain ⟨M,a,C,hm,h1,h2,h3,h4,h5⟩ := choose_arc xx ha hb
  obtain ⟨i,_,R,cr,f⟩ := select_many hn hx hr h1 h2 h3 h4 pool
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) cr)
  obtain ⟨_,_,_,hp,_,he,_⟩ := f z hz
  have hpos : 0 < z.2.2.1 := (Nat.prime_of_mem_primesLE (mem_sdiff.mp (pool.left hp)).1).pos
  let y := sopf d + b + (C - arc a i)
  have yp : 0 < y := by unfold y;omega
  have ye : M^2 = a^2 + arc a i + y := by unfold y;omega
  obtain ⟨yb,ys⟩ := state_on_arc xx hm yp ye
  refine ⟨y,yp,yb,ys,block_of_hits hd yp (R.image (encode B)) ?_ ?_⟩
  · rw [card_image_of_injOn (encode_injective pool adj f)]
    exact cr
  · intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact encoded_term px hd pool adj bl w (f w hw)

/-- Scott Shannon's greedy sequence is a permutation of the integers at least two. -/
theorem permutation :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  obtain ⟨N,hN⟩ := scales
  obtain ⟨K,hK⟩ := scale_growth 100
  apply permutation_of_compression
  refine ⟨N+K+100000,?_⟩
  intro n hn r hr
  obtain ⟨m,hm⟩ := hN n (by omega)
  exact compress_level (by omega) (hK n (by omega)) hr hm

end Shannon

#print axioms Shannon.first_block
#print axioms Shannon.digit_interval
#print axioms Shannon.terminal_prime
#print axioms Shannon.permutation_of_compression
#print axioms Shannon.wave_low
#print axioms Shannon.wave_middle
#print axioms Shannon.smooth_bound
#print axioms Shannon.mode_energy
#print axioms Shannon.many_reps
#print axioms Shannon.scales
#print axioms Shannon.make_adjustments
#print axioms Shannon.state_on_arc
#print axioms Shannon.select_many
#print axioms Shannon.Pools.decode
#print axioms Shannon.Pools.multiplier_bound
#print axioms Shannon.Pools.multiplier_sum
#print axioms Shannon.encode_injective
#print axioms Shannon.encoded_term
#print axioms Shannon.compress_level
#print axioms Shannon.permutation
