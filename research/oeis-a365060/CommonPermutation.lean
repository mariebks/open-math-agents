import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# The permutation conjecture for OEIS A365060

Scott R. Shannon, https://oeis.org/A365060 . The definitions are from
Sudharsan Rajendiran's statement at Left to Solve, with the positive
candidate condition restored in `next` as discussed in issue 111612.
This is the positive-candidate problem. It has second term 4.

Parts of the prime sum and residue arguments are adapted from our proof of
A365059. The common divisor rule here gives a shorter proof. Choose a
prime witnessing each admissible step. If all cofactors were bounded,
a potential on these primes would remain bounded. Large blocks of
multiples follow. A pigeonhole argument in prime residue classes then
puts a multiple of every prime into the prime sums arbitrarily late.
-/

namespace ShannonCommon
open Finset

/-- A008472: the sum of the distinct primes dividing `n`. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopf (l.headD 0))}

/-- `terms k = [a(k+1), a(k), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A365060(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem sum_prime {p : ℕ} (hp : p.Prime) : sopf p = p := by
  simp [sopf, hp.primeFactors]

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

theorem v_eq (i : ℕ) : a (i+1) = v i := by simp [a,v]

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

theorem gcd_ok {p x y : ℕ} (hx0 : 0 < x) (hp : 2 ≤ p) (hx : p ∣ x) (hy : p ∣ y) :
    1 < Nat.gcd x y :=
  hp.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx0) (Nat.dvd_gcd hx hy))

theorem valid (i : ℕ) :
    2 ≤ v i ∧ 0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ 1 < Nat.gcd (v (i+1)) (D i) := by
  have step (i : ℕ) (h : 2 ≤ v i) :
      0 < v (i+1) ∧ v (i+1) ∉ terms i ∧ 1 < Nat.gcd (v (i+1)) (D i) := by
    let m := (terms i).sum + 1
    have hd : 2 ≤ D i := sum_two h
    have gt : (terms i).sum < D i * m :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left m (by omega))
    have he : {u : ℕ | 0 < u ∧ u ∉ terms i ∧ 1 < Nat.gcd u (D i)}.Nonempty :=
      ⟨D i*m, by omega, fun e => gt.not_ge (List.le_sum_of_mem e),
        by rw [Nat.gcd_eq_right (dvd_mul_right _ _)]; omega⟩
    exact Nat.sInf_mem he
  induction i with
  | zero => exact ⟨le_rfl, step 0 le_rfl⟩
  | succ i ih =>
    have hl : 2 ≤ v (i+1) := (show 2 ≤ Nat.gcd (v (i+1)) (D i) from ih.2.2.2).trans (Nat.le_of_dvd ih.2.1 (Nat.gcd_dvd_left _ _))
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

theorem chosen_le {i y p : ℕ} (hy : 0 < y) (hn : y ∉ terms i)
    (hp : 2 ≤ p) (ha : p ∣ D i) (hb : p ∣ y) : v (i+1) ≤ y :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ terms i ∧ 1 < Nat.gcd u (D i)})
    ⟨hy, hn, gcd_ok hy hp hb ha⟩

theorem earlier {i y p : ℕ} (hy : 0 < y) (h : y < v (i+1))
    (hp : 2 ≤ p) (ha : p ∣ D i) (hb : p ∣ y) : ∃ j ≤ i, v j = y := by
  rw [← history]
  by_contra hn
  exact h.not_ge (chosen_le hy hn hp ha hb)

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

/-- The common prime at a step need not be the only common prime. -/
noncomputable def P (i : ℕ) := (Nat.gcd (v (i+1)) (D i)).minFac
noncomputable def mult (i : ℕ) := v (i+1) / P i

theorem P_prime (i : ℕ) : Nat.Prime (P i) :=
  Nat.minFac_prime (ne_of_gt (valid i).2.2.2)

theorem P_dvd (i : ℕ) : P i ∣ D i :=
  dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)

theorem mul_mult (i : ℕ) : P i * mult i = v (i+1) :=
  Nat.mul_div_cancel' (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))

theorem mult_pos (i : ℕ) : 0 < mult i := by
  have h := (valid i).2.1
  rw [← mul_mult] at h
  exact Nat.pos_of_mul_pos_left h

theorem next_prime (i : ℕ) : P (i+1) ∣ sopf (P i * mult i) := by
  rw [mul_mult]
  exact P_dvd (i+1)

theorem step_le (i : ℕ) : P (i+1) ≤ P i + mult i := by
  have ht : 0 < sopf (P i * mult i) := by
    rw [mul_mult]
    have := D_two (i+1)
    unfold D at this
    omega
  refine (Nat.le_of_dvd ht (next_prime i)).trans ?_
  exact (sum_mul (P_prime i).pos (mult_pos i)).trans
    (Nat.add_le_add (sum_prime (P_prime i)).le (sum_upper _).1)

/-- Treat a large twin-prime pair as having a common value. -/
def W (p : ℕ) : ℕ := if (p+2).Prime then p+2 else p

theorem W_bounds (p : ℕ) : p ≤ W p ∧ W p ≤ p+2 := by
  unfold W
  split <;> omega

theorem proper_factor {p y : ℕ} (py : p ∣ y) (hy : 0 < y) (hne : y ≠ p) :
    2*p ≤ y := by
  obtain ⟨k,rfl⟩ := py
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left p hk

theorem two_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : 6 ≤ p) (hd : q ∣ p+2) : W q ≤ W p := by
  by_cases eq : p+2 = q
  · subst q
    have h0 : ¬3 ∣ p := fun e => (Nat.not_prime_of_dvd_of_lt e (by decide) (by omega)) hp
    have h1 : ¬3 ∣ p+2 := fun e => (Nat.not_prime_of_dvd_of_lt e (by decide) (by omega)) hq
    have h2 : ¬(p+2+2).Prime :=
      Nat.not_prime_of_dvd_of_lt (by omega : 3 ∣ p+2+2) (by decide) (by omega)
    simp [W,hq,h2]
  · have := proper_factor hd (by omega) eq
    have h1 := W_bounds p
    have h2 := W_bounds q
    omega

theorem sum_small {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hle : k < p) :
    sopf (p*k) = p + sopf k := by
  have hn : ¬p ∣ k := fun e => hle.not_ge (Nat.le_of_dvd hk e)
  rw [sum_coprime (hp.coprime_iff_not_dvd.mpr hn),sum_prime hp]

noncomputable def gain (i : ℕ) := W (P (i+1)) - W (P i)
noncomputable def loss (i : ℕ) := W (P i) - W (P (i+1))

theorem gain_le (i : ℕ) : gain i ≤ mult i+2 := by
  have h1 := W_bounds (P i)
  have h2 := W_bounds (P (i+1))
  have h3 := step_le i
  unfold gain
  omega

theorem large_mult {i : ℕ} (hl : 6 ≤ P i) (hg : W (P i) < W (P (i+1))) :
    3 ≤ mult i := by
  have h := next_prime i
  have hp := P_prime i
  have hq := P_prime (i+1)
  have hk := mult_pos i
  by_contra! e
  interval_cases mult i
  · rw [mul_one,sum_prime hp] at h
    have he := (hp.eq_one_or_self_of_dvd _ h).resolve_left hq.ne_one
    rw [he] at hg
    omega
  · rw [sum_small hp (by decide) (by omega),sum_prime Nat.prime_two] at h
    exact hg.not_ge (two_step hp hq hl h)

/-- A third visit to a large prime forces a large fall.
The next common prime divides the even number p+3. -/
theorem drop_three {t p : ℕ} (hp : p.Prime) (hl : 6 ≤ p) (he : v (t+1) = p*3) :
    2*P (t+1) ≤ p+3 := by
  have hd := P_dvd (t+1)
  unfold D at hd
  rw [he,sum_small hp (by decide) (by omega),sum_prime (by decide : Nat.Prime 3)] at hd
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hc : ¬ (p+3).Prime := Nat.not_prime_of_dvd_of_lt (by omega : 2 ∣ p+3) le_rfl (by omega)
  exact proper_factor hd (by omega) (fun e => hc (e.symm ▸ P_prime (t+1)))

def cutoff (K : ℕ) := 2*((K+1)*(K+2))+8

theorem charged {n K i : ℕ} (hm : ∀ u < n, mult u ≤ K) (hi : i < n)
    (hl : cutoff K < P i) (hr : W (P i) < W (P (i+1))) :
    ∃ t < n, P t = P i ∧ (K+1)*gain i ≤ loss t := by
  have hk : K < P i := by unfold cutoff at hl; nlinarith
  have hb : 6 ≤ P i := by unfold cutoff at hl; omega
  have h3 := large_mult hb hr
  have pre : ∃ t < n, v (t+1) = P i*3 := by
    have le : P i*3 ≤ v (i+1) := (Nat.mul_le_mul_left _ h3).trans_eq (mul_mult i)
    rcases le.eq_or_lt with e|e
    · exact ⟨i,hi,e.symm⟩
    obtain ⟨t,ht,h⟩ := earlier (by omega) e (P_prime i).two_le (P_dvd i) (dvd_mul_right _ _)
    cases t with
    | zero => have : v 0 = 2 := rfl; omega
    | succ t => exact ⟨t,by omega,h⟩
  obtain ⟨t,ht,he⟩ := pre
  have hd : P i ∣ P t * mult t := by rw [mul_mult,he]; exact dvd_mul_right _ _
  have hpt : P i ∣ P t := ((P_prime i).dvd_mul.mp hd).resolve_right
    (fun h => hk.not_ge ((Nat.le_of_dvd (mult_pos t) h).trans (hm t ht)))
  have heq := ((P_prime t).eq_one_or_self_of_dvd _ hpt).resolve_left (P_prime i).ne_one
  refine ⟨t,ht,heq.symm,?_⟩
  have drop := drop_three (P_prime i) hb he
  have est := Nat.mul_le_mul_left (K+1) ((gain_le i).trans (Nat.add_le_add_right (hm i hi) 2))
  have up := (W_bounds (P (t+1))).2
  have low := (W_bounds (P i)).1
  unfold loss
  rw [← heq]
  unfold cutoff at hl
  omega


theorem high_cost {n K : ℕ} (hm : ∀ i < n, mult i ≤ K) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n ∧ cutoff K < P i ∧ W (P i) < W (P (i+1))) :
    ∑ i ∈ I, gain i ≤ ∑ i ∈ range n, loss i := by
  classical
  choose! t ht he hc using
    fun i (hi : i ∈ I) => charged hm (hI i hi).1 (hI i hi).2.1 (hI i hi).2.2
  let f := fun i => (t i, mult i)
  have hf : Set.InjOn f I := by
    intro x hx y hy h
    have h1 : t x = t y := congrArg Prod.fst h
    have h2 : mult x = mult y := congrArg Prod.snd h
    have h3 : P x = P y := by rw [← he x hx, ← he y hy,h1]
    apply Nat.succ.inj
    apply v_injective
    rw [← mul_mult, ← mul_mult, h3, h2]
  have hsub : I.image f ⊆ range n ×ˢ range (K+1) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (ht i hi),mem_range.mpr (Nat.lt_succ_of_le (hm i (hI i hi).1))⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos K)
  calc
    _ = ∑ i ∈ I, (K+1)*gain i := mul_sum _ _ _
    _ ≤ ∑ i ∈ I, loss (t i) := sum_le_sum hc
    _ = ∑ z ∈ I.image f, loss z.1 := by rw [sum_image hf]
    _ ≤ ∑ z ∈ range n ×ˢ range (K+1), loss z.1 := sum_le_sum_of_subset hsub
    _ = _ := by rw [sum_product]; simp [mul_sum]

theorem low_cost {n K : ℕ} (hm : ∀ i < n, mult i ≤ K)
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n ∧ P i ≤ cutoff K) :
    ∑ i ∈ I, gain i ≤ cutoff K*K*(K+2) := by
  have hc : I.card ≤ cutoff K*K := by
    rw [← card_range (cutoff K*K)]
    apply card_le_card_of_injOn (fun i => v (i+1) - 1)
    · intro i hi
      have hl := Nat.mul_le_mul (hI i hi).2 (hm i (hI i hi).1)
      rw [mul_mult] at hl
      have hv := (valid i).2.1
      exact mem_range.mpr (show v (i+1)-1 < cutoff K*K by omega)
    · intro x _ y _ e
      have hx := (valid x).2.1
      have hy := (valid y).2.1
      change v (x+1)-1 = v (y+1)-1 at e
      have ev : v (x+1) = v (y+1) := by omega
      exact Nat.succ.inj (v_injective ev)
  calc
    _ ≤ ∑ _i ∈ I, (K+2) := sum_le_sum fun i hi =>
       (gain_le i).trans (Nat.add_le_add_right (hm i (hI i hi).1) 2)
    _ = I.card * (K+2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem ledger (n : ℕ) :
    W (P n) + ∑ i ∈ range n, loss i = W (P 0) + ∑ i ∈ range n, gain i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h : W (P (n+1)) + loss n = W (P n) + gain n := by unfold gain loss; omega
    omega

theorem bound {n K : ℕ} (hm : ∀ i < n, mult i ≤ K) :
    P n ≤ W (P 0) + cutoff K*K*(K+2) := by
  classical
  let I := (range n).filter (fun i => P i ≤ cutoff K)
  let J := (range n).filter (fun i => cutoff K < P i ∧ W (P i) < W (P (i+1)))
  have hI := low_cost hm I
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
  have he := ledger n
  have hd := (W_bounds (P n)).1
  omega

theorem large_block (K : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ j : ℕ, 0 < j → j ≤ K → ∃ i, v i = p*j := by
  have he : ∃ n, K < mult n := by
    by_contra! no
    obtain ⟨N,hN⟩ := escapes ((W (P 0) + cutoff K*K*(K+2))*K)
    have hle := Nat.mul_le_mul (bound (n := N) (K := K) (fun i _ => no i)) (no N)
    rw [mul_mult] at hle
    exact (hN (N+1) (by omega)).not_ge hle
  obtain ⟨n,hn⟩ := he
  refine ⟨P n,P_prime n,?_⟩
  intro j hj hj'
  have hp := (P_prime n).pos
  have hv : P n*j < v (n+1) := by
    rw [← mul_mult]
    exact Nat.mul_lt_mul_of_pos_left (hj'.trans_lt hn) hp
  obtain ⟨i,_,e⟩ := earlier (by positivity) hv (P_prime n).two_le (P_dvd n) (dvd_mul_right _ _)
  exact ⟨i,e⟩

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

theorem support_prod {P : Finset ℕ} {z : ℕ} (hp : P ⊆ z.primesLE) :
    0 < (∏ p ∈ P, p) ∧ (∏ p ∈ P, p) ≤ z^P.card ∧
    (∏ p ∈ P, p).primeFactors = P := by
  have h : ∀ p ∈ P, Nat.Prime p := fun _ e => Nat.prime_of_mem_primesLE (hp e)
  refine ⟨prod_pos (fun p e => (h p e).pos),?_,Nat.primeFactors_prod h⟩
  calc
    _ ≤ ∏ _p ∈ P, z := prod_le_prod' fun p e => Nat.le_of_mem_primesLE (hp e)
    _ = _ := by simp

/-- A finite reservoir whose members are all above a chosen bound. -/
theorem prime_pool (M n : ℕ) :
    ∃ V : Finset ℕ, V.card = n ∧ ∀ p ∈ V, M < p ∧ Nat.Prime p := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨V,cV,hV⟩ := ih
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M+(∑ x ∈ V, x)+1)
    have np : p ∉ V := by
      intro e
      have := single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x) e
      omega
    refine ⟨insert p V, by rw [card_insert_of_notMem np,cV],?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|ht
    · exact ⟨by omega,pr⟩
    · exact hV r ht

theorem offset_residue {q : ℕ} (hq : 0 < q) {W : Finset ℕ}
    (hw : ∀ a : ℕ, ∃ T ⊆ W, (∑ y ∈ T, y) ≡ a [MOD q]) (a : ℕ) :
    ∃ T ⊆ W, q ∣ a + ∑ y ∈ T, y := by
  have hle : a ≤ q*a := Nat.le_mul_of_pos_left _ hq
  obtain ⟨T,ht,e⟩ := hw (q*a-a)
  have h := Nat.ModEq.add_left a e
  rw [Nat.add_sub_of_le hle] at h
  exact ⟨T,ht, (h.dvd_iff (dvd_refl q)).mpr (dvd_mul_right q a)⟩

theorem sum_extra {d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (h : Disjoint d.primeFactors j.primeFactors) :
    sopf (d*j) = sopf d + sopf j := by
  unfold sopf
  rw [Nat.primeFactors_mul hd.ne' hj.ne',sum_union h]

/-- A finite choice of auxiliary primes works for every possible block base.
One extra prime ensures that the term found is arbitrarily large. -/
theorem prime_return {q : ℕ} (hq : Nat.Prime q) (B : ℕ) :
    ∃ i, B < v i ∧ q ∣ D i := by
  obtain ⟨V,cV,hV⟩ := prime_pool (B+q) (q*q+3)
  let z := ∑ v ∈ V, v
  have sub : V ⊆ z.primesLE := by
    intro r hr
    exact Nat.mem_primesLE.mpr ⟨single_le_sum (f := fun y : ℕ => y)
      (fun _ _ => Nat.zero_le _) hr,(hV r hr).2⟩
  obtain ⟨p,hp,block⟩ := large_block (z^V.card)
  have size : q*q+2 ≤ (V.erase p).card := by
    have h : V.card-1 ≤ (V.erase p).card := pred_card_le_card_erase
    omega
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (V.erase p).card by omega)
  have hv := (mem_erase.mp hr).2
  have lr := (hV r hv).1
  have zp : 0 < z := by
    have hz := Nat.le_of_mem_primesLE (sub hv)
    omega
  let U := (V.erase p).erase r
  have hu : q*q < U.card := by
    unfold U
    rw [card_erase_of_mem hr]
    omega
  have us : U ⊆ V.erase p := erase_subset _ _
  have cop : ∀ y ∈ U, q.Coprime y := by
    intro y hy
    have e := hV _ (mem_of_mem_erase (us hy))
    exact (Nat.coprime_primes hq e.2).mpr (by omega)
  obtain ⟨W,hW,_,hw⟩ := get_residues hq.pos hu cop
  obtain ⟨T,hT,e⟩ := offset_residue hq.pos hw (p+r)
  have nr : r ∉ T := fun h => (mem_erase.mp (hW (hT h))).1 rfl
  let J := insert r T
  have js : J ⊆ V.erase p := insert_subset hr (hT.trans (hW.trans us))
  have jv := js.trans (erase_subset p V)
  let j := ∏ y ∈ J, y
  obtain ⟨jp,ub,fac⟩ := support_prod (jv.trans sub)
  have cost : j ≤ z^V.card := ub.trans (Nat.pow_le_pow_right zp (card_le_card jv))
  obtain ⟨i,hi⟩ := block j jp cost
  have dj : Disjoint p.primeFactors j.primeFactors := by
    rw [hp.primeFactors,fac,disjoint_singleton_left]
    exact fun h => (mem_erase.mp (js h)).1 rfl
  have rj : r ∣ j := Nat.dvd_of_mem_primeFactors (by rw [fac]; exact mem_insert_self _ _)
  refine ⟨i,?_,?_⟩
  · rw [hi]
    exact (show B < r by omega).trans_le
      ((Nat.le_of_dvd jp rj).trans (Nat.le_mul_of_pos_left j hp.pos))
  · unfold D
    rw [hi,sum_extra hp.pos jp dj,sum_prime hp]
    have hsum : sopf j = r + ∑ t ∈ T, t := by unfold sopf; rw [fac]; unfold J; rw [sum_insert nr]
    rwa [hsum,← add_assoc]

theorem all_multiples {q : ℕ} (hq : Nat.Prime q) (t : ℕ) (ht : 0 < t) :
    ∃ i, v i = q*t := by
  by_contra hmiss
  obtain ⟨N,hN⟩ := escapes (q*t)
  obtain ⟨i,hi,e⟩ := prime_return hq (terms N).sum
  have hni : N < i := by
    by_contra! le
    exact hi.not_ge (List.le_sum_of_mem ((history N _).mpr ⟨i,le,rfl⟩))
  have hn : q*t ∉ terms i := by
    intro h
    obtain ⟨k,_,hk⟩ := (history i _).mp h
    exact hmiss ⟨k,hk⟩
  exact (hN (i+1) (by omega)).not_ge
    (chosen_le (Nat.mul_pos hq.pos ht) hn hq.two_le e (dvd_mul_right _ _))

/-- The second term is 4, as required by the OEIS entry. -/
theorem a_two : a 2 = 4 := by
  have hv := valid 0
  have ht : terms 0 = [2] := rfl
  have hd : D 0 = 2 := sum_prime Nat.prime_two
  have up : v (0+1) ≤ 4 := chosen_le (by decide) (by rw [ht]; decide)
    (show 2 ≤ 2 by decide) (by rw [hd]) (by decide)
  rw [ht,hd] at hv
  rw [show 2=1+1 by rfl,v_eq]
  have h := hv.2
  change 0 < v 1 ∧ v 1 ∉ [2] ∧ 1 < (v 1).gcd 2 at h
  change v 1 ≤ 4 at up
  interval_cases v 1 <;> norm_num [Nat.gcd] at *

/-- Scott R. Shannon's A365060 permutes the integers from two onward. -/
theorem permutation : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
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
    obtain ⟨i,hi⟩ := all_multiples hq t ht0
    exact ⟨i+1, Nat.succ_pos i, (v_eq i).trans (hi.trans ht.symm)⟩

end ShannonCommon

#print axioms ShannonCommon.v_eq
#print axioms ShannonCommon.valid
#print axioms ShannonCommon.v_injective
#print axioms ShannonCommon.chosen_le
#print axioms ShannonCommon.P_prime
#print axioms ShannonCommon.mul_mult
#print axioms ShannonCommon.next_prime
#print axioms ShannonCommon.step_le
#print axioms ShannonCommon.large_mult
#print axioms ShannonCommon.drop_three
#print axioms ShannonCommon.charged
#print axioms ShannonCommon.high_cost
#print axioms ShannonCommon.bound
#print axioms ShannonCommon.large_block
#print axioms ShannonCommon.get_residues
#print axioms ShannonCommon.prime_pool
#print axioms ShannonCommon.offset_residue
#print axioms ShannonCommon.prime_return
#print axioms ShannonCommon.all_multiples
#print axioms ShannonCommon.a_two
#print axioms ShannonCommon.permutation
