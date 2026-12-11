import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restrictions on nested binomial-ratio collisions

Credit: @mariebks. The nested-interval formulation is from the earlier
MO 80550 reduction. The key observation here is that the inner and outer
products have to change in the same direction at each prime. A large
prime can occur in at most one position of each outer product.
-/

namespace BinomialCollision
open Finset

def P (w t : ℕ) := ∏ k ∈ range w, (t+k+1)

lemma pos (w t : ℕ) : 0 < P w t :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

lemma pne (w t : ℕ) : P w t ≠ 0 := (pos w t).ne'

lemma split (u v t : ℕ) : P (u+v) t = P u t * P v (t+u) := by
  simp only [P,prod_range_add,Nat.add_assoc]

lemma choose_eq (w z : ℕ) : P w z = w.factorial * (z+w).choose w := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl (fun i _ => by omega)

lemma interval {p w t : ℕ} (hp : Nat.Prime p) (h : p ∣ P w t) :
    ∃ m, t < m ∧ m ≤ t+w ∧ p ∣ m := by
  induction w with
  | zero =>
    simp [P,hp.ne_one] at h
  | succ w ih =>
    rw [P,prod_range_succ] at h
    rcases hp.dvd_mul.mp h with ha|hb
    · obtain ⟨m,hm,hm',hd⟩ := ih ha
      exact ⟨m,hm,by omega,hd⟩
    · exact ⟨_,by omega,by omega,hb⟩

lemma only_one {t a b p : ℕ} (ha : t < a) (hb : b ≤ t+p) (hab : a < b)
    (hpa : p ∣ a) (hpb : p ∣ b) : False := by
  have h := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub hpb hpa)
  omega

lemma nested {p w v a z : ℕ} (hp : Nat.Prime p) (hw : w ≤ p) (ha : a+v ≤ w) :
    let x := (P w z).factorization p
    let y := (P v (z+a)).factorization p
    y ≤ x ∧ (0 < y → x = y) := by
  dsimp only
  let r := w-(a+v)
  have e : P w z = P a z * P v (z+a) * P r (z+(a+v)) := by
    conv_lhs => rw [show w = a+v+r by omega,split,split]
  rw [e,Nat.factorization_mul (mul_ne_zero (pne _ _) (pne _ _)) (pne _ _),
    Nat.factorization_mul (pne _ _) (pne _ _),Finsupp.add_apply,Finsupp.add_apply]
  refine ⟨by omega,fun hy => ?_⟩
  obtain ⟨b,hb,hb',hpb⟩ := interval hp (Nat.dvd_of_factorization_pos hy.ne')
  have h₁ : ¬p ∣ P a z := by
    intro h
    obtain ⟨c,hc,hc',hpc⟩ := interval hp h
    exact only_one hc (by omega : b ≤ z+p) (by omega) hpc hpb
  have h₂ : ¬p ∣ P r (z+(a+v)) := by
    intro h
    obtain ⟨c,hc,hc',hpc⟩ := interval hp h
    exact only_one (show z < b by omega) (by omega : c ≤ z+p) (by omega) hpb hpc
  rw [Nat.factorization_eq_zero_of_not_dvd h₁,Nat.factorization_eq_zero_of_not_dvd h₂]
  omega

lemma compare {x y z u v w : ℕ} (hv : 0 < v) (hw : v < w)
    (hy : y ≤ x) (hu : 0 < u → z = u)
    (he : v*x + w*u = v*z + w*y) : z ≤ x := by
  by_contra! h
  have hu' : 0 < u := by nlinarith
  rw [← hu hu'] at he
  nlinarith

/-- Large prime valuations on the two full intervals must agree exactly.
The argument needs no upper bound on either endpoint. -/
theorem rigidity {i r v w t s p : ℕ} (hv : 0 < v) (hw : v < w)
    (hi : i+v ≤ w) (hr : r+v ≤ w)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w)
    (hp : Nat.Prime p) (hwp : w ≤ p) :
    (P w s).factorization p = (P w t).factorization p := by
  have eqn := congrArg (fun x : ℕ => x.factorization p) he
  rw [Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _)),
    Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _))] at eqn
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eqn
  have ht := nested (z:=t) hp hwp hi
  have hs := nested (z:=s) hp hwp hr
  exact le_antisymm (compare hv hw ht.1 hs.2 eqn) (compare hv hw hs.1 ht.2 eqn.symm)


lemma smooth_bound {A B w N : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : ∀ p : ℕ, Nat.Prime p → w ≤ p → A.factorization p = B.factorization p)
    (hN : ∀ p : ℕ, p ^ A.factorization p ≤ N) :
    A ≤ B * N ^ w.primesBelow.card := by
  let f := fun p : ℕ => p ^ A.factorization p
  let m := ∏ p ∈ w.primesBelow, f p
  have hm : 0 < m := Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primesBelow hp).pos _)
  have hd : A ∣ B*m := by
    rw [← Nat.factorization_le_iff_dvd ha.ne' (mul_pos hb hm).ne']
    intro p
    by_cases hp : Nat.Prime p
    · apply (hp.pow_dvd_iff_le_factorization (mul_pos hb hm).ne').mp
      by_cases hlt : p < w
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f
          (Nat.mem_primesBelow.mpr ⟨hlt,hp⟩)) B
      · rw [h p hp (by omega)]
        exact dvd_mul_of_dvd_left (Nat.ordProj_dvd B p) m
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  refine (Nat.le_of_dvd (mul_pos hb hm) hd).trans (Nat.mul_le_mul_left B ?_)
  rw [← prod_const]
  exact prod_le_prod' (fun p _ => hN p)

lemma outer_bound {w s t : ℕ} (hw : 0 < w)
    (h : ∀ p, Nat.Prime p → w ≤ p → (P w s).factorization p = (P w t).factorization p) :
    P w s ≤ (t+w)^w * (s+w)^w.primesBelow.card := by
  have ha := Nat.choose_pos (Nat.le_add_left w s)
  have hb := Nat.choose_pos (Nat.le_add_left w t)
  have hc : ∀ p, Nat.Prime p → w ≤ p →
      ((s+w).choose w).factorization p = ((t+w).choose w).factorization p := by
    intro p hp he
    have hh := h p hp he
    rw [choose_eq,choose_eq,Nat.factorization_mul w.factorial_ne_zero ha.ne',
      Nat.factorization_mul w.factorial_ne_zero hb.ne',Finsupp.add_apply,Finsupp.add_apply] at hh
    omega
  have hsb := smooth_bound ha hb hc (N:=s+w) (fun _ => Nat.pow_factorization_choose_le (by omega))
  have hst : P w s ≤ P w t * (s+w)^w.primesBelow.card := by
    rw [choose_eq,choose_eq,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hsb
  have hhigh : P w t ≤ (t+w)^w := by
    rw [P,← card_range w,← prod_const,card_range]
    exact prod_le_prod' (fun k hk => by have := mem_range.mp hk; omega)
  exact hst.trans (Nat.mul_le_mul_right _ hhigh)

lemma half (w : ℕ) : w.primesBelow.card * 2 ≤ w := by
  let f (p : ℕ) := if p = 2 then 0 else p / 2
  have h : w.primesBelow.card ≤ (range (w/2)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hlt := Nat.lt_of_mem_primesBelow hp
      have hor := (Nat.prime_of_mem_primesBelow hp).eq_two_or_odd
      simp only [mem_coe,mem_range,f]
      split <;> omega
    · intro p hp q hq e
      have h₁ := (Nat.prime_of_mem_primesBelow hp).eq_two_or_odd
      have h₂ := (Nat.prime_of_mem_primesBelow hq).eq_two_or_odd
      have h₃ := Nat.two_le_of_mem_primesBelow hp
      have h₄ := Nat.two_le_of_mem_primesBelow hq
      unfold f at e
      split_ifs at e <;> omega
  rw [card_range] at h
  omega


/-- Pair opposite positions in the interval. -/
lemma pairs (w t : ℕ) :
    P w t ^ 2 = ∏ i ∈ range w, ((t+i+1)*(t+(w-1-i)+1)) := by
  rw [prod_mul_distrib,prod_range_reflect (fun i => t+i+1) w,sq]
  rfl

lemma lower (w t : ℕ) : ((t+1)*(t+w))^w ≤ P w t ^ 2 := by
  rw [pairs]
  conv_lhs => rw [← card_range w,← prod_const,card_range]
  apply prod_le_prod'
  intro i hi
  have h := mem_range.mp hi
  have e : w = i + (w-1-i) + 1 := by omega
  nlinarith [congrArg (fun x => (t+1)*(t+x)) e, Nat.zero_le (i*(w-1-i))]

lemma upper (v t : ℕ) : 4^v * P v t ^ 2 ≤ ((2*t+v+1)^2)^v := by
  rw [pairs]
  have ef : 4^v = ∏ _i ∈ range v, (4:ℕ) := by simp
  rw [ef,← prod_mul_distrib]
  conv_rhs => rw [← card_range v,← prod_const,card_range]
  apply prod_le_prod'
  intro i hi
  have h := mem_range.mp hi
  have he : 2*t+v+1 = (t+i+1)+(t+(v-1-i)+1) := by omega
  rw [he]
  nlinarith [sq_nonneg ((t:ℤ)+i+1-(t+(↑(v-1-i):ℤ)+1))]

lemma near_end {v w t i : ℕ} (hv : 0 < v) (hi : 2*i+v < w)
    (h : P w t ^ v < P v (t+i) ^ w) : 4*(t+w) < w^2 := by
  have hw : 0 < w := by omega
  have hp : 4*((t+1)*(t+w)) < (2*(t+i)+v+1)^2 := by
    apply (Nat.pow_lt_pow_iff_left (mul_ne_zero hw.ne' hv.ne')).mp
    calc
      _ = 4^(w*v) * (((t+1)*(t+w))^w)^v := by rw [mul_pow,pow_mul ((t+1)*(t+w)) w v]
      _ ≤ 4^(w*v) * (P w t ^ v)^2 := by
        rw [pow_right_comm (P w t) v 2]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lower w t) v)
      _ < 4^(w*v) * (P v (t+i) ^ w)^2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) (by positivity)
      _ = (4^v * P v (t+i)^2)^w := by
        rw [mul_pow,← pow_mul 4 v w,Nat.mul_comm v w,pow_right_comm (P v (t+i)) w 2]
      _ ≤ _ := by
        rw [Nat.mul_comm w v,pow_mul]
        exact Nat.pow_le_pow_left (upper v (t+i)) w
  have hu := Nat.pow_le_pow_left (show 2*(t+i)+v+1 ≤ 2*t+w by omega) 2
  nlinarith

lemma far_end {w s t : ℕ} (hw : 0 < w)
    (h : ∀ p, Nat.Prime p → w ≤ p → (P w s).factorization p = (P w t).factorization p) :
    s+1 ≤ (t+w)^2 := by
  have hw' : 0 < s+w := by omega
  have hr : P w s ≤ (t+w)^w * (s+w)^w.primesBelow.card := by
    exact outer_bound hw h
  apply (Nat.pow_le_pow_iff_left hw.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hw' w)
  rw [← mul_pow]
  refine (lower _ _).trans ((Nat.pow_le_pow_left hr 2).trans ?_)
  rw [mul_pow,← pow_mul (s+w),pow_right_comm (t+w) w 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw' (half w))


/-- A crude but elementary exponential upper bound on w raised to the
number of primes below w. Use the factors w+i for prime i and the
factors i at the other indices, then cancel the factorial. -/
lemma primes_exp (w : ℕ) : w ^ w.primesBelow.card ≤ 16 ^ w := by
  let S := w.primesBelow
  let T := Ico 1 (w+1)
  have hst : S ⊆ T := by
    intro p hp
    have := Nat.lt_of_mem_primesBelow hp
    have := Nat.two_le_of_mem_primesBelow hp
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have fac : (∏ p ∈ T, p) = w.factorial := by
    unfold T
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, Nat.factorial_eq_prod_range_add_one]
    exact prod_congr rfl (fun i _ => Nat.add_comm _ _)
  have top : (∏ p ∈ T, (w+p)) = w.factorial * (w+w).choose w := by
    unfold T
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel,← choose_eq,P]
    exact prod_congr rfl (fun i _ => by omega)
  have hp : (∏ p ∈ S, p) ≤ 4^w := by
    unfold S
    rw [Nat.primesBelow_eq_primesLE_sub_one,← primorial_eq_prod_primesLE]
    exact (primorial_le_four_pow _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : (w+w).choose w ≤ 4^w := by
    have h := Nat.choose_le_two_pow (w+w) w
    rw [← two_mul,pow_mul,two_mul] at h
    exact h
  have hmain : w ^ S.card * (∏ p ∈ T, p) ≤ (∏ p ∈ S, p) * ∏ p ∈ T, (w+p) := by
    rw [← prod_sdiff (f:=fun p => p) hst, ← prod_sdiff (f:=fun p => w+p) hst]
    calc
      _ = (∏ p ∈ S, p) * ((∏ p ∈ T \ S, p) * (∏ _p ∈ S, w)) := by rw [prod_const]; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (prod_le_prod' (fun i _ => Nat.le_add_left i w))
          (prod_le_prod' (fun i _ => Nat.le_add_right w i))
  rw [fac,top] at hmain
  apply Nat.le_of_mul_le_mul_right _ w.factorial_pos
  refine hmain.trans ((Nat.mul_le_mul hp (Nat.mul_le_mul_left _ hc)).trans_eq ?_)
  rw [← mul_assoc,mul_right_comm,← mul_pow]
  rfl

/-- The previous exponential cutoff in the endpoint distance can be
replaced by a quadratic bound in the outer width. -/
theorem quadratic {i r v w t s : ℕ} (hv : 0 < v)
    (hi : i < r) (hw : w = i+v+r)
    (hlt : P w t ^ v < P v (t+i)^w)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w) :
    4*(t+w) < w^2 ∧ s+1 ≤ (t+w)^2 ∧ s+1 ≤ 65536 * (t+w) := by
  have hw' : 0 < w := by omega
  have hrig (p : ℕ) := rigidity (p:=p) hv (by omega : v < w) (by omega : i+v ≤ w) (by omega : r+v ≤ w) he
  have ht := near_end hv (by omega : 2*i+v < w) hlt
  have hs := far_end hw' hrig
  have hs' : s+w ≤ w^4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    have h1 : (t+w)^2 + w ≤ (4*(t+w))^2 := by nlinarith
    exact (show s+w ≤ (t+w)^2 + w by omega).trans (h1.trans (Nat.pow_le_pow_left ht.le 2))
  refine ⟨ht,hs,?_⟩
  have hsmall : (s+w)^w.primesBelow.card ≤ 65536^w := by
    refine (Nat.pow_le_pow_left hs' _).trans ?_
    rw [pow_right_comm w 4 _]
    refine (Nat.pow_le_pow_left (primes_exp w) 4).trans ?_
    rw [pow_right_comm 16 w 4]
    exact le_rfl
  apply (Nat.pow_le_pow_iff_left hw'.ne').mp
  have hlow : (s+1)^w ≤ P w s := by
    rw [P,← card_range w,← prod_const,card_range]
    exact prod_le_prod' (fun k _ => by omega)
  rw [mul_comm 65536,mul_pow]
  exact hlow.trans ((outer_bound hw' hrig).trans (Nat.mul_le_mul_left _ hsmall))


lemma strict {w : ℕ} (hw : 0 < w) : StrictMono (P w) := by
  intro a b hab
  exact Finset.prod_lt_prod_of_nonempty (fun i _ => by omega)
    (fun i _ => by omega) (nonempty_range_iff.mpr hw.ne')

lemma shift_ne {i r v w t s : ℕ} (hv : 0 < v)
    (hi : i < r) (hw : w = i+v+r)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w) : s ≠ t := by
  intro hs
  subst s
  have : P w t ^ v * P v (t+i)^w < P w t ^ v * P v (t+r)^w :=
    Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (strict hv (Nat.add_lt_add_left hi t)) (by omega))
      (pow_pos (pos _ _) _)
  exact this.ne he.symm

lemma gap {a b i r v w p : ℕ} (hw : 0 < w) (hp : p.Prime)
    (h : (P w a).factorization p < (P w b).factorization p)
    (he : P w a ^ v * P v (b+r)^w = P w b ^ v * P v (a+i)^w) :
    ∃ d : ℕ, 0 < d ∧ w ∣ v*d ∧ 2^d ≤ b+w := by
  let A := (P w a).factorization p
  let B := (P w b).factorization p
  have eqn := congrArg (fun x : ℕ => x.factorization p) he
  rw [Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _)),
    Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _))] at eqn
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eqn
  have hc : v*A ≡ v*B [MOD w] := by
    have hh := congrArg (fun z : ℕ => z % w) eqn
    simpa only [Nat.ModEq,A,B,Nat.add_mul_mod_self_left] using hh
  refine ⟨B-A,Nat.sub_pos_of_lt h,?_,?_⟩
  · rw [Nat.mul_sub]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left v h.le)).mp hc
  · have hh : B-A ≤ ((b+w).choose w).factorization p := by
      unfold A B
      rw [choose_eq,choose_eq,Nat.factorization_mul w.factorial_ne_zero
          (Nat.choose_pos (Nat.le_add_left w b)).ne',
        Nat.factorization_mul w.factorial_ne_zero (Nat.choose_pos (Nat.le_add_left w a)).ne',
        Finsupp.add_apply,Finsupp.add_apply]
      omega
    exact (Nat.pow_le_pow_left hp.two_le _).trans
      ((Nat.pow_le_pow_right hp.pos hh).trans (Nat.pow_factorization_choose_le (by omega)))

/-- A collision forces a small, nonzero multiple of the inner width
to be divisible by the outer width. -/
theorem short_multiple {i r v w t s : ℕ} (hv : 0 < v)
    (hi : i < r) (hw : w = i+v+r)
    (hlt : P w t ^ v < P v (t+i)^w)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w) :
    ∃ d : ℕ, 0 < d ∧ w ∣ v*d ∧ 2^d ≤ w^4 := by
  have hw' : 0 < w := by omega
  have hn := (strict hw').injective.ne (shift_ne hv hi hw he)
  obtain ⟨p,hp⟩ : ∃ p, (P w s).factorization p ≠ (P w t).factorization p := by
    by_contra! h
    exact hn (Nat.eq_of_factorization_eq (pne _ _) (pne _ _) h)
  have hprime : Nat.Prime p := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_prime _ h] at hp
  obtain ⟨ht,hs,_⟩ := quadratic hv hi hw hlt he
  have hub : (t+w)^2 + w ≤ w^4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact le_trans (by nlinarith : (t+w)^2 + w ≤ (4*(t+w))^2) (Nat.pow_le_pow_left ht.le 2)
  rcases lt_or_gt_of_ne hp with hh|hh
  · obtain ⟨d,hd,hm,hl⟩ := gap hw' hprime hh he.symm
    exact ⟨d,hd,hm,hl.trans (le_trans (by nlinarith) hub)⟩
  · obtain ⟨d,hd,hm,hl⟩ := gap hw' hprime hh he
    exact ⟨d,hd,hm,hl.trans (by omega)⟩

lemma small_exponent {w d : ℕ} (hw : 20 < w) (h : 2^d ≤ w^4) : d < w := by
  have hu : w^4 < 2^w := by
    clear h
    induction w,hw using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      have hh : (n+1)^4 < n^4*2 := by
        have hpow := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 4
        rw [mul_pow,mul_pow] at hpow
        have hpos : 0 < n^4 := by positivity
        nlinarith
      exact hh.trans (Nat.mul_lt_mul_of_pos_right ih (by decide))
  by_contra! hd
  exact hu.not_ge ((Nat.pow_le_pow_right (by decide) hd).trans h)

theorem not_coprime {i r v w t s : ℕ} (hv : 0 < v)
    (hi : i < r) (hw : w = i+v+r) (hw' : 20 < w)
    (hlt : P w t ^ v < P v (t+i)^w)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w) :
    ¬ Nat.Coprime w v := by
  intro hc
  obtain ⟨d,hd,hm,hl⟩ := short_multiple hv hi hw hlt he
  exact (small_exponent hw' hl).not_ge (Nat.le_of_dvd hd (hc.dvd_of_dvd_mul_left hm))

/-- Despite the unbounded endpoint positions, the list of possible inner
widths is short. Every candidate has the form w*k/d with 0 < k < d. -/
def candidates (w : ℕ) : Finset ℕ :=
  let L := Nat.log 2 (w^4)
  (Icc 1 L ×ˢ range L).image (fun u => w * u.2 / u.1)

theorem candidates_card (w : ℕ) :
    (candidates w).card ≤ (Nat.log 2 (w^4))^2 := by
  unfold candidates
  dsimp only
  refine Finset.card_image_le.trans ?_
  simp [sq]

theorem in_candidates {i r v w t s : ℕ} (hv : 0 < v)
    (hi : i < r) (hw : w = i+v+r)
    (hlt : P w t ^ v < P v (t+i)^w)
    (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w) :
    v ∈ candidates w := by
  obtain ⟨d,hd,⟨k,hk⟩,hpow⟩ := short_multiple hv hi hw hlt he
  have hd' := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have hk' : k < d := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right (show v < w by omega) hd
    have := Nat.mul_le_mul_left w h
    omega
  exact mem_image.mpr ⟨(d,k), mem_product.mpr ⟨mem_Icc.mpr ⟨hd,hd'⟩,
    mem_range.mpr (hk'.trans_le hd')⟩,by
      change w*k/d = v
      rw [← hk,Nat.mul_div_cancel _ hd]⟩

end BinomialCollision

#print axioms BinomialCollision.rigidity
#print axioms BinomialCollision.quadratic
#print axioms BinomialCollision.short_multiple
#print axioms BinomialCollision.not_coprime
#print axioms BinomialCollision.in_candidates
#print axioms BinomialCollision.candidates_card

