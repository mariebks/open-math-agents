import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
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

namespace OMA.S_oeis_a367950

/-- Sum of the distinct prime factors. -/
def sopf (n : ℕ) : ℕ := n.primeFactors.sum id

/-- Greedy construction: list of terms built so far, most recent term first. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    sInf {k : ℕ | 0 < k ∧ k ∉ build n ∧ ∃ m : ℕ, sopf ((build n).headD 0 + k) = m ^ 3} :: build n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).headD 0

end OMA.S_oeis_a367950

/-!
## The cube condition

This proof adapts the reflection, sampling and collision arguments from our
A367949 proof (mariebks/open-math-agents, aa3b32c0a4086325b86a80921a6caa291ebcf24a).
The main new ingredient is a bound for cubic exponential sums on a short arc,
proved using two levels of differencing. It supplies a coprime extra factor
with a specified contribution to the sum of prime factors. We use the
construction 3 * 5^k for unboundedness as in LeftToSolve note 494165.
-/

namespace Mirror
open OMA.S_oeis_a367950 Finset

/-- The additive condition required on prime factors in A367950. -/
def Cube (n : ℕ) : Prop := ∃ m : ℕ, n = m^3

open Filter
theorem sum_prime {p : ℕ} (hp : p.Prime) : sopf p = p := by
  simp [sopf, hp.primeFactors]

theorem sum_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sopf (p^e) = p := by
  simp [sopf, Nat.primeFactors_pow p he.ne', hp.primeFactors]

theorem sum_coprime {u v : ℕ} (hc : u.Coprime v) :
    sopf (u*v) = sopf u + sopf v := by
  unfold sopf
  rw [hc.primeFactors_mul, sum_union hc.disjoint_primeFactors]

theorem sopf_both {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    sopf (u*v) ≤ sopf u + sopf v := by
  unfold sopf
  rw [Nat.primeFactors_mul hu.ne' hv.ne', ← sum_union_inter]
  exact Nat.le_add_right _ _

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
        exact (sopf_both (by omega) (by omega)).trans (Nat.add_le_add (ih u hu).1 (ih v hv).1)
      have h2 : 2*(u+v) ≤ m+4 := by nlinarith
      have h3 : 4 ≤ m := by nlinarith
      omega
    · interval_cases m <;> simp [sopf]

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
  · change (∑ t ∈ (∏ p ∈ P, p).primeFactors, t) = _
    rw [he,e,one_mul]

end Mirror

namespace Mirror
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

def arc (a i : ℕ) : ℕ := 3*a^2*i+3*a*i^2+i^3

noncomputable def wave (a : ℕ) (x : ℝ) (i : ℕ) : ℂ :=
  phase (x * (arc a i : ℝ))

theorem wave_norm (a : ℕ) (x : ℝ) (i : ℕ) : ‖wave a x i‖ = 1 := phase_norm _

theorem sum_next {f : ℕ → ℂ} {L : ℕ} (h : f L = f 0) :
    ∑ i ∈ range L, f (i+1) = ∑ i ∈ range L, f i := by
  have h1 := sum_range_succ f L
  have h2 := sum_range_succ' f L
  rw [h] at h1
  exact add_right_cancel (h2.symm.trans h1)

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

/-- Cancellation by summing the difference from a rotation. The last term
records the boundary cost, which vanishes for the original full period. -/
theorem rotate_bound {f : ℕ → ℂ} {t B R : ℝ} {L : ℕ} (ht : 0 < t) (ht' : 2*t ≤ 1)
    (step : ∀ i < L, ‖f i * phase t - f (i+1)‖ ≤ B)
    (last : ‖(∑ i ∈ range L, f (i+1)) - ∑ i ∈ range L, f i‖ ≤ R) :
    ‖∑ i ∈ range L, f i‖ * t ≤ L*B + R := by
  let S := ∑ i ∈ range L, f i
  let w := ∑ i ∈ range L, (f i * phase t - f (i+1))
  have iden : S*(phase t-1) = w + ((∑ i ∈ range L, f (i+1)) - S) := by
    unfold w S
    rw [mul_sub,mul_one,sum_sub_distrib,Finset.sum_mul]
    ring
  have h : ‖w‖ ≤ L*B := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ range L, B := sum_le_sum fun i hi => step i (mem_range.mp hi)
      _ = _ := by simp
  calc
    _ ≤ ‖S‖ * ‖phase t-1‖ := mul_le_mul_of_nonneg_left (phase_gap_lower ht ht') (norm_nonneg _)
    _ ≤ _ := by rw [← norm_mul,iden]; exact (norm_add_le _ _).trans (add_le_add h last)

theorem cubic_first {a i L : ℕ} {x : ℝ} (hx : 0 < x) (hi : i < L) (la : L ≤ a) :
    ‖wave a x i * phase (3*x*a^2) - wave a x (i+1)‖ ≤ 192*x*a*L := by
  unfold wave
  rw [← phase_add,phase_sub_norm]
  apply le_trans (phase_gap_upper _)
  have hi' : (i:ℝ)+1 ≤ L := by exact_mod_cast hi
  have hl' : (L:ℝ) ≤ a := by exact_mod_cast la
  have hi0 : (0:ℝ) ≤ i := by positivity
  have h0 : (0:ℝ) ≤ L := by positivity
  have h1 : 6*(a:ℝ)*i+3*a+3*(i:ℝ)^2+3*i+1 ≤ 12*(a:ℝ)*L := by
    nlinarith [mul_le_mul_of_nonneg_left hi' (by positivity : (0:ℝ) ≤ a),
      mul_le_mul_of_nonneg_right hl' h0]
  unfold arc
  push_cast
  rw [show (x * (3*(a:ℝ)^2*i+3*a*(i:ℝ)^2+(i:ℝ)^3)+3*x*a^2 -
       x * (3*a^2*(i+1)+3*a*((i:ℝ)+1)^2+((i:ℝ)+1)^3)) =
       -(x*(6*a*i+3*a+3*(i:ℝ)^2+3*i+1)) by ring, abs_neg,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 hx.le]

private theorem low_algebra {x a L E S : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hl : 0 < L) (hp : 0 < E) (cost : 64*E*L ≤ a)
    (h : S*(3*x*a^2) ≤ L*(192*x*a*L)+0) : E*S ≤ L := by
  apply le_of_mul_le_mul_right _ (show 0 < 3*x*a^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 3*x*a*L)]

theorem cubic_low {a L : ℕ} {x E : ℝ} (hx : 0 < x) (hl : 0 < L) (la : L ≤ a)
    (hp : 0 < E) (cost : 64*E*L ≤ a) (low : 2*(3*x*a^2) ≤ 1)
    (edge : phase (x*arc a L) = 1) :
    E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
  have pa : 0 < a := by omega
  have eq : wave a x L = wave a x 0 := by unfold wave;rw [edge];simp [arc]
  have last : ‖(∑ i ∈ range L, wave a x (i+1)) - ∑ i ∈ range L, wave a x i‖ ≤ 0 := by
    rw [sum_next (f:=wave a x) eq,sub_self,norm_zero]
  have h := rotate_bound (f:=wave a x) (L:=L) (t:=3*x*a^2)
    (B:=192*x*a*L) (R:=0) (by positivity) low (fun _ hi => cubic_first hx hi la) last
  exact low_algebra hx (by positivity) (by positivity) hp cost h

noncomputable def gapWave (a : ℕ) (x : ℝ) (j k i : ℕ) : ℂ :=
  wave a x (i+j) * conj (wave a x (i+k))

theorem gap_unit (a : ℕ) (x : ℝ) (j k i : ℕ) : ‖gapWave a x j k i‖ = 1 := by
  rw [gapWave,norm_mul,Complex.norm_conj,wave_norm,wave_norm,one_mul]

theorem gap_phase (a : ℕ) (x : ℝ) (j k i : ℕ) :
    gapWave a x j k i = phase (x*((arc a (i+j):ℝ)-arc a (i+k))) := by
  unfold gapWave wave
  rw [←phase_neg,←phase_add]
  congr 1
  ring

theorem gap_step {j k i L : ℕ} {x : ℝ} (a : ℕ) (hx : 0 < x)
    (hk : k < j) (hj : j ≤ L) (hi : i < L) :
    ‖gapWave a x j k i * phase (6*x*a*((j:ℝ)-k)) - gapWave a x j k (i+1)‖ ≤
      192*x*((j:ℝ)-k)*L := by
  have h1 : (i:ℝ)+1 ≤ L := by exact_mod_cast hi
  have h2 : (j:ℝ) ≤ L := by exact_mod_cast hj
  have h3 : (k:ℝ) < j := by exact_mod_cast hk
  have h4 : 0 < (j:ℝ)-k := sub_pos.mpr h3
  have hh : 2*(i:ℝ)+j+k+1 ≤ 4*(L:ℝ) := by linarith
  rw [gap_phase,gap_phase,←phase_add,phase_sub_norm]
  apply le_trans (phase_gap_upper _)
  have iden :
      x*((arc a (i+j):ℝ)-arc a (i+k)) + 6*x*a*((j:ℝ)-k) -
        x*((arc a (i+1+j):ℝ)-arc a (i+1+k)) =
      -(3*x*((j:ℝ)-k)*(2*i+j+k+1)) := by
    unfold arc
    push_cast
    ring
  rw [iden,abs_neg,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 48*x*((j:ℝ)-k))]

private theorem drift_algebra {L S x a v T : ℝ} (hx : 0 < x) (hv : 0 < v)
    (ha : 0 < a) (hl : 0 < L) (ht : 0 < T)
    (cost : 64*T*L ≤ a) (freq : 8*T ≤ 6*x*a*v*L)
    (h : S*(6*x*a*v) ≤ L*(192*x*v*L) + 2) : S*T ≤ L := by
  apply le_of_mul_le_mul_right _ (show 0 < 6*x*a*v by positivity)
  linarith only [mul_le_mul_of_nonneg_right h ht.le, freq,
    mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 3*x*v*L), ht]

/-- At intermediate frequencies one difference gives a quadratic whose
successive increments stay close to a fixed small positive rotation. -/
theorem drift_bound {a j k T L : ℕ} {x : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hl : 0 < L) (ht : 0 < T) (hk : k < j) (hj : j ≤ L)
    (cost : 64*(T:ℝ)*L ≤ a) (top : 2*(6*x*a*((j:ℝ)-k)) ≤ 1)
    (freq : 8*(T:ℝ) ≤ 6*x*a*((j:ℝ)-k)*L) :
    ‖corr (wave a x) L j k‖ * T ≤ L := by
  have hv : 0 < (j:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have e := translate_error (gap_unit a x j k) L 1
  rw [Nat.cast_one,mul_one] at e
  have bound := rotate_bound (f:=gapWave a x j k) (t:=6*x*a*((j:ℝ)-k))
    (B:=192*x*((j:ℝ)-k)*L) (L:=L) (R:=2) (by positivity) top
    (fun _ hi => gap_step a hx hk hj hi) e
  exact drift_algebra hx hv (by positivity) (by positivity) (by positivity) cost freq bound

theorem cubic_middle {a L T h : ℕ} {x E : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hl : 0 < L) (ht : 0 < T) (hh : 0 < h) (hp : 1 ≤ E) (hb : 8*E^2 ≤ T)
    (cost : 64*(T:ℝ)*L ≤ a)
    (he : 4*E*h*(4*T) ≤ L) (hs : 4*(3*x*a)*h*(4*T) ≤ 1)
    (hf : 4*(T:ℝ) ≤ 3*x*a*h*L) :
    E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
  have ep : 0 < E := by linarith
  have h0 := mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ h*(T:ℝ) by positivity)
  have hhT : h*T ≤ L := by
    have h1 : (h:ℝ)*T ≤ L := by linarith
    exact_mod_cast h1
  apply differencing (h:=h) (wave_norm a x) ht ep hb (by linarith)
  intro j hj k hk
  have jj : h*j ≤ L := (Nat.mul_le_mul_left _ hj.le).trans hhT
  have high : (↑(h*j):ℝ) - ↑(h*k) ≤ h*(T:ℝ) := by
    apply le_trans (sub_le_self _ (by positivity))
    exact_mod_cast Nat.mul_le_mul_left h hj.le
  have low : (h:ℝ) ≤ ↑(h*j) - ↑(h*k) := by
    apply le_sub_iff_add_le.mpr
    have e : h+h*k ≤ h*j := by
      rw [Nat.add_comm,←Nat.mul_succ]
      exact Nat.mul_le_mul_left h hk
    exact_mod_cast e
  apply drift_bound hx ha hl ht (Nat.mul_lt_mul_of_pos_left hk hh) jj cost
  · linarith only [hs,mul_le_mul_of_nonneg_left high (show 0 ≤ 12*x*a by positivity),
      show (0:ℝ) ≤ x*a*h*T by positivity]
  · linarith only [hf,mul_le_mul_of_nonneg_left low (show 0 ≤ 6*x*a*L by positivity)]

noncomputable def quadPhase (u b x : ℝ) (i : ℕ) : ℂ :=
  phase (u+b*i+x*(i:ℝ)^2)

theorem quadratic_unit (u b x : ℝ) (i : ℕ) : ‖quadPhase u b x i‖ = 1 := phase_norm _

theorem gap_quadratic (a j k : ℕ) (x : ℝ) :
    ∃ u b : ℝ, gapWave a x j k = quadPhase u b (3*x*((j:ℝ)-k)) := by
  refine ⟨x*((arc a j:ℝ)-arc a k),
    3*x*((j:ℝ)-k)*(2*(a:ℝ)+j+k),?_⟩
  funext i
  rw [gap_phase,quadPhase]
  congr 1
  unfold arc
  push_cast
  ring

theorem quadratic_corr {u r : ℝ} {L T h : ℕ} {x : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hs : 4*x*h*T ≤ 1) (ht : (T:ℝ) ≤ x*h*L)
    (j : ℕ) (hj : j < T) (k : ℕ) (hk : k < j) :
    ‖corr (quadPhase u r x) L (h*j) (h*k)‖ * T ≤ L := by
  let y := 2*x*h*((j:ℝ)-k)
  let b := r*((↑(h*j):ℝ)-↑(h*k)) + x*((↑(h*j):ℝ)^2-(↑(h*k):ℝ)^2)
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
  have eq : corr (quadPhase u r x) L (h*j) (h*k) =
      ∑ i ∈ range L, phase (b+i*y) := by
    apply sum_congr rfl
    intro i _
    unfold quadPhase
    rw [← phase_neg,← phase_add]
    congr 1
    unfold b y
    push_cast
    ring
  rw [eq]
  have he := phase_geometric yp hy' L b
  apply le_of_mul_le_mul_right _ yp
  calc
    _ = ‖∑ i ∈ range L, phase (b+i*y)‖ * y * T := by ring
    _ ≤ 2*T := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ L)]

theorem quadratic_bound {u r : ℝ} {L T h : ℕ} {x E : ℝ} (hx : 0 < x) (hh : 0 < h)
    (ht : 0 < T) (hp : 0 < E) (hb : 8*E^2 ≤ T) (he : 4*E*h*T ≤ L)
    (hs : 4*x*h*T ≤ 1) (hl : (T:ℝ) ≤ x*h*L) :
    E * ‖∑ i ∈ range L, quadPhase u r x i‖ ≤ L :=
  differencing (quadratic_unit u r x) ht hp hb he (quadratic_corr hx hh hs hl)


/-- At higher frequencies a second differencing step removes the remaining
quadratic term, so the resulting sums are geometric. -/
theorem cubic_high {a L T U : ℕ} {x E : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hl : 0 < L) (ht : 0 < T) (hu : 0 < U) (hp : 0 < E) (hb : 8*E^2 ≤ T)
    (he : 4*E*T ≤ L) (hb2 : 8*(T:ℝ)^2 ≤ U)
    (lo : 1 ≤ 96*x*a*T) (hi : 24*x*T*U ≤ 1)
    (u1 : 8*(U:ℝ)^2 ≤ L) (u2 : 8*(T:ℝ)*U ≤ L)
    (u3 : 16*(T:ℝ)*(100*a*T)*(U:ℝ)^2 ≤ (L:ℝ)^2) :
    E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
  apply differencing (h:=1) (wave_norm a x) ht hp hb (by simpa using he)
  intro j hj k hk
  rw [one_mul,one_mul]
  let y := 3*x*((j:ℝ)-k)
  have top : y ≤ 3*x*T :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
      (by exact_mod_cast hj.le)) (by positivity)
  have bot : 3*x ≤ y := by
    have hk' : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have py : 0 < y := lt_of_lt_of_le (by positivity) bot
  have h1 : 1 ≤ 2*y*(100*a*T) := by
    linarith only [lo,mul_le_mul_of_nonneg_right bot (show (0:ℝ) ≤ 200*a*T by positivity),
      show 0 ≤ x*a*T by positivity]
  have h2 : 8*y*U ≤ 1 := by
    linarith only [hi,mul_le_mul_of_nonneg_right top (show (0:ℝ) ≤ 8*U by positivity)]
  obtain ⟨h,ph,c1,c2,c3⟩ := spacing py (by positivity) (by positivity)
    (by positivity) (by positivity) h1 h2 u1 u2 u3
  obtain ⟨u,r,eq⟩ := gap_quadratic a j k x
  change ‖∑ i ∈ range L, gapWave a x j k i‖ * T ≤ L
  rw [eq,mul_comm]
  exact quadratic_bound py ph hu (by positivity) hb2 c1 c2 c3

/-- The outer and inner families of shifts have sizes T and U respectively.
A short interval of length H controls the remaining high frequencies. -/
def Parameters (a L H T : ℕ) (E : ℝ) : Prop :=
  0 < L ∧ 0 < T ∧ 0 < E ∧ 1 ≤ E ∧ 8*E^2 ≤ T ∧ L ≤ a ∧
  64*(T:ℝ)*L ≤ a ∧ 8*(4*(T:ℝ))^2 ≤ L ∧ 8*E*(4*T) ≤ L ∧
  16*E*a*(4*(T:ℝ))^2 ≤ (L:ℝ)^2 ∧
  ∃ U : ℕ, 0 < U ∧ 8*(T:ℝ)^2 ≤ U ∧
    8*(U:ℝ)^2 ≤ L ∧ 8*(T:ℝ)*U ≤ L ∧
    16*(T:ℝ)*(100*a*T)*(U:ℝ)^2 ≤ (L:ℝ)^2 ∧ 48*E*T*U ≤ H

theorem smooth_bound {a L H T : ℕ} {x E : ℝ} (params : Parameters a L H T E)
    (hx : 0 < x) (hx' : 2*x ≤ 1) (hfull : phase (x*arc a L) = 1) :
    E * ‖smoothSum a L H x‖ ≤ (L:ℝ)*H := by
  obtain ⟨hl,ht,hp,ep,hb,la,cost,m1,m2,m3,U,hu,hb2,u1,u2,u3,sg⟩ := params
  have hl' : (0:ℝ) < L := by positivity
  have ht' : (0:ℝ) < T := by positivity
  have ha : 0 < a := by omega
  unfold smoothSum
  rw [norm_mul]
  by_cases high : 1 ≤ 24*x*T*U
  · have es : E*‖∑ u ∈ range H, phase (x*u)‖ ≤ H := by
      have g := phase_geometric hx hx' H 0
      simp_rw [zero_add,mul_comm _ x] at g
      calc
        _ ≤ E*‖∑ u ∈ range H, phase (x*u)‖ * (24*x*T*U) :=
          le_mul_of_one_le_right (by positivity) high
        _ ≤ 48*E*T*U := by
          linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 24*E*T*U)]
        _ ≤ _ := sg
    rw [mul_left_comm]
    exact mul_le_mul (sum_unit (wave_norm a x) L) es (by positivity) hl'.le
  have small : E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
    by_cases low : 2*(3*x*a^2) ≤ 1
    · have et : E ≤ (T:ℝ) := by nlinarith
      have c : 64*E*L ≤ a := le_trans (by gcongr) cost
      exact cubic_low hx hl la hp c low hfull
    by_cases mid : 8*(3*x*a)*(4*T) ≤ 1
    · have bot : 1 ≤ 2*(3*x*a)*a := by linarith only [low]
      obtain ⟨h,hh,c1,c2,c3⟩ := spacing (by positivity) (by positivity) hp hl'
        (by positivity) bot mid m1 m2 m3
      exact cubic_middle hx ha hl ht hh ep hb cost c1 c2 c3
    · have he : 4*E*T ≤ L := by linarith only [m2,mul_pos hp ht']
      exact cubic_high hx ha hl ht hu hp hb he hb2 (by linarith only [mid])
        (le_of_not_ge high) u1 u2 u3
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

theorem arc_limits {x a : ℕ} (hx : 100 ≤ x) (ha : x^150 ≤ a) (ha' : a ≤ 2*x^150) :
    4*x^100 ≤ x^150 ∧ 8*x^400 ≤ arc a (4*x^100) ∧ arc a (4*x^100) ≤ 80*x^400 := by
  have hl : 4*x^100 ≤ x^150 := power_room (by omega) (by omega) (by decide)
  have eq : arc a (4*x^100) = (3*a^2+3*a*(4*x^100)+(4*x^100)^2)*(4*x^100) := by
    unfold arc
    ring
  have big : 3*a^2+3*a*(4*x^100)+(4*x^100)^2 ≤ 20*x^300 := by
    calc
      _ ≤ 3*(2*x^150)^2+3*(2*x^150)*x^150+(x^150)^2 := by gcongr
      _ = 19*x^300 := by ring
      _ ≤ _ := by omega
  refine ⟨hl,?_,?_⟩
  · calc
      _ = 2*(x^150)^2*(4*x^100) := by ring
      _ ≤ 3*a^2*(4*x^100) := by gcongr <;> omega
      _ ≤ _ := by rw [eq];gcongr;omega
  · calc
      _ ≤ 20*x^300*(4*x^100) := by rw [eq];exact Nat.mul_le_mul_right _ big
      _ = _ := by ring

theorem admissible {x n a : ℕ} (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (ha : x^150 ≤ a) (ha' : a ≤ 2*x^150) :
    Parameters a (4*x^100) (n^60) (n^16) (↑(n^6:ℕ)) := by
  have pos : 0 < n := by omega
  have power {k : ℕ} (hk : k ≤ 100) : n^k ≤ x := (Nat.pow_le_pow_right pos hk).trans hx
  have nx : n ≤ x := by simpa using power (by decide : 1 ≤ 100)
  have px : 0 < x := by omega
  have h6 := power (by decide : 6 ≤ 100)
  have h16 := power (by decide : 16 ≤ 100)
  have h36 := power (by decide : 36 ≤ 100)
  have big : 10000 ≤ x := by nlinarith [power (by decide : 2 ≤ 100)]
  have tiny : 128*x^2 ≤ 4*x^100 :=
    le_trans (power_room px (by omega) (by decide : 2 < 100)) (by omega)
  have mid : 3200*x^154 ≤ (4*x^100)^2 := by
    calc
      _ ≤ x^200 := power_room px (by omega) (by decide)
      _ ≤ _ := by rw [mul_pow,← pow_mul]; norm_num; omega
  have h1 : 8*(n^6)^2 ≤ n^16 := by
    rw [←pow_mul]
    exact power_room pos (by omega) (by decide)
  have h2 : 64*n^16*(4*x^100) ≤ a := by
    calc
      _ ≤ 64*x*(4*x^100) := by gcongr
      _ = 256*x^101 := by ring
      _ ≤ x^150 := power_room px (by omega) (by decide)
      _ ≤ a := ha
  have h3 : 8*(4*n^16)^2 ≤ 4*x^100 := by
    apply le_trans _ tiny
    calc
      _ ≤ 8*(4*x)^2 := by gcongr
      _ = _ := by ring
  have h4 : 8*n^6*(4*n^16) ≤ 4*x^100 := by
    apply le_trans _ tiny
    calc
      _ ≤ 8*x*(4*x) := by gcongr
      _ ≤ _ := by nlinarith
  have h5 : 16*n^6*a*(4*n^16)^2 ≤ (4*x^100)^2 := by
    apply le_trans _ mid
    calc
      _ ≤ 16*x*(2*x^150)*(4*x)^2 := by gcongr
      _ = 512*x^153 := by ring
      _ ≤ 3200*x^154 := by gcongr <;> omega
  have h7 : 8*(n^16)^2 ≤ n^36 := by
    rw [←pow_mul]
    exact power_room pos (by omega) (by decide)
  have h8 : 8*(n^36)^2 ≤ 4*x^100 := by
    apply le_trans _ tiny
    gcongr <;> omega
  have h9 : 8*n^16*n^36 ≤ 4*x^100 := by
    apply le_trans _ tiny
    calc
      _ ≤ 8*x*x := by gcongr
      _ ≤ _ := by nlinarith
  have h10 : 16*n^16*(100*a*n^16)*(n^36)^2 ≤ (4*x^100)^2 := by
    apply le_trans _ mid
    calc
      _ ≤ 16*x*(100*(2*x^150)*x)*x^2 := by gcongr
      _ = _ := by ring
  have h11 : 48*n^6*n^16*n^36 ≤ n^60 := by
    rw [mul_assoc,←pow_add,mul_assoc,←pow_add]
    exact power_room pos (by omega) (by decide)
  have la := (arc_limits (by omega) ha ha').1.trans ha
  exact ⟨by positivity,by positivity,by positivity,by exact_mod_cast (Nat.one_le_pow 6 n pos),
    by exact_mod_cast h1,la,by exact_mod_cast h2,
    by exact_mod_cast h3,by exact_mod_cast h4,by exact_mod_cast h5,
    n^36,by positivity,by exact_mod_cast h7,by exact_mod_cast h8,by exact_mod_cast h9,
    by exact_mod_cast h10,by exact_mod_cast h11⟩

theorem arc_increasing {i L : ℕ} (a : ℕ) (h : i < L) : arc a i < arc a L := by
  unfold arc
  apply Nat.add_lt_add_of_le_of_lt
  · gcongr
  · exact Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)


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
    (hN : N ≤ 80*x^400)
    (hp : x^400 ≤ n^2*p) (hq : x^400 ≤ n^2*q) :
    2*N*(p+q) ≤ n^6*(p*q) ∧ 2*N*x^395 ≤ n^60*(p*q) := by
  have pos : 0 < n := by omega
  have h2 : n^2 ≤ x := (Nat.pow_le_pow_right pos (by decide : 2 ≤ 100)).trans hx
  have px : 0 < x := by have := Nat.one_le_pow 2 n (by omega);omega
  have h1 : 2*N ≤ 160*n^2*p := by rw [mul_assoc];omega
  have h2' : 2*N ≤ 160*n^2*q := by rw [mul_assoc];omega
  have fac {d t : ℕ} (hd : d ≤ 320) (ht : 4 ≤ t) : d*n^2 ≤ n^t := by
    calc
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right pos ht
  have e : 320*n^2 ≤ n^6 := fac (by decide) (by decide)
  have eq : 160*n^2 ≤ n^60 := fac (by decide) (by decide)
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
cubic index together give enough solutions for the next block. -/
theorem many_reps {n a x y : ℕ} {P Q : Finset ℕ} (hn : 100 ≤ n)
    (hx : n^100 ≤ x) (ha : x^150 ≤ a) (ha' : a ≤ 2*x^150)
    (hy : 3*x^400 ≤ y) (hy' : y ≤ 5*x^400)
    (hp : ∀ p ∈ P, p ≤ x^400) (hq : ∀ q ∈ Q, q ≤ x^400)
    (cp : x^400 ≤ n^2*P.card) (cq : x^400 ≤ n^2*Q.card) :
    4*x^100*x^395 ≤ (reps a (4*x^100) (n^60) y P Q).card := by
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

theorem from_top {P : Finset ℕ} {N : ℕ} (hp : P ⊆ N.primesLE) :
    (P.image (N-·)).card = P.card ∧ (∀ j ∈ P.image (N-·), j ≤ N) := by
  constructor
  · apply card_image_of_injOn
    intro u hu v hv eq
    have hu' := Nat.le_of_mem_primesLE (hp hu)
    have hv' := Nat.le_of_mem_primesLE (hp hv)
    dsimp only at eq
    omega
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact Nat.sub_le _ _

theorem pick_primes {L a x y : ℕ} {P Q : Finset ℕ} (hl : 100 ≤ L)
    (hx : L^100 ≤ x) (ha : x^150 ≤ a) (ha' : a ≤ 2*x^150)
    (hy : 3*x^400 ≤ y) (hy' : y ≤ 5*x^400)
    (hp : P ⊆ (x^400).primesLE) (hq : Q ⊆ (x^400).primesLE)
    (cp : x^400 ≤ L^2*P.card) (cq : x^400 ≤ L^2*Q.card) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ v < L^60, ∃ i : ℕ, (a+i)^3+v+2*x^400=y+a^3+p+q := by
  obtain ⟨ep,bp⟩ := from_top hp
  obtain ⟨eq,bq⟩ := from_top hq
  have r := many_reps hl hx ha ha' hy hy' bp bq (by rwa [ep]) (by rwa [eq])
  have pl : 0 < L := by omega
  have px : 0 < x := lt_of_lt_of_le (by positivity) hx
  obtain ⟨⟨⟨i,v⟩,p',q'⟩,hz⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) r)
  obtain ⟨ht,hv⟩ := mem_filter.mp hz
  obtain ⟨hi,hpq⟩ := mem_product.mp ht
  obtain ⟨hp',hq'⟩ := mem_product.mp hpq
  obtain ⟨p,pp,rfl⟩ := mem_image.mp hp'
  obtain ⟨q,pq,rfl⟩ := mem_image.mp hq'
  refine ⟨p,pp,q,pq,v,mem_range.mp (mem_product.mp hi).2,i,?_⟩
  have cp' := Nat.le_of_mem_primesLE (hp pp)
  have cq' := Nat.le_of_mem_primesLE (hq pq)
  simp only [value,arc] at hv
  rw [show (a+i)^3=a^3+(3*a^2*i+3*a*i^2+i^3) by ring]
  omega

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

theorem root_step (x k : ℕ) (h : 2*k ≤ x) : (x+1)^k*x ≤ (x+2*k)*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (x+1)^k*x*(x+1) := by ring
      _ ≤ (x+2*k)*x^k*(x+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ((x+2*k)*(x+1))*x^k := by ring
      _ ≤ ((x+2*(k+1))*x)*x^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

theorem root_scale {D Z : ℕ} (hz : 100 ≤ Z) (hd : Z^45000 ≤ D) :
    ∃ x : ℕ, Z^100 ≤ x ∧ x^450 ≤ D ∧ D < 2*x^450 := by
  have ex : ∃ n : ℕ, D < n^450 :=
    ⟨D+1,lt_of_lt_of_le (Nat.lt_succ_self _) (by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos D) (by decide : 1 ≤ 450))⟩
  let t := Nat.find ex
  have ht : D < t^450 := Nat.find_spec ex
  have hu : Z^100 < t := by
    by_contra! hn
    apply ht.not_ge
    exact (Nat.pow_le_pow_left hn 450).trans (by rw [← pow_mul];exact hd)
  let x := t-1
  have h1 : x < t := by unfold x;omega
  have h2 : x+1 = t := by omega
  have low : Z^100 ≤ x := by omega
  have big : 2*450 ≤ x := by
    have pos : 0 < Z := by omega
    have h : Z^2 ≤ x := (Nat.pow_le_pow_right pos (by decide : 2 ≤ 100)).trans low
    nlinarith
  refine ⟨x,low,le_of_not_gt (Nat.find_min ex h1),ht.trans_le ?_⟩
  apply le_of_mul_le_mul_right _ (by omega : 0 < x)
  rw [← h2]
  exact (root_step x 450 big).trans
    ((Nat.mul_le_mul_right _ (show x+2*450 ≤ 2*x by omega)).trans_eq (by ring))

theorem room_adjust {D Z P L : ℕ} (hl : 100 ≤ L) (hz : L ≤ Z) (hp : Z^100000 ≤ P)
    (hd : P ≤ L^3*D) (hu : D ≤ L^3*P) :
    ∃ x : ℕ, Z^100 ≤ x ∧ 2*x^450 ≤ D ∧ D < 4*x^450 ∧ L^3*x^400 < P := by
  have p : 0 < Z := by omega
  have pl : 0 < L := by omega
  have eq : Z^45000 ≤ D/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
    calc
      _ ≤ Z^3*(Z^45000*Z) := Nat.mul_le_mul (Nat.pow_le_pow_left hz _) (Nat.mul_le_mul_left _ (by omega))
      _ = Z^(3+45001) := by rw [pow_add,pow_succ Z 45000]
      _ ≤ Z^100000 := Nat.pow_le_pow_right p (by decide)
      _ ≤ _ := hp.trans hd
  obtain ⟨x,hx,lo,hi⟩ := root_scale (by omega : 100 ≤ Z) eq
  have hx' : Z ≤ x := by simpa using (Nat.pow_le_pow_right p (by decide : 1 ≤ 100)).trans hx
  refine ⟨x,hx,by omega,by omega,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ L^3 by omega)
  calc
    _ = L^6*x^400 := by ring
    _ ≤ x^6*x^400 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hz.trans hx') _)
    _ = x^(6+400) := (pow_add _ _ _).symm
    _ < x^450 := pow_lt_pow_right₀ (by omega) (by decide)
    _ ≤ _ := (lo.trans (Nat.div_le_self _ 2)).trans hu

theorem cube_center {D b x L : ℕ} (hl : 100 ≤ L) (hx : L^100 ≤ x)
    (hb : b ≤ x) (hd : 2*x^450 ≤ D) (hu : D < 4*x^450) :
    ∃ a y : ℕ, x^150 ≤ a ∧ a ≤ 2*x^150 ∧ 3*x^400 ≤ y ∧ y ≤ 5*x^400 ∧
      D+b+L^60+2*x^400=1+y+a^3 := by
  have pl : 0 < L := by omega
  have xl : L ≤ x := by simpa using (Nat.pow_le_pow_right pl (by decide : 1 ≤ 100)).trans hx
  have px : 0 < x := by omega
  have h1 : 3*x^400 ≤ x^450 := power_room px (by omega) (by decide)
  have h2 : x ≤ x^400 := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)

  have h3 : 21*x^300 ≤ x^400 := power_room px (by omega) (by decide)
  have h4 : x^150 ≤ x^300 := Nat.pow_le_pow_right px (by decide)
  have h5 : 1 ≤ L^60 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h6 := (Nat.pow_le_pow_right pl (by decide : 60 ≤ 100)).trans hx
  have h7 : x ≤ x^150 := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 150)
  let T := D+b-2*x^400
  have ex : ∃ n : ℕ, T < n^3 :=
    ⟨T+1,lt_of_lt_of_le (Nat.lt_succ_self _) (by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos T) (by decide : 1 ≤ 3))⟩
  let t := Nat.find ex
  have ht : T < t^3 := Nat.find_spec ex
  have ht' : x^150 < t := by
    by_contra! hn
    apply ht.not_ge
    exact (Nat.pow_le_pow_left hn 3).trans (by rw [←pow_mul,show 150*3=450 by decide];unfold T;omega)
  let a := t-1
  have lo : x^150 ≤ a := by unfold a;omega
  have suc : a+1 = t := by unfold a;omega
  have sa : a^3 ≤ T := le_of_not_gt (Nat.find_min ex (show a < t by omega))
  have hi : a ≤ 2*x^150 := by
    have up : T ≤ (2*x^150)^3 := by
      rw [mul_pow,←pow_mul,show 150*3=450 by decide,show (2:ℕ)^3=8 by decide]
      unfold T
      omega
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : (3:ℕ) ≠ 0)).not_ge (sa.trans up)
  have he : T < a^3+3*a^2+3*a+1 := by
    rw [show a^3+3*a^2+3*a+1=(a+1)^3 by ring,suc]
    exact ht
  have ha : a^2 ≤ 4*x^300 := (Nat.pow_le_pow_left hi 2).trans_eq (by ring)
  unfold T at sa he
  exact ⟨a,D+b+L^60+2*x^400-(1+a^3),lo,hi,by omega,by omega,by omega⟩

theorem complements_large {x L : ℕ} {F : Finset ℕ} (hl : 100 ≤ L) (hx : L ≤ x)
    (hu : x^400 ≤ 2^L) (hf : F.card ≤ 2*x) :
    2*(x^400 / L^2 + 1) ≤ ((x^400).primesLE \ F).card := by
  let Y := x^400
  let k := Nat.log 2 Y
  have pl : 0 < L := by omega
  have px : 0 < x := by omega
  have m : x^4 ≤ Y := Nat.pow_le_pow_right px (by decide)
  have xY : x ≤ Y := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)
  have py : 0 < Y := px.trans_le xY
  have lk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have y : 2^k ≤ Y := Nat.pow_log_le_self _ py.ne'
  have ky : Y < 2*2^k := by rw [← pow_succ'];exact Nat.lt_pow_succ_log_self (by decide) _
  have hkl : k ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (y.trans hu)
  have low : Y < 2*(L*(Y.primesLE.card+1)) := by
    apply ky.trans_le
    exact Nat.mul_le_mul_left _ ((binary_primes lk).trans (Nat.mul_le_mul hkl
      (Nat.add_le_add_right (card_le_card (Nat.primesLE_mono y)) _)))
  have big : 2*L^2*(2*x+3) ≤ Y := by
    calc
      _ ≤ 2*x^2*(3*x) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)) (by omega)
      _ = 6*x^3 := by ring
      _ ≤ x*x^3 := Nat.mul_le_mul_right _ (by omega)
      _ = x^4 := (pow_succ' _ _).symm
      _ ≤ _ := m
  have h := card_le_card_sdiff_add_card (s := Y.primesLE) (t := F)
  change 2*(Y/L^2+1) ≤ (Y.primesLE \ F).card
  by_contra! bad
  have lo : Y < 2*(L*(2*(Y/L^2)+2*x+3)) :=
    low.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have e := Nat.mul_lt_mul_of_pos_left lo pl
  linarith [Nat.mul_div_le Y (L^2),Nat.mul_le_mul_right Y hl]

theorem prime_complements {x L : ℕ} {F : Finset ℕ} (hl : 100 ≤ L) (hx : L ≤ x)
    (hu : x^400 ≤ 2^L) (hf : F.card ≤ 2*x) :
    ∃ P Q : Finset ℕ, P ⊆ (x^400).primesLE \ F ∧ Q ⊆ (x^400).primesLE \ F ∧
      Disjoint P Q ∧ x^400 ≤ L^2*P.card ∧ x^400 ≤ L^2*Q.card := by
  let W := (x^400).primesLE \ F
  let K := x^400 / L^2 + 1
  have c : 2*K ≤ W.card := complements_large hl hx hu hf
  obtain ⟨P,sp,cp⟩ := exists_subset_card_eq (show K ≤ W.card by omega)
  have goal : x^400 ≤ L^2*K := by
    unfold K
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (x^400) (L^2)
    have pos : 0 < L := by omega
    have := Nat.mod_lt (x^400) (show 0 < L^2 by positivity)
    omega
  refine ⟨P,W \ P,sp,sdiff_subset,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi),
    by rwa [cp],?_⟩
  rw [card_sdiff_of_subset sp]
  exact goal.trans (Nat.mul_le_mul_left _ (by omega))

theorem joined {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hj : 0 < j)
    (hne : p ≠ q) (n1 : p ∉ j.primeFactors) (n2 : q ∉ j.primeFactors) :
    (p*q*j).primeFactors = insert p (insert q j.primeFactors) ∧
    sopf (p*q*j) = p+q+sopf j := by
  have pp := hp.pos
  have pq := hq.pos
  have e : (p*q*j).primeFactors = insert p (insert q j.primeFactors) := by
    rw [Nat.primeFactors_mul (by positivity) hj.ne',Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors,hq.primeFactors]
    simp
  refine ⟨e,?_⟩
  unfold sopf
  rw [e,sum_insert (by simp [hne,n1]),sum_insert n2,add_assoc]
  rfl

def SmallScale (P L m : ℕ) : Prop :=
  P = 2^L ∧ 100 ≤ L ∧ 100 ≤ m ∧ m^10 ≤ 2^m ∧ L^60 ≤ 2^(12*m) ∧
    12*m*m^10 ≤ L ∧ (2^m+L)^100000 ≤ P

def Completes (P L m D : ℕ) (F : Finset ℕ) (u : ℕ) : Prop :=
  0 < u ∧ u ≤ P^3 ∧ Cube (D+sopf u) ∧ u.primeFactors.card ≤ m^10+2 ∧
  ∀ p ∈ u.primeFactors, p ∉ F ∧ L^3*p < P

theorem complete_cube {P L m D : ℕ} {F : Finset ℕ} (h : SmallScale P L m)
    (hd : P ≤ L^3*D) (hu : D ≤ L^3*P) (hf : F.card ≤ 2^m) :
    ∃ u : ℕ, Completes P L m D F u := by
  obtain ⟨eq,hl,hm,he,h1,h2,h3⟩ := h
  have pl : 0 < L := by omega
  have pp : 0 < P := by rw [eq];positivity
  obtain ⟨x,hx,lo,hi,big⟩ := room_adjust (Z := 2^m+L) hl (by omega) h3 hd hu
  have hx' : L^100 ≤ x := (Nat.pow_le_pow_left (by omega : L ≤ 2^m+L) _).trans hx
  have xl : L ≤ x := by simpa using (Nat.pow_le_pow_right pl (by decide : 1 ≤ 100)).trans hx'
  have xx : 2^m ≤ x := by
    have pz : 0 < 2^m+L := by omega
    have le : 2^m+L ≤ x := by simpa using (Nat.pow_le_pow_right pz (by decide : 1 ≤ 100)).trans hx
    omega
  have spare : 2^(12*m) ≤ x := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (show 2^m ≤ 2^m+L by omega) 12).trans
      ((Nat.pow_le_pow_right (by omega) (by decide : 12 ≤ 100)).trans hx)
  have low : x^400 ≤ P := (Nat.le_mul_of_pos_left _ (show 0 < L^3 by positivity)).trans big.le
  obtain ⟨S,ss,cs,b,hb,ds⟩ := digit_products hm he hf
  have bl : b ≤ x := hb.trans ((Nat.pow_le_pow_right (by decide) (by omega : 10*m ≤ 12*m)).trans spare)
  obtain ⟨a,y,hlo,hhi,yl,yh,rel⟩ := cube_center hl hx' bl lo hi
  have c : (F ∪ S).card ≤ 2*x := by
    have := card_union_le F S
    omega
  obtain ⟨R,T,sR,sT,dis,cR,cT⟩ := prime_complements hl xl (low.trans_eq eq) c
  obtain ⟨p,hp,q,hq,v,hv,i,e⟩ := pick_primes hl hx' hlo hhi yl yh
    (sR.trans sdiff_subset) (sT.trans sdiff_subset) cR cT
  obtain ⟨pm,pn⟩ := mem_sdiff.mp (sR hp)
  obtain ⟨qm,qn⟩ := mem_sdiff.mp (sT hq)
  have pr := Nat.prime_of_mem_primesLE pm
  have qr := Nat.prime_of_mem_primesLE qm
  have pq : p ≠ q := by
    intro h
    exact disjoint_left.mp dis hp (h.symm ▸ hq)
  obtain ⟨j,pj,uj,sj,ej⟩ := ds (L^60-1-v) (by omega)
  obtain ⟨pf,sf⟩ := joined pr qr pj pq
    (fun h => pn (mem_union_right _ (sj h))) (fun h => qn (mem_union_right _ (sj h)))
  have p1 := pr.pos
  have p2 := qr.pos
  have bp := Nat.le_of_mem_primesLE pm
  have bq := Nat.le_of_mem_primesLE qm
  refine ⟨p*q*j,by positivity,?_,?_,?_,?_⟩
  · have hj : j ≤ P := uj.trans ((Nat.pow_le_pow_right (by decide) h2).trans_eq eq.symm)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (bp.trans low) (bq.trans low)) hj).trans_eq (by ring)
  · rw [sf,ej]
    exact ⟨a+i,by omega⟩
  · rw [pf]
    have := card_insert_le p (insert q j.primeFactors)
    have := card_insert_le q j.primeFactors
    have := card_le_card sj
    omega
  · intro r hr
    rw [pf,mem_insert,mem_insert] at hr
    rcases hr with rfl|rfl|hr
    · exact ⟨fun h => pn (mem_union_left _ h),(Nat.mul_le_mul_left _ bp).trans_lt big⟩
    · exact ⟨fun h => qn (mem_union_left _ h),(Nat.mul_le_mul_left _ bq).trans_lt big⟩
    obtain ⟨rp,rn⟩ := mem_sdiff.mp (ss (sj hr))
    have px : 0 < x := by omega
    have le : x ≤ x^400 := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)
    exact ⟨rn,(Nat.mul_le_mul_left _ ((Nat.le_of_mem_primesLE rp).trans (spare.trans le))).trans_lt big⟩

end Mirror
namespace Mirror
open OMA.S_oeis_a367950 Finset

noncomputable def v (i : ℕ) := (build i).headD 0

theorem v_eq (i : ℕ) : a (i+1) = v i := by simp [a,v]

theorem history (i y : ℕ) : y ∈ build i ↔ ∃ j ≤ i, v j = y := by
  induction i with
  | zero => simp [build, v, eq_comm]
  | succ i ih =>
    rw [build, List.mem_cons, ih]
    change y = v (i+1) ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨j,h,e⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases eq_or_lt_of_le h with rfl|h'
      · exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩

theorem sums_unbounded (B : ℕ) : ∃ t : ℕ, B < t ∧ Cube (sopf t) := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hcop : Nat.Coprime 3 5 := by decide
  refine ⟨3*5^(B+1), ?_, ?_⟩
  · have := (Nat.lt_two_pow_self (n := B+1)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _)
    omega
  · rw [sum_coprime (hcop.pow_right _),sum_prime h3,sum_prime_power h5 (by omega)]
    exact ⟨2, rfl⟩

theorem step (i : ℕ) : 0 < v (i+1) ∧ v (i+1) ∉ build i ∧
    Cube (sopf (v i + v (i+1))) := by
  obtain ⟨s,hs,h⟩ := sums_unbounded ((build i).sum + v i)
  have he : {u : ℕ | 0 < u ∧ u ∉ build i ∧ Cube (sopf (v i + u))}.Nonempty := by
    refine ⟨s-v i,by omega,fun hn => ?_,?_⟩
    · have := List.le_sum_of_mem hn
      omega
    · rwa [Nat.add_sub_of_le (by omega : v i ≤ s)]
  exact Nat.sInf_mem he

theorem v_pos (i : ℕ) : 0 < v i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact (step i).1

theorem v_injective : Function.Injective v := by
  have ne {i j : ℕ} (h : i < j) (e : v i = v j) : False := by
    cases j with
    | zero => omega
    | succ j =>
      exact (step j).2.1 ((history j _).mpr ⟨i, by omega, e⟩)
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (ne h' h).elim
  · exact h'
  · exact (ne h' h.symm).elim

def Vis (x : ℕ) : Prop := ∃ i, v i = x

noncomputable def seen (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter Vis

theorem mem_seen {x B : ℕ} : x ∈ seen B ↔ x ≤ B ∧ Vis x := by
  classical
  simp [seen, Nat.lt_succ_iff]

theorem one_seen : Vis 1 := ⟨0,rfl⟩

theorem vis_pos {x : ℕ} (h : Vis x) : 0 < x := by
  obtain ⟨i,rfl⟩ := h
  exact v_pos i

theorem greedy {i y : ℕ} (hy : 0 < y) (hn : ¬Vis y)
    (hs : Cube (sopf (v i + y))) : v (i+1) ≤ y :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ build i ∧ Cube (sopf (v i + u))})
    ⟨hy,fun h => hn (let ⟨j,_,e⟩ := (history i _).mp h; ⟨j,e⟩),hs⟩

noncomputable def prev (y : ℕ) : ℕ := by
  classical
  exact if h : Vis y then v (h.choose-1) else 0

theorem prev_succ (i : ℕ) : prev (v (i+1)) = v i := by
  have h : Vis (v (i+1)) := ⟨_,rfl⟩
  unfold prev
  rw [dif_pos h, v_injective h.choose_spec,Nat.add_sub_cancel]

noncomputable def exceptions (B : ℕ) : Finset ℕ := (seen B).image prev

theorem exception_card (B : ℕ) : (exceptions B).card ≤ (seen B).card := card_image_le

theorem reflect {x y B : ℕ} (hx : Vis x) (hy : 0 < y) (hn : ¬Vis y) (hb : y ≤ B)
    (hs : Cube (sopf (x+y))) : x ∈ exceptions B := by
  obtain ⟨i,rfl⟩ := hx
  exact mem_image.mpr ⟨v (i+1),mem_seen.mpr ⟨(greedy hy hn hs).trans hb,i+1,rfl⟩,prev_succ i⟩

theorem first_missing {m : ℕ} (hm : 0 < m) (hn : ¬Vis m) :
    ∃ B, ∀ s > B, Cube (sopf s) → 0 < s-m ∧ ¬Vis (s-m) := by
  refine ⟨m+(exceptions m).sup id,?_⟩
  intro s hs h
  refine ⟨by omega, fun hx => ?_⟩
  have ex := reflect hx hm hn le_rfl (by rwa [Nat.sub_add_cancel (by omega : m ≤ s)])
  have hh : s-m ≤ (exceptions m).sup id := le_sup (f := id) ex
  omega

theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < v i := by
  induction B with
  | zero => exact ⟨0,fun i _ => by have := v_pos i; omega⟩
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

theorem exit_point {H : ℕ} (hh : 1 ≤ H) :
    ∃ x ≤ H, ∀ t, x < t → t ≤ x+H → Cube (sopf t) → Vis (t-x) := by
  obtain ⟨N,hN⟩ := escapes H
  have ex : ∃ i, H < v i := ⟨N,hN N le_rfl⟩
  have pn : 0 < Nat.find ex := by
    have h := Nat.find_spec ex
    by_contra! hz
    rw [show Nat.find ex = 0 by omega,show v 0 = 1 from rfl] at h
    omega
  let i := Nat.find ex - 1
  have hi : i+1 = Nat.find ex := by unfold i; omega
  have he : H < v (i+1) := hi.symm ▸ Nat.find_spec ex
  refine ⟨v i,le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by omega)),?_⟩
  intro t ht hl hs
  by_contra hn
  have := greedy (i := i) (by omega : 0 < t-v i) hn
    (by rwa [Nat.add_sub_of_le ht.le])
  omega

theorem bijective (h : ∀ m : ℕ, 0 < m → Vis m) : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · rw [v_eq]
      exact v_pos i
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [v_eq,v_eq] at he
    rw [v_injective he]
  · intro m hm
    obtain ⟨i,rfl⟩ := h m hm
    exact ⟨i+1,show 1 ≤ i+1 by omega,v_eq i⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

noncomputable def countV (x : ℕ) := (seen x).card

theorem lower_count {x : ℕ} (hx : 0 < x) : 0 < countV x :=
  card_pos.mpr ⟨1, mem_seen.mpr ⟨hx,one_seen⟩⟩

theorem upper_count (x : ℕ) : countV x ≤ x := by
  suffices seen x ⊆ Icc 1 x by
    simpa [countV] using card_le_card this
  intro i hi
  obtain ⟨h,hv⟩ := mem_seen.mp hi
  exact mem_Icc.mpr ⟨vis_pos hv,h⟩

def Peak (k X : ℕ) : Prop := ∀ b ≤ X, countV b ^ k * X^(k-1) ≤ countV X ^ k * b^(k-1)

def Thick (k : ℕ) : Prop := ∀ C : ℕ, ∃ x : ℕ, C * x^(k-1) < countV x ^ k

theorem records {k : ℕ} (hk : 2 ≤ k) (h : Thick k) (B : ℕ) :
    ∃ X : ℕ, B < X ∧ Peak k X := by
  classical
  let X := Nat.find (h (B^k))
  have le : B^k*X^(k-1) < countV X ^ k := Nat.find_spec (h (B^k))
  have hX : ∀ b, B^k*b^(k-1) < countV b ^ k → X ≤ b := fun b h => Nat.find_min' _ h
  have he : 0 < k := by omega
  have pos : 0 < X := by
    by_contra! hh
    rw [show countV X = 0 by have := upper_count X; omega,zero_pow he.ne'] at le
    omega
  refine ⟨X,?_,?_⟩
  · by_contra! hl
    exact le.not_ge ((Nat.pow_le_pow_left ((upper_count X).trans hl) k).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  intro b hb
  rcases eq_or_lt_of_le hb with rfl|h'
  · exact le_rfl
  have hb' : countV b ^ k ≤ B^k*b^(k-1) :=
    le_of_not_gt (fun ht => h'.not_ge (hX _ ht))
  calc
    _ ≤ (B^k*b^(k-1))*X^(k-1) := Nat.mul_le_mul_right _ hb'
    _ = (B^k*X^(k-1))*b^(k-1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ le.le

theorem Peak.small {k X b : ℕ} (peak : Peak k X) (hk : 2 ≤ k) (hX : 0 < X)
    (hb : 4*b ≤ X) : 2*countV b ≤ countV X := by
  have hw : 2^k ≤ (4:ℕ)^(k-1) := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_of_pow_le_pow_left₀ (n := k) (by omega) (by omega)
  have pb := peak b (by omega)
  have ex : 0 < X^(k-1) := by positivity
  have p2 : (2*countV b)^k*X^(k-1) ≤ countV X^k*X^(k-1) := by
    rw [mul_pow,mul_assoc]
    calc
      _ ≤ 4^(k-1) * (countV X^k*b^(k-1)) := Nat.mul_le_mul hw pb
      _ = countV X^k * (4*b)^(k-1) := by rw [mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
  exact le_of_mul_le_mul_right p2 ex

noncomputable def rate (X : ℕ) : ℝ := countV X / (X:ℝ)

theorem rate_pos {X : ℕ} (hX : 0 < X) : 0 < rate X := by
  have := lower_count hX
  unfold rate
  positivity

theorem Peak.bound {k X b : ℕ} (peak : Peak k X) (hk : 2 ≤ k) (hX : 0 < X)
    (hb : b ≤ X) {u : ℝ} (hu : 0 ≤ u) (hx : (X:ℝ) ≤ u^k*b) :
    (countV b : ℝ) ≤ rate X * u * b := by
  have pk : (countV b : ℝ)^k * X^(k-1) ≤ (countV X : ℝ)^k*b^(k-1) := by
    exact_mod_cast peak b hb
  have pos : (0:ℝ) < X := by exact_mod_cast hX
  unfold rate
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ pos]
  apply le_of_pow_le_pow_left₀ (n := k) (by omega) (by positivity)
  have hxk : (X:ℝ)^k = (X:ℝ)^(k-1) * X := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hbk : (b:ℝ)^k = (b:ℝ)^(k-1) * b := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [mul_pow,hxk,mul_pow,mul_pow,hbk,← mul_assoc]
  exact (mul_le_mul pk hx pos.le (by positivity)).trans_eq (by ring)

theorem Peak.mass {k X : ℕ} (peak : Peak k X) (hk : 2 ≤ k) (hX : 0 < X) :
    ∃ s : Finset ℕ, (countV X : ℝ) ≤ 2*s.card ∧ ∀ j ∈ s, Vis j ∧ X ≤ 4*j ∧ j ≤ X := by
  let t := seen (X/4)
  refine ⟨seen X \ t,?_,?_⟩
  · have h : 2*t.card ≤ (seen X).card := peak.small hk hX (Nat.mul_div_le X 4)
    have hm := card_le_card_sdiff_add_card (s := seen X) (t := t)
    unfold countV
    exact_mod_cast (show (seen X).card ≤ 2*(seen X \ t).card by omega)
  · intro j hj
    obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    have jx := mem_seen.mp h
    have jt : ¬ j ≤ X/4 := fun he => h' (mem_seen.mpr ⟨he,jx.2⟩)
    exact ⟨jx.2,by omega,jx.1⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

structure Draw where
  Ω : Type
  s : Finset Ω
  ne : s.Nonempty
  f : Ω → ℕ

namespace Draw

noncomputable def avg (A : Draw) (g : ℕ → ℝ) := (∑ i ∈ A.s, g (A.f i)) / A.s.card

noncomputable def cavg (A : Draw) (g : ℕ → ℂ) := (∑ i ∈ A.s, g (A.f i)) / A.s.card

def All (A : Draw) (P : ℕ → Prop) : Prop := ∀ i ∈ A.s, P (A.f i)

theorem all_imp {A : Draw} {P Q : ℕ → Prop} (h : A.All P) (ht : ∀ x, P x → Q x) :
    A.All Q := fun i hi => ht _ (h i hi)

theorem cpos (A : Draw) : 0 < A.s.card := card_pos.mpr A.ne

theorem avg_mono {A : Draw} {g h : ℕ → ℝ} (hgh : A.All (fun x => g x ≤ h x)) :
    A.avg g ≤ A.avg h :=
  div_le_div_of_nonneg_right (sum_le_sum hgh) (by positivity)

theorem avg_eq {A : Draw} {g h : ℕ → ℝ} (hgh : A.All (fun x => g x = h x)) :
    A.avg g = A.avg h := by unfold avg;rw [sum_congr rfl hgh]

theorem avg_sum {ι : Type} (A : Draw) (s : Finset ι) (g : ι → ℕ → ℝ) :
    A.avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, A.avg (g i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem avg_add (A : Draw) (g h : ℕ → ℝ) :
    A.avg (fun x => g x + h x) = A.avg g + A.avg h := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem avg_const (A : Draw) (r : ℝ) : A.avg (fun _ => r) = r := by
  have := A.cpos
  simp [avg,mul_comm (A.s.card:ℝ),mul_div_cancel_right₀,show (A.s.card:ℝ) ≠ 0 by positivity]

theorem avg_le {A : Draw} {g : ℕ → ℝ} {r : ℝ} (h : A.All (fun x => g x ≤ r)) :
    A.avg g ≤ r := (avg_mono (h := fun _ => r) h).trans_eq (A.avg_const r)

theorem le_avg {A : Draw} {g : ℕ → ℝ} {r : ℝ} (h : A.All (fun x => r ≤ g x)) :
    r ≤ A.avg g := (A.avg_const r).symm.trans_le (avg_mono h)

theorem avg_mul (A : Draw) (g : ℕ → ℝ) (r : ℝ) :
    A.avg (fun x => r*g x) = r*A.avg g := by
  rw [avg,← mul_sum,mul_div_assoc,avg]

theorem norm_cavg_le (A : Draw) (g : ℕ → ℂ) :
    ‖A.cavg g‖ ≤ A.avg (fun x => ‖g x‖) := by
  rw [cavg,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem cavg_eq {A : Draw} {g h : ℕ → ℂ} (hgh : A.All (fun x => g x = h x)) :
    A.cavg g = A.cavg h := by unfold cavg;rw [sum_congr rfl hgh]

theorem cavg_sum {ι : Type} (A : Draw) (s : Finset ι) (g : ι → ℕ → ℂ) :
    A.cavg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, A.cavg (g i) := by
  unfold cavg
  rw [sum_comm,sum_div]

theorem cavg_mul (A : Draw) (g : ℕ → ℂ) (r : ℂ) :
    A.cavg (fun x => r*g x) = r*A.cavg g := by
  rw [cavg,← mul_sum,mul_div_assoc,cavg]

theorem cavg_right (A : Draw) (g : ℕ → ℂ) (r : ℂ) :
    A.cavg (fun x => g x*r) = A.cavg g*r := by
  rw [cavg,← Finset.sum_mul,cavg,mul_div_right_comm]

def map (A : Draw) (g : ℕ → ℕ) : Draw := ⟨A.Ω,A.s,A.ne,fun i => g (A.f i)⟩

def pair (A B : Draw) (g : ℕ → ℕ → ℕ) : Draw :=
  ⟨A.Ω × B.Ω,A.s ×ˢ B.s,A.ne.product B.ne,fun i => g (A.f i.1) (B.f i.2)⟩

def unif (s : Finset ℕ) (h : s.Nonempty) : Draw := ⟨ℕ,s,h,id⟩

def Const (n : ℕ) : Draw := unif {n} (singleton_nonempty _)

theorem all_pair {A B : Draw} {g : ℕ → ℕ → ℕ} {P : ℕ → Prop}
    (h : A.All (fun a => B.All (fun b => P (g a b)))) : (A.pair B g).All P := by
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  exact h _ hi _ hj

theorem avg_pair (A B : Draw) (g : ℕ → ℕ → ℕ) (h : ℕ → ℝ) :
    (A.pair B g).avg h = A.avg (fun a => B.avg (fun b => h (g a b))) := by
  simp only [avg,pair,sum_product,card_product,Nat.cast_mul,← sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cavg_pair (A B : Draw) (g : ℕ → ℕ → ℕ) (h : ℕ → ℂ) :
    (A.pair B g).cavg h = A.cavg (fun a => B.cavg (fun b => h (g a b))) := by
  simp only [cavg,pair,sum_product,card_product,Nat.cast_mul,← sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

noncomputable def atom (A : Draw) (j : ℕ) := A.avg (fun x => if x = j then 1 else 0)

theorem atom_nonneg (A : Draw) (j : ℕ) : 0 ≤ A.atom j :=
  le_avg (fun i hi => by dsimp;split <;> simp)

theorem atom_unif (s : Finset ℕ) (h : s.Nonempty) (j : ℕ) :
    (unif s h).atom j = if j ∈ s then 1/(s.card:ℝ) else 0 := by
  change (∑ i ∈ s, if i = j then (1:ℝ) else 0) / s.card = _
  rw [sum_ite_eq']
  split <;> simp_all

theorem sum_atoms (A : Draw) (s : Finset ℕ) :
    ∑ j ∈ s, A.atom j = A.avg (fun x => if x ∈ s then 1 else 0) := by
  unfold atom
  rw [← A.avg_sum s (fun j x => if x = j then 1 else 0)]
  simp

def Cap (A : Draw) (u : ℝ) : Prop := ∀ j, A.atom j ≤ u

theorem Cap.bound {A : Draw} {u : ℝ} (cap : A.Cap u) (s : Finset ℕ) :
    A.avg (fun x => if x ∈ s then 1 else 0) ≤ s.card*u := by
  rw [← sum_atoms]
  simpa using (sum_le_sum (s := s) (fun j _ => cap j))

theorem Cap.difference {A B : Draw} {u : ℝ} (cap : B.Cap u)
    (h : A.All (fun a => B.All (fun b => a ≤ b))) :
    (A.pair B (fun a b => b-a)).Cap u := by
  intro j
  rw [atom,avg_pair]
  refine avg_le ?_
  intro i hi
  refine le_trans (b := B.atom (A.f i+j)) (le_of_eq ?_) (cap _)
  refine avg_eq ?_
  intro k hk
  have e : A.f i ≤ B.f k := h i hi k hk
  simp only [show B.f k - A.f i = j ↔ B.f k = A.f i+j by omega]

end Draw

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Factor (A B : Draw) : Prop :=
  ∀ (P : ℕ → Prop), B.All P → ∀ f : ℕ → ℂ, ∃ t : ℕ,
    A.All (fun x => P (t*x)) ∧ ‖B.cavg f‖ ≤ ‖A.cavg (fun x => f (t*x))‖

theorem Factor.refl (A : Draw) : Factor A A := by
  intro P h f
  exact ⟨1,by simpa using h,by simp⟩

theorem Factor.trans {A B C : Draw} (h : Factor A B) (g : Factor B C) : Factor A C := by
  intro P hp f
  obtain ⟨r,hr,e⟩ := g P hp f
  obtain ⟨t,ht,et⟩ := h _ hr (fun y => f (r*y))
  exact ⟨r*t,by simpa only [mul_assoc] using ht,by simpa only [mul_assoc] using e.trans et⟩

theorem Factor.scale (A : Draw) (d : ℕ) : Factor A (A.map (d*·)) :=
  fun _ hp _ => ⟨d,hp,le_rfl⟩

theorem cavg_swap (A B : Draw) (f : ℕ → ℕ → ℂ) :
    A.cavg (fun x => B.cavg (f x)) = B.cavg (fun y => A.cavg (fun x => f x y)) := by
  unfold cavg
  simp only [← sum_div]
  rw [sum_comm,div_right_comm]

theorem maximize_avg (A : Draw) (f : ℕ → ℂ) :
    ∃ i ∈ A.s, ‖A.cavg f‖ ≤ ‖f (A.f i)‖ := by
  obtain ⟨i,hi,h⟩ := exists_max_image A.s (fun j => ‖f (A.f j)‖) A.ne
  exact ⟨i,hi,(A.norm_cavg_le f).trans (avg_le h)⟩

theorem Factor.right (A B : Draw) : Factor B (A.pair B (·*·)) := by
  intro P h f
  rw [cavg_pair]
  obtain ⟨i,hi,hv⟩ := maximize_avg A (fun x => B.cavg (fun y => f (x*y)))
  exact ⟨A.f i,fun j hj => h (i,j) (mem_product.mpr ⟨hi,hj⟩),hv⟩

theorem Factor.left (A B : Draw) : Factor A (A.pair B (·*·)) := by
  intro P h f
  rw [cavg_pair,cavg_swap A B (fun x y => f (x*y))]
  obtain ⟨j,hj,hv⟩ := maximize_avg B (fun y => A.cavg (fun x => f (x*y)))
  refine ⟨B.f j,?_,?_⟩
  · intro i hi
    rw [mul_comm]
    exact h (i,j) (mem_product.mpr ⟨hi,hj⟩)
  simpa only [mul_comm] using hv

theorem mean_real (A : Draw) (f : ℕ → ℝ) :
    A.cavg (fun x => (f x:ℂ)) = (A.avg f:ℂ) := by simp [cavg,avg]

theorem Factor.bound {A B : Draw} (h : Factor A B) {P : ℕ → Prop} (hp : B.All P)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) {v : ℝ}
    (he : ∀ t : ℕ, A.All (fun x => P (t*x)) → A.avg (fun x => f (t*x)) ≤ v) :
    B.avg f ≤ v := by
  obtain ⟨t,ht,e⟩ := h P hp (fun x => f x)
  rw [mean_real,mean_real A (fun x => f (t*x)),Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A.avg (fun x => f (t*x))
      from le_avg fun _ _ => hf _)] at e
  exact (le_abs_self _).trans (e.trans (he t ht))

theorem Factor.cap {A B : Draw} (h : Factor A B) (hp : B.All (fun x => 0 < x))
    {c : ℝ} (hc : A.Cap c) : B.Cap c := by
  intro j
  refine h.bound hp (fun x => if x=j then 1 else 0) (by intro;split <;> norm_num) ?_
  intro t ht
  obtain ⟨i,hi⟩ := A.ne
  have pt : 0 < t := Nat.pos_of_mul_pos_right (ht i hi)
  apply le_trans _ (hc (j/t))
  apply avg_mono
  intro k hk
  by_cases e : t*A.f k=j
  · simp [← e,Nat.mul_div_cancel_left _ pt]
  · simp only [if_neg e]
    split <;> norm_num

theorem Factor.single {A B : Draw} (h : Factor A B)
    {X C M : ℕ} (hs : B.All (fun y => X ≤ y ∧ y ≤ C*X)) (px : 0 < X)
    (ha : A.All (fun x => M ≤ x ∧ x ≤ 2*M))
    (g : ℕ → ℂ) :
    ∃ F : ℕ, 0 < F ∧ X ≤ 2*F*M ∧ F*M ≤ C*X ∧
      ‖B.cavg g‖ ≤ ‖A.cavg (fun x => g (F*x))‖ := by
  obtain ⟨F,hf,he⟩ := h _ hs g
  obtain ⟨i,hi⟩ := A.ne
  have e := hf i hi
  have p : 0 < F := Nat.pos_of_mul_pos_right (px.trans_le e.1)
  have hn := ha i hi
  exact ⟨F,p,e.1.trans ((Nat.mul_le_mul_left _ hn.2).trans_eq (by ring)),
    (Nat.mul_le_mul_left _ hn.1).trans e.2,he⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Single (A : Draw) (U : Finset ℕ) (M t : ℕ) : Prop :=
  0 < M ∧ A.All (fun x => M ≤ x ∧ x ≤ 2*M ∧ x.primeFactors ⊆ U ∧ sopf x = t)

def Box (A : Draw) (U : Finset ℕ) (M K t : ℕ) : Prop :=
  0 < M ∧ A.All (fun x => M ≤ x ∧ x ≤ K*M ∧ x.primeFactors ⊆ U ∧ sopf x=t)

theorem Single.box {A : Draw} {U : Finset ℕ} {M t : ℕ} (h : Single A U M t) :
    Box A U M 2 t := h

theorem Box.pos {A : Draw} {U : Finset ℕ} {M K t : ℕ} (h : Box A U M K t) :
    A.All (fun x => 0 < x) := fun _ hi => h.1.trans_le (h.2 _ hi).1

theorem Box.enlarge {A : Draw} {U V : Finset ℕ} {M K t : ℕ} (h : Box A U M K t)
    (hs : U ⊆ V) : Box A V M K t :=
  ⟨h.1,fun i hi => by
    obtain ⟨a,b,c,d⟩ := h.2 i hi
    exact ⟨a,b,c.trans hs,d⟩⟩

theorem Box.coprime {A B : Draw} {U V : Finset ℕ} {M N K J t r : ℕ}
    (ha : Box A U M K t) (hb : Box B V N J r) (hd : Disjoint U V) :
    A.All (fun x => B.All (fun y => x.Coprime y)) := by
  intro i hi j hj
  by_contra h
  obtain ⟨p,pp,px,py⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact disjoint_left.mp hd ((ha.2 i hi).2.2.1
    (Nat.mem_primeFactors.mpr ⟨pp,px,(ha.pos i hi).ne'⟩)) ((hb.2 j hj).2.2.1
    (Nat.mem_primeFactors.mpr ⟨pp,py,(hb.pos j hj).ne'⟩))

theorem Box.mul {A B : Draw} {U V : Finset ℕ} {M N K J t r : ℕ}
    (ha : Box A U M K t) (hb : Box B V N J r) (hd : Disjoint U V) :
    Box (A.pair B (·*·)) (U ∪ V) (M*N) (K*J) (t+r) := by
  refine ⟨Nat.mul_pos ha.1 hb.1,all_pair ?_⟩
  intro i hi j hj
  obtain ⟨a,b,c,d⟩ := ha.2 i hi
  obtain ⟨e,f,g,h⟩ := hb.2 j hj
  have cop := ha.coprime hb hd i hi j hj
  refine ⟨Nat.mul_le_mul a e,(Nat.mul_le_mul b f).trans_eq (by ring),?_,?_⟩
  · rw [cop.primeFactors_mul]
    exact union_subset_union c g
  · rw [← d,← h,sopf,cop.primeFactors_mul,sum_union cop.disjoint_primeFactors]
    rfl

theorem Box.scale {A : Draw} {U : Finset ℕ} {M K t u : ℕ} (ha : Box A U M K t)
    (hu : 0 < u) (hd : Disjoint u.primeFactors U) :
    Box (A.map (u*·)) (u.primeFactors ∪ U) (u*M) K (sopf u+t) := by
  refine ⟨Nat.mul_pos hu ha.1,?_⟩
  intro i hi
  obtain ⟨a,b,c,d⟩ := ha.2 i hi
  have de : Disjoint u.primeFactors (A.f i).primeFactors := hd.mono_right c
  refine ⟨Nat.mul_le_mul_left _ a,(Nat.mul_le_mul_left u b).trans_eq (by ring),?_,?_⟩
  · change (u*A.f i).primeFactors ⊆ _
    rw [Nat.primeFactors_mul hu.ne' (ha.pos i hi).ne']
    exact union_subset_union (Subset.refl _) c
  · change sopf (u*A.f i)=_
    rw [← d,sopf,Nat.primeFactors_mul hu.ne' (ha.pos i hi).ne',sum_union de]
    rfl

theorem exact_pair {A B : Draw}
    (h : A.All (fun x => B.All (fun y => x.Coprime y))) (hp : A.All (fun x => 0 < x))
    {i k : A.Ω} {j l : B.Ω} (hi : i ∈ A.s) (hj : j ∈ B.s) (hk : k ∈ A.s) (hl : l ∈ B.s)
    (e : A.f i*B.f j = A.f k*B.f l) : A.f i=A.f k ∧ B.f j=B.f l := by
  have h1 : A.f i ∣ A.f k :=
    (h i hi l hl).dvd_of_dvd_mul_right (e ▸ dvd_mul_right (A.f i) (B.f j))
  have h2 : A.f k ∣ A.f i :=
    (h k hk j hj).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right (A.f k) (B.f l))
  have eq := Nat.dvd_antisymm h1 h2
  rw [eq] at e
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (hp k hk) e⟩

theorem product_cap {A B : Draw} {c d : ℝ} (ca : A.Cap c) (cb : B.Cap d)
    (hp : A.All (fun x => 0 < x)) (h : A.All (fun x => B.All (fun y => x.Coprime y))) :
    (A.pair B (·*·)).Cap (c*d) := by
  intro x
  have pc := (A.atom_nonneg 0).trans (ca 0)
  have pd := (B.atom_nonneg 0).trans (cb 0)
  rw [atom,avg_pair]
  by_cases ex : ∃ i ∈ A.s, ∃ j ∈ B.s, A.f i*B.f j=x
  · obtain ⟨i,hi,j,hj,rfl⟩ := ex
    apply le_trans _ (mul_le_mul (ca (A.f i)) (cb (B.f j)) (B.atom_nonneg _) pc)
    change _ ≤ A.avg (fun x => if x=A.f i then 1 else 0)*B.atom (B.f j)
    rw [mul_comm _ (B.atom (B.f j)),← avg_mul]
    apply avg_mono
    intro k hk
    by_cases he : A.f k=A.f i
    · simp only [if_pos he,mul_one]
      exact le_of_eq (avg_eq (fun l hl => by
        have hx : A.f k*B.f l=A.f i*B.f j ↔ B.f l=B.f j :=
          ⟨fun e => (exact_pair h hp hk hl hi hj e).2,fun e => by rw [he,e]⟩
        simp only [hx]))
    · simp only [if_neg he,mul_zero]
      apply avg_le
      intro l hl
      exact le_of_eq (if_neg (fun e => he (exact_pair h hp hk hl hi hj e).1))
  · apply le_trans _ (mul_nonneg pc pd)
    apply avg_le
    intro i hi
    apply avg_le
    intro j hj
    exact le_of_eq (if_neg (fun e => ex ⟨i,hi,j,hj,e⟩))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Sample (A : Draw) (X C : ℕ) : Prop :=
  A.All (fun x => X ≤ x ∧ x ≤ C*X ∧ Cube (sopf x))

def Inside (A : Draw) (U : Finset ℕ) : Prop := A.All (fun x => x.primeFactors ⊆ U)

theorem Sample.pos {A : Draw} {X C : ℕ} (h : Sample A X C) (px : 0 < X) :
    A.All (fun x => 0 < x) := fun i hi => px.trans_le (h i hi).1

theorem Sample.increase {A : Draw} {X C D : ℕ} (h : Sample A X C)
    (hc : C ≤ D) : Sample A X D :=
  fun i hi => ⟨(h i hi).1,(h i hi).2.1.trans (Nat.mul_le_mul_right X hc),(h i hi).2.2⟩

theorem Sample.range {A : Draw} {X C : ℕ} (h : Sample A X C) :
    A.All (fun x => X ≤ x ∧ x ≤ C*X) := fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩

theorem tune {p M X : ℕ} (hp : 2 ≤ p) (pm : 0 < M) (hm : M ≤ X) :
    ∃ j : ℕ, X ≤ p^j*M ∧ p^j*M ≤ p*X := by
  have ex : ∃ n : ℕ, X ≤ p^n*M :=
    ⟨X,Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp X).trans (Nat.le_mul_of_pos_right _ pm))⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases hn : Nat.find ex with
  | zero => simpa using hm.trans (Nat.le_mul_of_pos_left X (by omega : 0 < p))
  | succ i =>
    have he : p^i*M < X := lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ he.le

theorem same_support {p u : ℕ} (hu : 0 < u) (hp : p.Prime) (hd : p ∣ u) (e : ℕ) :
    (p^e*u).primeFactors = u.primeFactors := by
  rcases Nat.eq_zero_or_pos e with h|h
  · simp [h]
  have pp := hp.pos
  have he : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hu.ne'⟩
  rw [Nat.primeFactors_mul (by positivity) hu.ne',Nat.primeFactors_pow p h.ne',hp.primeFactors,
    union_eq_right.mpr (singleton_subset_iff.mpr he)]

theorem Box.finish {A : Draw} {U : Finset ℕ} {M K t u p X : ℕ}
    (h : Box A U M K t) (hp : p.Prime) (hu : 0 < u) (hd : p ∣ u)
    (dis : Disjoint u.primeFactors U) (hs : Cube (sopf u+t)) (hl : u*M ≤ X) :
    ∃ F : ℕ, 0 < F ∧ X ≤ F*M ∧ F*M ≤ p*X ∧ F.primeFactors = u.primeFactors ∧
      Sample (A.map (F*·)) X (K*p) ∧ Inside (A.map (F*·)) (u.primeFactors ∪ U) := by
  have pm := h.1
  obtain ⟨j,lo,hi⟩ := tune hp.two_le (Nat.mul_pos hu pm) hl
  have pp := hp.pos
  let F := p^j*u
  have pf : 0 < F := by unfold F;positivity
  have eq : F.primeFactors=u.primeFactors := same_support hu hp hd j
  rw [← mul_assoc] at lo hi
  have sc := h.scale pf (by rwa [eq])
  refine ⟨F,pf,lo,hi,eq,?_,?_⟩
  · intro i he
    obtain ⟨e1,e2,_,e3⟩ := sc.2 i he
    refine ⟨lo.trans e1,e2.trans ((Nat.mul_le_mul_left K hi).trans_eq (by ring)),?_⟩
    change Cube (sopf ((A.map (F*·)).f i))
    rw [e3,show sopf F=sopf u by unfold sopf;rw [eq]]
    exact hs
  · rw [← eq]
    exact fun i hi => (sc.2 i hi).2.2.1

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

theorem strict_tune {M X : ℕ} (pm : 0 < M) (hm : M ≤ X) :
    ∃ j : ℕ, X < 2^j*M ∧ 2^j*M ≤ 2*X := by
  obtain ⟨j,lo,hi⟩ := tune le_rfl pm hm
  rcases lo.eq_or_lt with e|h
  · refine ⟨j+1,?_⟩
    rw [pow_succ',mul_assoc,← e]
    omega
  exact ⟨j,h,hi⟩

theorem force_exit {X x y : ℕ} (px : 0 < X) (hx : x ≤ 8*X)
    (he : ∀ t, x < t → t ≤ x+8*X → Cube (sopf t) → Vis (t-x))
    (hl : X ≤ y) (hy : y ≤ 4*X) (hs : Cube (sopf y)) (hd : 2 ∣ y) :
    ∃ z ∈ range 17 ×ˢ seen (8*X), (x+z.2)/z.1=y := by
  have py := px.trans_le hl
  obtain ⟨j,lo,hi⟩ := strict_tune py (hy.trans (le_max_right x _))
  have hv : x < 2^j*y := lt_of_le_of_lt (le_max_left _ _) lo
  have hu : 2^j*y ≤ x+8*X := by omega
  have hs' : Cube (sopf (2^j*y)) := by
    unfold sopf
    rw [same_support py Nat.prime_two hd]
    exact hs
  have hm : 2^j ≤ 16 := by
    apply le_of_mul_le_mul_right _ px
    exact (Nat.mul_le_mul_left _ hl).trans (by omega)
  refine ⟨(2^j,2^j*y-x),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_seen.mpr ⟨by omega,he _ hv hu hs'⟩⟩,?_⟩
  change (x+(2^j*y-x))/2^j=y
  rw [Nat.add_sub_of_le hv.le,Nat.mul_div_cancel_left _ (by positivity)]

theorem exit_population {X : ℕ} {A : Draw} {c : ℝ} (hs : Sample A X 4)
    (px : 0 < X) (hd : A.All (2 ∣ ·)) (ca : A.Cap c) :
    1 ≤ (17:ℝ)*countV (8*X)*c := by
  obtain ⟨x,hx,ex⟩ := exit_point (by omega : 1 ≤ 8*X)
  let s := (range 17 ×ˢ seen (8*X)).image (fun z => (x+z.2)/z.1)
  have he : A.All (fun y => y ∈ s) := by
    intro i hi
    obtain ⟨l,u,h⟩ := hs i hi
    exact mem_image.mpr (force_exit px hx ex l u h (hd i hi))
  have small : s.card ≤ 17*countV (8*X) := by
    unfold s
    exact card_image_le.trans (by rw [card_product,card_range];exact le_rfl)
  have pc := (A.atom_nonneg 0).trans (ca 0)
  have eq : A.avg (fun x => if x ∈ s then (1:ℝ) else 0) = 1 :=
    (avg_eq (h := fun _ => 1) (fun i hi => if_pos (he i hi))).trans (A.avg_const 1)
  exact eq.ge.trans ((ca.bound s).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) pc))

theorem enough_for_records {k : ℕ} (hk : 2 ≤ k) (h : ∀ C : ℕ, ∃ P : ℕ, C < P ∧
    ∃ A : Draw, Sample A (P^(10*k+5)) 4 ∧ A.All (2 ∣ ·) ∧ A.Cap ((P:ℝ)^2/(P:ℝ)^(10*k))) :
    Thick k := by
  intro C
  obtain ⟨P,hp,A,hs,hd,ca⟩ := h (C+17)
  have pp : 0 < P := by omega
  let H := 8*P^(10*k+5)
  have he := exit_population hs (by positivity) hd ca
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at he
  have cap : P^(10*k) ≤ 17*countV H*P^2 := by exact_mod_cast he
  have lb : P^(10*k-3) ≤ countV H := by
    apply le_of_mul_le_mul_right _ (show 0 < P^3 by positivity)
    rw [← pow_add,Nat.sub_add_cancel (show 3 ≤ 10*k by omega)]
    apply cap.trans
    calc
      _ ≤ P*countV H*P^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have ub : H ≤ P^(10*k+6) := by
    rw [show 10*k+6=10*k+5+1 by omega,pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have ex : 1+(10*k+6)*(k-1) ≤ (10*k-3)*k := by
    have eq : (k-1)+1 = k := by omega
    have e : (10*k-3)+3=10*k := by omega
    nlinarith [congrArg (fun x => (10*k+6)*x) eq,congrArg (fun x => x*k) e]
  refine ⟨H,?_⟩
  calc
    _ < P*H^(k-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by unfold H;positivity)
    _ ≤ P*(P^(10*k+6))^(k-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _)
    _ = P^(1+(10*k+6)*(k-1)) := by rw [pow_add P 1 ((10*k+6)*(k-1)),pow_one,pow_mul P (10*k+6) (k-1)]
    _ ≤ P^((10*k-3)*k) := Nat.pow_le_pow_right pp ex
    _ = (P^(10*k-3))^k := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left lb _

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Supply (U : Finset ℕ) (P L : ℕ) : Prop :=
  U ⊆ P.primesLE ∧ P ≤ L^2*U.card ∧ ∀ p ∈ U, P ≤ L^3*p

def stock (P L : ℕ) := P.primesLE.filter (fun p => P ≤ L^3*p)

theorem abundant {P L : ℕ} (hl : 100 ≤ L) (hp : P = 2^L) (he : L^5 ≤ P) :
    6*(P/L^2+1) ≤ (stock P L).card := by
  have pos : 0 < L := by omega
  have pc : P ≤ L*(P.primesLE.card+1) := hp.symm ▸ binary_primes (show 3 ≤ L by omega)
  let s := P.primesLE \ stock P L
  have h : s ⊆ range (P/L^3+1) := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    have hn' : L^3*x < P := lt_of_not_ge (fun e => hn (mem_filter.mpr ⟨hm,e⟩))
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr
      ((mul_comm x _).trans_le hn'.le)))
  have c : s.card ≤ P/L^3+1 := (card_le_card h).trans_eq (card_range _)
  have h1 : L^3*(P/L^2) ≤ L*P := by
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have h2 : L^3*s.card ≤ P+L^3 := calc
    _ ≤ L^3*(P/L^3+1) := Nat.mul_le_mul_left _ c
    _ ≤ _ := by rw [mul_add,mul_one];exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have ht := card_le_card_sdiff_add_card (s := P.primesLE) (t := stock P L)
  change P.primesLE.card ≤ s.card + _ at ht
  have h3 : L^2*P ≤ L^3*(s.card+(stock P L).card+1) := calc
    _ ≤ L^2*(L*(P.primesLE.card+1)) := Nat.mul_le_mul_left _ pc
    _ = L^3*(P.primesLE.card+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h4 : L^3 ≤ P := (Nat.pow_le_pow_right pos (by decide : 3 ≤ 5)).trans he
  have h5 : 6*L+9 ≤ L^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
  linarith [Nat.mul_le_mul_right P h5]

def Stocked (U : Finset ℕ) (P L n : ℕ) : Prop :=
  U ⊆ stock P L ∧ n*(P/L^2+1) ≤ U.card

theorem Stocked.cut {U : Finset ℕ} {P L m n : ℕ} (h : Stocked U P L (m+n)) :
    ∃ A B : Finset ℕ, A ∪ B = U ∧ Disjoint A B ∧ Stocked A P L m ∧ Stocked B P L n := by
  have le : m*(P/L^2+1) ≤ U.card :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right m n)).trans h.2
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq le
  refine ⟨A,U \ A,union_sdiff_of_subset ha,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi),
    ⟨ha.trans h.1,ca.ge⟩,sdiff_subset.trans h.1,?_⟩
  rw [card_sdiff_of_subset ha,ca]
  have := h.2
  rw [Nat.add_mul] at this
  omega

theorem Stocked.supply {U : Finset ℕ} {P L : ℕ} (h : Stocked U P L 1) (l : 0 < L) :
    Supply U P L := by
  refine ⟨h.1.trans (filter_subset _ _),?_,fun _ hi => (mem_filter.mp (h.1 hi)).2⟩
  have c := h.2
  rw [one_mul] at c
  apply le_trans _ (Nat.mul_le_mul_left _ c)
  rw [mul_add,mul_one]
  have := Nat.mod_add_div P (L^2)
  have := Nat.mod_lt P (show 0 < L^2 by positivity)
  omega

theorem separated_stock {P L Q T : ℕ} (h : P* T^3 < Q) :
    Disjoint (stock P L) (stock Q T) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hu := Nat.le_of_mem_primesLE (mem_filter.mp hx).1
  have hl := (mem_filter.mp hy).2
  exact h.not_ge (hl.trans ((Nat.mul_le_mul_left _ hu).trans_eq (mul_comm _ _)))

theorem popular_label {α ι : Type} [DecidableEq ι] {s : Finset α} {t : Finset ι}
    (hs : s.Nonempty) (f : α → ι) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ i ∈ t, ∃ u : Finset α, u.Nonempty ∧ s.card ≤ t.card*u.card ∧
      ∀ x ∈ u, x ∈ s ∧ f x = i := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi,h⟩ := exists_max_image t (fun i => (s.filter (fun x => f x=i)).card)
    ⟨_,hf x hx⟩
  let u := s.filter (fun x => f x=i)
  have c : s.card ≤ t.card*u.card := by
    calc
      _ = ∑ j ∈ t, (s.filter (fun x => f x=j)).card := card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _ ∈ t, u.card := sum_le_sum h
      _ = _ := by simp
  exact ⟨i,hi,u,card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨x,hx⟩).trans_le c)),c,
    fun _ he => mem_filter.mp he⟩

theorem pin {α : Type} {s : Finset α} {C L : ℕ} (hs : s.Nonempty)
    (f g : α → ℕ) (h : ∀ x ∈ s, f x ≤ C ∧ 0 < g x ∧ g x ≤ 2^L) :
    ∃ (t M : ℕ) (u : Finset α), t ≤ C ∧ 0 < M ∧ u.Nonempty ∧
      s.card ≤ (C+1)*(L+1)*u.card ∧
      ∀ x ∈ u, x ∈ s ∧ f x=t ∧ M ≤ g x ∧ g x ≤ 2*M := by
  let l (x : α) := (f x,Nat.log 2 (g x))
  have hl : ∀ x ∈ s, l x ∈ range (C+1) ×ˢ range (L+1) := by
    intro x hx
    obtain ⟨hc,hp,hu⟩ := h x hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc),mem_range.mpr ?_⟩
    exact Nat.log_lt_of_lt_pow hp.ne' (hu.trans_lt (pow_lt_pow_right₀ (by decide)
      (Nat.lt_succ_self _)))
  obtain ⟨⟨t,k⟩,hj,u,nu,cu,hu⟩ := popular_label hs l hl
  rw [card_product,card_range,card_range] at cu
  refine ⟨t,2^k,u,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hj).1),by positivity,nu,cu,?_⟩
  intro x hx
  obtain ⟨hxs,e⟩ := hu x hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨hxs,rfl,Nat.pow_log_le_self _ (h x hxs).2.1.ne',
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g x)).le.trans_eq (pow_succ' _ _)⟩

theorem choose_lower {N R B : ℕ} (hb : R*B+R ≤ N) : B^R ≤ N.choose R := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos R)
  calc
    _ ≤ R^R * B^R := Nat.mul_le_mul_right _ (Nat.factorial_le_pow R)
    _ = (R*B)^R := (mul_pow _ _ _).symm
    _ ≤ (N+1-R)^R := Nat.pow_le_pow_left (by omega) _
    _ ≤ N.descFactorial R := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

theorem Supply.amount {U : Finset ℕ} {P L : ℕ} (h : Supply U P L)
    (hl : 10 ≤ L) (hp : L^5 ≤ P) :
    ∃ K : ℕ, 0 < K ∧ 3*K ≤ U.card ∧ L*K+L ≤ U.card ∧ P ≤ L^5*K := by
  have l : 0 < L := by omega
  let K := P/L^4
  have large : L^4 ≤ P := (Nat.pow_le_pow_right l (by decide : 4 ≤ 5)).trans hp
  have pk : 0 < K := (Nat.div_pos large (by positivity))
  have e : K*L^4 ≤ P := Nat.div_mul_le_self P _
  have he : L*K+L ≤ U.card := by
    apply le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
    apply le_trans _ (e.trans h.2.1)
    calc
      _ ≤ L^2*(L*K+L*K) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pk) _)
      _ = 2*L^3*K := by ring
      _ ≤ L*L^3*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  refine ⟨K,pk,(Nat.mul_le_mul_right K (show 3 ≤ L by omega)).trans (by omega),he,?_⟩
  have h1 := Nat.mod_add_div P (L^4)
  have h2 := Nat.mod_lt P (show 0 < L^4 by positivity)
  change P%L^4+L^4*K=P at h1
  calc
    _ ≤ L^4*(K+1) := by rw [mul_add,mul_one];omega
    _ ≤ L^4*(L*K) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

theorem count_loss {P L K d : ℕ} (hl : 10 ≤ L) (hd : d ≤ L)
    (hp : L^(5*d+5) ≤ P) (hk : P ≤ L^5*K) :
    P^d*((d*P+1)*(L*d+1)) ≤ P^2*K^d := by
  have lp : 0 < L := by omega
  have pp : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h1 : d*P+1 ≤ 2*L*P := by nlinarith
  have h2 : L*d+1 ≤ 2*L^2 := by nlinarith
  calc
    _ ≤ (L^5*K)^d * ((2*L*P)*(2*L^2)) := Nat.mul_le_mul (Nat.pow_le_pow_left hk _)
      (Nat.mul_le_mul h1 h2)
    _ = 4*L^(5*d+3)*P*K^d := by rw [mul_pow,← pow_mul,pow_add];ring
    _ ≤ L^2*L^(5*d+3)*P*K^d := by gcongr;nlinarith
    _ = L^(5*d+5)*P*K^d := by rw [← pow_add,show 2+(5*d+3)=5*d+5 by omega]
    _ ≤ P*P*K^d := by gcongr
    _ = _ := by ring

def Big (A : Draw) (U : Finset ℕ) (P d M t : ℕ) : Prop :=
  Single A U M t ∧ M ≤ P^d ∧ P^d ≤ 2*M*P^2 ∧
    A.Cap ((P:ℝ)^2 / (P:ℝ)^d) ∧ t ≤ d*P ∧ ∃ p ∈ U, p ≤ t

theorem large_group {U : Finset ℕ} {P L d : ℕ} (h : Supply U P L) (hl : 10 ≤ L)
    (hu : P ≤ 2^L) (hp : L^(5*d+5) ≤ P) (hd : d ≤ L) (pd : 0 < d) :
    ∃ (A : Draw) (M t : ℕ), Big A U P d M t := by
  have lp : 0 < L := by omega
  have pp : 0 < P := lt_of_lt_of_le (by positivity) hp
  obtain ⟨K,pk,_,ck,hk⟩ := h.amount hl ((Nat.pow_le_pow_right lp
    (show 5 ≤ 5*d+5 by omega)).trans hp)
  have l := choose_lower (R := d) (B := K) (N := U.card)
    ((Nat.add_le_add (Nat.mul_le_mul_right _ hd) hd).trans ck)
  rw [← card_powersetCard] at l
  have ne := card_pos.mp (lt_of_lt_of_le (by positivity : 0 < K^d) l)
  let g (u : Finset ℕ) := ∏ p ∈ u, p
  let f (u : Finset ℕ) := ∑ p ∈ u, p
  have sizes (u : Finset ℕ) (hs : u ∈ U.powersetCard d) :
      f u ≤ d*P ∧ 0 < g u ∧ g u ≤ P^d ∧ (g u).primeFactors = u := by
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
    have ss := sub.trans h.1
    obtain ⟨po,le,e⟩ := support_prod ss
    rw [eq] at le
    refine ⟨?_,po,le,e⟩
    calc
      _ ≤ ∑ _p ∈ u, P := sum_le_sum fun p hx => Nat.le_of_mem_primesLE (ss hx)
      _ = d*P := by simp [eq]
  have hi : ∀ u ∈ U.powersetCard d, f u ≤ d*P ∧ 0 < g u ∧ g u ≤ 2^(L*d) := by
    intro u hs
    obtain ⟨c,pos,e,_⟩ := sizes u hs
    rw [pow_mul]
    exact ⟨c,pos,e.trans (Nat.pow_le_pow_left hu _)⟩
  obtain ⟨t,M,S,ct,pm,ns,cs,he⟩ := pin ne f g hi
  let s := S.image g
  have inj : Set.InjOn g S := by
    intro u hu v hv e
    rw [← (sizes _ (he u hu).1).2.2.2,e,(sizes _ (he v hv).1).2.2.2]
  have ns' : s.Nonempty := ns.image g
  have c : P^d ≤ P^2*s.card := by
    unfold s
    rw [card_image_of_injOn inj]
    have fac := count_loss hl hd hp hk
    apply le_of_mul_le_mul_right _ (show 0 < K^d by positivity)
    calc
      _ ≤ P^d * ((d*P+1)*(L*d+1)*S.card) := Nat.mul_le_mul_left _ (l.trans cs)
      _ = P^d*((d*P+1)*(L*d+1))*S.card := by ring
      _ ≤ P^2*K^d*S.card := Nat.mul_le_mul_right _ fac
      _ = _ := by ring
  have sb : ∀ x ∈ s, M ≤ x ∧ x ≤ 2*M ∧ x.primeFactors ⊆ U ∧ sopf x=t := by
    intro x hx
    obtain ⟨u,hS,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hf,h1,h2⟩ := he u hS
    rw [(sizes u hs).2.2.2]
    refine ⟨h1,h2,(mem_powersetCard.mp hs).1,?_⟩
    rw [sopf,(sizes u hs).2.2.2]
    exact hf
  have sc : s.card ≤ 2*M := by
    have hs : s ⊆ Icc 1 (2*M) := fun i hi =>
      mem_Icc.mpr ⟨pm.trans_le (sb _ hi).1,(sb _ hi).2.1⟩
    simpa using card_le_card hs
  obtain ⟨u,hs⟩ := ns
  obtain ⟨he',hf,h1,_⟩ := he u hs
  refine ⟨unif s ns',M,t,⟨pm,sb⟩,h1.trans (sizes u he').2.2.1,
    c.trans (by rw [mul_comm _ (P^2)];exact Nat.mul_le_mul_left _ sc),?_,ct,?_⟩
  · intro j
    rw [atom_unif]
    split
    · have := card_pos.mpr ns'
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast c
    · positivity
  · obtain ⟨su,cd⟩ := mem_powersetCard.mp he'
    obtain ⟨p,hu⟩ := card_pos.mp (cd.symm ▸ pd : 0 < u.card)
    exact ⟨p,su hu,(single_le_sum (f := fun p => p) (fun _ _ => Nat.zero_le _) hu).trans_eq hf⟩

def Adjust (P L m : ℕ) : Prop :=
  ∀ {D : ℕ} {F : Finset ℕ}, P ≤ L^3*D → D ≤ L^3*P → F.card ≤ 2^m →
    ∃ u : ℕ, Completes P L m D F u

def Shield (P L : ℕ) (V U : Finset ℕ) : Prop :=
  ∀ i ∈ U, i ∈ V ∨ P ≤ L^3*i

theorem Shield.join {P L : ℕ} {V U W : Finset ℕ} (hu : Shield P L V U)
    (hw : Shield P L V W) : Shield P L V (U ∪ W) := by
  intro i hi
  exact (mem_union.mp hi).elim (hu i) (hw i)

theorem Shield.disj {P L m D j : ℕ} {V U : Finset ℕ} (hu : Shield P L V U)
    (hj : Completes P L m D V j) : Disjoint j.primeFactors U := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨hn,hl⟩ := hj.2.2.2.2 i hi
  exact (hu i h).elim hn hl.not_ge

theorem Box.make {A : Draw} {P L m M K t X b p : ℕ} {U V : Finset ℕ}
    (ha : Box A U M K t) (ad : Adjust P L m) (hp : p.Prime)
    (pb : 0 < b) (pd : p ∣ b) (ds : Disjoint b.primeFactors U)
    (bv : b.primeFactors ⊆ V) (hu : Shield P L V U)
    (cv : V.card ≤ 2^m) (low : P ≤ L^3*(sopf b+t)) (high : sopf b+t ≤ L^3*P)
    (hm : P^3*b*M ≤ X) :
    ∃ j F : ℕ, Completes P L m (sopf b+t) V j ∧ 0 < F ∧ X ≤ F*M ∧ F*M ≤ p*X ∧
      F.primeFactors = j.primeFactors ∪ b.primeFactors ∧ Sample (A.map (F*·)) X (K*p) ∧
      Inside (A.map (F*·)) ((j.primeFactors ∪ b.primeFactors) ∪ U) := by
  obtain ⟨j,hj⟩ := ad low high cv
  obtain ⟨pj,bj,hs,_,avoid⟩ := id hj
  have c : Disjoint j.primeFactors b.primeFactors := disjoint_left.mpr
    (fun i hi he => (avoid i hi).1 (bv he))
  have e := Nat.primeFactors_mul pj.ne' pb.ne'
  have hdis : Disjoint (j*b).primeFactors U := by
    rw [e]
    exact disjoint_union_left.mpr ⟨hu.disj hj,ds⟩
  have he : Cube (sopf (j*b)+t) := by
    rw [sopf,e,sum_union c]
    unfold sopf at hs
    convert hs using 1 <;> ring
  have le := (Nat.mul_le_mul_right M (Nat.mul_le_mul_right b bj)).trans hm
  obtain ⟨F,pf,h1,h2,hf,s,ins⟩ := ha.finish hp (Nat.mul_pos pj pb)
    (dvd_mul_of_dvd_right pd j) hdis he le
  rw [e] at hf ins
  exact ⟨j,F,hj,pf,h1,h2,hf,s,ins⟩

theorem Inside.scale {A : Draw} {U : Finset ℕ} (hi : Inside A U)
    (ha : A.All (fun x => 0 < x)) {F : ℕ} (pf : 0 < F) :
    Inside (A.map (F*·)) (F.primeFactors ∪ U) := by
  intro i hs
  change (F*A.f i).primeFactors ⊆ _
  rw [Nat.primeFactors_mul pf.ne' (ha i hs).ne']
  exact union_subset_union (Subset.refl _) (hi i hs)

def CanAdjust : Prop := ∀ {P L m : ℕ}, SmallScale P L m → Adjust P L m

theorem growing_base {z N K M d C : ℕ} (hN : ∀ L ≥ N, L^(900000+5*d+5) ≤ 2^L)
    (hK : ∀ L ≥ K, L^12 ≤ 2^L) (hM : ∀ L ≥ M, L^10 ≤ 2^L)
    (hz : N+K+M+d+C+12*8^11+100 ≤ z) {P L m : ℕ}
    (eL : L = 2^z) (em : m = 8*z) (ep : P = 2^L) :
    SmallScale P L m ∧ C < P ∧ d ≤ L ∧ L^(5*d+5) ≤ P := by
  have z1 : z < L := eL ▸ Nat.lt_two_pow_self
  have z2 : L < P := ep ▸ Nat.lt_two_pow_self
  have hl : 100 ≤ L := by omega
  have lp : 0 < L := by omega
  have h : L^(900000+5*d+5) ≤ P := (hN L (by omega)).trans_eq ep.symm
  have po : 2^m = L^8 := by rw [em,eL,← pow_mul,mul_comm]
  refine ⟨⟨ep,hl,by omega,hM _ (by omega),?_,?_,?_⟩,by omega,by omega,
    (Nat.pow_le_pow_right lp (by omega : 5*d+5 ≤ 900000+5*d+5)).trans h⟩
  · rw [mul_comm,pow_mul,po,← pow_mul]
    exact Nat.pow_le_pow_right lp (by decide)
  · calc
      _ = (12*8^11)*z^11 := by rw [em];ring
      _ ≤ z*z^11 := Nat.mul_le_mul_right _ (by omega)
      _ = z^12 := (pow_succ' _ _).symm
      _ ≤ L := (hK _ (by omega)).trans_eq eL.symm
  · rw [po]
    have b : L^8+L ≤ L^9 := by
      have x : L ≤ L^8 := by simpa using Nat.pow_le_pow_right lp (by decide : 1 ≤ 8)
      rw [pow_succ' L 8]
      have e : 2*L^8 ≤ L*L^8 := Nat.mul_le_mul_right _ (by omega)
      omega
    apply (Nat.pow_le_pow_left b 100000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right lp (by omega : 9*100000 ≤ 900000+5*d+5)).trans h

theorem unlimited (d C : ℕ) :
    ∃ P L m : ℕ, SmallScale P L m ∧ C < P ∧ d ≤ L ∧ L^(5*d+5) ≤ P := by
  obtain ⟨N,hN⟩ := scale_growth (900000+5*d+5)
  obtain ⟨K,hK⟩ := scale_growth 12
  obtain ⟨M,hM⟩ := scale_growth 10
  let z := N+K+M+d+C+12*8^11+100
  exact ⟨2^(2^z),2^z,8*z,growing_base hN hK hM (le_refl z) rfl rfl rfl⟩

theorem Supply.range {U : Finset ℕ} {P L : ℕ} (h : Supply U P L) :
    U ⊆ stock P L := fun i hi => mem_filter.mpr ⟨h.1 hi,h.2.2 i hi⟩

theorem Box.twice {P L m d : ℕ} (sc : SmallScale P L m) (ad : Adjust P L m)
    (hd : d ≤ L) (hdp : 0 < d) (he : L^(5*d+5) ≤ P) :
    ∃ A : Draw, Sample A (P^(d+5)) 4 ∧ A.All (2 ∣ ·) ∧ A.Cap ((P:ℝ)^2/(P:ℝ)^d) := by
  obtain ⟨eq,hl,hm,_⟩ := sc
  have lp : 0 < L := by omega
  have pp : 0 < P := by rw [eq];positivity
  have high : L^5 ≤ P := (Nat.pow_le_pow_right lp (by omega : 5 ≤ 5*d+5)).trans he
  have wp : 2*L^3 < P := by
    apply lt_of_lt_of_le _ high
    have hp : 2 < L^2 := lt_of_lt_of_le (by decide : 2 < (100:ℕ)^2) (Nat.pow_le_pow_left hl 2)
    exact (Nat.mul_lt_mul_of_pos_right hp (show 0 < L^3 by positivity)).trans_eq (by ring)
  have pop := abundant hl eq high
  have stock1 : Stocked (stock P L) P L 1 := ⟨Subset.refl _,(Nat.mul_le_mul_right _ (by decide : 1 ≤ 6)).trans pop⟩
  have s := stock1.supply lp
  obtain ⟨A,M,t,h,low,hi,ca,tu,q,hq,qt⟩ := large_group s ((by decide : 10 ≤ 100).trans hl) eq.le he hd hdp
  have pp' : 2 ≤ P := by
    exact (Nat.le_mul_of_pos_right 2 (by positivity)).trans wp.le
  have dis : Disjoint (2:ℕ).primeFactors (stock P L) := by
    rw [Nat.prime_two.primeFactors]
    apply disjoint_singleton_left.mpr
    intro hx
    have := s.2.2 _ hx
    exact wp.not_ge (this.trans_eq (mul_comm _ _))
  have shield : Shield P L (2:ℕ).primeFactors (stock P L) := fun _ hi => Or.inr (s.2.2 _ hi)
  have small : (2:ℕ).primeFactors.card ≤ 2^m := by
    rw [Nat.prime_two.primeFactors,card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have le : P ≤ L^3*(sopf 2+t) :=
    (s.2.2 q hq).trans (Nat.mul_le_mul_left _ (qt.trans (Nat.le_add_left _ _)))
  have up : sopf 2+t ≤ L^3*P := by
    rw [sum_prime Nat.prime_two]
    have e : 2+t ≤ (L+1)*P := by
      rw [add_mul,one_mul,add_comm 2]
      exact Nat.add_le_add (tu.trans (Nat.mul_le_mul_right _ hd)) pp'
    have h3 : 2*L ≤ L^3 := by
      rw [pow_succ L 2]
      exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ (100 : ℕ)^2).trans (Nat.pow_le_pow_left hl 2))
    exact e.trans (Nat.mul_le_mul_right _ (by omega))
  have hm' : P^3*2*M ≤ P^(d+5) := by
    calc
      _ ≤ P^3*P*P^d := Nat.mul_le_mul (Nat.mul_le_mul_left _ pp') low
      _ = P^(d+4) := by ring
      _ ≤ _ := Nat.pow_le_pow_right pp (by omega)
  obtain ⟨j,F,_,pf,_,_,ef,hA,_⟩ := h.box.make ad Nat.prime_two (by decide : 0 < 2)
    (dvd_refl 2) dis (Subset.refl _) shield small le up hm'
  have dv : 2 ∣ F := Nat.dvd_of_mem_primeFactors
    (by rw [ef,Nat.prime_two.primeFactors];simp)
  refine ⟨A.map (F*·),hA,fun i _ => dvd_mul_of_dvd_left dv (A.f i),?_⟩
  exact (Factor.scale A F).cap (hA.pos (by positivity)) ca

theorem thick_general (ad : CanAdjust) {k : ℕ} (hk : 2 ≤ k) : Thick k := by
  apply enough_for_records hk
  intro C
  obtain ⟨P,L,m,h,pc,hd,he⟩ := unlimited (10*k) C
  exact ⟨P,pc,Box.twice h (ad h) hd (by omega) he⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

theorem representative {m i : ℕ} (hm : 100 ≤ m) (he : m^10 ≤ 2^m) (hi : i < m) :
    ∃ t : ℕ, m ≤ t ∧ t ≤ 2^(m^13) ∧ Cube (sopf t) ∧ t ≡ i [MOD m] := by
  have mp : 0 < m := by omega
  have small : 2*m+1 ≤ 2^m := by
    have h : m^2 ≤ m^10 := Nat.pow_le_pow_right mp (by decide)
    nlinarith
  have cf : (range (2*m+1)).card ≤ 2^m := (card_range _).le.trans small
  obtain ⟨S,hs,_,a,ha,hd⟩ := digit_products hm he cf
  let x := m+i
  have px : 0 < x := by unfold x;omega
  have ux : x ≤ 2^m := by unfold x;omega
  have base : sopf x+a ≤ 2^(12*m) := by
    have le := (sum_upper x).1.trans (ux.trans (Nat.pow_le_pow_right (by decide)
      (show m ≤ 10*m by omega)))
    exact (Nat.add_le_add le ha).trans (by
      rw [← two_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨d,pd,ud,sd,ed⟩ := hd (2^(12*m)-(sopf x+a)) (Nat.sub_le _ _)
  have newp : ∀ p ∈ d.primeFactors, 2*m < p := by
    intro p hp
    have h := (mem_sdiff.mp (hs (sd hp))).2
    rw [mem_range] at h
    omega
  have cop : d.Coprime m := by
    by_contra nc
    obtain ⟨p,pp,hp,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have := newp p (Nat.mem_primeFactors.mpr ⟨pp,hp,pd.ne'⟩)
    have := Nat.le_of_dvd mp hpm
    omega
  have pt : 0 < m.totient := Nat.totient_pos.mpr mp
  have eq : (d^m.totient).primeFactors = d.primeFactors := Nat.primeFactors_pow d pt.ne'
  have dis : Disjoint x.primeFactors (d^m.totient).primeFactors := by
    rw [eq]
    apply disjoint_left.mpr
    intro p hp hq
    have hxp := Nat.le_of_dvd px (Nat.dvd_of_mem_primeFactors hp)
    have := newp p hq
    unfold x at hxp
    omega
  refine ⟨x*d^m.totient, le_trans (by unfold x;omega : m ≤ x)
    (Nat.le_mul_of_pos_right _ (by positivity)),?_,?_,?_⟩
  · apply (Nat.mul_le_mul ux (Nat.pow_le_pow_left ud _)).trans
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have e := Nat.totient_le m
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left (12*m*m^10) e) m).trans
    have h : m ≤ m^12 := by simpa using Nat.pow_le_pow_right mp (by decide : 1 ≤ 12)
    linarith [Nat.mul_le_mul_left (m^12) hm]
  · have h : sopf (d^m.totient) = sopf d := by unfold sopf;rw [eq]
    rw [sum_extra px (by positivity) dis,h,ed,
      show sopf x+(a+(2^(12*m)-(sopf x+a)))=2^(12*m) by omega]
    exact ⟨2^(4*m),by rw [← pow_mul,show 4*m*3=12*m by omega]⟩
  · have h : x*d^m.totient ≡ x*1 [MOD m] := (Nat.ModEq.pow_totient cop).mul_left _
    rw [mul_one] at h
    exact h.trans (by unfold x;rw [Nat.ModEq,Nat.add_mod_left])

theorem representatives {m : ℕ} (hm : 100 ≤ m) (he : m^10 ≤ 2^m) :
    ∃ f : ℕ → ℕ, ∀ i < m, m ≤ f i ∧ f i ≤ 2^(m^13) ∧ Cube (sopf (f i)) ∧
      f i ≡ i [MOD m] := by
  have h : ∀ i : ℕ, ∃ t : ℕ, i < m →
      m ≤ t ∧ t ≤ 2^(m^13) ∧ Cube (sopf t) ∧ t ≡ i [MOD m] := by
    intro i
    by_cases hi : i < m
    · obtain ⟨t,ht⟩ := representative hm he hi
      exact ⟨t, fun _ => ht⟩
    exact ⟨0, fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice h

noncomputable def hit (x : ℕ) : ℝ := by
  classical
  exact if Vis x then 1 else 0

def jump (A S : Draw) := A.pair S (fun a s => s-a)

def Legal (A S : Draw) (b : ℕ) : Prop :=
  A.All (fun a => 0 < a ∧ a ≤ b ∧ S.All (fun s => a < s ∧ Cube (sopf s)))

theorem estimate {A S : Draw} {b : ℕ} (h : Legal A S b) {c : ℝ}
    (hc : (jump A S).Cap c) :
    (jump A S).avg hit ≤ A.avg hit + countV b * c := by
  classical
  let g (x : ℕ) : ℝ := if x ∈ exceptions b then 1 else 0
  have p : (jump A S).avg g ≤ countV b * c := by
    have hh : 0 ≤ c := ((jump A S).atom_nonneg 0).trans (hc 0)
    exact (hc.bound _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (exceptions b).card ≤ countV b from exception_card b)) hh)
  apply le_trans _ (add_le_add_right p _)
  rw [jump,avg_pair,avg_pair,← avg_add]
  apply avg_mono
  intro i hi
  nth_rw 1 [← S.avg_const (hit (A.f i))]
  rw [← avg_add]
  apply avg_mono
  intro j hj
  obtain ⟨ha,hb,hs⟩ := h i hi
  obtain ⟨hlt,he⟩ := hs j hj
  by_cases hv : Vis (A.f i)
  · simp only [hit, g, if_pos hv]
    split_ifs <;> norm_num
  by_cases hx : Vis (S.f j-A.f i)
  · have ex := reflect hx ha hv hb (by rwa [Nat.sub_add_cancel hlt.le])
    simp [hit,hv,hx,g,ex]
  · simp only [hit, g,if_neg hv, if_neg hx]
    split_ifs <;> norm_num

theorem Peak.step_bound {k X b : ℕ} (peak : Peak k X) (hk : 2 ≤ k) (hX : 0 < X)
    {A S : Draw} (h : Legal A S b) {c : ℝ} (hc : (jump A S).Cap c)
    (hb : b ≤ X) {u : ℝ} (hu : 0 ≤ u) (hx : (X:ℝ) ≤ u^k*b)
    {α ε : ℝ} (hA : A.avg hit ≤ rate X * α) (he : u*b*c ≤ ε) :
    (jump A S).avg hit ≤ rate X * (α+ε) := by
  rw [mul_add]
  refine (estimate h hc).trans (add_le_add hA ?_)
  have hp : 0 ≤ c := ((jump A S).atom_nonneg 0).trans (hc 0)
  refine (mul_le_mul_of_nonneg_right (peak.bound hk hX hb hu hx) hp).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (rate_pos hX).le

theorem Peak.stop {k X : ℕ} (peak : Peak k X) (hk : 2 ≤ k) (hX : 0 < X)
    {A : Draw} {e : ℝ} (h : A.avg hit ≤ rate X * e)
    (hl : ∀ j, X ≤ 4*j → j ≤ X → 2*e/X < A.atom j) : False := by
  classical
  obtain ⟨s,hs,ha⟩ := peak.mass hk hX
  have cp : 0 < (countV X:ℝ) := by exact_mod_cast lower_count hX
  have ps : 0 < (s.card:ℝ) := by linarith
  have hn : s.Nonempty := card_pos.mp (by exact_mod_cast ps)
  have ha0 : 0 ≤ A.avg hit := by
    apply le_avg
    intro i hi
    unfold hit
    split <;> norm_num
  have he : 0 ≤ e := nonneg_of_mul_nonneg_right (ha0.trans h) (rate_pos hX)
  have hl' : ∑ _j ∈ s, 2*e/X < ∑ j ∈ s, A.atom j :=
    sum_lt_sum_of_nonempty hn fun j hj => hl _ (ha j hj).2.1 (ha j hj).2.2
  rw [sum_const,nsmul_eq_mul,sum_atoms] at hl'
  have hm : A.avg (fun x => if x ∈ s then 1 else 0) ≤ A.avg hit := by
    apply avg_mono
    intro i hi
    by_cases hf : A.f i ∈ s
    · simp [hf,hit,(ha _ hf).1]
    · simp only [if_neg hf,hit]
      split <;> norm_num
  apply (hl'.trans_le (hm.trans h)).not_ge
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  calc
    _ = (countV X : ℝ) * (e/X) := by unfold rate;ring
    _ ≤ 2*s.card * (e/X) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem first_draw {m : ℕ} (hm : 0 < m) (hn : ¬Vis m) :
    ∃ b, ∀ S : Draw, S.All (fun s => b < s ∧ Cube (sopf s)) →
      (S.map (fun s => s-m)).avg hit = 0 ∧
      (S.map (fun s => s-m)).All (fun z => 0 < z) := by
  classical
  obtain ⟨b,h⟩ := first_missing hm hn
  refine ⟨b,?_⟩
  intro S hS
  refine ⟨?_,fun i hi => (h _ (hS i hi).1 (hS i hi).2).1⟩
  apply Eq.trans _ ((S.map (fun s => s-m)).avg_const 0)
  apply avg_eq
  intro i hi
  exact if_neg (h _ (hS i hi).1 (hS i hi).2).2

theorem all_adjust : CanAdjust := fun {_ _ _} h {_ _} => complete_cube h

theorem thick {k:ℕ} (hk:2≤k) : Thick k := thick_general all_adjust hk

theorem peaks {k:ℕ} (hk:2≤k) (B:ℕ) : ∃ X : ℕ, B < X ∧ Peak k X := records hk (thick hk) B

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def quadratic (t x : ℕ) := x*(t-x)

def quadDraw (s : Finset ℕ) (h : s.Nonempty) (t : ℕ) : Draw :=
  (unif s h).map (quadratic t)

def PairData (A : Draw) (P R M : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (h : s.Nonempty) (t : ℕ), A = quadDraw s h t ∧
    0 < P ∧ 0 < R ∧ P ≤ R*s.card ∧ t ≤ 2*P ∧ M ≤ P^2 ∧
    ∀ x ∈ s, 2*x < t ∧ P ≤ R*(t-2*x)

theorem separate {U : Finset ℕ} {K : ℕ} (hK : 0 < K) (hU : 3*K ≤ U.card) :
    ∃ V ⊆ U, ∃ W ⊆ U, K ≤ V.card ∧ K ≤ W.card ∧ ∀ x ∈ V, ∀ y ∈ W, x+K ≤ y := by
  let L (n : ℕ) := U.filter (· < n)
  have ex : ∃ n : ℕ, K ≤ (L n).card := by
    refine ⟨U.sup id + 1,?_⟩
    have eq : L (U.sup id+1) = U := filter_true_of_mem (fun _ hi => Nat.lt_succ_of_le (le_sup (f := id) hi))
    rw [eq]
    omega
  let n := Nat.find ex
  have hn : K ≤ (L n).card := Nat.find_spec ex
  have np : n ≠ 0 := by
    intro h
    rw [h] at hn
    simp [L] at hn
    omega
  have l : (L (n-1)).card < K := Nat.lt_of_not_ge (Nat.find_min ex (by change n-1 < n;omega))
  have b : L (n+K) ⊆ L (n-1) ∪ Ico (n-1) (n+K) := by
    intro i hi
    obtain ⟨hu,ht⟩ := mem_filter.mp hi
    rcases lt_or_ge i (n-1) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨h,ht⟩)
  have c := (card_le_card b).trans (card_union_le _ _)
  rw [Nat.card_Ico] at c
  refine ⟨L n,filter_subset _ _, U \ L (n+K),sdiff_subset,hn,?_,?_⟩
  · have := card_le_card_sdiff_add_card (s := U) (t := L (n+K))
    omega
  · intro x hx y hy
    have h := (mem_filter.mp hx).2
    have b' := mem_sdiff.mp hy
    have hn : ¬ y < n+K := fun hh => b'.2 (mem_filter.mpr ⟨b'.1,hh⟩)
    omega

theorem prime_pair {U : Finset ℕ} {P R L K : ℕ} (hu : U ⊆ P.primesLE)
    (hp : 0 < P) (hl : P ≤ 2^L) (hk : 0 < K) (hc : 3*K ≤ U.card)
    (hr : P*(2*P+1)*(2*L+1) ≤ R*K^2) (hg : P ≤ R*K) :
    ∃ A : Draw, ∃ M t : ℕ, Single A U M t ∧ PairData A P R M ∧ t ≤ 2*P := by
  obtain ⟨V,hv,W,hw,cv,cw,gap⟩ := separate hk hc
  have ne := (card_pos.mp (hk.trans_le cv)).product (card_pos.mp (hk.trans_le cw))
  have vp (i : ℕ) (hi : i ∈ V) := Nat.prime_of_mem_primesLE (hu (hv hi))
  have wp (i : ℕ) (hi : i ∈ W) := Nat.prime_of_mem_primesLE (hu (hw hi))
  have ok : ∀ z ∈ V ×ˢ W, z.1+z.2 ≤ 2*P ∧ 0 < z.1*z.2 ∧ z.1*z.2 ≤ 2^(2*L) := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    have im : i ≤ P := Nat.le_of_mem_primesLE (hu (hv hi))
    have jm : j ≤ P := Nat.le_of_mem_primesLE (hu (hw hj))
    refine ⟨by dsimp;omega,Nat.mul_pos (vp _ hi).pos (wp _ hj).pos,?_⟩
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (im.trans hl) (jm.trans hl)
  obtain ⟨t,M,u,ht,pm,nu,cu,h⟩ := pin ne (fun z => z.1+z.2) (fun z => z.1*z.2) ok
  let s := u.image Prod.fst
  have ns : s.Nonempty := nu.image _
  have inj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (↑u : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have a := (h _ hij).2.1
    have b := (h _ hkl).2.1
    dsimp at a b he
    simp only [Prod.mk.injEq]
    omega
  have cs : P ≤ R*s.card := by
    unfold s
    rw [card_image_of_injOn inj]
    rw [card_product] at cu
    have ha : K^2 ≤ (2*P+1)*(2*L+1)*u.card :=
      (show K^2 ≤ V.card*W.card by rw [sq];exact Nat.mul_le_mul cv cw).trans cu
    have hb := Nat.mul_le_mul_right u.card hr
    have he := (Nat.mul_le_mul_left P ha).trans_eq (show P*((2*P+1)*(2*L+1)*u.card)=P*(2*P+1)*(2*L+1)*u.card by ring)
    apply le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
    exact (he.trans hb).trans_eq (by ring)
  have spec : ∀ i ∈ s, 2*i < t ∧ P ≤ R*(t-2*i) ∧ M ≤ quadratic t i ∧
      quadratic t i ≤ 2*M ∧ (quadratic t i).primeFactors ⊆ U ∧ sopf (quadratic t i) = t ∧
      quadratic t i ≤ P^2 := by
    intro i hi
    obtain ⟨⟨x,y⟩,hu',rfl⟩ := mem_image.mp hi
    obtain ⟨hh,he,h1,h2⟩ := h _ hu'
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    have g := gap x hx y hy
    dsimp at he h1 h2 ⊢
    have eq : quadratic t x=x*y := by unfold quadratic;rw [show t-x=y by omega]
    rw [eq]
    have px := vp x hx
    have py := wp y hy
    have dis : x ≠ y := by omega
    have pf : (x*y).primeFactors = {x,y} := by
      rw [Nat.primeFactors_mul px.ne_zero py.ne_zero,px.primeFactors,py.primeFactors]
      simp
    refine ⟨by omega,hg.trans (Nat.mul_le_mul_left _ (by omega)),h1,h2,?_,?_,?_⟩
    · rw [pf]
      exact insert_subset (hv hx) (singleton_subset_iff.mpr (hw hy))
    · simp [sopf,pf,dis,he]
    · rw [sq]
      exact Nat.mul_le_mul (Nat.le_of_mem_primesLE (hu (hv hx))) (Nat.le_of_mem_primesLE (hu (hw hy)))
  have pr : 0 < R := Nat.pos_of_mul_pos_right (hp.trans_le hg)
  have mp : M ≤ P^2 := by
    obtain ⟨i,hi⟩ := ns
    exact (spec _ hi).2.2.1.trans (spec i hi).2.2.2.2.2.2
  refine ⟨quadDraw s ns t,M,t,⟨pm,?_⟩,⟨s,ns,t,rfl,hp,pr,cs,ht,mp,?_⟩,ht⟩
  · change ∀ i ∈ s, M ≤ quadratic t i ∧ _
    intro i hi
    obtain ⟨_,_,h1,h2,h3,h4,_⟩ := spec i hi
    exact ⟨h1,h2,h3,h4⟩
  · intro i hi
    exact ⟨(spec i hi).1,(spec i hi).2.1⟩

theorem Supply.pair {U : Finset ℕ} {P L : ℕ} (h : Supply U P L)
    (hl : 10 ≤ L) (hu : P ≤ 2^L) (hp : L^14 ≤ P) :
    ∃ (A : Draw) (M t : ℕ), Single A U M t ∧ PairData A P (L^14) M ∧
    t ≤ 2*P := by
  have lp : 0 < L := by omega
  have pp : 0 < P := lt_of_lt_of_le (by positivity) hp
  obtain ⟨K,pk,ck,_,hk⟩ := h.amount hl ((Nat.pow_le_pow_right lp (by decide : 5 ≤ 14)).trans hp)
  have hr : P*(2*P+1)*(2*L+1) ≤ L^14*K^2 := by
    calc
      _ ≤ (L^5*K)*(3*(L^5*K))*(3*L) :=
        Nat.mul_le_mul (Nat.mul_le_mul hk (by omega)) (by omega)
      _ = 9*L^11*K^2 := by ring
      _ ≤ L^3*L^11*K^2 := by
        gcongr
        exact (show 9 ≤ L by omega).trans (by simpa using Nat.pow_le_pow_right lp (by decide : 1 ≤ 3))
      _ = _ := by ring
  have hg : P ≤ L^14*K :=
    hk.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp (by decide)))
  exact prime_pair h.1 pp hu pk ck hr hg

def Duo (A : Draw) (P L : ℕ) : Prop :=
  ∃ (B C : Draw) (U V : Finset ℕ) (M N r s : ℕ),
    Single B U M r ∧ Single C V N s ∧
    PairData B P (L^14) M ∧ PairData C P (L^14) N ∧ Factor (B.pair C (·*·)) A

theorem Duo.up {A B : Draw} {P L : ℕ} (a : Duo A P L) (h : Factor A B) :
    Duo B P L := by
  obtain ⟨E,F,U,V,M,N,r,s,x,y,p,q,f⟩ := a
  exact ⟨E,F,U,V,M,N,r,s,x,y,p,q,f.trans h⟩

theorem PairData.size {A : Draw} {P R M : ℕ} (h : PairData A P R M) : M ≤ P^2 := by
  obtain ⟨s,hs,t,_,_,_,_,_,e,_⟩ := h
  exact e

def Plenty (P L : ℕ) : Prop := 100 ≤ L ∧ P = 2^L ∧ L^14 ≤ P

theorem Plenty.full {P L : ℕ} (h : Plenty P L) : Stocked (stock P L) P L 6 :=
  ⟨Subset.refl _,abundant h.1 h.2.1 ((Nat.pow_le_pow_right
    (show 0 < L by have := h.1;omega) (by decide : 5 ≤ 14)).trans h.2.2)⟩

theorem Stocked.less {U : Finset ℕ} {P L a b : ℕ}
    (h : Stocked U P L a) (e : b ≤ a) : Stocked U P L b :=
  ⟨h.1,(Nat.mul_le_mul_right _ e).trans h.2⟩

theorem Stocked.duo {U : Finset ℕ} {P L : ℕ} (h : Stocked U P L 2)
    (e : Plenty P L) :
    ∃ (A : Draw) (M t : ℕ), Box A U M 4 t ∧ M ≤ P^4 ∧ t ≤ 4*P ∧ Duo A P L := by
  obtain ⟨V,W,rfl,d,hv,hw⟩ := h.cut (m:=1) (n:=1)
  obtain ⟨hl,eq,high⟩ := e
  have lp : 0 < L := by omega
  obtain ⟨B,N,r,b,s,t⟩ := (hv.supply lp).pair (by omega) eq.le high
  obtain ⟨C,O,u,c,w,v⟩ := (hw.supply lp).pair (by omega) eq.le high
  exact ⟨_,_,_,b.box.mul c.box d,(Nat.mul_le_mul s.size w.size).trans_eq (by ring),
    by omega,B,C,V,W,N,O,r,u,b,c,s,w,Factor.refl _⟩

def Triple (A : Draw) (P L Q H R I : ℕ) : Prop :=
  Duo A P L ∧ Duo A Q H ∧ Duo A R I

theorem Triple.up {A B : Draw} {P L Q H R I : ℕ} (a : Triple A P L Q H R I)
    (h : Factor A B) : Triple B P L Q H R I :=
  ⟨a.1.up h,a.2.1.up h,a.2.2.up h⟩

theorem trio {U V W : Finset ℕ} {P L Q H R I : ℕ}
    (p : Plenty P L) (q : Plenty Q H) (r : Plenty R I)
    (pq : Q ≤ P) (pr : R ≤ P)
    (a : Stocked U P L 2) (b : Stocked V Q H 2) (c : Stocked W R I 2)
    (d : Disjoint U V) (e : Disjoint (U ∪ V) W) :
    ∃ (A : Draw) (M t : ℕ), Box A (U ∪ V ∪ W) M 64 t ∧
      M ≤ P^12 ∧ t ≤ 12*P ∧ Triple A P L Q H R I := by
  obtain ⟨D,M,s,x,xm,xs,xd⟩ := a.duo p
  obtain ⟨E,N,t,y,yn,yt,yd⟩ := b.duo q
  obtain ⟨F,O,u,z,zo,zu,zd⟩ := c.duo r
  have h := (x.mul y d).mul z e
  have w := Factor.left (D.pair E (·*·)) F
  refine ⟨_,_,_,h,?_,by omega,(xd.up (Factor.left D E)).up w,
    (yd.up (Factor.right D E)).up w,zd.up (Factor.right _ _)⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul xm (yn.trans (Nat.pow_le_pow_left pq 4)))
    (zo.trans (Nat.pow_le_pow_left pr 4))).trans_eq (by ring)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Margin (P L X : ℕ) : Prop :=
  0 < X ∧ ∃ d : ℕ, 0 < d ∧ d ≤ L ∧ L^(5*d+5) ≤ P ∧ P^(d+16) ≤ X ∧ X ≤ P^(d+17)

def Mold (A : Draw) (U : Finset ℕ) (P : ℕ) : Prop :=
  ∃ M t : ℕ, Box A U M 64 t ∧ M ≤ P^12 ∧ t ≤ 12*P

theorem base_mold {P : ℕ} (h : 0 < P) : Mold (Const 1) ∅ P := by
  refine ⟨1,0,⟨by decide,?_⟩,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.zero_le _⟩
  change ∀ i ∈ ({1} : Finset ℕ), 1 ≤ i ∧ i ≤ 64*1 ∧ i.primeFactors ⊆ ∅ ∧ sopf i=0
  simp [sopf]
  intro i hi e
  exact (hi.ne_one e).elim

theorem margin {P L X D : ℕ} (hp : 1 < P) (lp : 0 < L) (hl : D ≤ L)
    (lb : P^17 ≤ X) (ub : X ≤ P^D) (hh : L^(5*D+5) ≤ P) : Margin P L X := by
  have px := lt_of_lt_of_le (by positivity : 0 < P^17) lb
  let n := Nat.log P X
  have hv : 17 ≤ n := (Nat.le_log_iff_pow_le hp px.ne').mpr lb
  have hx : P^n ≤ X := Nat.pow_log_le_self _ px.ne'
  have hw : X < P^(n+1) := Nat.lt_pow_succ_log_self hp _
  have hd := (Nat.pow_le_pow_iff_right hp).mp (hx.trans ub)
  refine ⟨px,n-16,by omega,by omega,
    (Nat.pow_le_pow_right lp (show 5*(n-16)+5 ≤ 5*D+5 by omega)).trans hh,?_,?_⟩
  · rwa [Nat.sub_add_cancel (by omega : 16 ≤ n)]
  · rw [show n-16+17=n+1 by omega]
    exact hw.le

theorem Mold.fill {A : Draw} {U V W : Finset ℕ} {P L m X b p : ℕ}
    (a : Mold A U P) (s : Stocked W P L 1) (d : Disjoint U W)
    (h : Plenty P L) (ad : Adjust P L m) (g : Margin P L X)
    (ph : p.Prime) (pl : p ≤ 3) (pb : 0 < b) (pd : p ∣ b) (bp : b ≤ P)
    (bs : sopf b ≤ P) (db : Disjoint b.primeFactors (U ∪ W))
    (bv : b.primeFactors ⊆ V) (hu : Shield P L V U) (cv : V.card ≤ 2^m) :
    ∃ (S : Draw) (j : ℕ), Sample S X 384 ∧ S.Cap ((P:ℝ)^19/X) ∧ Factor A S ∧
      Inside S ((j.primeFactors ∪ b.primeFactors) ∪ (U ∪ W)) ∧
      j.primeFactors.card ≤ m^10+2 ∧ Disjoint j.primeFactors V ∧
      Disjoint j.primeFactors (stock P L) ∧ S.All (fun x => b.primeFactors ⊆ x.primeFactors) := by
  obtain ⟨px,n,pn,nl,he,l,u⟩ := g
  obtain ⟨hl,eq,_⟩ := h
  have pp : 0 < P := pb.trans_le bp
  have lp : 0 < L := by omega
  obtain ⟨M,t,box,ml,tl⟩ := a
  have w := s.supply lp
  obtain ⟨B,N,r,z,nh,_,ca,rs,q,hq,qr⟩ :=
    large_group w ((by decide : 10 ≤ 100).trans hl) eq.le he nl pn
  have sh : Shield P L V W := fun _ i => Or.inr (w.2.2 _ i)
  have le : P ≤ L^3*(sopf b+(t+r)) :=
    (w.2.2 q hq).trans (Nat.mul_le_mul_left _ (by omega))
  have hi : sopf b+(t+r) ≤ L^3*P := by
    have e : sopf b+(t+r) ≤ (13+n)*P := by rw [add_mul];omega
    have a1 : 2*L ≤ L^3 := by
      rw [pow_succ L 2]
      exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ (100 : ℕ)^2).trans (Nat.pow_le_pow_left hl 2))
    exact e.trans (Nat.mul_le_mul_right _ (by omega))
  have m1 : P^3*b*(M*N) ≤ X := by
    apply le_trans _ l
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ bp) (Nat.mul_le_mul ml nh)).trans_eq (by ring)
  obtain ⟨j,F,c,pf,_,_,ff,ss,si⟩ :=
    (box.mul z.box d).make ad ph pb pd db bv (hu.join sh) cv le hi m1
  have ss' := ss.increase (show 64*2*p ≤ 384 by omega)
  have sf := Factor.scale (A.pair B (·*·)) F
  have ca' := ((Factor.right A B).trans sf).cap (ss'.pos px) ca
  have gs : Shield P L V (stock P L) := fun _ i => Or.inr (mem_filter.mp i).2
  refine ⟨_,j,ss',?_,(Factor.left A B).trans sf,si,c.2.2.2.1,
    disjoint_left.mpr (fun i hi => (c.2.2.2.2 i hi).1),gs.disj c,?_⟩
  · intro i
    apply (ca' i).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (P:ℝ)^2 * P^(n+17) := mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by positivity)
      _ = _ := by ring
  intro i hi
  change b.primeFactors ⊆ (F*(A.pair B (·*·)).f i).primeFactors
  rw [Nat.primeFactors_mul pf.ne' ((box.mul z.box d).pos i hi).ne',ff]
  exact Subset.trans subset_union_right subset_union_left

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem Plenty.gt {P L : ℕ} (h : Plenty P L) {z : ℕ} (gz : z ≤ L) :
    z * L^3 < P := by
  obtain ⟨hl,_,hi⟩ := h
  apply lt_of_lt_of_le _ hi
  apply (Nat.mul_le_mul_right _ gz).trans_lt
  rw [← pow_succ']
  exact (Nat.pow_lt_pow_right (by omega : 1 < L) (by decide : 3+1 < 14))

theorem Plenty.high {P L : ℕ} (h : Plenty P L) {x : ℕ} (hx : x ∈ stock P L) :
    L < x := by
  by_contra! e
  exact (h.gt e).not_ge ((mem_filter.mp hx).2.trans_eq (mul_comm _ _))

theorem Plenty.le {P L : ℕ} (h : Plenty P L) : L < P :=
  Nat.lt_two_pow_self.trans_eq h.2.1.symm

theorem smooth {P L m X Q : ℕ} (h : Plenty P L) (ad : Adjust P L m)
    (g : Margin P L X) (hq : 2 ≤ Q) (hl : Q^2 ≤ L) (hm : Q ≤ 2^m) :
    ∃ S : Draw, Sample S X 384 ∧ S.Cap ((P:ℝ)^19/X) ∧
      S.All (fun d => ∀ v : ℕ, 0 < v → v ≤ Q → Cube (sopf (d*v))) := by
  have ql : Q ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) Q).trans hl
  have pp : 0 < P := by have := h.le;omega
  let b := Q.factorial
  have pb : 0 < b := Nat.factorial_pos _
  have u : b ≤ P := by
    apply Q.factorial_le_pow.trans
    apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le Q).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by rwa [← sq] : Q*Q ≤ L)).trans_eq h.2.1.symm
  have f : b.primeFactors ⊆ Icc 1 Q := by
    intro p hp
    obtain ⟨e,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨e.pos,e.dvd_factorial.mp d⟩
  have c : b.primeFactors.card ≤ Q := by simpa using card_le_card f
  have bs : sopf b ≤ P := by
    calc
      _ ≤ ∑ _i ∈ b.primeFactors, Q := sum_le_sum fun i hi => (mem_Icc.mp (f hi)).2
      _ = b.primeFactors.card*Q := by simp
      _ ≤ Q^2 := by rw [sq];exact Nat.mul_le_mul_right _ c
      _ ≤ P := hl.trans h.le.le
  have ds : Disjoint b.primeFactors (∅ ∪ stock P L) := by
    rw [empty_union]
    exact disjoint_left.mpr fun _ i j => (h.high j).not_ge ((mem_Icc.mp (f i)).2.trans ql)
  obtain ⟨A,j,s,a,_,_,_,_,_,inc⟩ := (base_mold pp).fill
    (h.full.less (by decide : 1 ≤ 6)) (by simp) h ad g Nat.prime_two (by decide)
    pb (Nat.dvd_factorial (by decide) hq) u bs ds (Subset.refl _) (by simp [Shield]) (c.trans hm)
  refine ⟨A,s,a,?_⟩
  intro i hi v pv vq
  have sv : v.primeFactors ⊆ (A.f i).primeFactors := by
    apply Subset.trans _ (inc i hi)
    intro z hz
    obtain ⟨zp,zd,_⟩ := Nat.mem_primeFactors.mp hz
    exact Nat.mem_primeFactors.mpr ⟨zp,zd.trans (Nat.dvd_factorial pv vq),pb.ne'⟩
  rw [sopf,Nat.primeFactors_mul (s.pos g.1 i hi).ne' pv.ne',union_eq_left.mpr sv]
  exact (s i hi).2.2

theorem buffer {P L m X : ℕ} (h : Plenty P L) (ad : Adjust P L m)
    (g : Margin P L X) (hm : 1 ≤ m) :
    ∃ S : Draw, Sample S X 384 ∧ S.Cap ((P:ℝ)^19/X) := by
  obtain ⟨S,s,c,_⟩ := smooth h ad g (le_refl 2)
    ((by decide : (2:ℕ)^2 ≤ 100).trans h.1) (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  exact ⟨S,s,c⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw

def Mutually (A B : Draw) : Prop := A.All (fun a => B.All (fun b => a.Coprime b))

structure Tier (P L Q H R I m : ℕ) : Prop where
  top : Plenty P L
  mid : Plenty Q H
  bot : Plenty R I
  sep : Q*L^3 < P
  sep' : R*H^3 < Q
  room : Q+1+(m^10+2) ≤ 2^m
  ad : Adjust P L m

def Rich (S : Draw) (P L Q H R I X : ℕ) : Prop :=
  Sample S X 384 ∧ S.Cap ((P:ℝ)^19/X) ∧ Triple S P L Q H R I

def domain (P L Q : ℕ) := range (Q+1) ∪ stock P L

theorem Tier.parts {P L Q H R I m : ℕ} (h : Tier P L Q H R I m) :
    Q < P ∧ R < Q ∧ Disjoint (stock P L) (stock Q H) ∧
      Disjoint (stock Q H) (stock R I) ∧ Disjoint (stock P L) (stock R I) := by
  have lp : 0 < L := lt_of_lt_of_le (by decide : 0 < 100) h.top.1
  have hp : 0 < H := lt_of_lt_of_le (by decide : 0 < 100) h.mid.1
  have pq := (Nat.le_mul_of_pos_right Q (show 0 < L^3 by positivity)).trans_lt h.sep
  have qr := (Nat.le_mul_of_pos_right R (show 0 < H^3 by positivity)).trans_lt h.sep'
  exact ⟨pq,qr,(separated_stock h.sep).symm,(separated_stock h.sep').symm,
    (separated_stock ((Nat.mul_le_mul_right _ qr.le).trans_lt h.sep)).symm⟩

theorem Tier.bands {P L Q H R I m : ℕ} (h : Tier P L Q H R I m)
    {U V W : Finset ℕ} (a : Stocked U P L 3) (b : Stocked V Q H 2) (c : Stocked W R I 2) :
    U ∪ V ∪ W ⊆ domain P L Q ∧ ∀ i ∈ U ∪ V ∪ W, 3 < i := by
  have qr := h.parts.2.1
  constructor
  · intro i hi
    rw [mem_union,mem_union] at hi
    rcases hi with (hu|hv)|hw
    · exact mem_union_right _ (a.1 hu)
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_mem_primesLE (mem_filter.mp (b.1 hv)).1)))
    exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primesLE (mem_filter.mp (c.1 hw)).1).trans qr.le)))
  intro i hi
  rw [mem_union,mem_union] at hi
  rcases hi with (hu|hv)|hw
  · exact (show 3 ≤ L from (by decide : 3 ≤ 100).trans h.top.1).trans_lt (h.top.high (a.1 hu))
  · exact (show 3 ≤ H from (by decide : 3 ≤ 100).trans h.mid.1).trans_lt (h.mid.high (b.1 hv))
  exact (show 3 ≤ I from (by decide : 3 ≤ 100).trans h.bot.1).trans_lt (h.bot.high (c.1 hw))

theorem Tier.one {P L Q H R I m X p : ℕ} (h : Tier P L Q H R I m)
    {U V W E : Finset ℕ} (a : Stocked U P L 3) (b : Stocked V Q H 2) (c : Stocked W R I 2)
    (g : Margin P L X) (ph : p.Prime) (pl : p ≤ 3) (ce : E.card ≤ m^10+2) :
    ∃ (S : Draw) (J : Finset ℕ), Rich S P L Q H R I X ∧
      Inside S (J ∪ insert p (U ∪ V ∪ W)) ∧ J.card ≤ m^10+2 ∧
      Disjoint J (domain P L Q) ∧ Disjoint J E := by
  obtain ⟨pq,qr,d1,d2,d3⟩ := h.parts
  obtain ⟨A,B,eu,dab,aa,bb⟩ := a.cut (m:=2) (n:=1)
  have dv := d1.mono aa.1 b.1
  have dw := disjoint_union_left.mpr ⟨d3.mono aa.1 c.1,d2.mono b.1 c.1⟩
  obtain ⟨D,M,t,x,y,z,tr⟩ := trio h.top h.mid h.bot pq.le (qr.trans pq).le aa b c dv dw
  have du : Disjoint (A ∪ V ∪ W) B := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨dab,d1.symm.mono b.1 bb.1⟩,d3.symm.mono c.1 bb.1⟩
  have un : A ∪ V ∪ W ∪ B = U ∪ V ∪ W := by rw [← eu];ac_rfl
  let F := range (Q+1) ∪ E
  have pp : p ≤ Q := pl.trans (((by decide : 3 ≤ 100).trans h.mid.1).trans h.mid.le.le)
  have su : p.primeFactors ⊆ F := by
    rw [ph.primeFactors]
    exact singleton_subset_iff.mpr (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le pp)))
  have dis : Disjoint p.primeFactors (A ∪ V ∪ W ∪ B) := by
    rw [ph.primeFactors,un]
    exact disjoint_singleton_left.mpr fun hi => ((h.bands a b c).2 _ hi).not_ge pl
  have sh : Shield P L F (A ∪ V ∪ W) := by
    intro i hi
    have im := (h.bands a b c).1 (un ▸ (mem_union_left B hi) : i ∈ U ∪ V ∪ W)
    exact (mem_union.mp im).elim (fun e => Or.inl (mem_union_left E e))
      (fun e => Or.inr (mem_filter.mp e).2)
  have card : F.card ≤ 2^m := (card_union_le _ _).trans
    ((Nat.add_le_add (card_range (Q+1)).le ce).trans h.room)
  have um := pp.trans pq.le
  have sm : sopf p ≤ P := by rw [sum_prime ph];exact um
  have mold : Mold D (A ∪ V ∪ W) P := ⟨M,t,x,y,z⟩
  obtain ⟨S,j,ss,ca,f,ins,cs,ds,dd,_⟩ :=
    mold.fill bb du h.top h.ad g ph pl ph.pos (dvd_refl p) um sm dis su sh card
  obtain ⟨dr,de⟩ := disjoint_union_right.mp ds
  refine ⟨S,j.primeFactors,⟨ss,ca,tr.up f⟩,?_,cs,disjoint_union_right.mpr ⟨dr,dd⟩,de⟩
  rw [un,ph.primeFactors,union_assoc,singleton_union] at ins
  exact ins

theorem Tier.pair {P L Q H R I m X Y : ℕ} (h : Tier P L Q H R I m)
    (g : Margin P L X) (k : Margin P L Y) :
    ∃ A B : Draw, Rich A P L Q H R I X ∧ Rich B P L Q H R I Y ∧ Mutually A B := by
  obtain ⟨_,_,d1,d2,d3⟩ := h.parts
  obtain ⟨U,U',_,du,a,a'⟩ := h.top.full.cut (m:=3) (n:=3)
  obtain ⟨V,V',_,dv,b,b'⟩ := (h.mid.full.less (by decide : 2+2 ≤ 6)).cut (m:=2) (n:=2)
  obtain ⟨W,W',_,dw,c,c'⟩ := (h.bot.full.less (by decide : 2+2 ≤ 6)).cut (m:=2) (n:=2)
  obtain ⟨A,J,x,ix,cj,sj,_⟩ := h.one a b c g Nat.prime_two (by decide)
    (E:=∅) (by simp)
  obtain ⟨B,K,y,iy,_,sk,kj⟩ := h.one a' b' c' k Nat.prime_three le_rfl cj
  have d : Disjoint (U ∪ V ∪ W) (U' ∪ V' ∪ W') := by
    simp only [disjoint_union_left]
    simp only [disjoint_union_right]
    exact ⟨⟨⟨⟨du,d1.mono a.1 b'.1⟩,d3.mono a.1 c'.1⟩,
      ⟨⟨d1.symm.mono b.1 a'.1,dv⟩,d2.mono b.1 c'.1⟩⟩,
      ⟨⟨d3.symm.mono c.1 a'.1,d2.symm.mono c.1 b'.1⟩,dw⟩⟩
  obtain ⟨s,e⟩ := h.bands a b c
  obtain ⟨s',e'⟩ := h.bands a' b' c'
  have lq : 3 ≤ Q := ((by decide : 3 ≤ 100).trans h.mid.1).trans h.mid.le.le
  have i3 : 3 ∈ domain P L Q := mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le lq))
  have i2 : 2 ∈ domain P L Q := mem_union_left _ (mem_range.mpr (by omega))
  have sub : insert 2 (U ∪ V ∪ W) ⊆ domain P L Q := insert_subset i2 s
  have sub' : insert 3 (U' ∪ V' ∪ W') ⊆ domain P L Q := insert_subset i3 s'
  have dl : Disjoint (insert 2 (U ∪ V ∪ W)) (insert 3 (U' ∪ V' ∪ W')) := by
    refine disjoint_insert_left.mpr ⟨?_,disjoint_insert_right.mpr ⟨?_,d⟩⟩
    · rw [mem_insert]
      exact fun he => he.elim (by decide) (fun h2 => (e' 2 h2).not_ge (by decide))
    exact fun h3 => (e 3 h3).false
  have ds := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨kj.symm,sj.mono_right sub'⟩,
    disjoint_union_right.mpr ⟨(sk.mono_right sub).symm,dl⟩⟩
  refine ⟨A,B,x,y,?_⟩
  intro i hi j hj
  by_contra no
  obtain ⟨p,pp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  exact disjoint_left.mp ds (ix i hi (Nat.mem_primeFactors.mpr ⟨pp,pa,(x.1.pos g.1 i hi).ne'⟩))
    (iy j hj (Nat.mem_primeFactors.mpr ⟨pp,pb,(y.1.pos k.1 j hj).ne'⟩))

theorem Tier.single {P L Q H R I m X : ℕ} (h : Tier P L Q H R I m) (g : Margin P L X) :
    ∃ S : Draw, Rich S P L Q H R I X := by
  obtain ⟨S,_,a,_⟩ := h.pair g g
  exact ⟨S,a⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Live (A : Draw) (b : ℕ) : Prop := A.All (fun x => 0 < x ∧ x ≤ b)

def FinalMass (S : Draw) (X : ℕ) : Prop :=
  S.Cap (2/X) ∧ ∀ j, X ≤ 4*j → j ≤ X → 1/(200000000*(X:ℝ)) ≤ S.atom j

def Stage (k X U : ℕ) : Prop :=
  Peak k X ∧ 2 ≤ k ∧ 0 < X ∧ 0 < U

def Track (X U Z i : ℕ) (A : Draw) : Prop :=
  Live A (384*Z) ∧ A.avg hit ≤ rate X * (i/(U:ℝ))

def Cost (k X U Z W D : ℕ) : Prop :=
  ∃ u : ℕ, X ≤ u^k*(384*Z) ∧ U*u*(384*Z)*D ≤ W

theorem Cost.raw {k X U Z u R W D : ℕ} (pz : 0 < Z)
    (a : X ≤ u^k) (b : U*u*384*D ≤ R) (c : R*Z ≤ W) : Cost k X U Z W D :=
  ⟨u,a.trans (Nat.le_mul_of_pos_right _ (by positivity)),by
    rw [show U*u*(384*Z)*D=U*u*384*D*Z by ring]
    exact (Nat.mul_le_mul_right _ b).trans c⟩

theorem Cost.suffix {k X U Z u R W D : ℕ} (a : X ≤ u^k*Z)
    (b : U*u*384*D ≤ R) (c : R*Z ≤ W) : Cost k X U Z W D :=
  ⟨u,a.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))),by
    rw [show U*u*(384*Z)*D=U*u*384*D*Z by ring]
    exact (Nat.mul_le_mul_right _ b).trans c⟩

theorem Live.legal {A S : Draw} {b W : ℕ} (ha : Live A b)
    (h : Sample S W 384) (wb : b < W) : Legal A S b :=
  fun i hi => ⟨(ha i hi).1,(ha i hi).2,fun j hj =>
    ⟨((ha i hi).2.trans_lt wb).trans_le (h j hj).1,(h j hj).2.2⟩⟩

theorem Legal.le {A S : Draw} {b : ℕ} (h : Legal A S b) :
    A.All (fun a => S.All (fun s => a ≤ s)) :=
  fun i hi j hj => ((h i hi).2.2 j hj).1.le

theorem advance {A S : Draw} {k X U Z W i D : ℕ} (st : Stage k X U)
    (a : Track X U Z i A) (h : Legal A S (384*Z)) (hb : 384*Z ≤ X)
    (cost : Cost k X U Z W D) (pw : 0 < W) (c : (jump A S).Cap ((D:ℝ)/W)) :
    (jump A S).avg hit ≤ rate X * (((i+1:ℕ):ℝ)/U) := by
  obtain ⟨peak,hk,hx,pu⟩ := st
  obtain ⟨u,x,z⟩ := cost
  rw [Nat.cast_add,Nat.cast_one,add_div]
  refine peak.step_bound hk hx h c hb (u:=(u:ℝ)) (by positivity)
    (by exact_mod_cast x) a.2 ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show u*(384*Z)*D*U ≤ W by
    rw [show u*(384*Z)*D*U=U*u*(384*Z)*D by ring];exact z)

theorem Track.next {A S : Draw} {k X U Z W i D : ℕ}
    (a : Track X U Z i A) (st : Stage k X U) (s : Sample S W 384)
    (gap : 384*Z < W) (le : W ≤ X)
    (cost : Cost k X U Z W D) (c : (jump A S).Cap ((D:ℝ)/W)) :
    Track X U W (i+1) (jump A S) := by
  have h := a.1.legal s gap
  refine ⟨all_pair ?_,advance st a h (gap.le.trans le) cost
    (Nat.zero_le _ |>.trans_lt gap) c⟩
  intro i hi j hj
  exact ⟨Nat.sub_pos_of_lt ((h i hi).2.2 j hj).1,
    (Nat.sub_le _ _).trans (s j hj).2.1⟩

theorem Track.raw {A S : Draw} {k X U Z W i D : ℕ}
    (a : Track X U Z i A) (st : Stage k X U) (s : Sample S W 384)
    (gap : 384*Z < W) (le : W ≤ X)
    (cost : Cost k X U Z W D) (c : S.Cap ((D:ℝ)/W)) :
    Track X U W (i+1) (jump A S) :=
  a.next st s gap le cost (c.difference (a.1.legal s gap).le)

theorem Track.endgame {A S : Draw} {k X U Z i : ℕ} (a : Track X U Z i A)
    (st : Stage k X U) (h : Legal A S (384*Z)) (hb : 384*Z ≤ X)
    (cost : Cost k X U Z X 2) (mass : FinalMass (jump A S) X)
    (budget : 400000000*(i+1) < U) : False := by
  have hx := st.2.2.1
  have pu := st.2.2.2
  have e := advance st a h hb cost hx (by simpa using mass.1)
  apply st.1.stop st.2.1 hx e
  intro j lj uj
  apply lt_of_lt_of_le _ (mass.2 j lj uj)
  rw [show (1:ℝ)/(200000000*X)=1/200000000/X by ring]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show 2*(i+1)*200000000<U by linarith)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

noncomputable def cf (A : Draw) (t : ℝ) := A.cavg (fun x => phase (t*x))

theorem cf_le (A : Draw) (t : ℝ) : ‖cf A t‖ ≤ 1 :=
  (A.norm_cavg_le _).trans (avg_le (fun i hi => (phase_norm _).le))

theorem cf_zero (A : Draw) : cf A 0 = 1 := by
  have := A.cpos
  simp [cf,cavg,this.ne']

theorem cavg_conj (A : Draw) (h : ℕ → ℂ) :
    A.cavg (fun x => conj (h x)) = conj (A.cavg h) := by simp [cavg]

theorem cavg_sub (A : Draw) (f g : ℕ → ℂ) :
    A.cavg (fun x => f x-g x) = A.cavg f-A.cavg g := by
  simp [cavg,sum_sub_distrib,sub_div]

theorem cf_diff {A : Draw} {B : ℝ} (hb : A.All (fun x => (x:ℝ) ≤ B)) (t u : ℝ) :
    ‖cf A t - cf A u‖ ≤ 16*|t-u| * B := by
  unfold cf
  rw [← cavg_sub]
  apply le_trans (A.norm_cavg_le _)
  apply avg_le
  intro i hi
  rw [phase_sub_norm,← sub_mul]
  apply le_trans (phase_gap_upper _)
  rw [abs_mul, Nat.abs_cast,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i hi) (by positivity)

theorem cf_reflect {A S : Draw} (h : A.All (fun a => S.All (fun s => a ≤ s))) (t : ℝ) :
    cf (A.pair S (fun a s => s-a)) t = conj (cf A t)*cf S t := by
  unfold cf
  rw [cavg_pair,← cavg_conj,← cavg_right]
  apply cavg_eq
  intro i hi
  rw [← cavg_mul]
  apply cavg_eq
  intro j hj
  rw [Nat.cast_sub (h i hi j hj),mul_sub,sub_eq_add_neg,phase_add,phase_neg,mul_comm]

theorem cf_add (A S : Draw) (t : ℝ) :
    cf (A.pair S (·+·)) t = cf A t * cf S t := by
  unfold cf
  rw [cavg_pair,← cavg_right]
  apply cavg_eq
  intro i hi
  rw [← cavg_mul]
  apply cavg_eq
  intro j hj
  rw [Nat.cast_add,mul_add,phase_add]

theorem cf_neg (A : Draw) (t : ℝ) : cf A (-t) = conj (cf A t) := by
  unfold cf
  rw [← cavg_conj]
  apply cavg_eq
  intro i hi
  rw [neg_mul,phase_neg]

theorem cf_mirror (A : Draw) (t : ℝ) : cf A (1-t) = conj (cf A t) := by
  unfold cf
  rw [← cavg_conj]
  apply cavg_eq
  intro i hi
  rw [sub_mul,one_mul,sub_eq_add_neg,phase_add,phase_neg,phase_integer,one_mul]

def Fits (A : Draw) (N : ℕ) : Prop := A.All (fun x => x < N)

theorem inversion {N j : ℕ} {A : Draw} (h : Fits A N) (hj : j < N) :
    ∑ k ∈ range N, cf A ((k:ℝ)/N) * conj (chi N k j) = (N:ℂ)*A.atom j := by
  unfold cf
  simp_rw [← cavg_right]
  change (∑ k ∈ range N, A.cavg (fun x => chi N k x * conj (chi N k j))) = _
  rw [← cavg_sum A (range N) (fun k x => chi N k x * conj (chi N k j))]
  have he : A.cavg (fun x => ∑ k ∈ range N, chi N k x * conj (chi N k j)) =
      A.cavg (fun x => if x=j then (N:ℂ) else 0) := by
    apply cavg_eq
    intro i hi
    have := h i hi
    exact orthogonal (by omega) (by omega)
  rw [he, atom,avg,cavg]
  push_cast
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by split <;> simp)

theorem point_bound {N j : ℕ} {A : Draw} (h : Fits A N) (hj : j < N) :
    (N:ℝ)*A.atom j ≤ ∑ k ∈ range N, ‖cf A ((k:ℝ)/N)‖ := by
  have he := norm_sum_le (range N) (fun k => cf A ((k:ℝ)/N)*conj (chi N k j))
  rw [inversion h hj] at he
  simpa only [norm_mul,Complex.norm_conj,chi_norm,mul_one,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (A.atom_nonneg j)] using he

theorem compare_points {N j : ℕ} {A B : Draw} (h : Fits A N) (hb : Fits B N) (hj : j < N) :
    (N:ℝ)*|A.atom j-B.atom j| ≤ ∑ k ∈ range N, ‖cf A ((k:ℝ)/N)-cf B ((k:ℝ)/N)‖ := by
  have he := norm_sum_le (range N) (fun k => (cf A ((k:ℝ)/N)-cf B ((k:ℝ)/N))*conj (chi N k j))
  simp_rw [sub_mul] at he
  rw [sum_sub_distrib,inversion h hj,inversion hb hj,← mul_sub,← Complex.ofReal_sub] at he
  simpa only [← sub_mul,norm_mul,Complex.norm_conj,chi_norm,mul_one,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs] using he

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
noncomputable def block (H : ℕ) (hH : 0 < H) := unif (range H) (nonempty_range_iff.mpr hH.ne')

open scoped Real ComplexConjugate

theorem chi_mod {q : ℕ} (hq : 0 < q) (k m : ℕ) : chi q k (m%q) = chi q k m := by
  have h : chi q k (q * (m/q)) = 1 := by
    rw [chi,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    simpa using phase_integer (k*(m/q))
  have e := chi_add q k (m%q) (q*(m/q))
  rw [Nat.mod_add_div,h,mul_one] at e
  exact e.symm

theorem kills {q a m : ℕ} (hm : 0 < m) (hq : 1 < q) (ha : a ≤ q) (hqa : q.Coprime a)
    (hd : q ∣ m) {f : ℕ → ℕ} (hf : ∀ i < m, f i ≡ i [MOD m]) :
    cf ((block m hm).map f) ((a:ℝ)/q) = 0 := by
  have pq : 0 < q := by omega
  have pa : 0 < a := by
    by_contra! e
    rw [show a=0 by omega,Nat.coprime_zero_right] at hqa
    omega
  have aq : a < q := by
    by_contra! e
    rw [show a=q by omega] at hqa
    have h : q.gcd q=1 := hqa
    rw [Nat.gcd_self] at h
    omega
  let d := m/q
  have e : q*d=m := Nat.mul_div_cancel' hd
  have pd : 0 < d := Nat.pos_of_mul_pos_left (show 0 < q*d by omega)
  have eq : (a:ℝ)/q = ↑(a*d:ℕ)/(m:ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show a*m = a*d*q by rw [← e];ring)
  have he : ∀ i ∈ range m, chi m (a*d) (f i) = chi m (a*d) i := by
    intro i hi
    rw [← chi_mod hm _ (f i),← chi_mod hm (a*d) i,show f i%m=i%m from hf i (mem_range.mp hi)]
  rw [eq]
  change (∑ i ∈ range m, chi m (a*d) (f i))/↑(range m).card = (0:ℂ)
  rw [sum_congr rfl he]
  have h : a*d < m := (Nat.mul_lt_mul_of_pos_right aq pd).trans_eq e
  simp_rw [chi_symm m (a*d)]
  rw [chi_sum_zero (by positivity) h,zero_div]

theorem residue_start {m B Y J : ℕ} (hm : 0 < m) (hb : B < m) (hj : J.factorial = m)
    (hf : ∃ f : ℕ → ℕ, ∀ i < m, m ≤ f i ∧ f i ≤ Y ∧ Cube (sopf (f i)) ∧
      f i ≡ i [MOD m]) :
    ∃ A : Draw, A.All (fun s => B < s ∧ s ≤ Y ∧ Cube (sopf s)) ∧
      ∀ a q : ℕ, 1 < q → q ≤ J → a ≤ q → q.Coprime a → cf A ((a:ℝ)/q) = 0 := by
  obtain ⟨f,h⟩ := hf
  refine ⟨(block m hm).map f,?_,?_⟩
  · change ∀ i ∈ range m, B < f i ∧ f i ≤ Y ∧ Cube (sopf (f i))
    intro i hi
    obtain ⟨l,u,hs,_⟩ := h _ (mem_range.mp hi)
    exact ⟨hb.trans_le l,u,hs⟩
  intro a q hq hle ha hqa
  exact kills hm hq ha hqa (by rw [← hj];exact Nat.dvd_factorial (by omega) hle)
    (fun i hi => (h i hi).2.2.2)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped ComplexConjugate
def Rigid (J T i : ℕ) (A : Draw) : Prop :=
  ∀ q a, 1 < q → q ≤ T → a ≤ q → q.Coprime a →
    (q ≤ J → cf A ((a:ℝ)/q)=0) ∧ ‖cf A ((a:ℝ)/q)‖^16*(q:ℝ)^i ≤ 1

def Damp (J T : ℕ) (A B : Draw) : Prop :=
  ∀ q a, J < q → q ≤ T → a ≤ q → q.Coprime a →
    (‖cf A ((a:ℝ)/q)‖*‖cf B ((a:ℝ)/q)‖)^16*q ≤ 1

theorem cf_sub_const {A : Draw} {m : ℕ} (h : A.All (fun x => m ≤ x)) (t : ℝ) :
    cf (A.map (fun x => x-m)) t = cf A t * phase (-(t*m)) := by
  rw [cf,cf,← cavg_right]
  change A.cavg (fun x => phase (t*((x-m:ℕ):ℝ))) = _
  apply cavg_eq
  intro i hi
  rw [Nat.cast_sub (h i hi),mul_sub,sub_eq_add_neg,phase_add]

theorem start_path {m B Z Y J X U T : ℕ} (bm : m ≤ B) (hb : B < J.factorial)
    (hf : ∃ f : ℕ → ℕ, ∀ i < J.factorial,
      J.factorial ≤ f i ∧ f i ≤ Y ∧ Cube (sopf (f i)) ∧ f i ≡ i [MOD J.factorial])
    (y : Y ≤ Z) (init : ∀ S : Draw, S.All (fun s => B < s ∧ Cube (sopf s)) →
      (S.map (fun s => s-m)).avg hit = 0 ∧
      (S.map (fun s => s-m)).All (fun z => 0 < z)) :
    ∃ A : Draw, Track X U Z 0 A ∧ Rigid J T 0 A := by
  obtain ⟨S,s,eq⟩ := residue_start (Nat.factorial_pos _) hb rfl hf
  obtain ⟨h,l⟩ := init S fun i hi => ⟨(s i hi).1,(s i hi).2.2⟩
  have sm : S.All (fun x => m ≤ x) := fun i hi => bm.trans (s i hi).1.le
  refine ⟨S.map (fun x => x-m),⟨?_,by simp [h]⟩,?_⟩
  · intro i hi
    have := (s i hi).2.1
    exact ⟨l i hi,(Nat.sub_le _ _).trans (by omega)⟩
  intro q a hq _ aq qa
  constructor
  · intro p
    rw [cf_sub_const sm,eq a q hq p aq qa,zero_mul]
  rw [pow_zero,mul_one]
  exact pow_le_one₀ (norm_nonneg _) (cf_le _ _)

theorem Rigid.step {A B C : Draw} {J T i b c : ℕ} (r : Rigid J T i A)
    (s : Legal A B b) (t : Legal (jump A B) C c) (d : Damp J T B C) :
    Rigid J T (i+1) (jump (jump A B) C) := by
  intro q a hq qt aq qa
  obtain ⟨h,g⟩ := r q a hq qt aq qa
  have z (e : q ≤ J) : cf (jump (jump A B) C) ((a:ℝ)/q) = 0 := by
    rw [jump,cf_reflect t.le,jump,cf_reflect s.le,h e]
    simp
  refine ⟨z,?_⟩
  rcases le_or_gt q J with e|e
  · rw [z e];norm_num
  rw [jump,cf_reflect t.le,norm_mul,Complex.norm_conj,jump,cf_reflect s.le,
    norm_mul,Complex.norm_conj]
  have u := d q a e qt aq qa
  exact le_trans (by apply le_of_eq;ring) (mul_le_one₀ g (by positivity) u)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
noncomputable def grid (N k : ℕ) := (k:ℝ)/N

def Arc (N T q a : ℕ) (X : ℝ) (k : ℕ) : Prop :=
  0 < q ∧ q ≤ T ∧ a ≤ q ∧ q.Coprime a ∧ |grid N k-a/(q:ℝ)| * X ≤ T

noncomputable def amp (A : Draw) (N k : ℕ) := ‖cf A (grid N k)‖

theorem amp_nn (A : Draw) (N k : ℕ) : 0 ≤ amp A N k := norm_nonneg _
theorem amp_le (A : Draw) (N k : ℕ) : amp A N k ≤ 1 := cf_le _ _

def Major (N T : ℕ) (X J : ℝ) (A : Draw) : Prop :=
  ∀ q a k, k < N → Arc N T q a X k →
    amp A N k ≤ 2/(q:ℝ)^3 ∧ (1 < q → amp A N k ≤ 2/J/(q:ℝ)^3)

theorem Major.down {N T : ℕ} {X J : ℝ} {A B : Draw}
    (h : Major N T X J A) (e : ∀ k < N, amp B N k ≤ amp A N k) :
    Major N T X J B := fun q a k hk arc' =>
  ⟨(e k hk).trans (h q a k hk arc').1,fun p => (e k hk).trans ((h q a k hk arc').2 p)⟩

def Raw (A : Draw) (Z D : ℕ) : Prop := Sample A Z 384 ∧ A.Cap ((D:ℝ)/Z)

def PairsAt (J T Z X D : ℕ) : Prop :=
  ∀ L M : ℕ, Z ≤ L → L ≤ X → Z ≤ M → M ≤ X →
    ∃ A B : Draw, Raw A L D ∧ Raw B M D ∧ Damp J T A B

theorem gap_scale {R z : ℕ} (p : 0 < z) (g : 384 < R) : 384*z < R*z :=
  Nat.mul_lt_mul_of_pos_right g p

theorem rounds {k X U Z J T D R u : ℕ} {A : Draw} (st : Stage k X U)
    (h : Track X U Z 0 A) (init : Rigid J T 0 A) (p : 0 < Z)
    (r : 384 < R) (x : X ≤ u^k) (d : U*u*384*D ≤ R)
    (s : PairsAt J T Z X D) (i : ℕ) (le : R^(2*i)*Z ≤ X) :
    ∃ B : Draw, Track X U (R^(2*i)*Z) (2*i) B ∧ Rigid J T i B := by
  have rp : 0 < R := by omega
  induction i with
  | zero => simpa using (show ∃ B : Draw, Track X U Z 0 B ∧ Rigid J T 0 B from ⟨A,h,init⟩)
  | succ i ih =>
    let z := R^(2*i)*Z
    have zp : 0 < z := by unfold z;positivity
    have mg : R^(2*(i+1))*Z = R*(R*z) := by
      rw [show 2*(i+1)=2*i+1+1 by omega,pow_succ',pow_succ',mul_assoc,mul_assoc]
    rw [mg] at le ⊢
    have mz : Z ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
    have z1 : z ≤ R*z := Nat.le_mul_of_pos_left _ rp
    have z2 : R*z ≤ R*(R*z) := Nat.le_mul_of_pos_left _ rp
    have l := z2.trans le
    obtain ⟨B,b,g⟩ := ih (z1.trans l)
    obtain ⟨C,E,⟨c,cc⟩,⟨e,ce⟩,dc⟩ := s _ _ (mz.trans z1) l (mz.trans (z1.trans z2)) le
    have a1 := gap_scale zp r
    have a2 := gap_scale (Nat.mul_pos rp zp) r
    have y := b.raw st c a1 l (Cost.raw zp x d le_rfl) cc
    rw [show 2*(i+1)=2*i+1+1 by omega]
    exact ⟨_,y.raw st e a2 le (Cost.raw (Nat.mul_pos rp zp) x d le_rfl) ce,
      g.step (b.1.legal c a1) (y.1.legal e a2) dc⟩

def Strong (N T : ℕ) (X : ℝ) (A : Draw) : Prop :=
  ∀ q a k, k < N → Arc N T q a X k → amp A N k * (q:ℝ)^67 ≤ 2

theorem Strong.down {N T : ℕ} {X : ℝ} {A B : Draw}
    (h : Strong N T X A) (e : ∀ k < N, amp B N k ≤ amp A N k) :
    Strong N T X B :=
  fun q a k hk g => (mul_le_mul_of_nonneg_right (e k hk) (by positivity)).trans (h q a k hk g)

theorem Rigid.on_grid {N T X J E : ℕ} {A : Draw}
    (r : Rigid J T 2048 A) (s : Live A (384*E)) (px : 0 < X)
    (jt : J ≤ T) (pj : 0 < J) (room : 16*(384*E)*T^68 ≤ X) :
    Strong N T X A ∧ Major N T X J A := by
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast (pj.trans_le jt)
  have lb : A.All (fun i => (i:ℝ) ≤ ↑(384*E:ℕ)) := fun i hi => by exact_mod_cast (s i hi).2
  have est (q a k : ℕ) (c : Arc N T q a X k) (w : ℝ)
      (nw : 0 ≤ w) (wt : w ≤ (T:ℝ)^67)
      (bw : J < q → w ≤ (q:ℝ)^128) (hq : 1 < q) : amp A N k * w ≤ 2 := by
    obtain ⟨pq,qt,aq,co,z⟩ := c
    obtain ⟨zero,qm⟩ := r q a hq qt aq co
    have xc : ‖cf A ((a:ℝ)/q)‖ * w ≤ 1 := by
      rcases le_or_gt q J with e|e
      · rw [zero e];simp
      apply (mul_le_mul_of_nonneg_left (bw e) (norm_nonneg _)).trans
      apply le_of_pow_le_pow_left₀ (show 16 ≠ 0 by decide) zero_le_one
      rw [mul_pow,← pow_mul,one_pow]
      exact qm
    have xd : ‖cf A (grid N k)-cf A ((a:ℝ)/q)‖*w ≤ 1 := by
      have xx : (0:ℝ) < X := by positivity
      apply le_of_mul_le_mul_right _ xx
      calc
        _ ≤ 16*|grid N k-(a:ℝ)/q| * ↑(384*E:ℕ)*w*X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cf_diff lb _ _) nw) xx.le
        _ = 16*↑(384*E:ℕ)*((|grid N k-(a:ℝ)/q| * X)*w) := by ring
        _ ≤ 16*↑(384*E:ℕ)*(T*(T:ℝ)^67) :=
          mul_le_mul_of_nonneg_left (mul_le_mul z wt nw (by positivity)) (by positivity)
        _ ≤ _ := by rw [← pow_succ',one_mul];exact_mod_cast room
    have e := mul_le_mul_of_nonneg_right (norm_sub_norm_le (cf A (grid N k)) (cf A ((a:ℝ)/q))) nw
    unfold amp
    linarith only [xd,xc,e]
  have high (q a k : ℕ) (c : Arc N T q a X k) : amp A N k * (q:ℝ)^67 ≤ 2 := by
    have pq := c.1
    have qt := c.2.1
    by_cases e : 1 < q
    · exact est q a k c _ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast qt) _)
        (fun _ => pow_le_pow_right₀ (by exact_mod_cast pq : (1:ℝ) ≤ q) (by decide)) e
    rw [show q=1 by omega,Nat.cast_one,one_pow,mul_one]
    exact (amp_le _ _ _).trans (by norm_num)
  refine ⟨fun q a k _ c => high q a k c,?_⟩
  intro q a k _ c
  have pq := c.1
  have qt := c.2.1
  have p : (1:ℝ) ≤ q := by exact_mod_cast pq
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by decide : 3 ≤ 67))
      (amp_nn _ _ _)).trans (high q a k c)
  intro e
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc]
  refine est q a k c _ (by positivity) ?_ ?_ e
  · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast qt) 3)
      (by exact_mod_cast jt) (by positivity) (by positivity)).trans
      ((pow_succ _ 3).symm.trans_le (pow_le_pow_right₀ t (by decide)))
  intro j
  exact (mul_le_mul_of_nonneg_left (show (J:ℝ) ≤ q by exact_mod_cast j.le) (by positivity)).trans
    ((pow_succ _ 3).symm.trans_le (pow_le_pow_right₀ p (by decide)))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

noncomputable def mass {ι : Type} [DecidableEq ι] (A : Draw) (L : ℕ → ι) (i : ι) :=
  A.avg (fun x => if L x = i then 1 else 0)

noncomputable def collision {ι : Type} [DecidableEq ι] (A : Draw) (L : ℕ → ι) :=
  A.avg (fun x => mass A L (L x))

theorem mass_nn {ι : Type} [DecidableEq ι] (A : Draw) (L : ℕ → ι) (i : ι) :
    0 ≤ mass A L i := le_avg (fun _ _ => by dsimp;split <;> simp)

theorem coll_nn {ι : Type} [DecidableEq ι] (A : Draw) (L : ℕ → ι) :
    0 ≤ collision A L := le_avg (fun _ _ => mass_nn _ _ _)

theorem grouped {ι : Type} [DecidableEq ι] {A : Draw} {L : ℕ → ι} {s : Finset ι}
    (h : A.All (fun x => L x ∈ s)) (g : ι → ℝ) :
    A.avg (fun x => g (L x)) = ∑ i ∈ s, g i * mass A L i := by
  simp only [mass,← avg_mul]
  rw [← A.avg_sum s (fun i x => g i * if L x = i then (1:ℝ) else 0)]
  apply avg_eq
  intro j hj
  simp [mul_ite,h j hj]

theorem cgrouped {ι : Type} [DecidableEq ι] {A : Draw} {L : ℕ → ι} {s : Finset ι}
    (h : A.All (fun x => L x ∈ s)) (g : ι → ℂ) :
    A.cavg (fun x => g (L x)) = ∑ i ∈ s, g i * (mass A L i:ℂ) := by
  have eq (i : ι) : (mass A L i:ℂ) =
      A.cavg (fun x => if L x = i then 1 else 0) := by
    simp [mass,avg,cavg,apply_ite Complex.ofReal]
  simp_rw [eq,← cavg_mul]
  rw [← A.cavg_sum s (fun i x => g i * if L x = i then (1:ℂ) else 0)]
  apply cavg_eq
  intro j hj
  simp [mul_ite,h j hj]

theorem coll_eq {ι : Type} [DecidableEq ι] {A : Draw} {L : ℕ → ι} {s : Finset ι}
    (h : A.All (fun x => L x ∈ s)) : collision A L = ∑ i ∈ s, mass A L i ^ 2 := by
  simpa only [sq,collision] using grouped h (mass A L)

theorem label_cauchy {ι : Type} [DecidableEq ι] {A : Draw} {L : ℕ → ι} {s : Finset ι}
    (h : A.All (fun x => L x ∈ s)) (g : ι → ℂ) :
    ‖A.cavg (fun x => g (L x))‖^2 ≤ collision A L * ∑ i ∈ s, ‖g i‖^2 := by
  rw [cgrouped h,coll_eq h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nn _ _ _)]
  rw [mul_comm]
  exact sum_mul_sq_le_sq_mul_sq s (fun i => ‖g i‖) (mass A L)

theorem cavg_square (A : Draw) (f : ℕ → ℂ) :
    (↑(‖A.cavg f‖^2):ℂ) = A.cavg (fun x => A.cavg (fun y => f x * conj (f y))) := by
  simp_rw [cavg_mul A (fun y => conj (f y)),cavg_conj,cavg_right,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem cavg_sq_sum {ι : Type} (B : Draw) (s : Finset ι) (f : ι → ℕ → ℂ) :
    ∑ i ∈ s, ‖B.cavg (f i)‖^2 ≤
    B.avg (fun x => B.avg (fun y => ‖∑ i ∈ s, f i x*conj (f i y)‖)) := by
  have eq : (↑(∑ i ∈ s, ‖B.cavg (f i)‖^2):ℂ) =
      B.cavg (fun x => B.cavg (fun y => ∑ i ∈ s, f i x*conj (f i y))) := by
    rw [Complex.ofReal_sum]
    simp_rw [cavg_square]
    rw [← cavg_sum B s (fun i x => B.cavg (fun y => f i x * conj (f i y)))]
    apply cavg_eq
    intro j _
    exact (B.cavg_sum s (fun i y => f i (B.f j)*conj (f i y))).symm
  have hp := le_trans (B.norm_cavg_le (fun x => B.cavg
      (fun y => ∑ i ∈ s, f i x*conj (f i y)))) (avg_mono
      (h := fun x => B.avg (fun y => ‖∑ i ∈ s, f i x*conj (f i y)‖))
      (fun _ _ => B.norm_cavg_le _))
  rw [← eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg] at hp
  · exact hp
  · exact sum_nonneg fun _ _ => sq_nonneg _

theorem bilinear {ι : Type} [DecidableEq ι] {A : Draw} {L : ℕ → ι} {s : Finset ι}
    (h : A.All (fun x => L x ∈ s)) (B : Draw) (f : ι → ℕ → ℂ) :
    ‖A.cavg (fun x => B.cavg (f (L x)))‖^2 ≤
    collision A L * B.avg (fun x => B.avg (fun y => ‖∑ i ∈ s, f i x*conj (f i y)‖)) :=
  (label_cauchy h (fun i => B.cavg (f i))).trans
    (mul_le_mul_of_nonneg_left (cavg_sq_sum B s f) (coll_nn _ _))

theorem coll_id {A : Draw} {c : ℝ} (h : A.Cap c) : collision A id ≤ c :=
  avg_le (fun i _ => h (A.f i))

noncomputable def mulCF (A B : Draw) (t : ℝ) :=
  A.cavg (fun a => B.cavg (fun b => phase (t*a*b)))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

noncomputable def intervalWeight (M w d : ℝ) (x : ℕ) : ℝ :=
  if |(x:ℝ)-d| * w ≤ M then 1 else 0

def Regular (A : Draw) (M W D : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → w ≤ W → ∀ d : ℝ, A.avg (intervalWeight M w d) ≤ D/w

theorem phase_gsum (x : ℝ) (hx : 2*|x| ≤ 1) (n : ℕ) :
    ‖∑ i ∈ range n, phase (i*x)‖ * |x| ≤ 2 := by
  rcases lt_trichotomy 0 x with h|h|h
  · rw [abs_of_pos h] at hx ⊢
    simpa using phase_geometric h hx n 0
  · subst x
    simp
  · rw [abs_of_neg h] at hx ⊢
    have he := phase_geometric (neg_pos.mpr h) hx n 0
    simpa only [zero_add,mul_neg,phase_neg,← map_sum,Complex.norm_conj] using he

theorem cavg_distance {A : Draw} {g f : ℕ → ℂ} {r : ℝ}
    (h : A.All (fun x => ‖g x-f x‖ ≤ r)) :
    ‖A.cavg g-A.cavg f‖ ≤ r := by
  rw [← cavg_sub]
  exact (norm_cavg_le _ _).trans (avg_le h)

noncomputable def label (q H : ℕ) (M : ℝ) (a : ℕ) := (a%q, ⌊H*(a:ℝ)/M⌋₊)

noncomputable def coarse (q r H : ℕ) (u M : ℝ) (i : ℕ × ℕ) (b : ℕ) :=
  chi q i.1 (r*b) * phase (i.2 * (u*M/H*b))

theorem bin_fit {M : ℝ} (hm : 0 < M) {H : ℕ} (hH : 0 < H) (a : ℕ) :
    |(a:ℝ) - (⌊H*(a:ℝ)/M⌋₊:ℝ)*M/H| * H ≤ M := by
  let k := ⌊H*(a:ℝ)/M⌋₊
  have ph : (0:ℝ) < H := by positivity
  have hk : (k:ℝ)*M ≤ H*(a:ℝ) := (le_div_iff₀ hm).mp (Nat.floor_le (by positivity))
  have hk' : H*(a:ℝ) < ((k:ℝ)+1)*M := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  rw [show |(a:ℝ) - (k:ℝ)*M/H| * H = |((a:ℝ)-k*M/H)*H| by rw [abs_mul,abs_of_pos ph], sub_mul, div_mul_cancel₀ _ ph.ne',abs_le]
  constructor <;> linarith

theorem label_fit {A : Draw} {M : ℝ} {H q : ℕ} (hq : 0 < q) (hm : 0 < M)
    (hA : A.All (fun x => (x:ℝ) ≤ 2*M)) :
    A.All (fun x => label q H M x ∈ range q ×ˢ range (2*H+1)) := by
  intro i hi
  refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_range.mpr ?_⟩
  change ⌊H*(A.f i:ℝ)/M⌋₊ < 2*H+1
  rw [Nat.floor_lt (by positivity),div_lt_iff₀ hm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (hA i hi) (show (0:ℝ) ≤ H by positivity)]

theorem label_bound {A : Draw} {M W D : ℝ} {H : ℕ} (h : Regular A M W D)
    (q : ℕ) (hm : 0 < M) (hh : 0 < H) (hu : (H:ℝ) ≤ W) :
    collision A (label q H M) ≤ D/H := by
  apply avg_le
  intro i hi
  let d := (⌊H*(A.f i:ℝ)/M⌋₊:ℝ)*M/H
  apply le_trans _ (h H (by exact_mod_cast hh) hu d)
  apply avg_mono
  intro j hj
  change (if label q H M (A.f j) = label q H M (A.f i) then (1:ℝ) else 0) ≤ _
  split
  · next he =>
      have ef : ⌊H*(A.f j:ℝ)/M⌋₊ = ⌊H*(A.f i:ℝ)/M⌋₊ := congrArg Prod.snd he
      have e := bin_fit hm hh (A.f j)
      rw [ef] at e
      exact le_of_eq (if_pos e).symm
  · unfold intervalWeight
    split <;> norm_num

theorem coarse_dist {q r H : ℕ} {M L u v : ℝ} (hq : 0 < q) (hh : 0 < H)
    (hm : 0 < M) (hv : v = |u| * M * L) (a b : ℕ) (hb : (b:ℝ) ≤ 2*L) :
    ‖phase (((r:ℝ)/q+u)*a*b) - coarse q r H u M (label q H M a) b‖ ≤ 32*v/H := by
  let i := (⌊H*(a:ℝ)/M⌋₊:ℝ)
  have e : phase ((r:ℝ)/q*a*b) = chi q (a%q) (r*b) := by
    rw [chi_symm,chi_mod hq,chi,Nat.cast_mul]
    congr 1
    ring
  change ‖phase _ - chi q (a%q) (r*b)*phase (i*(u*M/H*b))‖ ≤ _
  rw [add_mul,add_mul,phase_add,e,← mul_sub,norm_mul,chi_norm,one_mul,phase_sub_norm]
  apply (phase_gap_upper _).trans
  rw [show u*a*b-i*(u*M/H*b)=u*((a:ℝ)-i*M/H)*b by ring,abs_mul,abs_mul,Nat.abs_cast,
    le_div_iff₀ (by positivity : (0:ℝ) < H)]
  calc
    _ = 16*|u| * (|(a:ℝ)-i*M/H| * H) * b := by ring
    _ ≤ 16*|u| * M * (2*L) := by
      have h := bin_fit hm hh a
      gcongr
    _ = _ := by rw [hv];ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

theorem phase_pair (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem coarse_kernel {H : ℕ} {M L u v K : ℝ} (r q : ℕ)
    (hm : 0 < M) (hl : 0 < L) (hv : v = |u| * M * L)
    (hk : 1 ≤ K) (hvk : K^2 ≤ v) (hh : 4*v ≤ H)
    {x y : ℕ} (hx : (x:ℝ) ≤ 2*L) (hy : (y:ℝ) ≤ 2*L) :
    ‖∑ i ∈ range q ×ˢ range (2*H+1), coarse q r H u M i x * conj (coarse q r H u M i y)‖ ≤
    (q:ℝ) * (3*H*intervalWeight L K x y + 2*H/K) := by
  have pk : 0 < K := by linarith
  have pv : 1 ≤ v := by nlinarith
  have ph : (1:ℝ) ≤ H := by linarith
  have ph' : (0:ℝ) < H := by linarith
  let d := u*M/H*((x:ℝ)-y)
  have ek (i j : ℕ) : coarse q r H u M (i,j) x * conj (coarse q r H u M (i,j) y) =
      chi q i (r*x)*conj (chi q i (r*y)) * phase (j*d) := by
    simp only [coarse,map_mul]
    rw [mul_mul_mul_comm,phase_pair]
    congr 2
    unfold d
    ring
  have ed : |d| * H = |u| * M * |(y:ℝ)-x| := by
    unfold d
    rw [abs_mul,abs_div,abs_mul,abs_of_pos hm,abs_of_pos ph',abs_sub_comm]
    field_simp
  have small : 2*|d| ≤ 1 := by
    apply le_of_mul_le_mul_right _ ph'
    rw [mul_assoc,ed,one_mul]
    have z : |(y:ℝ)-x| ≤ 2*L := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) y],
      by linarith [Nat.cast_nonneg (α := ℝ) x]⟩
    have hh' := mul_le_mul_of_nonneg_left z (show 0 ≤ |u| * M by positivity)
    nlinarith
  have e : ‖∑ j ∈ range (2*H+1), phase (j*d)‖ ≤
      3*H*intervalWeight L K x y + 2*H/K := by
    unfold intervalWeight
    split
    · rw [mul_one]
      apply (norm_sum_le _ _).trans
      simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith [show (0:ℝ) ≤ 2*H/K by positivity]
    · next hf =>
      rw [mul_zero,zero_add]
      have big : K ≤ |d| * H := by
        rw [ed]
        apply le_of_mul_le_mul_right _ pk
        have hl' := mul_le_mul_of_nonneg_left (not_le.mp hf).le
          (show 0 ≤ |u| * M by positivity)
        rw [← mul_assoc] at hl'
        exact (show K*K ≤ |u| * M*L by rw [← sq,← hv];exact hvk).trans hl'
      rw [le_div_iff₀ pk]
      apply (mul_le_mul_of_nonneg_left big (norm_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (phase_gsum d small _) ph'.le
  rw [sum_product]
  simp_rw [ek, ← mul_sum]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,Complex.norm_conj,chi_norm,one_mul,sum_const,nsmul_eq_mul,
    card_range] using mul_le_mul_of_nonneg_left e (Nat.cast_nonneg q)

theorem coarse_bound {A B : Draw} {M L W u v K D : ℝ} {H q : ℕ} (r : ℕ) (hq : 0 < q)
    (hm : 0 < M) (hl : 0 < L) (hv : v = |u| * M * L)
    (hk : 1 ≤ K) (hvk : K^2 ≤ v) (hh : 4*v ≤ H) (hu : (H:ℝ) ≤ W) (hd : 1 ≤ D)
    (ha : A.All (fun x => (x:ℝ) ≤ 2*M)) (hb : B.All (fun y => (y:ℝ) ≤ 2*L))
    (regA : Regular A M W D) (regB : Regular B L W D) :
    ‖A.cavg (fun a => B.cavg (coarse q r H u M (label q H M a)))‖^2 ≤
      5*q*D^2/K := by
  have pk : 0 < K := by linarith
  have pd : 0 < D := by linarith
  have pw : K ≤ W := by nlinarith
  have ph : (0:ℝ) < H := by nlinarith
  have hh' : 0 < H := by exact_mod_cast ph
  have hf := label_fit (H := H) hq hm ha
  apply (bilinear (L := label q H M) hf B (coarse q r H u M)).trans
  have e : B.avg (fun x => B.avg (fun y => ‖∑ z ∈ range q ×ˢ range (2*H+1),
      coarse q r H u M z x*conj (coarse q r H u M z y)‖)) ≤
      (q:ℝ)*(3*H*(D/K)+2*H/K) := by
    apply avg_le
    intro i hi
    apply le_trans (avg_mono (A := B)
      (h := fun y => (q:ℝ)*(3*H*intervalWeight L K (B.f i) y + 2*H/K))
      (fun j hj => coarse_kernel r q hm hl hv hk hvk hh (hb i hi) (hb j hj)))
    rw [avg_mul,avg_add,avg_mul,avg_const]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (regB K hk pw (B.f i)) (by positivity)) _) (by positivity)
  refine (mul_le_mul (label_bound regA q hm hh' hu) e ?_ (by positivity)).trans ?_
  · apply le_avg
    intro i hi
    apply le_avg
    intro j hj
    exact norm_nonneg _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) q)]

theorem real_decay {A B : Draw} {M L W u v K D : ℝ} {q : ℕ} (r : ℕ) (hq : 0 < q)
    (hm : 0 < M) (hl : 0 < L) (hv : v = |u| * M * L)
    (hk : 1 ≤ K) (hvk : K^2 ≤ v) (hu : 33*v^2 ≤ W) (hd : 1 ≤ D)
    (ha : A.All (fun x => (x:ℝ) ≤ 2*M)) (hb : B.All (fun y => (y:ℝ) ≤ 2*L))
    (regA : Regular A M W D) (regB : Regular B L W D) :
    ‖mulCF A B ((r:ℝ)/q+u)‖^2*K ≤ 12*q*D^2 := by
  let H := ⌈32*v^2⌉₊
  have pk : 0 < K := by linarith
  have pv : 1 ≤ v := by nlinarith
  have p : 0 < v := by linarith
  have hh : 32*v^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hh' : (H:ℝ) < 32*v^2+1 := Nat.ceil_lt_add_one (by positivity)
  have ph : (0:ℝ) < H := by nlinarith
  let z := A.cavg (fun a => B.cavg (coarse q r H u M (label q H M a)))
  have e : ‖mulCF A B ((r:ℝ)/q+u) - z‖ ≤ 1/v := by
    have he : 32*v/(H:ℝ) ≤ 1/v := (div_le_div_iff₀ ph p).mpr (by nlinarith)
    apply le_trans _ he
    refine cavg_distance (fun i _ => cavg_distance fun j hj => ?_)
    exact coarse_dist hq (by exact_mod_cast ph) hm hv _ _ (hb j hj)
  have hz : ‖z‖^2*K ≤ 5*q*D^2 :=
    (le_div_iff₀ pk).mp (coarse_bound r hq hm hl hv hk hvk (by nlinarith)
      (by nlinarith) hd ha hb regA regB)
  have hs : ‖mulCF A B ((r:ℝ)/q+u)‖ ≤ 1/v+‖z‖ :=
    (by have h := norm_sub_norm_le (mulCF A B ((r:ℝ)/q+u)) z;linarith)
  have small : (1/v)^2*K ≤ 1 := by
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    nlinarith
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have high : 1 ≤ (q:ℝ)*D^2 := one_le_mul_of_one_le_of_one_le hq' (one_le_pow₀ hd)
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2) pk.le
  nlinarith [mul_nonneg (sq_nonneg (1/v-‖z‖)) pk.le]

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped ComplexConjugate
noncomputable def residue (A : Draw) (q : ℕ) := collision A (·%q)

theorem rational_orth {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) (x y : ℕ) :
    ‖∑ i ∈ range q, chi q i (a*x)*conj (chi q i (a*y))‖ =
      (q:ℝ)*(if y%q=x%q then 1 else 0) := by
  have ex := Nat.mod_lt (a*x) hq
  have ey := Nat.mod_lt (a*y) hq
  have h : (a*x)%q=(a*y)%q ↔ y%q=x%q := by
    constructor
    · intro e
      exact Nat.ModEq.symm (Nat.ModEq.cancel_left_of_coprime ha e)
    · intro e
      exact (Nat.ModEq.symm e).mul_left a
  have eq := orthogonal (N := q) (y := (a*x)%q) (z := (a*y)%q) (by omega) (by omega)
  simp only [chi_mod hq] at eq
  rw [eq]
  simp only [h]
  split <;> simp

theorem rational_mul (A B : Draw) {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) :
    ‖mulCF A B ((a:ℝ)/q)‖^2 ≤ (q:ℝ) * residue A q * residue B q := by
  have h : A.All (fun x => x%q ∈ range q) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  have e (x y : ℕ) : phase ((a:ℝ)/q*x*y) = chi q (x%q) (a*y) := by
    rw [chi_symm,chi_mod hq,chi,Nat.cast_mul]
    congr 1
    ring
  have he := bilinear (L := (·%q)) h B (fun i y => chi q i (a*y))
  simp_rw [rational_orth hq ha,avg_mul] at he
  unfold mulCF
  simp_rw [e]
  exact he.trans_eq (by unfold residue collision mass; ring)

theorem reduced {a q : ℕ} (hq : 0 < q) :
    ∃ r b : ℕ, 0 < b ∧ b ≤ q ∧ b.Coprime r ∧
      b * q.gcd a = q ∧ (a:ℝ)/q = r/(b:ℝ) := by
  let g := q.gcd a
  let b := q / g
  let r := a / g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have eg : b*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ea : r*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have pb : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*g by omega)
  refine ⟨r,b,pb,Nat.div_le_self _ _,Nat.coprime_div_gcd_div_gcd pg,eg,?_⟩
  rw [div_eq_div_iff (by positivity : (q:ℝ) ≠ 0) (by positivity : (b:ℝ) ≠ 0)]
  exact_mod_cast (show a*b = r*q by rw [← ea,← eg];ring)

theorem factor_cost {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^4 ≤ (if p < 16 then 4^4 else 1)*p^e := by
  split
  · have hl : e+1 ≤ 4*2^(e/4) := by have := Nat.lt_two_pow_self (n := e/4);omega
    apply (Nat.pow_le_pow_left hl 4).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
      (show e/4*4 ≤ e by omega)).trans (Nat.pow_le_pow_left hp _))
  next h =>
    rw [one_mul]
    apply (Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) 4).trans
    rw [← pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (show 2^4 ≤ p by omega) _

theorem tau_cost {q : ℕ} (hq : 0 < q) : q.divisors.card^4 ≤ 4^64*q := by
  let s := q.primeFactors
  have es : (s.filter (· < 16)).card ≤ 16 := by
    simpa using card_le_card (show s.filter (· < 16) ⊆ range 16 from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  have small : (∏ p ∈ s, if p < 16 then (4:ℕ)^4 else 1) ≤ 4^64 := by
    rw [← prod_filter,prod_const,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.card_divisors hq.ne',← prod_pow]
  apply le_trans (prod_le_prod' (g := fun p => (if p < 16 then (4:ℕ)^4 else 1)*
    p^q.factorization p) (fun p h => factor_cost (Nat.prime_of_mem_primeFactors h).two_le _))
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq.ne']
  exact Nat.mul_le_mul_right _ small

def slots (P d : ℕ) := (range (3*P/d+1)).image (fun i => i*d)

theorem slots_mem {P d y : ℕ} (hy : y ≤ 3*P) (h : d ∣ y) : y ∈ slots P d :=
  mem_image.mpr ⟨y/d,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hy)),
    Nat.div_mul_cancel h⟩

theorem slots_cap {P d : ℕ} (hd : d ≤ P) : (slots P d).card * d ≤ 4*P := by
  apply (Nat.mul_le_mul_right d (show (slots P d).card ≤ 3*P/d+1 from
    card_image_le.trans_eq (card_range _))).trans
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self (3*P) d
  omega

def quadGrid (P q : ℕ) :=
  q.divisors.biUnion (fun d => slots P d ×ˢ slots P (q/d))

theorem grid_mem {P q u v : ℕ} (hq : 0 < q) (hu : u ≤ 3*P) (hv : v ≤ 3*P)
    (h : q ∣ u*v) : (u,v) ∈ quadGrid P q := by
  have eq : u*v ≡ u*0 [MOD q] := by rw [mul_zero];exact Nat.modEq_zero_iff_dvd.mpr h
  have hd : q / q.gcd u ∣ v := Nat.modEq_zero_iff_dvd.mp (eq.cancel_left_div_gcd hq)
  exact mem_biUnion.mpr ⟨q.gcd u,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩,
    mem_product.mpr ⟨slots_mem hu (Nat.gcd_dvd_right _ _),slots_mem hv hd⟩⟩

theorem grid_cap {P q : ℕ} (hq : 0 < q) (hp : q ≤ P) :
    (quadGrid P q).card * q ≤ q.divisors.card*(16*P^2) := by
  let S (d : ℕ) := slots P d ×ˢ slots P (q/d)
  apply (Nat.mul_le_mul_right _ (card_biUnion_le (s := q.divisors) (t := S))).trans
  rw [sum_mul,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  have dv := Nat.dvd_of_mem_divisors hd
  have h1 := slots_cap ((Nat.le_of_dvd hq dv).trans hp)
  have h2 := slots_cap ((Nat.div_le_self q d).trans hp)
  change (slots P d ×ˢ slots P (q/d)).card * q ≤ _
  rw [card_product]
  calc
    _ = (slots P d).card*d*((slots P (q/d)).card*(q/d)) := by
      rw [show (slots P d).card*d*((slots P (q/d)).card*(q/d)) =
        (slots P d).card * (slots P (q/d)).card * ((q/d)*d) by ring,Nat.div_mul_cancel dv]
    _ ≤ (4*P)*(4*P) := Nat.mul_le_mul h1 h2
    _ = _ := by ring

theorem quadratic_count {P q t : ℕ} {s : Finset ℕ} (hq : 0 < q) (hp : q ≤ P)
    (ht : t ≤ 2*P) (hs : ∀ x ∈ s, 2*x ≤ t) :
    ((s ×ˢ s).filter (fun z => quadratic t z.1%q = quadratic t z.2%q)).card * q ≤
    q.divisors.card*(16*P^2) := by
  let d := (P/q+1)*q
  have dl : P ≤ d := by
    unfold d
    rw [Nat.add_mul,one_mul,mul_comm (P/q) q]
    have := Nat.mod_add_div P q
    have := Nat.mod_lt P hq
    omega
  have du : d ≤ 2*P := by
    unfold d
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self P q
    omega
  let f (z : ℕ × ℕ) := (z.1+d-z.2,t-z.1-z.2)
  let w := (s ×ˢ s).filter (fun z => quadratic t z.1%q = quadratic t z.2%q)
  have sub : w.image f ⊆ quadGrid P q := by
    intro z he
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy,hxy⟩ : x ∈ s ∧ y ∈ s ∧ quadratic t x ≡ quadratic t y [MOD q] := by
      obtain ⟨hz,he⟩ := mem_filter.mp h
      exact ⟨(mem_product.mp hz).1,(mem_product.mp hz).2,he⟩
    have xt := hs x hx
    have yt := hs y hy
    change (x+d-y,t-x-y) ∈ quadGrid P q
    apply grid_mem hq (by omega) (by omega)
    have hd : d ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have e : (x+d-y)*(t-x-y)+quadratic t y = quadratic t x+d*(t-x-y) := by
      unfold quadratic
      zify [show x ≤ t by omega,show y ≤ t by omega,show y ≤ x+d by omega,
        show y ≤ t-x by omega]
      ring
    have hm : (x+d-y)*(t-x-y)+quadratic t y ≡ 0+quadratic t y [MOD q] := by
      rw [e,zero_add]
      simpa using hxy.add (hd.mul_right (t-x-y))
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hm)
  have inj : Set.InjOn f w := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    have xy := mem_product.mp (mem_filter.mp h).1
    have uv := mem_product.mp (mem_filter.mp h').1
    have xt := hs _ xy.1
    have yt := hs _ xy.2
    have ut := hs _ uv.1
    have vt := hs _ uv.2
    simp only [f,Prod.mk.injEq] at he ⊢
    dsimp at xt yt ut vt
    constructor <;> omega
  apply le_trans _ (grid_cap hq hp)
  exact Nat.mul_le_mul_right _ ((card_image_of_injOn inj).symm.le.trans (card_le_card sub))

def loss (R : ℕ) : ℕ := 16*4^16*R^2

theorem quad_coll (s : Finset ℕ) (h : s.Nonempty) (t q : ℕ) :
    residue (quadDraw s h t) q =
    (((s ×ˢ s).filter (fun z => quadratic t z.1%q = quadratic t z.2%q)).card:ℝ)/s.card^2 := by
  have e : (((s ×ˢ s).filter (fun z => quadratic t z.1%q = quadratic t z.2%q)).card:ℝ) =
      ∑ x ∈ s, ∑ y ∈ s, if quadratic t y%q = quadratic t x%q then (1:ℝ) else 0 := by
    conv => rhs; rw [← sum_product' ]
    simp [eq_comm,← sum_filter]
  rw [e]
  rw [sq,← div_div,sum_div]
  rfl

theorem PairData.res {A : Draw} {P R M q : ℕ} (h : PairData A P R M)
    (hq : 0 < q) (hp : q ≤ P) : residue A q ^ 4 * q^3 ≤ (loss R:ℝ)^4 := by
  obtain ⟨s,hs,t,rfl,p,r,hc,ht,_,hl⟩ := h
  have c := quadratic_count hq hp ht (fun i hi => (hl i hi).1.le)
  let n := ((s ×ˢ s).filter (fun z => quadratic t z.1%q = quadratic t z.2%q)).card
  have e : (n*q)^4 ≤ q* (loss R)^4 * (s.card^2)^4 := by
    apply (Nat.pow_le_pow_left c 4).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul (tau_cost hq)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hc 2)) 4)).trans
    unfold loss
    exact le_of_eq (by ring)
  have sn := card_pos.mpr hs
  have eq : n^4*q^3 ≤ (loss R)^4*(s.card^2)^4 := by
    apply le_of_mul_le_mul_left _ hq
    rw [show q*(n^4*q^3)=(n*q)^4 by ring,← mul_assoc]
    exact e
  rw [quad_coll,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast eq

theorem quad_gap {P R t x y : ℕ} (hy : 2*y < t) (h : P ≤ R*(t-2*y)) (hx : x ≤ y) :
    (P:ℝ)*((y:ℝ)-x) ≤ R*((quadratic t y:ℝ)-quadratic t x) := by
  have he : (P:ℝ) ≤ R*((t:ℝ)-2*y) := by
    have h' : (P:ℝ) ≤ R*((↑(t-2*y:ℕ)):ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hy.le,Nat.cast_mul,Nat.cast_ofNat] at h'
    exact h'
  have hh : (x:ℝ) ≤ y := by exact_mod_cast hx
  apply (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hh)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold quadratic
  push_cast [Nat.cast_sub (show y ≤ t by omega),Nat.cast_sub (show x ≤ t by omega)]
  nlinarith [sq_nonneg ((y:ℝ)-x)]

theorem PairData.reg {A : Draw} {P R M : ℕ} (h : PairData A P R M) :
    Regular A M P (loss R) := by
  obtain ⟨s,hs,t,rfl,p,r,hc,_,hm,hl⟩ := h
  intro w hw hp d
  have pw : 0 < w := by linarith
  have cs := card_pos.mpr hs
  have p' : (0:ℝ) < P := by positivity
  have r' : (1:ℝ) ≤ R := by exact_mod_cast r
  let T := s.filter (fun x : ℕ => |(quadratic t x:ℝ)-d| * w ≤ M)
  have he : (quadDraw s hs t).avg (intervalWeight M w d) = (T.card:ℝ)/s.card := by
    change (∑ x ∈ s, if |(quadratic t x:ℝ)-d| * w ≤ M then (1:ℝ) else 0)/s.card = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he,div_le_div_iff₀ (by positivity) pw]
  have aux : (T.card:ℝ)*w ≤ 3*R*P := by
    by_cases he : T.Nonempty
    · let x := T.min' he
      let y := T.max' he
      obtain ⟨ys,hy⟩ := mem_filter.mp (show y ∈ T from max'_mem _ _)
      obtain ⟨_,hx⟩ := mem_filter.mp (show x ∈ T from min'_mem _ _)
      have hxy : x ≤ y := min'_le T _ (max'_mem _ _)
      have b : T ⊆ Icc x y := fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
      have c := card_le_card b
      rw [Nat.card_Icc] at c
      have c' : (T.card:ℝ) ≤ (y:ℝ)-x+1 := by
        have hh : (T.card:ℝ)+x ≤ (y:ℝ)+1 := by exact_mod_cast (show T.card+x ≤ y+1 by omega)
        linarith
      have h1 := (mul_le_mul_of_nonneg_right (le_abs_self ((quadratic t y:ℝ)-d)) pw.le).trans hy
      have h2 := (mul_le_mul_of_nonneg_right (neg_le_abs ((quadratic t x:ℝ)-d)) pw.le).trans hx
      have b1 : ((quadratic t y:ℝ)-quadratic t x)*w ≤ 2*(P:ℝ)^2 := by
        linarith [show (M:ℝ) ≤ (P:ℝ)^2 by exact_mod_cast hm]
      have hi := mul_le_mul_of_nonneg_right (quad_gap (hl _ ys).1 (hl _ ys).2 hxy) pw.le
      have h3 : ((y:ℝ)-x)*w ≤ 2*R*P := by
        apply le_of_mul_le_mul_left _ p'
        nlinarith [mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) R)]
      nlinarith [mul_le_mul_of_nonneg_right c' pw.le]
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
      positivity
  apply aux.trans
  have h' : (P:ℝ) ≤ (R:ℝ)*s.card := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 3*R by positivity)).trans
  rw [loss,Nat.cast_mul,Nat.cast_pow,← mul_assoc]
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ ↑(16*4^16:ℕ) by norm_num)
      (sq_nonneg (R:ℝ))) (Nat.cast_nonneg (α := ℝ) s.card) using 1 <;> ring

theorem PairData.big_scale {A B : Draw} {P R M N : ℕ}
    (ha : PairData A P R M) (hb : PairData B P R N)
    {q a F : ℕ} (hq : 0 < q) (hr : q ≤ P) (haq : q.Coprime a)
    (hg : (q.gcd F)^2 ≤ q) (hd : loss R ^ 16 ≤ q) :
    ‖mulCF A B ((a:ℝ)/q*F)‖^16*q ≤ 1 := by
  let z := ‖mulCF A B ((a:ℝ)/q*F)‖
  obtain ⟨r,b,pb,bq,co,eq,e⟩ := reduced (a := F) hq
  have hbq : b ∣ q := ⟨_,eq.symm⟩
  have h : z^2 ≤ (b:ℝ)*residue A b*residue B b := by
    unfold z
    rw [show (a:ℝ)/q*F=↑(a*r:ℕ)/(b:ℝ) by rw [div_mul_eq_mul_div,mul_div_assoc,e,Nat.cast_mul,mul_div_assoc]]
    exact rational_mul A B pb ((haq.of_dvd_left hbq).mul_right co)
  have hgb : q ≤ b^2 := by
    apply le_of_mul_le_mul_right _ hq
    calc
      _ = b^2*(q.gcd F)^2 := by rw [← mul_pow,eq,sq]
      _ ≤ _ := Nat.mul_le_mul_left _ hg
  have h1 := ha.res pb (bq.trans hr)
  have h2 := hb.res pb (bq.trans hr)
  have h3 : z^8*b^2 ≤ (loss R:ℝ)^8 := by
    calc
      _ = (z^2)^4*b^2 := by ring
      _ ≤ ((b:ℝ)*residue A b*residue B b)^4*b^2 := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h 4) (by positivity)
      _ = (residue A b^4*b^3)*(residue B b^4*b^3) := by ring
      _ ≤ ((loss R:ℝ)^4)*((loss R:ℝ)^4) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<q by positivity)
  rw [one_mul]
  change z^16*q*q ≤ _
  calc
    _ = z^16*((q:ℝ)^2) := by ring
    _ ≤ z^16*(((b:ℝ)^2)^2) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hgb) 2) (by positivity)
    _ = (z^8*b^2)^2 := by ring
    _ ≤ ((loss R:ℝ)^8)^2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = (loss R:ℝ)^16 := by ring
    _ ≤ _ := by exact_mod_cast hd

theorem PairData.real_scale {A B : Draw} {P R M N : ℕ}
    (ha : PairData A P R M) (hb : PairData B P R N)
    {U V : Finset ℕ} {c d : ℕ} (sa : Single A U M c) (sb : Single B V N d)
    {q a F : ℕ} (hq : 0 < q) {v w u : ℝ}
    (hv : v = |u| * F*M*N) (hp : 1 ≤ v) (hw : 33*v^2 ≤ P)
    (hl : (12*(loss R:ℝ)^2)^16 ≤ w) (hg : w ≤ v^4) :
    ‖mulCF A B (((a:ℝ)/q+u)*F)‖^32*w ≤ (q:ℝ)^16 := by
  have hd : (1:ℝ) ≤ loss R := by
    have rp : 0 < R := by obtain ⟨s,h,t,_,_,hr,_⟩ := ha;exact hr
    exact_mod_cast (show 0 < loss R by unfold loss; positivity)
  have hm : (0:ℝ) < M := by exact_mod_cast sa.1
  have hn : (0:ℝ) < N := by exact_mod_cast sb.1
  have ev : v = |u*F| * M * N := by rw [abs_mul,Nat.abs_cast,hv]
  have ha' : A.All (fun x => (x:ℝ) ≤ 2*M) := fun i hi => by exact_mod_cast (sa.2 i hi).2.1
  have hb' : B.All (fun x => (x:ℝ) ≤ 2*N) := fun i hi => by exact_mod_cast (sb.2 i hi).2.1
  have hv0 : 0 ≤ v := by linarith
  have e := real_decay (a*F) hq hm hn ev (Real.one_le_sqrt.mpr hp)
    (Real.sq_sqrt hv0).le hw hd ha' hb' ha.reg hb.reg
  rw [Nat.cast_mul,show (a:ℝ)*F/q+u*F=(a/q+u)*F by ring] at e
  let z := ‖mulCF A B (((a:ℝ)/q+u)*F)‖
  have wh : 0 < w := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ wh
  change z^32*w*w ≤ _
  calc
    _ = z^32*w^2 := by ring
    _ ≤ z^32*(v^4)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wh.le hg 2) (by positivity)
    _ = (z^2*Real.sqrt v)^16 := by
      rw [mul_pow,show Real.sqrt v ^ 16 = (Real.sqrt v^2)^8 by ring,Real.sq_sqrt hv0]
      ring
    _ ≤ (12*q*(loss R:ℝ)^2)^16 := pow_le_pow_left₀ (by positivity) e _
    _ = (q:ℝ)^16*(12*(loss R:ℝ)^2)^16 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

theorem prod_cf (A B : Draw) (F : ℕ) (t : ℝ) :
    cf ((A.pair B (·*·)).map (F*·)) t = mulCF A B (t*F) := by
  change (A.pair B (·*·)).cavg (fun z => phase (t*((F*z:ℕ):ℝ))) = _
  rw [cavg_pair,mulCF]
  apply cavg_eq
  intro i hi
  apply cavg_eq
  intro j hj
  simp only [Nat.cast_mul,mul_assoc]

def Spread (A : Draw) (H : ℕ) (D : ℝ) : Prop :=
  ∀ x : ℕ, A.avg (fun z => if z ≤ x ∧ x < z+H then 1 else 0) ≤ D*H

theorem observe {A B C : Draw} {U V : Finset ℕ} {M N r s X K : ℕ}
    (h : Factor (B.pair C (·*·)) A) (b : Single B U M r) (c : Single C V N s)
    (sa : Sample A X K) (xp : 0 < X) (t : ℝ) :
    ∃ F : ℕ, 0 < F ∧ X ≤ 4*F*M*N ∧ F*M*N ≤ K*X ∧
      (∃ i ∈ A.s, F ∣ A.f i) ∧ ‖cf A t‖ ≤ ‖mulCF B C (t*F)‖ := by
  have im : A.All (fun x => ∃ i ∈ A.s, A.f i = x ∧ X ≤ x ∧ x ≤ K*X) :=
    fun i hi => ⟨i,hi,rfl,(sa i hi).1,(sa i hi).2.1⟩
  obtain ⟨F,hf,e⟩ := h _ im (fun x => phase (t*x))
  obtain ⟨i,hi⟩ := B.ne
  obtain ⟨j,hj⟩ := C.ne
  obtain ⟨k,hk,eq,l,u⟩ := hf (i,j) (mem_product.mpr ⟨hi,hj⟩)
  change A.f k = F*(B.f i*C.f j) at eq
  change X ≤ F*(B.f i*C.f j) at l
  change F*(B.f i*C.f j) ≤ K*X at u
  have lb := (b.2 i hi).1
  have ub := (b.2 i hi).2.1
  have lc := (c.2 j hj).1
  have uc := (c.2 j hj).2.1
  refine ⟨F,Nat.pos_of_mul_pos_right (xp.trans_le l),
    l.trans ((Nat.mul_le_mul_left F (Nat.mul_le_mul ub uc)).trans_eq (by ring)),?_,
    ⟨k,hk,B.f i*C.f j,eq⟩,?_⟩
  · rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul lb lc)).trans u
  · rw [← prod_cf]
    exact e

theorem disjoint_gcd {F G : ℕ} (h : F.Coprime G) {q : ℕ} (hq : 0 < q) :
    (q.gcd F)^2 ≤ q ∨ (q.gcd G)^2 ≤ q := by
  have c := h.of_dvd (Nat.gcd_dvd_right q F) (Nat.gcd_dvd_right q G)
  have e := Nat.le_of_dvd hq
    (c.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left q F) (Nat.gcd_dvd_left q G))
  rcases le_total (q.gcd F) (q.gcd G) with a|a
  · left
    rw [sq]
    exact (Nat.mul_le_mul_left _ a).trans e
  right
  rw [sq]
  exact (Nat.mul_le_mul_right _ a).trans e

theorem Duo.rational {A B : Draw} {X Y K J P L q a : ℕ}
    (da : Duo A P L) (db : Duo B P L) (m : Mutually A B)
    (sa : Sample A X K) (sb : Sample B Y J) (xp : 0 < X) (yp : 0 < Y)
    (hq : 0 < q) (hq' : q ≤ P) (haq : q.Coprime a) (h : loss (L^14)^16 ≤ q) :
    (‖cf A ((a:ℝ)/q)‖*‖cf B ((a:ℝ)/q)‖)^16*q ≤ 1 := by
  obtain ⟨C,D,U,V,M,N,r,s,c,d,pc,pd,fa⟩ := da
  obtain ⟨E,H,W,Z,T,I,u,v,e,g,pe,pg,fb⟩ := db
  obtain ⟨F,_,_,_,⟨i,hi,f⟩,a1⟩ := observe fa c d sa xp ((a:ℝ)/q)
  obtain ⟨G,_,_,_,⟨j,hj,l⟩,b1⟩ := observe fb e g sb yp ((a:ℝ)/q)
  rcases disjoint_gcd ((m i hi j hj).of_dvd f l) hq with hf|hg
  · apply le_trans _ (pc.big_scale pd hq hq' haq hf h)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right (norm_nonneg _) (cf_le _ _)).trans a1) _) (by positivity)
  apply le_trans _ (pe.big_scale pg hq hq' haq hg h)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (cf_le _ _)).trans b1) _) (by positivity)

theorem Duo.real_bound {A : Draw} {X K P L a q : ℕ} {w u : ℝ}
    (d : Duo A P L) (s : Sample A X K) (px : 0 < X) (hq : 0 < q)
    (h1 : 1 ≤ |u| * X/4) (h2 : 33*(|u| * (K*X))^2 ≤ P)
    (h3 : (12*(loss (L^14):ℝ)^2)^16 ≤ w) (h4 : w ≤ (|u| * X/4)^4) :
    ‖cf A ((a:ℝ)/q+u)‖^32*w ≤ (q:ℝ)^16 := by
  obtain ⟨B,C,U,V,M,N,r,t,b,c,p,l,f⟩ := d
  obtain ⟨F,pf,low,high,_,z⟩ := observe f b c s px ((a:ℝ)/q+u)
  let v := |u| * F*M*N
  have vl : |u| * X/4 ≤ v := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply (mul_le_mul_of_nonneg_left
      (show (X:ℝ) ≤ 4*F*M*N by exact_mod_cast low) (abs_nonneg u)).trans_eq
    unfold v
    ring
  have vu : v ≤ |u| * (K*X) := by
    unfold v
    simp only [mul_assoc] at high ⊢
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast high) (abs_nonneg u)
  have v0 := h1.trans vl
  have vw := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans v0) vu 2) (show (0:ℝ) ≤ 33 by norm_num)).trans h2
  have e := p.real_scale l b c (a:=a) hq (v:=v) (F:=F) (u:=u) rfl v0 vw h3
    (h4.trans (pow_le_pow_left₀ (by positivity) vl 4))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) z 32)
    ((by positivity : (0:ℝ) ≤ (12*(loss (L^14):ℝ)^2)^16).trans h3)).trans e

theorem Duo.spread {A : Draw} {X K P L H : ℕ}
    (d : Duo A P L) (s : Sample A X K) (hp : 0 < H) (h : 2*H ≤ X)
    (u : X ≤ 2*H*P) :
    Spread A H (2*(loss (L^14):ℝ)/X) := by
  obtain ⟨B,C,U,V,M,N,r,t,b,c,p,l,f⟩ := d
  have g := (Factor.left B C).trans f
  have pp : 0 < X := by omega
  have hr : 0 < (H:ℝ) := by positivity
  have xr : 0 < (X:ℝ) := by positivity
  let w := (X:ℝ)/(2*H)
  have w1 : 1 ≤ w := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h
  have w2 : w ≤ P := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast u
  intro x
  apply g.bound s.range _ (fun z => by split <;> norm_num)
  intro F hf
  obtain ⟨i,hi⟩ := B.ne
  have pf : 0 < F := Nat.pos_of_mul_pos_right (pp.trans_le (hf i hi).1)
  have fr : (0:ℝ) < F := by positivity
  have fm : (X:ℝ) ≤ F*(2*M:ℝ) := by
    exact_mod_cast (hf i hi).1.trans (Nat.mul_le_mul_left _ (b.2 i hi).2.1)
  apply le_trans _ ((p.reg w w1 w2 (x/F:ℝ)).trans_eq (by unfold w;field_simp))
  apply avg_mono
  intro j hj
  unfold intervalWeight
  split
  · next hx =>
      have hx1 : (F:ℝ)*B.f j ≤ x := by exact_mod_cast hx.1
      have hx2 : (x:ℝ) ≤ F*B.f j+H := by exact_mod_cast hx.2.le
      have hz : |(B.f j:ℝ)-x/F| * w ≤ M := by
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
          ((le_div_iff₀ fr).mpr (by rw [mul_comm];exact hx1)))]
        have bound : (x:ℝ)/F-B.f j ≤ H/F := by
          rw [sub_le_iff_le_add,div_le_iff₀ fr,add_mul,div_mul_cancel₀ _ fr.ne']
          simpa only [mul_comm,add_comm] using hx2
        apply (mul_le_mul_of_nonneg_right bound (zero_le_one.trans w1)).trans
        unfold w
        field_simp
        linarith only [fm]
      rw [if_pos hz]
  · split <;> norm_num

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem Rich.raw {P L Q H R I Z : ℕ} {A : Draw} (h : Rich A P L Q H R I Z) :
    Raw A Z (P^19) :=
  ⟨h.1,by simpa only [Nat.cast_pow] using h.2.1⟩

structure ArcScales (P L Q H R I J T : ℕ) : Prop where
  top : T ≤ P
  mid : loss (L^14)^16 ≤ Q
  bot : loss (H^14)^16 ≤ R
  threshold : loss (I^14)^16 ≤ J

theorem Rich.damp {P L Q H R I J T X Y : ℕ} {A B : Draw}
    (a : Rich A P L Q H R I X) (b : Rich B P L Q H R I Y) (d : Mutually A B)
    (px : 0 < X) (py : 0 < Y) (k : ArcScales P L Q H R I J T) : Damp J T A B := by
  intro q r jq qt _ co
  have pq : 0 < q := by omega
  rcases le_or_gt q R with e|e
  · exact a.2.2.2.2.rational b.2.2.2.2 d a.1 b.1 px py pq e co (k.threshold.trans jq.le)
  rcases le_or_gt q Q with f|f
  · exact a.2.2.2.1.rational b.2.2.2.1 d a.1 b.1 px py pq f co (k.bot.trans e.le)
  exact a.2.2.1.rational b.2.2.1 d a.1 b.1 px py pq (qt.trans k.top) co (k.mid.trans f.le)

theorem Tier.at_scales {P L Q H R I m J T Z X : ℕ} (h : Tier P L Q H R I m)
    (k : ArcScales P L Q H R I J T) (g : ∀ Y, Z ≤ Y → Y ≤ X → Margin P L Y) :
    PairsAt J T Z X (P^19) := by
  intro u v l r l' r'
  have ga := g u l r
  have gb := g v l' r'
  obtain ⟨A,B,a,b,d⟩ := h.pair ga gb
  exact ⟨A,B,a.raw,b.raw,a.damp b d ga.1 gb.1 k⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

noncomputable def wt (A : Draw) (w : A.Ω → ℂ) (N k : ℕ) :=
  (∑ i ∈ A.s, w i*chi N k (A.f i))/(A.s.card:ℂ)

theorem wt_coeff {N j : ℕ} {A : Draw} {w : A.Ω → ℂ} (hw : ∀ i ∈ A.s, ‖w i‖ ≤ 1)
    (h : Fits A N) (hj : j < N) :
    ‖∑ k ∈ range N, wt A w N k * conj (chi N k j)‖ ≤ (N:ℝ)*A.atom j := by
  unfold wt
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,mul_assoc]
  rw [← sum_div,sum_comm,norm_div,Complex.norm_natCast,atom,avg,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro i hi
  have hfi := h i hi
  rw [← mul_sum,orthogonal (by omega) (by omega),norm_mul]
  split
  · rw [Complex.norm_natCast,mul_one]
    exact mul_le_of_le_one_left (by positivity) (hw i hi)
  · simp

theorem wt_parseval {N : ℕ} {A : Draw} {w : A.Ω → ℂ}
    (hw : ∀ i ∈ A.s, ‖w i‖ ≤ 1) (h : Fits A N) {c : ℝ} (hc : A.Cap c) :
    ∑ k ∈ range N, ‖wt A w N k‖^2 ≤ (N:ℝ)*c := by
  have he : ∑ k ∈ range N, ‖wt A w N k‖^2 =
      ‖∑ k ∈ range N, wt A w N k * conj (wt A w N k)‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [he]
  have eq (k : ℕ) : wt A w N k * conj (wt A w N k) =
      (∑ i ∈ A.s, conj (w i) * (wt A w N k * conj (chi N k (A.f i)))) / A.s.card := by
    unfold wt
    rw [map_div₀,map_natCast,map_sum,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  simp_rw [eq]
  rw [← sum_div,sum_comm,norm_div,Complex.norm_natCast]
  have := A.cpos
  rw [div_le_iff₀ (by positivity : (0:ℝ) < A.s.card)]
  apply le_trans (norm_sum_le _ _)
  rw [mul_comm _ (A.s.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum,norm_mul,Complex.norm_conj]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (hw _ hi))
  exact (wt_coeff hw h (h i hi)).trans (mul_le_mul_of_nonneg_left (hc _) (by positivity))

theorem cf_energy {N : ℕ} {A : Draw} (h : Fits A N) {c : ℝ} (hc : A.Cap c) :
    ∑ k ∈ range N, ‖cf A ((k:ℝ)/N)‖^2 ≤ (N:ℝ)*c := by
  simpa only [wt,one_mul,cf,cavg,chi] using
    wt_parseval (w := fun _ => 1) (fun _ _ => (norm_one (α := ℂ)).le) h hc

theorem cf_energy_twist {N : ℕ} {A B : Draw} (h : Fits (A.pair B (·+·)) N)
    {c : ℝ} (hc : (A.pair B (·+·)).Cap c) (u : ℝ) :
    ∑ k ∈ range N, ‖cf A ((k:ℝ)/N)‖^2 * ‖cf B ((k:ℝ)/N-u)‖^2 ≤ (N:ℝ)*c := by
  let w : (A.pair B (·+·)).Ω → ℂ := fun i => phase (-u*B.f i.2)
  have hw : ∀ i ∈ (A.pair B (·+·)).s, ‖w i‖ ≤ 1 := fun _ _ => (phase_norm _).le
  have eq (k : ℕ) : wt (A.pair B (·+·)) w N k = cf A ((k:ℝ)/N) * cf B ((k:ℝ)/N-u) := by
    simp only [wt,cf,cavg,pair,sum_product,card_product,Nat.cast_mul,w,chi]
    rw [div_mul_div_comm,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← phase_add,← phase_add,Nat.cast_add]
    congr 1
    ring
  simpa only [eq,norm_mul,mul_pow] using wt_parseval hw h hc

theorem block_near {H : ℕ} (hH : 0 < H) {t : ℝ} (ht : 32*|t| * H ≤ 1) :
    1 ≤ 2*‖cf (block H hH) t‖ := by
  have h : (block H hH).All (fun x => (x:ℝ) ≤ H) := by
    change ∀ i ∈ range H, (i:ℝ) ≤ H
    intro i hi
    exact_mod_cast (mem_range.mp hi).le
  have he := cf_diff h t 0
  rw [sub_zero,cf_zero] at he
  have ht' := norm_sub_norm_le (1:ℂ) (cf (block H hH) t)
  rw [norm_sub_rev,norm_one] at ht'
  linarith

theorem Spread.cap {A : Draw} {H : ℕ} (hH : 0 < H) {D : ℝ} (h : Spread A H D) :
    (A.pair (block H hH) (·+·)).Cap D := by
  intro x
  rw [atom,avg_pair]
  have pos : (0:ℝ) < H := by positivity
  apply le_trans _ ((div_le_iff₀ pos).mpr (h x))
  unfold avg
  rw [div_right_comm _ (A.s.card:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_div _ _ (H:ℝ)]
  apply sum_le_sum
  intro i hi
  change (∑ j ∈ range H, if A.f i + j = x then (1:ℝ) else 0)/(range H).card ≤ _
  rw [card_range]
  apply div_le_div_of_nonneg_right _ pos.le
  have eq (j : ℕ) : (if A.f i+j=x then (1:ℝ) else 0) =
      if j = x-A.f i then (if A.f i ≤ x then 1 else 0) else 0 := by
    split_ifs <;> first | rfl | omega
  simp_rw [eq]
  rw [sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> first | norm_num1;done | omega

theorem window_energy {N H : ℕ} {A : Draw} {D : ℝ} (hH : 0 < H)
    (h : A.All (fun x => x+H ≤ N)) (hs : Spread A H D)
    {s : Finset ℕ} (ss : s ⊆ range N) {u : ℝ}
    (hu : ∀ k ∈ s, 32*|((k:ℝ)/N)-u| * H ≤ 1) :
    ∑ k ∈ s, ‖cf A ((k:ℝ)/N)‖^2 ≤ 4*(N:ℝ)*D := by
  have fit : Fits (A.pair (block H hH) (·+·)) N := by
    apply all_pair
    intro i hi
    change ∀ j ∈ range H, A.f i + j < N
    intro j hj
    have hh : j < H := mem_range.mp hj
    change A.f i+j < N
    have := h i hi
    omega
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cf_energy_twist fit (hs.cap hH) u)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro k hk
  have hw := block_near hH (hu k hk)
  have he : (1:ℝ) ≤ 4*‖cf (block H hH) ((k:ℝ)/N-u)‖^2 := by nlinarith
  simpa only [mul_one,mul_left_comm] using
    mul_le_mul_of_nonneg_left he (sq_nonneg ‖cf A ((k:ℝ)/N)‖)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

noncomputable def bell (W x : ℝ) := 1 / (W + |x|)^2

noncomputable def climb (W x : ℝ) := x / (W + |x|)

theorem climb_le {W : ℝ} (p : 0 < W) (x : ℝ) : |climb W x| ≤ 1 := by
  rw [climb,abs_div,abs_of_pos (show 0 < W+|x| by positivity),div_le_iff₀ (by positivity),one_mul]
  linarith

theorem climb_diff {W h : ℝ} (p : 0 < W) (a : 0 ≤ h) (b : h ≤ W) (x : ℝ) :
    h*W*bell W x ≤ 2*(climb W (x+h)-climb W x) := by
  have ax := abs_nonneg x
  have d : x*|x+h| ≤ (x+h)*|x| := by
    rcases le_total 0 x with t|t
    · rw [abs_of_nonneg t,abs_of_nonneg (add_nonneg t a),mul_comm]
    rw [abs_of_nonpos t,mul_neg,mul_comm (x+h),← mul_neg]
    exact mul_le_mul_of_nonpos_left (neg_le_abs _) t
  have g : W+|x+h| ≤ 2*(W+|x|) := by linarith [abs_add_le x h,abs_of_nonneg a]
  have s : (x+h)*(W+|x|)-(W+|x+h|)*x ≥ h*W := by linarith only [d]
  unfold bell climb
  rw [div_sub_div _ _ (by positivity : W+|x+h| ≠ 0) (by positivity : W+|x| ≠ 0),
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ h*W*1*(2*(W+|x|)*(W+|x|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (by positivity)) (by positivity)
    _ = 2*(h*W)*(W+|x|)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)

theorem bell_grid {N : ℕ} {W Z : ℝ} (pw : 1 ≤ W) (pz : 0 < Z)
    (le : Z ≤ N) (u : ℝ) :
    ∑ k ∈ range N, bell W ((grid N k-u)*Z) ≤ 4*N/(W*Z) := by
  have np : (0:ℝ) < N := pz.trans_le le
  let h := Z/N
  have ph : 0 < h := by unfold h;positivity
  have wh : h ≤ W := ((div_le_one np).mpr le).trans pw
  have wp := zero_lt_one.trans_le pw
  let f (k : ℕ) := (grid N k-u)*Z
  have gap (k : ℕ) : f (k+1)=f k+h := by unfold f grid h;push_cast;ring
  have st (k : ℕ) : h*W*bell W (f k) ≤ 2*(climb W (f (k+1))-climb W (f k)) := by
    rw [gap]
    exact climb_diff wp ph.le wh _
  apply le_of_mul_le_mul_left _ (show 0 < h*W by positivity)
  rw [mul_sum]
  apply (sum_le_sum (fun i _ => st i)).trans
  rw [← mul_sum,sum_range_sub (fun i => climb W (f i))]
  have ub := (abs_le.mp (climb_le wp (f N))).2
  have lb := (abs_le.mp (climb_le wp (f 0))).1
  apply (show 2*(climb W (f N)-climb W (f 0)) ≤ 4 by linarith only [ub,lb]).trans_eq
  unfold h
  field_simp

theorem bell_out {x W : ℝ} (h : 1 ≤ W) (e : W ≤ |x|) :
    1/|x|^2 ≤ 4 * bell W x := by
  have p := zero_lt_one.trans_le h
  have a := p.trans_le e
  rw [bell,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show W+|x| ≤ 2*|x| by linarith) 2) (show (0:ℝ) ≤ 1 by norm_num)).trans_eq
  ring

theorem bell_in {x W : ℝ} (h : 1 ≤ W) (e : |x| ≤ W) :
    1 ≤ 4*W^2*bell W x := by
  have p := zero_lt_one.trans_le h
  rw [bell,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_one]
  apply (pow_le_pow_left₀ (by positivity) (show W+|x| ≤ 2*W by linarith) 2).trans_eq
  ring

def InArc (t X : ℝ) (T : ℕ) : Prop :=
  ∃ a q : ℕ, 0 < q ∧ q ≤ T ∧ a ≤ q ∧ q.Coprime a ∧ |t-a/(q:ℝ)| * X ≤ T

theorem bell_subset {N : ℕ} {W Z : ℝ} (pw : 1 ≤ W) (pz : 0 < Z)
    (le : Z ≤ N) (u : ℝ) {s : Finset ℕ} (ss : s ⊆ range N) :
    ∑ k ∈ s, bell W ((grid N k-u)*Z) ≤ 4*N/(W*Z) := by
  apply le_trans _ (bell_grid pw pz le u)
  exact sum_le_sum_of_subset_of_nonneg ss (by intros;unfold bell;positivity)

theorem qmass (T : ℕ) :
    ∑ i ∈ range T, (((i:ℝ)+1)+1)/((i:ℝ)+1)^3 ≤ 4 := by
  let g (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have b (q : ℝ) (h : 1 ≤ q) : (q+1)/q^3 ≤ 4*(1/q-1/(q+1)) := by
    have pq := zero_lt_one.trans_le h
    rw [div_sub_div _ _ pq.ne' (by positivity : q+1 ≠ 0),
      show 1*(q+1)-q*1=1 by ring]
    field_simp
    nlinarith
  have c (i : ℕ) : (((i:ℝ)+1)+1)/((i:ℝ)+1)^3 ≤ 4*(g i-g (i+1)) := by
    unfold g
    push_cast
    exact b _ (by simp)
  apply (sum_le_sum (s:=range T) (fun i _ => c i)).trans
  rw [← mul_sum,sum_range_sub' g]
  have z : g 0 = 1 := by simp [g]
  have nn : 0 ≤ g T := by unfold g;positivity
  linarith

theorem sum_cover {s t : Finset ℕ} {f : ℕ → ℝ} (pf : ∀ k, 0 ≤ f k)
    (v : ℕ → Finset ℕ) (h : ∀ k ∈ s, ∃ i ∈ t, k ∈ v i) :
    ∑ k ∈ s, f k ≤ ∑ i ∈ t, ∑ k ∈ v i, f k := by
  calc
    _ ≤ ∑ k ∈ s, ∑ i ∈ t, if k ∈ v i then f k else 0 := by
      refine sum_le_sum ?_
      intro k hk
      obtain ⟨i,hi,hm⟩ := h k hk
      apply le_trans _ (single_le_sum
        (f:=fun j => if k ∈ v j then f k else 0)
        (fun j _ => by split <;> simp [pf]) hi)
      simp [hm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro i hi
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.mp hk).2) (fun k _ _ => pf k)

theorem arc_total {N T : ℕ} {X B : ℝ} {s : Finset ℕ} {f : ℕ → ℝ}
    (pf : ∀ k, 0 ≤ f k) (pb : 0 ≤ B) (ss : s ⊆ range N)
    (hs : ∀ k ∈ s, InArc (grid N k) X T)
    (local_bound : ∀ q a : ℕ, 0 < q → q ≤ T → a ≤ q → q.Coprime a →
      ∀ r : Finset ℕ, r ⊆ range N → (∀ k ∈ r, Arc N T q a X k) →
        ∑ k ∈ r, f k ≤ B/(q:ℝ)^3) :
    ∑ k ∈ s, f k ≤ 4*B := by
  classical
  let v (i a : ℕ) := s.filter (Arc N T (i+1) a X)
  let u (i : ℕ) := s.filter (fun k => ∃ a ≤ i+1, Arc N T (i+1) a X k)
  have cover : ∀ k ∈ s, ∃ i ∈ range T, k ∈ u i := by
    intro k hk
    obtain ⟨a,q,hq,t,e,g,d⟩ := hs _ hk
    refine ⟨q-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hk,?_⟩⟩
    rw [Nat.sub_add_cancel hq]
    exact ⟨a,e,hq,t,e,g,d⟩
  apply (sum_cover pf u cover).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (qmass T) pb)
  rw [Finset.sum_mul]
  refine sum_le_sum ?_
  intro i hi
  have ht := mem_range.mp hi
  have c : ∀ k ∈ u i, ∃ a ∈ range (i+1+1), k ∈ v i a := by
    intro k hk
    obtain ⟨hk',a,ha,he⟩ := mem_filter.mp hk
    exact ⟨a,mem_range.mpr (by omega),mem_filter.mpr ⟨hk',he⟩⟩
  apply (sum_cover pf (v i) c).trans
  calc
    _ ≤ ∑ _a ∈ range (i+1+1), B/((i+1:ℕ):ℝ)^3 := by
      refine sum_le_sum ?_
      intro a ha
      rcases (v i a).eq_empty_or_nonempty with h|⟨k,hk⟩
      · rw [h,sum_empty]
        positivity
      obtain ⟨_,p,t,b,g,_⟩ := mem_filter.mp hk
      exact local_bound _ _ p t b g _ ((filter_subset _ _).trans ss) (fun _ l => (mem_filter.mp l).2)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast;ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Window (A : Draw) (N : ℕ) (Z W D : ℝ) : Prop :=
  ∀ (u : ℝ) (s : Finset ℕ), s ⊆ range N → (∀ k ∈ s, |grid N k-u| * Z ≤ W) →
    ∑ k ∈ s, (amp A N k)^2 ≤ (N:ℝ)*D/Z

theorem raw_window {A : Draw} {N : ℕ} {Z W D : ℝ} (h : Fits A N) (c : A.Cap (D/Z)) :
    Window A N Z W D := by
  intro u s ss _
  rw [mul_div_assoc]
  apply le_trans _ (cf_energy h c)
  exact sum_le_sum_of_subset_of_nonneg ss fun i _ _ => sq_nonneg _

theorem Window.lift {A : Draw} {N : ℕ} {Z Z' W D E : ℝ}
    (h : Window A N Z W D) (p : 0 < Z) (q : Z ≤ Z')
    (e : D*Z' ≤ E*Z) : Window A N Z' W E := by
  intro u s ss hs
  apply (h u s ss fun k hk =>
    (mul_le_mul_of_nonneg_left q (abs_nonneg _)).trans (hs k hk)).trans
  rw [div_le_div_iff₀ p (p.trans_le q),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem mix_bound {s : Finset ℕ} {f g : ℕ → ℝ} {a b c : ℝ}
    (h : ∑ i ∈ s, (f i)^2 ≤ a) (k : ∑ i ∈ s, (g i)^2 ≤ b)
    (hc : 0 ≤ c) (t : a*b ≤ c^2) : ∑ i ∈ s, f i*g i ≤ c := by
  have ha : 0 ≤ a := (sum_nonneg (fun i _ => sq_nonneg _)).trans h
  apply le_of_sq_le_sq _ hc
  exact (sum_mul_sq_le_sq_mul_sq s f g).trans
    ((mul_le_mul h k (sum_nonneg fun i _ => sq_nonneg _) ha).trans t)

theorem Window.mix {A B : Draw} {N : ℕ} {Z W D E C : ℝ}
    (a : Window A N Z W D) (b : Window B N Z W E) (pz : 0 < Z)
    (pc : 0 ≤ C) (de : D*E ≤ C^2) (u : ℝ) {s : Finset ℕ}
    (ss : s ⊆ range N) (h : ∀ k ∈ s, |grid N k-u| * Z ≤ W) :
    ∑ k ∈ s, amp A N k * amp B N k ≤ (N:ℝ)*C/Z := by
  apply mix_bound (a _ _ ss h) (b _ _ ss h) (by positivity)
  calc
    _ = ((N:ℝ)/Z)^2*(D*E) := by ring
    _ ≤ ((N:ℝ)/Z)^2*C^2 := mul_le_mul_of_nonneg_left de (sq_nonneg _)
    _ = _ := by ring

theorem local_window {A : Draw} {N Z H : ℕ} {W D : ℝ}
    (hz : 0 < Z) (hp : 0 < H) (fh : A.All (fun x => x+H ≤ N))
    (hd : Spread A H (D/Z)) (hw : 32*W*H ≤ Z) :
    Window A N Z W (4*D) := by
  intro u s ss hs
  have b (k : ℕ) (hk : k ∈ s) : 32*|grid N k-u| * H ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Z by positivity)
    calc
      _ = 32*(|grid N k-u| * Z)*H := by ring
      _ ≤ 32*W*H := by gcongr; exact hs k hk
      _ ≤ _ := hw.trans_eq (one_mul _).symm
  exact (window_energy hp fh hd ss b).trans_eq (by ring)

theorem width {P W Z : ℕ} (pw : 0 < W) (lw : 128*W ≤ P) (lz : 128*W ≤ Z) :
    ∃ H : ℕ, 0 < H ∧ 2*H ≤ Z ∧ Z ≤ 2*H*P ∧ 32*W*H ≤ Z := by
  let H := Z/(64*W)
  have p64 : 0 < 64*W := by positivity
  have hp : 0 < H := Nat.div_pos (by omega) p64
  have h : H*(64*W) ≤ Z := Nat.div_mul_le_self _ _
  have z : Z < (H+1)*(64*W) := Nat.lt_mul_div_succ _ p64 |>.trans_eq (mul_comm _ _)
  have m : H ≤ Z := (Nat.le_mul_of_pos_right H p64).trans h
  refine ⟨H,hp,?_,?_,?_⟩
  · have e := Nat.mul_le_mul_left H (show 2 ≤ 64*W by omega)
    rw [mul_comm 2]
    exact e.trans h
  · exact z.le.trans (Nat.mul_le_mul (by omega) (by omega))
  exact (Nat.mul_le_mul_right _ (show 32*W ≤ 64*W by omega)).trans (by rwa [mul_comm])

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
noncomputable def dev (N q a : ℕ) (Z : ℝ) (k : ℕ) :=
  |grid N k-a/(q:ℝ)| * Z

def Off (N T : ℕ) (X B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ s : Finset ℕ, s ⊆ range N → (∀ k ∈ s, ¬InArc (grid N k) X T) → ∑ k ∈ s, f k ≤ B

def Tail (N T : ℕ) (X Z W : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ q a k : ℕ, k < N → Arc N T q a X k → W < dev N q a Z k →
    f k ≤ 2/(q:ℝ)^3 * (1/(dev N q a Z k)^2)

theorem Off.down {N T : ℕ} {X B D : ℝ} {f g : ℕ → ℝ}
    (h : Off N T X B f) (e : B ≤ D) (h1 : ∀ k < N, g k ≤ f k) :
    Off N T X D g := by
  intro s ss hs
  exact (sum_le_sum fun k hk => h1 _ (mem_range.mp (ss hk))).trans ((h _ ss hs).trans e)

theorem Tail.down {N T : ℕ} {X Z W : ℝ} {f g : ℕ → ℝ}
    (h : Tail N T X Z W f) (h1 : ∀ k < N, g k ≤ f k) :
    Tail N T X Z W g := fun q a k hk c e => (h1 _ hk).trans (h q a k hk c e)

theorem Tail.start {N T : ℕ} {X Z W : ℝ} (h : Z ≤ X) (u : (T:ℝ) ≤ W) (f : ℕ → ℝ) :
    Tail N T X Z W f := by
  intro q a k _ c e
  exact (e.not_ge ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    (c.2.2.2.2.trans u))).elim

theorem Tail.sum {N T : ℕ} {X Z W : ℝ} {f : ℕ → ℝ} (h : Tail N T X Z W f)
    (pw : 1 ≤ W) (pz : 0 < Z) (le : Z ≤ N)
    {q a : ℕ} {s : Finset ℕ} (ss : s ⊆ range N)
    (hs : ∀ k ∈ s, Arc N T q a X k) (hh : ∀ k ∈ s, W < dev N q a Z k) :
    ∑ k ∈ s, f k ≤ 32*N/(W*Z)/(q:ℝ)^3 := by
  let u := (a:ℝ)/q
  have abs (k : ℕ) : |(grid N k-u)*Z| = dev N q a Z k := by
    rw [abs_mul,abs_of_pos pz];rfl
  calc
    _ ≤ ∑ k ∈ s, 2/(q:ℝ)^3 * (4*bell W ((grid N k-u)*Z)) := by
      refine sum_le_sum fun k hk => (h q a k (mem_range.mp (ss hk)) (hs _ hk) (hh _ hk)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← abs]
      exact bell_out pw (by rw [abs]; exact (hh _ hk).le)
    _ = 2/(q:ℝ)^3 * (4 * ∑ k ∈ s, bell W ((grid N k-u)*Z)) := by rw [← mul_sum,← mul_sum]
    _ ≤ 2/(q:ℝ)^3 * (4*(4*N/(W*Z))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (bell_subset pw pz le u ss) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem collect {N T : ℕ} {X Z W B C : ℝ} {f : ℕ → ℝ}
    (pf : ∀ k, 0 ≤ f k) (pc : 0 ≤ C) (pw : 1 ≤ W) (pz : 0 < Z) (le : Z ≤ N)
    (off : Off N T X B f) (tail : Tail N T X Z W f)
    (main : ∀ q a : ℕ, 0 < q → q ≤ T → a ≤ q → q.Coprime a →
      ∀ s : Finset ℕ, s ⊆ range N → (∀ k ∈ s, Arc N T q a X k) →
        (∀ k ∈ s, dev N q a Z k ≤ W) → ∑ k ∈ s, f k ≤ C/(q:ℝ)^3) :
    ∑ k ∈ range N, f k ≤ B + 4*(C+32*N/(W*Z)) := by
  classical
  have p := zero_lt_one.trans_le pw
  rw [← sum_filter_add_sum_filter_not (s:=range N) (fun k => InArc (grid N k) X T), add_comm]
  apply add_le_add (off _ (filter_subset _ _) fun k hk => (mem_filter.mp hk).2)
  apply arc_total pf (by positivity) (filter_subset _ _) (fun k hk => (mem_filter.mp hk).2)
  intro q a pq qt aq co s ss hs
  rw [add_div,← sum_filter_add_sum_filter_not (s:=s) (fun k => dev N q a Z k ≤ W)]
  exact add_le_add (main _ _ pq qt aq co _ ((filter_subset _ _).trans ss)
    (fun k hk => hs _ (mem_filter.mp hk).1) (fun k hk => (mem_filter.mp hk).2))
    (tail.sum pw pz le ((filter_subset _ _).trans ss)
      (fun k hk => hs _ (mem_filter.mp hk).1)
      (fun k hk => lt_of_not_ge (mem_filter.mp hk).2))

theorem Fits.cap {A : Draw} {N : ℕ} {D : ℝ} (h : Fits A N)
    (np : 0 < N) (pd : 0 ≤ D)
    (hs : ∑ k ∈ range N, amp A N k ≤ (N:ℝ)*D) : A.Cap D := by
  intro j
  by_cases hj : j < N
  · exact le_of_mul_le_mul_left ((point_bound h hj).trans hs)
      (show (0:ℝ) < N by positivity)
  apply le_trans _ pd
  apply avg_le
  intro i hi
  rw [if_neg (fun e : A.f i = j => hj (e ▸ h i hi))]

theorem local_cap {A B S : Draw} {N T : ℕ} {X Z W D E C : ℝ}
    (np : 0 < N) (hz : 0 < Z) (hw : 1 ≤ W) (hc : 1 ≤ C)
    (le : Z ≤ N) (fit : Fits S N)
    (da : Window A N Z W D) (db : Window B N Z W E) (de : D*E ≤ C^2)
    (off : Off N T X (N/Z) (amp S N)) (tail : Tail N T X Z W (amp S N))
    (major : ∀ q a k, k < N → Arc N T q a X k →
      amp S N k ≤ 2/(q:ℝ)^3 * (amp A N k * amp B N k)) :
    S.Cap (200*C/Z) := by
  have pc : 0 < C := zero_lt_one.trans_le hc
  have pw : 0 < W := zero_lt_one.trans_le hw
  apply fit.cap np (by positivity)
  have z : 0 ≤ 2*N*C/Z := by positivity
  apply le_trans (collect (amp_nn S N) z hw hz le off tail ?_)
  · have e : (N:ℝ)/Z ≤ N*C/Z := by gcongr;exact le_mul_of_one_le_right (by positivity) hc
    have e' : 32*(N:ℝ)/(W*Z) ≤ 32*(N:ℝ)/Z := by
      exact div_le_div_of_nonneg_left (by positivity) hz (le_mul_of_one_le_left hz.le hw)
    have nn : 0 ≤ (N:ℝ)/Z := by positivity
    simp only [div_eq_mul_inv] at e e' nn ⊢
    linarith only [e,e',nn]
  intro q a pq _ _ _ s ss hs h
  calc
    _ ≤ ∑ k ∈ s, 2/(q:ℝ)^3*(amp A N k * amp B N k) :=
      sum_le_sum fun k hk => major q a k (mem_range.mp (ss hk)) (hs k hk)
    _ = 2/(q:ℝ)^3 * ∑ k ∈ s, amp A N k * amp B N k := (mul_sum _ _ _).symm
    _ ≤ 2/(q:ℝ)^3 * ((N:ℝ)*C/Z) :=
      mul_le_mul_of_nonneg_left (da.mix db hz pc.le de _ ss h) (by positivity)
    _ = _ := by ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
noncomputable def slab {n : ℕ} (hn : 0 < n) (d t : ℕ) :=
  (block n hn).map (fun i => t+d*i)

theorem slab_range {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (slab hn d t).All (fun x => t ≤ x ∧ x < t+d*n) := by
  change ∀ i ∈ range n, t ≤ t+d*i ∧ t+d*i < t+d*n
  intro i hi
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd) _⟩

theorem slab_atom {n : ℕ} (hn : 0 < n) (t j : ℕ) :
    (slab hn 1 t).atom j = if t ≤ j ∧ j < t+n then 1/(n:ℝ) else 0 := by
  change (block n hn).avg (fun i => if t+1*i=j then 1 else 0) = _
  by_cases h : t ≤ j
  · have e : (block n hn).avg (fun i => if t+1*i=j then 1 else 0) = (block n hn).atom (j-t) :=
      avg_eq fun i hi => by simp only [one_mul];split <;> split <;> first | rfl | omega
    rw [e,block,atom_unif]
    simp only [mem_range,card_range,show j-t<n ↔ t ≤ j ∧ j < t+n by omega]
  rw [if_neg (by omega : ¬(t ≤ j ∧ j < t+n))]
  exact (avg_eq (A:=block n hn) (h:=fun _ => 0)
    (fun i hi => if_neg (by omega))).trans (avg_const _ _)

theorem slab_spread {n d H X : ℕ} (hn : 0 < n) (hd : 0 < d) (t : ℕ)
    (hx : 0 < X) (h : X ≤ d*n) (dh : d ≤ H) :
    Spread (slab hn d t) H (2/X) := by
  intro x
  let s := (range n).filter (fun i => t+d*i ≤ x ∧ x < t+d*i+H)
  let m := (x-t)/d
  have sub : s ⊆ Icc (m-H/d) m := by
    intro i hi
    obtain ⟨_,lo,up⟩ := mem_filter.mp hi
    have im : i ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
    have gap : m-i ≤ H/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.sub_mul,mul_comm i d]
      have mm : m*d ≤ x-t := Nat.div_mul_le_self _ _
      omega
    exact mem_Icc.mpr ⟨by omega,im⟩
  have count : s.card ≤ H/d+1 := by
    have b := card_le_card sub
    rw [Nat.card_Icc] at b
    have e (u v : ℕ) : u+1-(u-v) ≤ v+1 := by omega
    exact b.trans (e m (H/d))
  have c : s.card*d ≤ 2*H := by
    apply (Nat.mul_le_mul_right _ count).trans
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self H d
    omega
  change (∑ i ∈ range n, if t+d*i ≤ x ∧ x < t+d*i+H then (1:ℝ) else 0) /
    ((range n).card:ℝ) ≤ _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_range,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have b : s.card*X ≤ 2*H*n := (Nat.mul_le_mul_left _ h).trans (by
    rw [← mul_assoc];exact Nat.mul_le_mul_right _ c)
  exact_mod_cast b

noncomputable def twice (A : Draw) := A.pair A (·+·)

theorem twice_atom (A : Draw) (j : ℕ) :
    (twice A).atom j = A.avg (fun x => if x ≤ j then A.atom (j-x) else 0) := by
  rw [twice,atom,avg_pair]
  apply avg_eq
  intro i hi
  split
  · next h =>
    apply avg_eq
    intro k hk
    simp only [show A.f i+A.f k=j ↔ A.f k=j-A.f i by omega]
  · next h =>
    apply Eq.trans _ (A.avg_const 0)
    exact avg_eq fun k _ => if_neg (by omega)

theorem twice_cap {A : Draw} {c : ℝ} (h : A.Cap c) : (twice A).Cap c := by
  intro j
  rw [twice_atom]
  apply avg_le
  intro i hi
  split
  · exact h _
  · exact (A.atom_nonneg 0).trans (h 0)

theorem triangle {X n t j : ℕ} (hx : 100 ≤ X) (hn : 0 < n) (lo : X ≤ n)
    (up : n ≤ 768*X) (st : 64*t ≤ X) (lj : X ≤ 4*j) (uj : 32*j ≤ 33*X) :
    1/(100000000*(X:ℝ)) ≤ (twice (slab hn 1 t)).atom j := by
  let S := slab hn 1 t
  have xp : 0 < X := by omega
  let v := Icc (X/16) (X/8)
  have nv : X ≤ 16*v.card := by unfold v;rw [Nat.card_Icc];omega
  have sub : v ⊆ range n := fun i h => mem_range.mpr (by have := (mem_Icc.mp h).2;omega)
  let weight (i : ℕ) := if t+i ≤ j then S.atom (j-(t+i)) else 0
  have val : ∀ i ∈ v, weight i = 1/(n:ℝ) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    unfold weight S
    rw [if_pos (by omega),slab_atom,if_pos (by omega)]
  rw [twice_atom]
  change 1/(100000000*(X:ℝ)) ≤
    (∑ i ∈ range n, if t+1*i ≤ j then S.atom (j-(t+1*i)) else 0) / ((range n).card:ℝ)
  simp only [one_mul,card_range]
  have y : n*n ≤ 100000000*X*v.card := by
    calc
      _ ≤ (768*X)*(768*(16*v.card)) :=
        Nat.mul_le_mul up (up.trans (Nat.mul_le_mul_left _ nv))
      _ = 9437184*X*v.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  calc
    _ ≤ (∑ _i ∈ v, (1:ℝ)/n)/n := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (v.card:ℝ)]
      exact_mod_cast y
    _ = (∑ i ∈ v, weight i)/n := by rw [sum_congr rfl (fun i hi => (val i hi).symm)]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => by unfold weight;split;exact atom_nonneg _ _;exact le_rfl)) (by positivity)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped ComplexConjugate
theorem tile (n d : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range n, ∑ j ∈ range d, f (d*i+j)) = ∑ k ∈ range (d*n), f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

theorem tile_cf {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (b : ℕ) (t : ℝ) :
    cf (slab (Nat.mul_pos hd hn) 1 b) t = cf (slab hn d b) t * cf (block d hd) t := by
  rw [← cf_add,cf,cf,cavg_pair]
  change (∑ i ∈ range (d*n),phase (t*((b+1*i:ℕ):ℝ)))/((range (d*n)).card:ℂ) =
    (∑ i ∈ range n,(∑ j ∈ range d,phase (t*((b+d*i+j:ℕ):ℝ)))/((range d).card:ℂ))/((range n).card:ℂ)
  simp only [card_range,one_mul,add_assoc,← sum_div,Nat.cast_mul,div_div]
  rw [tile n d (fun k => phase (t*((b+k:ℕ):ℝ)))]

noncomputable def edge (t : ℝ) := min t (1-t)

theorem edge_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ edge t ∧ 2*edge t ≤ 1 := by
  unfold edge
  constructor
  · exact le_min ht (by linarith)
  linarith [min_le_left t (1-t),min_le_right t (1-t)]

theorem edge_cf (A : Draw) (t : ℝ) : ‖cf A t‖ = ‖cf A (edge t)‖ := by
  rcases le_total t (1-t) with h|h
  · rw [edge,min_eq_left h]
  rw [edge,min_eq_right h,cf_mirror,Complex.norm_conj]

theorem edge_diff (A B : Draw) (t : ℝ) :
    ‖cf A t-cf B t‖ = ‖cf A (edge t)-cf B (edge t)‖ := by
  rcases le_total t (1-t) with h|h
  · rw [edge,min_eq_left h]
  rw [edge,min_eq_right h,cf_mirror,cf_mirror,← map_sub,Complex.norm_conj]

theorem slab_decay {n : ℕ} (hn : 0 < n) (b : ℕ) {t : ℝ} (ht : 0 < t) (hu : 2*t ≤ 1) :
    ‖cf (slab hn 1 b) t‖ * (t*n) ≤ 2 := by
  change ‖(∑ i ∈ range n, phase (t*((b+1*i:ℕ):ℝ))) / ((range n).card:ℂ)‖ * (t*n) ≤ 2
  simp only [one_mul,Nat.cast_add,mul_add,mul_comm t (_:ℝ),card_range,norm_div,Complex.norm_natCast]
  have n0 : (n:ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,div_mul_cancel₀ _ n0]
  simpa only [add_mul] using phase_geometric ht hu n (b*t)

theorem slab_close {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (b : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cf (slab hn d b) t - cf (slab (Nat.mul_pos hd hn) 1 b) t‖ ≤ 16*t*d := by
  have hb : (block d hd).All (fun i => (i:ℝ) ≤ d) := by
    change ∀ i ∈ range d, (i:ℝ) ≤ d
    exact fun i hi => by exact_mod_cast (mem_range.mp hi).le
  have e := cf_diff hb t 0
  rw [sub_zero,abs_of_nonneg ht,cf_zero,norm_sub_rev] at e
  rw [tile_cf hn hd,← mul_one (cf (slab hn d b) t)]
  rw [mul_assoc (cf (slab hn d b) t) 1,one_mul,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cf_le _ _)).trans e

theorem twice_cf (A : Draw) (t : ℝ) : cf (twice A) t = (cf A t)^2 := by
  rw [twice,cf_add,sq]

theorem twice_close (A B : Draw) (t : ℝ) :
    ‖cf (twice A) t-cf (twice B) t‖ ≤ 2*‖cf A t-cf B t‖ := by
  rw [twice_cf,twice_cf,sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans ((add_le_add (cf_le A t) (cf_le B t)).trans_eq (by norm_num)))
    (norm_nonneg _)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped ComplexConjugate
def Below (A : Draw) (b : ℕ) : Prop := A.All (fun x => x < b)

theorem under {n d b : ℕ} (hn : 0 < n) (hd : 0 < d) {A : Draw} (ha : Below A b) :
    A.All (fun x => (twice (slab hn d b)).All (fun y => x ≤ y)) := by
  intro i hi
  apply all_pair
  intro j hj k hk
  exact (ha i hi).le.trans (((slab_range hn hd b) _ hj).1.trans (Nat.le_add_right _ _))

theorem jump_atom {A S : Draw} (h : A.All (fun x => S.All (fun y => x ≤ y))) (j : ℕ) :
    (jump A S).atom j = A.avg (fun x => S.atom (j+x)) := by
  rw [jump,atom,avg_pair]
  apply avg_eq
  intro i hi
  apply avg_eq
  intro k hk
  have := h i hi k hk
  simp only [show S.f k-A.f i=j ↔ S.f k=j+A.f i by omega]

theorem jump_amp {A B : Draw} {N k : ℕ} (h : A.All (fun x => B.All (fun y => x ≤ y))) :
    amp (jump A B) N k = amp A N k * amp B N k := by
  rw [amp,jump,cf_reflect h,norm_mul,Complex.norm_conj];rfl

theorem twice_amp (A : Draw) (N k : ℕ) : amp (twice A) N k = amp A N k ^ 2 := by
  rw [amp,twice_cf,norm_pow];rfl

noncomputable def lastDraw (A : Draw) {n : ℕ} (hn : 0 < n) (d b : ℕ) :=
  jump A (twice (slab hn d b))

theorem fits_last {X N b n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : d*n ≤ 768*X)
    (st : 64*b ≤ X) (grid' : 4096*X ≤ N) (A : Draw) :
    Fits (lastDraw A hn d b) N := by
  have := Nat.mul_pos hd hn
  unfold Fits lastDraw jump twice
  apply all_pair
  intro i hi
  apply all_pair
  intro j hj k hk
  have a := (slab_range hn hd b j hj).2
  have c := (slab_range hn hd b k hk).2
  omega

theorem tiled_low {X n b j : ℕ} (hx : 100 ≤ X) (hn : 0 < n) (lo : X ≤ n)
    (up : n ≤ 768*X) (st : 64*b ≤ X) (lj : X ≤ 4*j) (uj : j ≤ X)
    {A : Draw} (ha : Below A b) :
    1/(100000000*(X:ℝ)) ≤ (lastDraw A hn 1 b).atom j := by
  rw [lastDraw,jump_atom (under hn (by decide : 0 < 1) ha)]
  apply le_avg
  intro i hi
  have := ha i hi
  exact triangle hx hn lo up st (by omega) (by omega)

theorem tiled_high {X n b : ℕ} (hn : 0 < n) (hx : 0 < X) (lo : X ≤ n)
    {A : Draw} (ha : Below A b) :
    (lastDraw A hn 1 b).Cap (1/X) := by
  apply Cap.difference _ (under hn (by decide : 0 < 1) ha)
  apply twice_cap
  intro j
  rw [slab_atom]
  split
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo)
  · positivity

theorem tile_close {A : Draw} {n d b : ℕ} (hn : 0 < n) (hd : 0 < d) (ha : Below A b)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖cf (lastDraw A hn d b) t - cf (lastDraw A (Nat.mul_pos hd hn) 1 b) t‖ ≤ 32*edge t*d := by
  rw [edge_diff,lastDraw,lastDraw,jump,jump,cf_reflect (under hn hd ha),
    cf_reflect (under (Nat.mul_pos hd hn) (by decide : 0 < 1) ha),
    ← mul_sub,norm_mul,Complex.norm_conj]
  apply (mul_le_of_le_one_left (norm_nonneg _) (cf_le _ _)).trans
  apply (twice_close _ _ _).trans
  exact (mul_le_mul_of_nonneg_left (slab_close hn hd b (edge_bounds ht hu).1)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem tile_decay {A : Draw} {n X b : ℕ} (hn : 0 < n) (ha : Below A b)
    (hx : 0 < X) (lo : X ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : 0 < edge t) :
    ‖cf (lastDraw A hn 1 b) t‖ ≤ 4 * (1 / (edge t * X)^2) := by
  rw [edge_cf,lastDraw,jump,cf_reflect (under hn (by decide : 0 < 1) ha),twice_cf,
    norm_mul,norm_pow,Complex.norm_conj]
  apply (mul_le_of_le_one_left (sq_nonneg _) (cf_le _ _)).trans
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← mul_pow,mul_one]
  have c := slab_decay hn b he (edge_bounds ht hu).2
  have l : edge t*X ≤ edge t*n := mul_le_mul_of_nonneg_left (by exact_mod_cast lo) he.le
  exact (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans c) 2).trans_eq (by norm_num)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem time_grid {N k : ℕ} (h : k < N) : 0 ≤ grid N k ∧ grid N k ≤ 1 := by
  have p : 0 < N := by omega
  unfold grid
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast h.le)⟩

theorem edge_sum {N : ℕ} {V X : ℝ} (v : 1 ≤ V) (px : 0 < X) (le : X ≤ N) :
    ∑ k ∈ range N, bell V (edge (grid N k)*X) ≤ 8*N/(V*X) := by
  have a (t : ℝ) : bell V (edge t*X) ≤ bell V ((t-0)*X)+bell V ((t-1)*X) := by
    rcases le_total t (1-t) with h|h
    · rw [edge,min_eq_left h,sub_zero]
      exact le_add_of_nonneg_right (by unfold bell;positivity)
    rw [edge,min_eq_right h,show 1-t= -(t-1) by ring,neg_mul]
    have eq (y : ℝ) : bell V (-y) = bell V y := by rw [bell,abs_neg];rfl
    rw [eq]
    exact le_add_of_nonneg_left (by unfold bell;positivity)
  apply (sum_le_sum (fun k _ => a (grid N k))).trans
  rw [sum_add_distrib]
  exact (add_le_add (bell_grid v px le 0) (bell_grid v px le 1)).trans_eq (by ring)

theorem close_num {V X J n d t : ℝ} (v : 1 ≤ V) (px : 0 < X)
    (pj : 0 < J) (nn : 0 < n) (pt : 0 ≤ t) (pd : 0 < d)
    (h : J*V^2 ≤ n) (e : d*n ≤ 768*X) (c : t*X ≤ V) :
    32*t*d ≤ 100000*V/J * bell V (t*X) := by
  have pv := zero_lt_one.trans_le v
  have x : 32*t*d ≤ 25000/(J*V) := by
    apply le_of_mul_le_mul_right _ px
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ pv
    calc
      _ = 32*(t*X)*(d*(J*V^2)) := by ring
      _ ≤ 32*V*(768*X) := mul_le_mul (by gcongr) ((mul_le_mul_of_nonneg_left h pd.le).trans e)
        (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  apply x.trans
  have a := bell_in v (by rw [abs_of_nonneg (mul_nonneg pt px.le)];exact c : |t*X| ≤ V)
  calc
    _ = 25000/(J*V)*1 := (mul_one _).symm
    _ ≤ 25000/(J*V)*(4*V^2*bell V (t*X)) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by field_simp;ring

noncomputable def outside (N : ℕ) (X V : ℝ) (A : Draw) (k : ℕ) :=
  if V < edge (grid N k)*X then amp A N k else 0

theorem outside_nn (N : ℕ) (X V : ℝ) (A : Draw) (k : ℕ) :
    0 ≤ outside N X V A k := by unfold outside;split;exact amp_nn _ _ _;exact le_rfl

theorem outside_le (N : ℕ) (X V : ℝ) (A : Draw) (k : ℕ) :
    outside N X V A k ≤ amp A N k := by unfold outside;split;exact le_rfl;exact amp_nn _ _ _

theorem tile_error {N X n d b k : ℕ} {V J : ℝ}
    (hn : 0 < n) (hd : 0 < d) {A : Draw} (ha : Below A b) (hx : 0 < X)
    (lo : X ≤ d*n) (up : d*n ≤ 768*X) (hv : 1 ≤ V) (pj : 0 < J)
    (jv : J ≤ V) (h : J*V^2 ≤ n) (hk : k < N) :
    ‖cf (lastDraw A hn d b) (grid N k) -
      cf (lastDraw A (Nat.mul_pos hd hn) 1 b) (grid N k)‖ ≤
    outside N X V (lastDraw A hn d b) k +
      100000*V/J * bell V (edge (grid N k)*X) := by
  obtain ⟨ht,hu⟩ := time_grid hk
  have et := (edge_bounds ht hu).1
  have pv := zero_lt_one.trans_le hv
  unfold outside
  split
  · next c =>
    have ge : 0 < edge (grid N k) := pos_of_mul_pos_left (pv.trans c) (by positivity)
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    apply (tile_decay (Nat.mul_pos hd hn) ha hx lo ht hu ge).trans
    have e := bell_out hv (show V ≤ |edge (grid N k)*X| by
      rw [abs_of_nonneg (by positivity : 0 ≤ edge (grid N k) * (X:ℝ))];exact c.le)
    rw [abs_of_nonneg (by positivity : 0 ≤ edge (grid N k) * (X:ℝ))] at e
    apply (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ pj).mpr (by linarith))
      (by unfold bell;positivity)
  · next c =>
    rw [zero_add]
    exact (tile_close hn hd ha ht hu).trans
      (close_num hv (by positivity) pj (by positivity) et (by positivity) h
        (by exact_mod_cast up) (le_of_not_gt c))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem slab_window {N X n d b : ℕ} {V : ℝ}
    (hn : 0 < n) (hd : 0 < d) (px : 0 < X) (lo : X ≤ d*n) (up : d*n ≤ 768*X)
    (st : 64*b ≤ X) (gn : 4096*X ≤ N) (e : 32*V*d ≤ X) :
    Window (slab hn d b) N X V 8 := by
  have a : d ≤ d*n := Nat.le_mul_of_pos_right _ hn
  have t : (slab hn d b).All (fun x => x+d ≤ N) := by
    intro i hi
    have y := (slab_range hn hd b i hi).2
    omega
  exact (by simpa only [show (4:ℝ)*2=8 by norm_num] using local_window px hd t (slab_spread hn hd b px lo le_rfl) e :
    Window (slab hn d b) N X V 8)

theorem edge_of_one {a : ℕ} (ha : a ≤ 1) (t : ℝ) : edge t ≤ |t-a/(1:ℕ)| := by
  rcases Nat.eq_zero_or_pos a with e|e
  · subst a
    simpa [edge] using (min_le_left t (1-t)).trans (le_abs_self t)
  rw [show a=1 by omega,Nat.cast_one,div_one]
  exact (min_le_right t (1-t)).trans (by rw [abs_sub_comm];exact le_abs_self _)

theorem sum_outside {N T X n d b : ℕ} {V J : ℝ} {A : Draw}
    (hn : 0 < n) (hd : 0 < d) (ha : Below A b) (px : 0 < X)
    (gn : X ≤ N) (pv : 1 ≤ V) (pj : 0 < J)
    (sw : Window (slab hn d b) N X V 8) (ma : Major N T X J A)
    (off : Off N T X (N/J/X) (amp A N)) (tail : Tail N T X X V (amp A N)) :
    ∑ k ∈ range N, outside N X V (lastDraw A hn d b) k ≤
      (N:ℝ)/J/X + 4*(16*N/J/X+32*N/(V*X)) := by
  let S := slab hn d b
  let L := lastDraw A hn d b
  have step (k : ℕ) : outside N X V L k ≤ amp A N k * (amp S N k)^2 := by
    apply (outside_le _ _ _ _ _).trans
    unfold L lastDraw
    rw [jump_amp (under hn hd ha),twice_amp]
  have sub (k : ℕ) (_ : k < N) : outside N X V L k ≤ amp A N k :=
    (step k).trans (mul_le_of_le_one_right (amp_nn _ _ _)
      (pow_le_one₀ (amp_nn _ _ _) (amp_le _ _ _)))
  apply collect (outside_nn _ _ _ _) (by positivity) pv (by positivity)
    (by exact_mod_cast gn) (off.down le_rfl sub) (tail.down sub)
  intro q a pq tq aq cq s ss hs hw
  rcases eq_or_lt_of_le (show 1 ≤ q from pq) with e|e
  · subst q
    have z (k : ℕ) (hk : k ∈ s) : outside N X V L k = 0 := by
      have h := (mul_le_mul_of_nonneg_right (edge_of_one aq (grid N k))
        (show 0 ≤ (X:ℝ) by positivity)).trans (hw k hk)
      exact if_neg h.not_gt
    rw [sum_eq_zero z]
    positivity
  calc
    _ ≤ ∑ k ∈ s, 2/J/(q:ℝ)^3*(amp S N k)^2 := by
      refine sum_le_sum fun k hk => (step k).trans ?_
      exact mul_le_mul_of_nonneg_right ((ma q a k (mem_range.mp (ss hk)) (hs _ hk)).2 e)
        (sq_nonneg _)
    _ = 2/J/(q:ℝ)^3 * ∑ k ∈ s, (amp S N k)^2 := (mul_sum _ _ _).symm
    _ ≤ 2/J/(q:ℝ)^3 * (N*8/X) :=
      mul_le_mul_of_nonneg_left (sw ((a:ℝ)/q) _ ss hw) (by positivity)
    _ = _ := by ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem error_total {N X V J : ℝ} (np : 0 ≤ N) (px : 0 < X)
    (big : 1000000000000000 ≤ J) (jv : J ≤ V) :
    N/J/X+4*(16*N/J/X+32*N/(V*X))+100000*V/J*(8*N/(V*X))
      ≤ N*(1/(200000000*X)) := by
  have pj : 0 < J := by linarith
  have pv : 0 < V := pj.trans_le jv
  have a : 32*N/(V*X) ≤ 32*N/(J*X) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  calc
    _ ≤ N/J/X+4*(16*N/J/X+32*N/(J*X))+100000*V/J*(8*N/(V*X)) := by gcongr
    _ = 800193*N/(J*X) := by field_simp;ring
    _ ≤ _ := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_left (show 800193*200000000 ≤ J by linarith)
        (show 0 ≤ N*X by positivity)
      linarith only [h]

theorem finish_tile {N T X n d b : ℕ} {V J : ℝ} {A : Draw}
    (hn : 0 < n) (hd : 0 < d) (ha : Below A b) (hx : 100 ≤ X)
    (lo : X ≤ d*n) (up : d*n ≤ 768*X) (st : 64*b ≤ X) (gn : 4096*X ≤ N)
    (big : 1000000000000000 ≤ J) (jv : J ≤ V) (h : J*V^2 ≤ n) (e : 32*V*d ≤ X)
    (ma : Major N T X J A) (off : Off N T X (N/J/X) (amp A N))
    (tail : Tail N T X X V (amp A N)) :
    FinalMass (lastDraw A hn d b) X := by
  let S := lastDraw A hn d b
  let B := lastDraw A (Nat.mul_pos hd hn) 1 b
  have le : X ≤ N := by omega
  have xp : 0 < X := by omega
  have px : 0 < (X:ℝ) := by positivity
  have np : 0 < N := by omega
  have pn : 0 < (N:ℝ) := by positivity
  have pj : 0 < J := by linarith
  have pv : 1 ≤ V := by linarith
  have hv : 0 < V := pj.trans_le jv
  have sf : Fits S N := fits_last hn hd up st gn A
  have bf : Fits B N := fits_last (Nat.mul_pos hd hn) (by decide : 0 < 1)
    (by simpa using up) st gn A
  let eta := 1 / (200000000 * (X:ℝ))
  have c (j : ℕ) (hj : j < N) : |S.atom j-B.atom j| ≤ eta := by
    apply le_of_mul_le_mul_left _ pn
    apply (compare_points sf bf hj).trans
    apply (sum_le_sum (s:=range N) (fun k hk =>
      tile_error hn hd ha xp lo up pv pj jv h (mem_range.mp hk))).trans
    rw [sum_add_distrib,← mul_sum]
    apply le_trans _ (error_total pn.le px big jv)
    exact add_le_add
      (sum_outside hn hd ha xp le pv pj (slab_window hn hd xp lo up st gn e) ma off tail)
      (mul_le_mul_of_nonneg_left (edge_sum pv px (by exact_mod_cast le)) (by positivity))
  constructor
  · intro j
    by_cases lt : j < N
    · have g : B.atom j ≤ 1/X := tiled_high (Nat.mul_pos hd hn) xp lo ha j
      have a := (abs_le.mp (c j lt)).2
      have ds : eta ≤ 1/X := one_div_le_one_div_of_le px (by linarith)
      change S.atom j ≤ _
      rw [show (2:ℝ)/X=1/X+1/X by ring]
      linarith only [g,a,ds]
    apply le_trans _ (by positivity : (0:ℝ) ≤ 2/X)
    apply avg_le
    intro i hi
    rw [if_neg (fun eq : S.f i = j => lt (eq ▸ sf i hi))]
  intro j lj uj
  have g : 1/(100000000*(X:ℝ)) ≤ B.atom j :=
    tiled_low hx (Nat.mul_pos hd hn) lo up st lj uj ha
  have a := (abs_le.mp (c j (by omega))).1
  have h2 : 1/(100000000*(X:ℝ)) = 2*eta := by unfold eta;ring
  change eta ≤ S.atom j
  linarith only [g,a,h2]

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Endpoint (X n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ X ≤ d*n ∧ d*n ≤ 768*X ∧
    ∀ v : ℕ, 0 < v → v ≤ 3*n → Cube (sopf (d*v))

theorem endpoint {X n : ℕ} (hn : 0 < n) (le : n ≤ X)
    (d : ℕ) (lo : X/n+1 ≤ d) (hi : d ≤ 384*(X/n+1))
    (ok : ∀ v : ℕ, 0 < v → v ≤ 3*n → Cube (sopf (d*v))) :
    Endpoint X n := by
  refine ⟨d,(Nat.zero_lt_succ _).trans_le lo,?_,?_,ok⟩
  · have b := Nat.mod_add_div X n
    have r := Nat.mod_lt X hn
    apply le_trans _ (Nat.mul_le_mul_right _ lo)
    rw [mul_comm, mul_add,mul_one]
    omega
  apply (Nat.mul_le_mul_right _ hi).trans
  rw [mul_assoc,add_mul,one_mul]
  have := Nat.div_mul_le_self X n
  omega

theorem last_legal {A : Draw} {b H n d : ℕ} (ha : Live A b)
    (hp : 0 < H) (hn : 0 < n) (eq : n = 1000000*H) (hb : b < d*H)
    (ok : ∀ v : ℕ, 0 < v → v ≤ 3*n → Cube (sopf (d*v))) :
    Legal A (twice (slab hn d (d*H))) b := by
  intro i hi
  obtain ⟨z,b0⟩ := ha i hi
  refine ⟨z,b0,all_pair ?_⟩
  change ∀ u ∈ range n, ∀ v ∈ range n, A.f i < d*H+d*u+(d*H+d*v) ∧
    Cube (sopf (d*H+d*u+(d*H+d*v)))
  intro u hu v hv
  have := mem_range.mp hu
  have := mem_range.mp hv
  refine ⟨by omega,?_⟩
  rw [← mul_add,← mul_add,← mul_add]
  exact ok _ (by omega) (by omega)

theorem last_sample {N T X J V b H n : ℕ} {A : Draw} (ha : Live A b)
    (hp : 0 < H) (eq : n = 1000000*H) (p : Endpoint X n)
    (hx : 100 ≤ X) (hb : 1000000*b < X) (gn : 4096*X ≤ N)
    (big : 1000000000000000 ≤ J) (jv : J ≤ V) (h : J*V^2 ≤ n)
    (ma : Major N T X J A) (off : Off N T X ((N:ℝ)/J/X) (amp A N))
    (tail : Tail N T X X V (amp A N)) :
    ∃ S : Draw, Legal A S b ∧ FinalMass (jump A S) X := by
  obtain ⟨d,hd,lo,up,ok⟩ := p
  have hn : 0 < n := by omega
  have hn' : d*n = 1000000*(d*H) := by rw [eq];ring
  have bl : b < d*H := by omega
  have st : 64*(d*H) ≤ X := by omega
  have under' : Below A (d*H) := fun i hi => (ha i hi).2.trans_lt bl
  have e : 32*V*d ≤ X := by
    have v : V ≤ V^2 := Nat.le_self_pow (by decide) _
    have m : (768*32)*V ≤ n := (Nat.mul_le_mul (show 768*32 ≤ J by omega) v).trans h
    have m' : 768*(32*V*d) ≤ 768*X := by
      rw [← mul_assoc,← mul_assoc]
      exact (Nat.mul_le_mul_right _ m).trans ((mul_comm n d).trans_le up)
    omega
  exact ⟨_,last_legal ha hp hn eq bl ok,finish_tile hn hd under' hx lo up st gn
    (by exact_mod_cast big) (by exact_mod_cast jv) (by exact_mod_cast h) (by exact_mod_cast e)
    ma off tail⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def SplitSample (S : Draw) (P W : ℕ) : Prop :=
  Sample S W 384 ∧ S.Cap ((P:ℝ)^21/W) ∧
  ∃ (A B : Draw) (M N F : ℕ), S = (A.pair B (·*·)).map (F*·) ∧
    0 < F ∧ F ≤ P^22 ∧ W ≤ F*(M*N) ∧ (P^50000)^2 ≤ N ∧ 16*P^50000*N < M ∧
    A.All (fun x => x ≤ 2*M) ∧ B.All (fun y => y ≤ 2*N) ∧
    A.Cap ((P:ℝ)^10000/M) ∧ B.Cap ((P:ℝ)^10000/N)

theorem Big.cap {A : Draw} {U : Finset ℕ} {P d M t : ℕ} (b : Big A U P d M t)
    (pp : 0 < P) : A.Cap ((P:ℝ)^10000/M) := by
  intro i
  have pm := b.1.1
  apply (b.2.2.2.1 i).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have le : P^2*M ≤ P^10000*P^d := Nat.mul_le_mul (Nat.pow_le_pow_right pp (by decide)) b.2.1
  exact_mod_cast le

theorem split_gap {P d M N : ℕ} (hp : 100 ≤ P) (hd : 300000 ≤ d)
    (lm : P^d ≤ 2*M*P^2) (ln : P^200000 ≤ 2*N*P^2) (un : N ≤ P^200000) :
    (P^50000)^2 ≤ N ∧ 16*P^50000*N < M := by
  have p : 0 < P := by omega
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 2*P^2 by positivity)
    calc
      _ ≤ (P^50000)^2 * (P*P^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = P^100003 := by rw [← pow_mul,← pow_succ',← pow_add]
      _ ≤ P^200000 := Nat.pow_le_pow_right p (by decide)
      _ ≤ _ := ln.trans_eq (by ring)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*P^2 by omega)
  calc
    _ ≤ 16*P^50000*P^200000*(2*P^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ un)
    _ = 32*(P^50000*P^200000*P^2) := by ring
    _ < P*(P^50000*P^200000*P^2) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = P^250003 := by rw [← pow_add,← pow_add,← pow_succ']
    _ ≤ P^d := Nat.pow_le_pow_right p (by omega)
    _ ≤ _ := lm.trans_eq (by ring)

theorem split_scale {P d e M N F W : ℕ} (hp : 100 ≤ P)
    (lm : P^d ≤ 2*M*P^2) (ln : P^e ≤ 2*N*P^2)
    (f : F*(M*N) ≤ 2*W) (u : W ≤ P^(d+e+17)) : F ≤ P^22 := by
  have pp : 0 < P := by omega
  apply le_of_mul_le_mul_right _ (show 0 < P^(d+e) by positivity)
  calc
    _ ≤ F*((2*M*P^2)*(2*N*P^2)) := by rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul lm ln)
    _ = F*(M*N)*(4*P^4) := by ring
    _ ≤ 2*P^(d+e+17)*(4*P^4) := Nat.mul_le_mul_right _ (f.trans (Nat.mul_le_mul_left _ u))
    _ = 8*(P^(d+e+17)*P^4) := by ring
    _ ≤ P*(P^(d+e+17)*P^4) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem split_sample {P L m W : ℕ} (h : Plenty P L) (ad : Adjust P L m)
    (margin' : Margin P L W) (lo : P^600000 ≤ W) : ∃ S : Draw, SplitSample S P W := by
  obtain ⟨pw,n,_,nl,nh,low,high⟩ := margin'
  have hl := h.1
  have hp := hl.trans h.le.le
  have lp : 0 < L := by omega
  have pp : 0 < P := by omega
  have ln := (Nat.pow_le_pow_iff_right (show 1 < P by omega)).mp (lo.trans high)
  let d := n-200000
  have hd : 300000 ≤ d := by unfold d;omega
  have dn : d+200000=n := by unfold d;omega
  obtain ⟨U,V,_,ds,au,av⟩ := (h.full.less (by decide : 1+1 ≤ 6)).cut (m:=1) (n:=1)
  have su := au.supply lp
  have sv := av.supply lp
  have e (j : ℕ) (hj : j ≤ n) := (Nat.pow_le_pow_right lp (by omega : 5*j+5 ≤ 5*n+5)).trans nh
  obtain ⟨A,M,t,a⟩ := large_group su (by omega) h.2.1.le (e d (by omega)) (by omega) (by omega)
  obtain ⟨B,N,r,b⟩ := large_group sv (by omega) h.2.1.le (e 200000 (by omega)) (by omega) (by decide)
  have box := a.1.box.mul b.1.box ds
  have up : U ∪ V ⊆ stock P L := union_subset au.1 av.1
  have di : Disjoint (2:ℕ).primeFactors (U ∪ V) := by
    rw [Nat.prime_two.primeFactors]
    exact disjoint_singleton_left.mpr fun i => (h.high (up i)).not_ge (by omega)
  have sh : Shield P L (2:ℕ).primeFactors (U ∪ V) := fun _ hi => Or.inr (mem_filter.mp (up hi)).2
  have cd : (2:ℕ).primeFactors.card ≤ 2^m := by
    rw [Nat.prime_two.primeFactors,card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨q,hq,qt⟩ := a.2.2.2.2.2
  have sl : P ≤ L^3*(sopf 2+(t+r)) := (su.2.2 q hq).trans (Nat.mul_le_mul_left _ (by omega))
  have sm : sopf 2+(t+r) ≤ L^3*P := by
    have s2 : sopf 2 = 2 := sum_prime Nat.prime_two
    have st : t+r ≤ n*P := (Nat.add_le_add a.2.2.2.2.1 b.2.2.2.2.1).trans_eq
      (by rw [← add_mul,dn])
    have h3 : 2*L ≤ L^3 := by
      rw [pow_succ L 2]
      exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ (100 : ℕ)^2).trans (Nat.pow_le_pow_left hl 2))
    apply le_trans _ (Nat.mul_le_mul_right P (by omega : n+1 ≤ L^3))
    rw [add_mul,one_mul]
    omega
  have size : M*N ≤ P^n := (Nat.mul_le_mul a.2.1 b.2.1).trans_eq (by rw [← pow_add,dn])
  have sz : P^3*2*(M*N) ≤ W := by
    apply le_trans _ low
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left (P^3) (show 2 ≤ P by omega)) size).trans
    rw [← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right pp (by omega)
  obtain ⟨j,F,_,pf,f1,f2,_,ss,_⟩ := box.make ad Nat.prime_two (by decide : 0 < 2)
    (dvd_refl _) di (Subset.refl _) sh cd sl sm sz
  have cap := product_cap a.2.2.2.1 b.2.2.2.1 a.1.box.pos (a.1.box.coprime b.1.box ds)
  have ca := (Factor.scale _ F).cap (ss.pos pw) cap
  obtain ⟨bn,bm⟩ := split_gap hp hd a.2.2.1 b.2.2.1 b.2.1
  refine ⟨_,ss.increase (by decide : 2*2*2 ≤ 384),?_,A,B,M,N,F,rfl,pf,
    split_scale hp a.2.2.1 b.2.2.1 f2 (by rw [dn];exact high),f1,bn,bm,
    fun i hi => (a.1.2 i hi).2.1,fun i hi => (b.1.2 i hi).2.1,a.cap pp,b.cap pp⟩
  intro i
  apply (ca i).trans
  rw [div_mul_div_comm,← pow_add (P:ℝ) d 200000,dn,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (P:ℝ)^2*P^2*P^(n+17) := mul_le_mul_of_nonneg_left (by exact_mod_cast high) (by positivity)
    _ = _ := by ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

theorem mulCF_le (A B : Draw) (t : ℝ) : ‖mulCF A B t‖ ≤ 1 := by
  have h := cf_le ((A.pair B (·*·)).map (1*·)) t
  rw [prod_cf,Nat.cast_one,mul_one] at h
  exact h

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

theorem near_two {s : Finset ℕ} {Q Z : ℕ} (hz : 8 ≤ Z) (hq : Z^2 ≤ Q)
    (hs : ∀ y ∈ s, y ≤ 2*Q) (hc : Q < Z*s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ y-x ≤ Z^2 := by
  by_contra! hn
  have pos : 0 < Z^2 := pow_pos (by omega) _
  let f (i : ℕ) := i / Z^2
  have hi : Set.InjOn f s := by
    have ne (i : ℕ) (he : i ∈ s) (j : ℕ) (hj : j ∈ s) (ht : i < j)
        (eq : f i = f j) : False := by
      have ht' := hn i he j hj ht
      have hi' := Nat.div_mul_le_self i (Z^2)
      have hj' := Nat.mod_add_div j (Z^2)
      have hu := Nat.mod_lt j pos
      unfold f at eq
      rw [← eq,mul_comm (Z^2) _] at hj'
      omega
    intro i hi j hj eq
    exact (lt_trichotomy i j).elim (fun h => (ne i hi j hj h eq).elim)
      (fun h => h.elim id (fun h' => (ne j hj i hi h' eq.symm).elim))
  have sub : s.image f ⊆ range (2*Q/Z^2+1) := by
    intro j hj
    obtain ⟨i,he,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs i he)))
  have h := card_le_card sub
  rw [card_image_of_injOn hi, card_range] at h
  have hd : s.card*Z^2 ≤ 3*Q := by
    apply (Nat.mul_le_mul_right (Z^2) h).trans
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (2*Q) (Z^2)
    omega
  have hh := Nat.mul_lt_mul_of_pos_right hc (show 0 < Z by omega)
  nlinarith [Nat.mul_le_mul_left Q hz]

theorem far_two {s : Finset ℕ} {Q Z : ℕ} (hz : 8 ≤ Z) (hq : Z^2 ≤ Q)
    (hc : Q < Z*s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ Q ≤ 2*Z*(y-x) := by
  have ne : s.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (by omega : 0 < Z*s.card))
  let x := s.min' ne
  let y := s.max' ne
  have h : s ⊆ Icc x y :=
    fun i hi => mem_Icc.mpr ⟨min'_le s _ hi, le_max' s _ hi⟩
  have hxy : x ≤ y := min'_le s _ (max'_mem s ne)
  have c := card_le_card h
  rw [Nat.card_Icc] at c
  have hl := Nat.mul_le_mul_left Z (show s.card ≤ y-x+1 by omega)
  rw [Nat.mul_add,mul_one] at hl
  have hp : 2*Z ≤ Q := by nlinarith
  have hb : Q ≤ 2*Z*(y-x) := by rw [mul_assoc];omega
  exact ⟨x,min'_mem _ _,y,max'_mem _ _,by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn,mul_zero] at hb
    omega,hb⟩

theorem near_diff {s : Finset ℕ} {P Z : ℕ} {t z : ℝ}
    (he : ∀ y ∈ s, ∃ a : ℤ, |t*y-z-a| * P ≤ Z)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    ∃ a : ℤ, |t*((y-x:ℕ):ℝ)-a| * P ≤ 2*Z := by
  obtain ⟨a,ha⟩ := he y hy
  obtain ⟨b,hb⟩ := he x hx
  refine ⟨a-b,?_⟩
  rw [Nat.cast_sub hxy,Int.cast_sub,show t*((y:ℝ)-x)-(a-b)=(t*y-z-a)-(t*x-z-b) by ring]
  have h := mul_le_mul_of_nonneg_right (abs_sub (t*y-z-a) (t*x-z-b)) (Nat.cast_nonneg (α := ℝ) P)
  linarith

theorem exact_relation {P Q Z q d : ℕ} {t : ℝ} {a b : ℤ}
    (hp : 16*Z*Q < P) (hq : q ≤ 2*Q) (hd : d ≤ 2*Q)
    (ha : |t*q-a| * P ≤ 2*Z) (hb : |t*d-b| * P ≤ 2*Z) :
    (a:ℝ)*d = b*q := by
  have hpr : 16*(Z:ℝ)*Q < P := by exact_mod_cast hp
  have hr : (q:ℝ) ≤ 2*Q := by exact_mod_cast hq
  have hl : (d:ℝ) ≤ 2*Q := by exact_mod_cast hd
  have h : |(a:ℝ)*d-b*q| * P < P := by
    rw [show (a:ℝ)*d-b*q=(t*d-b)*q-(t*q-a)*d by ring]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _))
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    nlinarith [mul_le_mul hb hr (by positivity) (by positivity),
      mul_le_mul ha hl (by positivity) (by positivity)]
  have h' : |(a:ℝ)*d-b*q| < 1 := lt_of_mul_lt_mul_right
    (by rw [one_mul];exact h) (Nat.cast_nonneg (α := ℝ) P)
  have hi : |a*d-b*q| < (1:ℤ) := by exact_mod_cast h'
  obtain ⟨hl',hu'⟩ := abs_lt.mp hi
  exact_mod_cast (show a*d=b*q by omega)

theorem small_fraction {s : Finset ℕ} {P Q Z F : ℕ} {t z : ℝ}
    (hz : 8 ≤ Z) (hq : Z^2 ≤ Q) (hp : 16*Z*Q < P) (ht : 0 ≤ t) (ht' : t ≤ F)
    (hs : ∀ y ∈ s, y ≤ 2*Q) (hc : Q < Z*s.card)
    (he : ∀ y ∈ s, ∃ a : ℤ, |t*y-z-a| * P ≤ Z) :
    ∃ a q : ℕ, 0 < q ∧ q ≤ Z^2 ∧ a ≤ F*q ∧ |t - a/(q:ℝ)| * P * Q ≤ 4*Z^2 := by
  obtain ⟨x,hx,y,hy,hxy,hg⟩ := near_two hz hq hs hc
  obtain ⟨a,ha⟩ := near_diff he hx hy hxy.le
  obtain ⟨i,hi,j,hj,hij,hd⟩ := far_two hz hq hc
  obtain ⟨b,hb⟩ := near_diff he hi hj hij.le
  let q := y-x
  let d := j-i
  have pq : 0 < q := by unfold q;omega
  have pd : 0 < d := by unfold d;omega
  have pr : (0:ℝ) < q := by positivity
  have pp : 2*Z < P := by nlinarith [show 1 ≤ Q by nlinarith]
  have eq : (a:ℝ)*d=b*q := exact_relation hp (by unfold q;omega)
    (by have := hs _ hj;unfold d;omega) ha hb
  have ha' : |t*q-a| < 1 := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) P)
    rw [one_mul]
    exact ha.trans_lt (by exact_mod_cast pp)
  have ha0 : (0:ℤ) ≤ a := by
    have : (-1:ℝ) < a := by linarith [(abs_lt.mp ha').2, mul_nonneg ht pr.le]
    have : (-1:ℤ) < a := by exact_mod_cast this
    omega
  have hfa : (a:ℝ) < (F:ℝ)*q+1 := by
    linarith [(abs_lt.mp ha').1,mul_le_mul_of_nonneg_right ht' pr.le]
  have hf : a < (F:ℤ)*q+1 := by exact_mod_cast hfa
  refine ⟨a.toNat,q,pq,hg,?_,?_⟩
  · apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg ha0,Nat.cast_mul]
    omega
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg ha0]
  have e : (t-(a:ℝ)/q)*d=t*d-b := by
    rw [sub_mul,div_mul_eq_mul_div,eq,mul_div_cancel_right₀ _ pr.ne']
  have hle : (Q:ℝ) ≤ 2*Z*d := by exact_mod_cast hd
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ |t-a/(q:ℝ)| * P)).trans
  calc
    _ = |(t-(a:ℝ)/q)*d| * P * (2*Z) := by rw [abs_mul,Nat.abs_cast];ring
    _ ≤ (2*Z:ℝ)*(2*Z) := by rw [e];exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
open scoped Real ComplexConjugate

theorem phase_int (a : ℤ) : phase a = 1 := by
  cases a with
  | ofNat m => simpa using phase_integer m
  | negSucc m =>
    rw [Int.cast_negSucc]
    simp [phase_neg,phase_add,show phase 1 = 1 by simpa using phase_integer 1]

theorem phase_gsum_shift (x : ℝ) (m : ℤ) (hx : 2*|x-m| ≤ 1) (n : ℕ) :
    ‖∑ i ∈ range n, phase (i*x)‖ * |x-m| ≤ 2 := by
  have e (i : ℕ) : phase (i*(x-m)) = phase (i*x) := by
    rw [mul_sub,sub_eq_add_neg,phase_add,phase_neg,phase_nat (m:ℝ) i,phase_int]
    simp
  simpa only [e] using phase_gsum _ hx n

noncomputable def good (P Q Z : ℕ) (t : ℝ) (x : ℕ) :=
  (range (2*Q+1)).filter (fun y : ℕ => |t*y-t*x-round (t*y-t*x)| * P ≤ Z)

theorem good_kernel {P Q Z : ℕ} (hp : 0 < P) (hz : 0 < Z)
    (t : ℝ) (x y : ℕ) (hy : y ≤ 2*Q) :
    ‖∑ i ∈ range (2*P+1), phase (t*i*x)*conj (phase (t*i*y))‖ ≤
      (3:ℝ)*P*(if y ∈ good P Q Z t x then 1 else 0) + 2*P/Z := by
  have e (i : ℕ) : phase (t*i*x)*conj (phase (t*i*y)) = phase (i*(-(t*y-t*x))) := by
    rw [phase_pair]
    congr 1
    ring
  simp_rw [e]
  split
  · apply (norm_sum_le _ _).trans
    simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,
      Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith [show (0:ℝ) ≤ 2*P/Z by positivity,show (1:ℝ) ≤ P by exact_mod_cast hp]
  next hn =>
    let a := t*y-t*x
    have lo : (Z:ℝ) < |a-round a| * P := lt_of_not_ge fun h =>
      hn (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    have hi : 2*|-a-↑(-round a)| ≤ 1 := by
      rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
      linarith [abs_sub_round a]
    have h := phase_gsum_shift (-a) (-round a) hi (2*P+1)
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm] at h
    rw [mul_zero,zero_add,le_div_iff₀ (by positivity : (0:ℝ) < Z)]
    apply (mul_le_mul_of_nonneg_left lo.le (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem minor_concentration {P Q R Z : ℕ} {A B : Draw} (t : ℝ)
    (hp : 0 < P) (hq : 0 < Q) (hr : 2 ≤ R) (hz : 8*R^4 ≤ Z)
    (ha : A.All (fun x => x ≤ 2*P)) (hb : B.All (fun y => y ≤ 2*Q))
    (ca : A.Cap ((R:ℝ)/P)) (cb : B.Cap ((R:ℝ)/Q))
    (ht : 1/(R:ℝ) < ‖mulCF A B t‖) :
    ∃ x : ℕ, Q < Z*(good P Q Z t x).card := by
  by_contra! small
  have pos : 0 < R := by omega
  have rr : (2:ℝ) ≤ R := by exact_mod_cast hr
  have hh : (8:ℝ)*R^4 ≤ Z := by exact_mod_cast hz
  have pz : 0 < Z := (show 0 < 8*R^4 by positivity).trans_le hz
  have ker : B.avg (fun x => B.avg (fun y => ‖∑ i ∈ range (2*P+1),
      phase (t*i*x)*conj (phase (t*i*y))‖)) ≤ 3*P*((R:ℝ)/Z)+2*P/Z := by
    apply avg_le
    intro i hi
    let s := good P Q Z t (B.f i)
    have c : (s.card:ℝ)*(R/Q:ℝ) ≤ R/Z := by
      have h : (Z:ℝ)*s.card ≤ Q := by exact_mod_cast small (B.f i)
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) R)]
    apply le_trans (avg_mono (A := B) (h := fun y =>
      3*P*(if y ∈ s then 1 else 0) + 2*P/Z) (fun j hj => good_kernel hp pz t _ _ (hb j hj)))
    rw [avg_add,avg_mul,avg_const]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ((cb.bound s).trans c) (by positivity)) _
  have hA : A.All (fun x => id x ∈ range (2*P+1)) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (ha i hi))
  have e := bilinear (L := id) hA B (fun i x => phase (t*i*x))
  have up : ‖mulCF A B t‖^2 ≤ (R:ℝ)/P*(3*P*(R/Z)+2*P/Z) := by
    apply e.trans
    refine mul_le_mul (coll_id ca) ker ?_ (by positivity)
    apply le_avg
    intro _ _
    apply le_avg
    intro _ _
    exact norm_nonneg _
  have big := (pow_lt_pow_left₀ ht (by positivity) (by decide : (2:ℕ) ≠ 0)).trans_le up
  field_simp at big
  nlinarith [show (0:ℝ) ≤ (R:ℝ)^3*(5*R-2) by exact mul_nonneg (by positivity) (by linarith)]

theorem minor_arc {P Q R Z F T : ℕ} {A B : Draw} {t X : ℝ}
    (hr : 2 ≤ R) (hz : 8*R^4 ≤ Z) (hq : Z^2 ≤ Q) (hp : 16*Z*Q < P)
    (pf : 0 < F) (px : 0 ≤ X) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : A.All (fun x => x ≤ 2*P)) (hb : B.All (fun y => y ≤ 2*Q))
    (ca : A.Cap ((R:ℝ)/P)) (cb : B.Cap ((R:ℝ)/Q))
    (hT : F*Z^2 ≤ T) (hX : 4*(Z:ℝ)^2*X ≤ T*(F:ℝ)*P*Q)
    (ho : ¬ InArc t X T) : ‖mulCF A B (t*F)‖ ≤ 1/(R:ℝ) := by
  by_contra! h
  have pos : 0 < R := by omega
  have h8 : 8 ≤ Z := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hz
  have pq : 0 < Q := by nlinarith
  have pp : 0 < P := by omega
  obtain ⟨x,hx⟩ := minor_concentration (t*F) pp pq hr hz ha hb ca cb h
  obtain ⟨a,d,pd,hd,had,he⟩ := small_fraction (s := good P Q Z (t*F) x)
    (z := (t*F)*x) (t := t*F) h8 hq hp (by positivity)
    (mul_le_of_le_one_left (by positivity) hu)
    (fun y hy => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hy).1)) hx
    (fun y hy => ⟨_,(mem_filter.mp hy).2⟩)
  have fd : 0 < F*d := by positivity
  obtain ⟨r,q,hq',le,co,eq,fr⟩ := reduced (a := a) fd
  have fac : (F:ℝ)*P*Q > 0 := by positivity
  have pr : (r:ℝ)/q ≤ 1 := by
    rw [← fr,div_le_one (by positivity : (0:ℝ) < ↑(F*d))]
    exact_mod_cast had
  have lr : r ≤ q := by
    exact_mod_cast (div_le_one (by positivity : (0:ℝ) < q)).mp pr
  apply ho
  refine ⟨r,q,hq',le.trans ((Nat.mul_le_mul_left _ hd).trans hT),lr,co,?_⟩
  rw [← fr,Nat.cast_mul]
  have ee : |t-(a:ℝ)/(F*d)| * F = |t*F-a/d| := by
    have e : (a:ℝ)/(F*d)*F=a/d := by field_simp
    calc
      _ = |(t-a/((F:ℝ)*d))*F| := by rw [abs_mul,Nat.abs_cast]
      _ = _ := by rw [sub_mul,e]
  have final : |t-(a:ℝ)/(F*d)| * (F*P*Q) ≤ 4*(Z:ℝ)^2 := by
    rw [← mul_assoc,← mul_assoc,ee]
    exact he
  apply le_of_mul_le_mul_right _ fac
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right final px).trans (hX.trans_eq (by ring))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem SplitSample.outside {S : Draw} {P W X : ℕ} (s : SplitSample S P W)
    (hp : 100 ≤ P) (x : X ≤ P^50000*W)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (ho : ¬ InArc t X (P^200000)) :
    ‖cf S t‖ ≤ 1/(P:ℝ)^10000 := by
  obtain ⟨_,_,A,B,M,N,F,rfl,pf,f,w,n,m,sa,sb,ca,cb⟩ := s
  have pp : 0 < P := by omega
  have r : 2 ≤ P^10000 :=
    (show 2 ≤ P by omega).trans (Nat.le_self_pow (by decide) _)
  have z : 8*(P^10000)^4 ≤ P^50000 := by
    apply (Nat.mul_le_mul_right _ (show 8 ≤ P by omega)).trans
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right pp (by decide)
  have u : F*(P^50000)^2 ≤ P^200000 := by
    apply (Nat.mul_le_mul_right _ f).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pp (by decide)
  have b : 4*(P^50000)^2*X ≤ P^200000*F*M*N := by
    calc
      _ ≤ P*(P^50000)^2*(P^50000*(F*(M*N))) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by omega)) (x.trans (Nat.mul_le_mul_left _ w))
      _ = P^150001*(F*(M*N)) := by
        rw [← pow_mul,← pow_succ',← mul_assoc,← pow_add]
      _ ≤ P^200000*(F*(M*N)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pp (by decide))
      _ = _ := by simp only [mul_assoc]
  rw [prod_cf]
  have e := minor_arc r z n m pf (by positivity : (0:ℝ) ≤ X) ht hu sa sb
    (by simpa using ca : A.Cap (↑(P^10000:ℕ)/M)) (by simpa using cb) u
    (by exact_mod_cast b) ho
  simpa only [Nat.cast_pow] using e

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Band (N T X W V : ℕ) (S : Draw) : Prop :=
  ∀ q a k : ℕ, k < N → Arc N T q a X k → V < dev N q a X k → dev N q a X k ≤ W →
    amp S N k ^ 32 * dev N q a X k ≤ (q:ℝ)^16

def Gain (N T X W V i : ℕ) (A B : Draw) : Prop :=
  ∀ q a k : ℕ, k < N → Arc N T q a X k → V < dev N q a X k → dev N q a X k ≤ W →
    amp B N k ^ 32 * dev N q a X k ^ i ≤ amp A N k ^ 32 * ((q:ℝ)^16)^i

theorem Gain.zero (N T X W V : ℕ) (A : Draw) : Gain N T X W V 0 A A := by
  intro q a k _ _ _ _
  simp

theorem Gain.succ {N T X W V i : ℕ} {A B C : Draw}
    (g : Gain N T X W V i A B) (b : Band N T X W V C)
    (h : B.All (fun x => C.All (fun y => x ≤ y))) :
    Gain N T X W V (i+1) A (jump B C) := by
  intro q a k hk arc' v w
  have p : 0 < dev N q a X k := lt_of_le_of_lt (by positivity) v
  rw [jump_amp h]
  calc
    _ = (amp B N k ^ 32 * dev N q a X k ^ i) *
      (amp C N k ^ 32 * dev N q a X k) := by ring
    _ ≤ (amp A N k ^ 32 * ((q:ℝ)^16)^i) * (q:ℝ)^16 :=
      mul_le_mul (g q a k hk arc' v w) (b q a k hk arc' v w)
        (by have := amp_nn C N k;positivity) (by have := amp_nn A N k;positivity)
    _ = _ := by ring

theorem Gain.finish {N T X W V : ℕ} {A B : Draw}
    (g : Gain N T X W V 128 A B) (s : Strong N T X A)
    (cut : Tail N T X X W (amp B N)) (pv : 0 < V) :
    Tail N T X X V (amp B N) := by
  intro q a k hk c v
  rcases lt_or_ge (W:ℝ) (dev N q a X k) with w|w
  · exact cut q a k hk c w
  have p : 0 < (q:ℝ) := by exact_mod_cast c.1
  let z := dev N q a X k
  have gz : (1:ℝ) ≤ z := (show (1:ℝ) ≤ V by exact_mod_cast pv).trans v.le
  have pz := zero_lt_one.trans_le gz
  have e : amp B N k * (q:ℝ)^3*z^4 ≤ amp A N k * (q:ℝ)^67 := by
    apply le_of_pow_le_pow_left₀ (show 32 ≠ 0 by decide) (by have := amp_nn A N k;positivity)
    calc
      _ = amp B N k ^ 32*z^128*((q:ℝ)^3)^32 := by ring
      _ ≤ amp A N k ^ 32*((q:ℝ)^16)^128*((q:ℝ)^3)^32 :=
        mul_le_mul_of_nonneg_right (g q a k hk c v w) (by positivity)
      _ = _ := by ring
  have y := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ gz (by decide : 2 ≤ 4))
    (show 0 ≤ amp B N k * (q:ℝ)^3 by have := amp_nn B N k;positivity)).trans (e.trans (s q a k hk c))
  change _ ≤ 2/(q:ℝ)^3 * (1/z^2)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact le_trans (by apply le_of_eq;ring) y

theorem Tail.reduce {N T : ℕ} {X Z W : ℝ} {f : ℕ → ℝ}
    (h : Tail N T X X W f) (xz : Z ≤ X) (pw : 0 < W) : Tail N T X Z W f := by
  intro q a k hk c w
  have g : dev N q a Z k ≤ dev N q a X k := mul_le_mul_of_nonneg_left xz (abs_nonneg _)
  apply (h q a k hk c (w.trans_le g)).trans
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by have := pw.trans w;positivity)
    (pow_le_pow_left₀ (pw.trans w).le g 2)) (by positivity)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
structure Resolution (P L W V B : ℕ) : Prop where
  window : 128*W ≤ P
  high : 33*(384*W)^2 ≤ P
  loss_le : (12*(loss (L^14))^2)^16 ≤ V
  low : (4*B)^4 ≤ V^3
  pos : 0 < V
  scale : 0 < B

theorem fourth {u X Z w B V : ℝ} (hu : 0 ≤ u) (pz : 0 < Z) (pb : 0 < B) (v : 1 ≤ V)
    (e : w=u*X) (hx : X ≤ B*Z) (t : V ≤ w) (lo : (4*B)^4 ≤ V^3) :
    1 ≤ u*Z/4 ∧ w ≤ (u*Z/4)^4 := by
  have p := v.trans t
  have z : 0 ≤ u*Z/4 := by positivity
  have w0 := zero_lt_one.trans_le p
  have g : w ≤ 4*B*(u*Z/4) := by
    rw [e]
    apply (mul_le_mul_of_nonneg_left hx hu).trans_eq
    ring
  have r : w ≤ (u*Z/4)^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < w^3 by positivity)
    calc
      _ = w^4 := by ring
      _ ≤ (4*B*(u*Z/4))^4 := pow_le_pow_left₀ w0.le g 4
      _ = (4*B)^4*(u*Z/4)^4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (lo.trans (pow_le_pow_left₀ (zero_le_one.trans v) t 3)) (by positivity)
  exact ⟨le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) z (by rw [one_pow];exact p.trans r),r⟩

theorem Duo.band {N T X Z W V B P L : ℕ} {A : Draw} (d : Duo A P L)
    (s : Sample A Z 384) (pz : 0 < Z) (zx : Z ≤ X) (xz : X ≤ B*Z)
    (r : Resolution P L W V B) : Band N T X W V A := by
  intro q a k _ c h e
  let u := grid N k - a/(q:ℝ)
  have pq := c.1
  have w : dev N q a X k = |u| * X := rfl
  obtain ⟨p,t⟩ := fourth (abs_nonneg u) (show (0:ℝ) < Z by positivity)
    (by exact_mod_cast r.scale : (0:ℝ) < B)
    (by exact_mod_cast r.pos : (1:ℝ) ≤ V) w (by exact_mod_cast xz) h.le (by exact_mod_cast r.low)
  have v : 33*(|u| * ((384:ℕ)*(Z:ℝ)))^2 ≤ (P:ℝ) := by
    have a1 : |u| * ((384:ℕ)*(Z:ℝ)) ≤ 384*(W:ℝ) := by
      calc
        _ = 384*(|u| * (Z:ℝ)) := by norm_num;ring
        _ ≤ 384*dev N q a X k :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast zx)
            (abs_nonneg u)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left e (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a1 2)
      (by norm_num : (0:ℝ) ≤ 33)).trans (by exact_mod_cast r.high)
  have l : (12*(loss (L^14):ℝ)^2)^16 ≤ dev N q a X k :=
    le_trans (by exact_mod_cast r.loss_le) h.le
  have f := d.real_bound (a:=a) s pz pq p v l t
  rw [show (a:ℝ)/q+u=grid N k by unfold u;ring] at f
  exact f

theorem Duo.window {P L Z W N : ℕ} {A : Draw} (d : Duo A P L)
    (s : Sample A Z 384) (pw : 0 < W) (lw : 128*W ≤ P) (lz : 128*W ≤ Z)
    (n : 385*Z ≤ N) :
    Window A N Z W (8*(loss (L^14):ℝ)) := by
  obtain ⟨H,hp,h,u,r⟩ := width pw lw lz
  have z : A.All (fun x => x+H ≤ N) := by
    intro i hi
    have := (s i hi).2.1
    omega
  have e : 32*(W:ℝ)*H ≤ Z := by exact_mod_cast r
  simpa only [← mul_assoc,show (4:ℝ)*2=8 by norm_num] using
    local_window (by omega : 0 < Z) hp z (d.spread s hp h u) e

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem jump_drop {A B : Draw} (h : A.All (fun x => B.All (fun y => x ≤ y)))
    (N k : ℕ) : amp (jump A B) N k ≤ amp A N k := by
  rw [jump_amp h]
  exact mul_le_of_le_one_right (amp_nn _ _ _) (amp_le _ _ _)

theorem jump_fit {A S : Draw} {N Z : ℕ} (s : Sample S Z 384) (zn : 384*Z < N) :
    Fits (jump A S) N := by
  unfold Fits jump
  apply all_pair
  intro i hi j hj
  exact ((Nat.sub_le _ _).trans (s j hj).2.1).trans_lt zn

structure Prefix (N T X J U Z i : ℕ) (A B : Draw) : Prop where
  run : Track X U Z i A
  strong : Strong N T X A
  major : Major N T X J A
  off : Off N T X ((N:ℝ)/J/X) (amp A N)
  latest : ∀ q a k, k < N → Arc N T q a X k →
    amp A N k ≤ 2/(q:ℝ)^3 * amp B N k

theorem make_prefix {N T X J U Z i : ℕ} {A S : Draw}
    (r : Track X U Z i (jump A S)) (h : A.All (fun x => S.All (fun y => x ≤ y)))
    (a : Strong N T X A) (b : Major N T X J A)
    (e : Off N T X ((N:ℝ)/J/X) (amp (jump A S) N)) : Prefix N T X J U Z i (jump A S) S := by
  refine ⟨r,a.down (fun k _ => jump_drop h N k),b.down (fun k _ => jump_drop h N k),e,?_⟩
  intro q u k hk c
  rw [jump_amp h]
  exact mul_le_mul_of_nonneg_right (b q u k hk c).1 (amp_nn _ _ _)

theorem Window.more {A : Draw} {N : ℕ} {Z W D E : ℝ}
    (h : Window A N Z W D) (pz : 0 < Z) (de : D ≤ E) :
    Window A N Z W E :=
  h.lift pz le_rfl (mul_le_mul_of_nonneg_right de pz.le)

theorem Prefix.step {N T X J U Z i k Y W D r : ℕ} {A B S : Draw}
    (a : Prefix N T X J U Z i A B) (st : Stage k X U)
    (gn : 4096*X ≤ N) (pj : 0 < J) (pw : 0 < W)
    (pz : 0 < Z) (pd : 0 < D) (pr : 0 < r)
    (gap : 384*Z < Y) (le : Y ≤ X) (rat : Y ≤ r^2*Z)
    (w : Window B N Z W D) (b : Window S N Y W D)
    (t : Tail N T X X W (amp A N)) (s : Sample S Y 384)
    (cost : Cost k X U Z Y (200*(r*D))) :
    Prefix N T X J U Y (i+1) (jump A S) S := by
  have py : 0 < Y := lt_of_le_of_lt (Nat.zero_le _) gap
  have pny : 384*Y < N := by omega
  have pn : 0 < N := by omega
  have zy : Z ≤ Y := by omega
  have yr : 0 < (Y:ℝ) := by positivity
  have xr : 0 < (X:ℝ) := yr.trans_le (by exact_mod_cast le)
  have yr' : (Y:ℝ) ≤ X := by exact_mod_cast le
  have w' : Window B N Y W ((r:ℝ)^2*D) := by
    apply w.lift (by positivity) (by exact_mod_cast zy)
    apply (mul_le_mul_of_nonneg_left (show (Y:ℝ) ≤ (r:ℝ)^2*Z by exact_mod_cast rat)
      (by positivity : 0 ≤ (D:ℝ))).trans_eq
    ring
  have h := (a.run.1.legal s gap).le
  have off := a.off.down (g:=amp (jump A S) N) le_rfl (fun l _ => jump_drop h N l)
  have down : (N:ℝ)/J/X ≤ N/Y := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) yr
      (yr'.trans (le_mul_of_one_le_left xr.le (by exact_mod_cast pj)))
  have c : (jump A S).Cap (200*((r:ℝ)*D)/Y) := by
    apply local_cap pn yr (by exact_mod_cast pw)
      (by exact_mod_cast Nat.mul_pos pr pd) (by exact_mod_cast (show Y ≤ N by omega))
      (jump_fit s pny) w' b (by apply le_of_eq;ring)
      (off.down down (fun _ _ => le_rfl))
      ((t.reduce yr' (by positivity)).down (fun l _ => jump_drop h N l))
    intro q u l hl m
    rw [jump_amp h,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.latest _ _ _ hl m) (amp_nn _ _ _)
  exact make_prefix (a.run.next st s gap le cost (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using c))
    h a.strong a.major off

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Produce (N T X Z W V D : ℕ) (K : Draw → ℕ → Prop) : Prop :=
  ∀ Y, Z ≤ Y → Y ≤ X →
    ∃ S : Draw, Sample S Y 384 ∧ Window S N Y W D ∧ Band N T X W V S ∧ K S Y

theorem price {U u D r : ℕ} (h : 76800*U*u*D ≤ r) :
    U*u*384*(200*(r*D)) ≤ r^2 := by
  exact le_trans (by apply le_of_eq;ring) ((Nat.mul_le_mul_right r h).trans_eq (sq r).symm)

theorem Prefix.iterate {N T X J U Z i k W V D r u : ℕ} {A B : Draw}
    {K : Draw → ℕ → Prop} (a : Prefix N T X J U Z i A B) (st : Stage k X U)
    (gn : 4096*X ≤ N) (pj : 0 < J) (pw : 0 < W) (pz : 0 < Z)
    (pd : 0 < D) (g : 384 < r^2) (w : Window B N Z W D)
    (t : Tail N T X X W (amp A N)) (b0 : K B Z)
    (x : X ≤ u^k*Z) (d : 76800*U*u*D ≤ r)
    (h : Produce N T X Z W V D K) (j : ℕ) (le : (r^2)^j*Z ≤ X) :
    ∃ C S : Draw, Prefix N T X J U ((r^2)^j*Z) (i+j) C S ∧
      Window S N ((r^2)^j*Z : ℕ) W D ∧ K S ((r^2)^j*Z) ∧
      Tail N T X X W (amp C N) ∧ Gain N T X W V j A C := by
  have pr : 0 < r := Nat.pos_of_ne_zero fun e => by simp [e] at g
  induction j with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero]
    exact ⟨A,B,a,w,b0,t,Gain.zero _ _ _ _ _ _⟩
  | succ j ih =>
    rw [pow_succ',mul_assoc] at le ⊢
    let Y := (r^2)^j*Z
    have yp : 0 < Y := by unfold Y;positivity
    have zy : Z ≤ Y := Nat.le_mul_of_pos_left Z (by positivity)
    have y1 : Y ≤ r^2*Y := Nat.le_mul_of_pos_left Y (by positivity)
    have gap : 384*Y < r^2*Y := Nat.mul_lt_mul_of_pos_right g yp
    obtain ⟨C,E,ce,we,_,te,ge⟩ := ih (y1.trans le)
    obtain ⟨S,ss,ws,bs,ks⟩ := h _ (zy.trans y1) le
    have cost := Cost.suffix (x.trans (Nat.mul_le_mul_left _ zy)) (price d) le_rfl
    have m := ce.step st gn pj pw yp pd pr gap le le_rfl we ws te ss cost
    have lk := (ce.run.1.legal ss gap).le
    exact ⟨_,S,m,ws,ks,te.down (fun l _ => jump_drop lk N l),ge.succ bs lk⟩

theorem Prefix.batch {N T X J U Z i k W V D r u : ℕ} {A B : Draw}
    {K : Draw → ℕ → Prop} (a : Prefix N T X J U Z i A B) (st : Stage k X U)
    (gn : 4096*X ≤ N) (pj : 0 < J) (pw : 0 < W) (pv : 0 < V) (pz : 0 < Z)
    (pd : 0 < D) (g : 384 < r^2) (w : Window B N Z W D)
    (t : Tail N T X X W (amp A N)) (b0 : K B Z)
    (x : X ≤ u^k*Z) (d : 76800*U*u*D ≤ r)
    (h : Produce N T X Z W V D K) (le : (r^2)^128*Z ≤ X) :
    ∃ C S : Draw, Prefix N T X J U ((r^2)^128*Z) (i+128) C S ∧
      K S ((r^2)^128*Z) ∧ Tail N T X X V (amp C N) := by
  obtain ⟨C,S,e,_,s,y,gain⟩ := a.iterate st gn pj pw pz pd g w t b0 x d h 128 le
  exact ⟨C,S,e,s,gain.finish a.strong y pv⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
theorem last_available {P L m X n : ℕ} (h : Plenty P L) (ad : Adjust P L m)
    (g : Margin P L (X/n+1)) (hn : 0 < n) (le : n ≤ X)
    (hl : (3*n)^2 ≤ L) (hm : 3*n ≤ 2^m) : Endpoint X n := by
  obtain ⟨A,s,_,a⟩ := smooth h ad g (by omega : 2 ≤ 3*n) hl hm
  obtain ⟨i,hi⟩ := A.ne
  exact endpoint hn le _ (s i hi).1 (s i hi).2.1 (a i hi)

theorem Track.close {N T k X U Z J V H n i : ℕ} {A : Draw}
    (a : Track X U Z i A) (st : Stage k X U)
    (hp : 0 < H) (eq : n = 1000000*H) (p : Endpoint X n)
    (hx : 100 ≤ X) (hb : 1000000*(384*Z) < X) (gn : 4096*X ≤ N)
    (big : 1000000000000000 ≤ J) (jv : J ≤ V) (h : J*V^2 ≤ n)
    (ma : Major N T X J A) (off : Off N T X ((N:ℝ)/J/X) (amp A N))
    (tail : Tail N T X X V (amp A N))
    (cost : Cost k X U Z X 2) (budget : 400000000*(i+1) < U) : False := by
  obtain ⟨S,s,c⟩ := last_sample a.1 hp eq p hx hb gn big jv h ma off tail
  exact a.endgame st s (by omega) cost c budget

theorem batch_windows {P L N X Z B W V D : ℕ} {A : Draw}
    (s : Sample A Z 384) (d : Duo A P L)
    (r : Resolution P L W V B) (loss' : 8*loss (L^14) ≤ D)
    (pw : 0 < W) (lw : 128*W ≤ Z) (zx : Z ≤ X) (gn : 4096*X ≤ N) :
    Window A N Z W D := by
  have pz : 0 < Z := by omega
  exact (d.window s pw r.window lw (by omega : 385*Z ≤ N)).more
    (by positivity) (by exact_mod_cast loss')

theorem production {P L N T X Z B W V D : ℕ} {K : Draw → ℕ → Prop}
    (h : ∀ Y, Z ≤ Y → Y ≤ X → ∃ S, K S Y)
    (k : ∀ {S Y}, K S Y → Sample S Y 384 ∧ Duo S P L)
    (r : Resolution P L W V B) (loss' : 8*loss (L^14) ≤ D)
    (pw : 0 < W) (lw : 128*W ≤ Z) (xz : X ≤ B*Z) (gn : 4096*X ≤ N) :
    Produce N T X Z W V D K := by
  intro Y zy yx
  obtain ⟨S,s⟩ := h Y zy yx
  obtain ⟨s1,d⟩ := k s
  exact ⟨S,s1,batch_windows s1 d r loss' pw (lw.trans zy) yx gn,
    d.band s1 (by omega) yx (xz.trans (Nat.mul_le_mul_left _ zy)) r,s⟩

end Mirror














namespace Mirror
open OMA.S_oeis_a367950 Finset

open Draw
def Rejects (N T X R : ℕ) (S : Draw) : Prop :=
  ∀ k < N, ¬InArc (grid N k) X T → amp S N k ≤ 1/(R:ℝ)

theorem clean_minor {N T X J F G D R : ℕ} {A B C S : Draw}
    (p : 0 < F) (fg : F ≤ G) (pj : 0 < J) (px : 0 < X) (pr : 0 < R)
    (af : Fits A N) (bf : Fits B N) (a : A.Cap ((D:ℝ)/F)) (b : B.Cap ((D:ℝ)/G))
    (c : Rejects N T X R C) (e : ∀ k, amp S N k ≤ amp A N k*amp B N k*amp C N k)
    (u : J*X*D ≤ R*F) : Off N T X ((N:ℝ)/J/X) (amp S N) := by
  intro s ss hs
  have p' : 0 < (F:ℝ) := by positivity
  have h : (D:ℝ)/G ≤ D/F :=
    div_le_div_of_nonneg_left (by positivity) p' (by exact_mod_cast fg)
  have ca : ∑ k ∈ s, (amp A N k)^2 ≤ N*((D:ℝ)/F) :=
    (sum_le_sum_of_subset_of_nonneg ss (fun i _ _ => sq_nonneg _)).trans (cf_energy af a)
  have cb : ∑ k ∈ s, (amp B N k)^2 ≤ N*((D:ℝ)/F) :=
    (sum_le_sum_of_subset_of_nonneg ss (fun i _ _ => sq_nonneg _)).trans
      (cf_energy bf (fun j => (b j).trans h))
  have m := mix_bound ca cb (by positivity : 0 ≤ (N:ℝ)*(D/F)) (sq _).symm.le
  calc
    _ ≤ ∑ k ∈ s, amp A N k*amp B N k*(1/(R:ℝ)) := by
      apply sum_le_sum
      intro k hk
      exact (e k).trans (mul_le_mul_of_nonneg_left (c k (mem_range.mp (ss hk)) (hs k hk))
        (mul_nonneg (amp_nn _ _ _) (amp_nn _ _ _)))
    _ = (∑ k ∈ s, amp A N k*amp B N k)*(1/(R:ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (N:ℝ)*(D/F)*(1/(R:ℝ)) := mul_le_mul_of_nonneg_right m (by positivity)
    _ ≤ _ := by
      have h' : (J:ℝ)*X*D ≤ R*F := by exact_mod_cast u
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ N by positivity)]

theorem sample_fits {A : Draw} {Z N : ℕ} (h : Sample A Z 384) (a : 384*Z < N) :
    Fits A N := fun i hi => (h i hi).2.1.trans_lt a

theorem buffers {N T X J U k Z i F G W D E R : ℕ} {A B C M : Draw}
    (st : Stage k X U) (gn : 4096*X ≤ N) (pj : 0 < J) (pr : 0 < R)
    (a : Track X U Z i A) (sg : Strong N T X A) (mj : Major N T X J A)
    (b : Raw B F D) (c : Raw C G D) (m : Raw M W E) (r : Rejects N T X R M)
    (g1 : 384*Z < F) (g2 : 384*F < G) (g3 : 384*G < W) (le : W ≤ X)
    (c1 : Cost k X U Z F D) (c2 : Cost k X U F G D) (c3 : Cost k X U G W E)
    (u : J*X*D ≤ R*F) :
    Prefix N T X J U W (i+3) (jump (jump (jump A B) C) M) M := by
  have pf : 0 < F := by omega
  have fg : F ≤ G := by omega
  have y := a.raw st b.1 g1 (by omega) c1 b.2
  have z := y.raw st c.1 g2 (by omega) c2 c.2
  have e := z.raw st m.1 g3 le c3 m.2
  have hb := (a.1.legal b.1 g1).le
  have hc := (y.1.legal c.1 g2).le
  have hm := (z.1.legal m.1 g3).le
  have step (l : ℕ) (_ : l < N) : amp (jump (jump A B) C) N l ≤ amp A N l :=
    (jump_drop hc _ _).trans (jump_drop hb _ _)
  apply make_prefix e hm (sg.down step) (mj.down step)
  apply clean_minor pf fg pj st.2.2.1 pr (sample_fits b.1 (by omega)) (sample_fits c.1 (by omega))
    b.2 c.2 r _ u
  intro l
  rw [jump_amp hm,jump_amp hc,jump_amp hb]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (amp_nn _ _ _) (amp_le _ _ _))
      (amp_nn _ _ _)) (amp_nn _ _ _)

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Filter
def ample (n : ℕ) : Prop :=
  10000000000000000 ≤ n ∧ 16*4^16*1000000^28 ≤ n ∧
  12*2000000^11 ≤ n ∧ n^1000000000000000000 ≤ 2^n

theorem large_enough (C : ℕ) :
    ∃ B : ℕ, C ≤ B ∧ ∀ n : ℕ, B ≤ n → ample n := by
  obtain ⟨A,a⟩ := scale_growth 1000000000000000000
  let B := A+C+10000000000000000+16*4^16*1000000^28+12*2000000^11
  have aux (a b c d e : ℕ) : let u := a+b+c+d+e
      b ≤ u ∧ ∀ n : ℕ, u ≤ n → c ≤ n ∧ d ≤ n ∧ e ≤ n ∧ a ≤ n := by
    dsimp only
    refine ⟨by omega,fun n hn => ?_⟩
    omega
  have t := aux A C 10000000000000000 (16*4^16*1000000^28) (12*2000000^11)
  refine ⟨B,t.1,?_⟩
  intro n h
  obtain ⟨u,v,w,y⟩ := t.2 n h
  exact ⟨u,v,w,a n y⟩

theorem ample.pow {n e : ℕ} (a : ample n) (he : e ≤ 1000000000000000000) :
    n^e ≤ 2^n := by
  have p := a.1
  exact (Nat.pow_le_pow_right (show 0 < n by omega) he).trans a.2.2.2

theorem ample.pow_lt {n e : ℕ} (a : ample n) (he : e < 1000000000000000000) :
    n^e < 2^n := by
  have p := a.1
  exact (Nat.pow_lt_pow_right (show 1 < n by omega) he).trans_le a.2.2.2

def doubles (x y : ℕ) : Prop := 2^x ≤ y ∧ y < 2^(x+1)

theorem log_band (y : ℕ) (p : 0 < y) : doubles (Nat.log 2 y) y :=
  ⟨Nat.pow_log_le_self _ p.ne',Nat.lt_pow_succ_log_self (by decide) y⟩

theorem doubles.lt {x y : ℕ} (h : doubles x y) : x < y :=
  Nat.lt_two_pow_self.trans_le h.1

theorem doubles.below {x y z : ℕ} (h : doubles x y) (l : 2^z ≤ y) : z ≤ x :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (l.trans_lt h.2))

theorem doubles.square {x y : ℕ} (h : doubles x y) (p : 1 ≤ x) :
    y ≤ (2^x)^2 := by
  rw [← pow_mul]
  exact h.2.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem ample.mega {n L : ℕ} (a : ample n) (e : L = 1000000*n) : n ≤ L ∧ L ≤ n^2 := by
  have p := a.1
  exact ⟨by omega,by rw [e,sq];exact Nat.mul_le_mul_right _ (by omega)⟩

theorem ample.pool {n L P : ℕ} (a : ample n) (l : n ≤ L) (u : L ≤ n^2)
    (e : P = 2^L) : Plenty P L ∧ L^(5*10000000000000000+5) ≤ P := by
  have p := a.1
  have g : L^(5*10000000000000000+5) ≤ 2^n := by
    apply (Nat.pow_le_pow_left u _).trans
    rw [← pow_mul]
    exact a.pow (by decide)
  have r := g.trans ((Nat.pow_le_pow_right (by decide) l).trans_eq e.symm)
  exact ⟨⟨by omega,e,(Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 14 ≤ 5*10000000000000000+5)).trans r⟩,r⟩

theorem ample.loss_cost {n L : ℕ} (a : ample n) (e : L = 1000000*n) :
    loss (L^14) ≤ n^32 := by
  have p := a.1
  calc
    _ = (16*4^16*1000000^28)*n^28 := by
      rw [loss,← pow_mul,e,mul_pow]
      simp only [mul_assoc]
    _ ≤ n*n^28 := Nat.mul_le_mul_right _ a.2.1
    _ = n^29 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem ample.sep {n m L P Q : ℕ} (a : ample n) (l : n ≤ L) (u : L ≤ n^2)
    (e : P=2^L) (q : Q=(2^m)^1000000) (b : doubles m n) : Q*L^3 < P := by
  rw [q,e]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left b.1 _) (Nat.pow_le_pow_left u _)).trans_lt
  rw [← pow_mul,← pow_add]
  exact (a.pow_lt (by decide)).trans_le (Nat.pow_le_pow_right (by decide) l)

theorem ample.prev {n m Q : ℕ} (a : ample m) (b : doubles m n)
    (q : Q=(2^m)^1000000) : n^500000 ≤ Q := by
  have p := a.1
  rw [q]
  apply (Nat.pow_le_pow_left (b.square (by omega)) _).trans
  rw [← pow_mul]

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

theorem between_u {m n : ℕ} (a : ample m) (d : doubles m n) :
    ∃ U : ℕ, m^2000 ≤ U ∧ U^20000 ≤ n := by
  have p := a.1
  let z := m/20000
  have le : 20000*z ≤ m := Nat.mul_div_le _ _
  have ge : m+1 ≤ 40000*z := by unfold z;omega
  refine ⟨2^z,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 40000 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm z]
    exact (a.pow (by decide)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [← pow_mul,mul_comm z]
  exact (Nat.pow_le_pow_right (by decide) le).trans d.1

theorem digit_bounds {n m f Q : ℕ} (a : ample m) (d : doubles m n)
    (q : Q=(2^m)^1000000) (ef : f=2000000*m) :
    100 ≤ f ∧ f^10 ≤ 2^f ∧ 12*f*f^10 ≤ n ∧ Q+1+(f^10+2) ≤ 2^f ∧ n ≤ 2^f := by
  have m0 := a.1
  have mp : 0 < m := by omega
  have p : 100 ≤ Q := by
    have le : 2^m ≤ Q := by rw [q];exact Nat.le_self_pow (by decide) _
    have := (Nat.lt_two_pow_self (n:=m)).trans_le le
    omega
  have fe : 2^f=Q^2 := by rw [q,← pow_mul,← pow_mul,ef,mul_comm 2000000]
  have fq : f ≤ m^2 := by rw [ef,sq];exact Nat.mul_le_mul_right _ (by omega)
  have mc : f^10 ≤ 2^m := by
    apply (Nat.pow_le_pow_left fq 10).trans
    rw [← pow_mul]
    exact a.pow (by decide)
  have qc : f^10 ≤ Q := mc.trans (by rw [q];exact Nat.le_self_pow (by decide) _)
  have le : n ≤ Q := (Nat.le_self_pow (by decide : 500000 ≠ 0) n).trans (a.prev d q)
  have low : 100*Q ≤ 2^f := by rw [fe,sq];exact Nat.mul_le_mul_right _ p
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  calc
    _ = (12*2000000^11)*m^11 := by rw [ef];ring
    _ ≤ m*m^11 := Nat.mul_le_mul_right _ a.2.2.1
    _ = m^12 := (pow_succ' _ _).symm
    _ ≤ n := (a.pow (by decide)).trans d.1

theorem adjusted {P L n m f Q : ℕ} (a : ample n) (b : ample m) (d : doubles m n)
    (q : Q=(2^m)^1000000) (ef : f=2000000*m)
    (l : n ≤ L) (u : L ≤ n^2) (e : P = 2^L) : SmallScale P L f := by
  have np := a.1
  have pn : 0 < n := by omega
  obtain ⟨h,c,x,_,_⟩ := digit_bounds b d q ef
  refine ⟨e,by omega,h,c,?_,x.trans l,?_⟩
  · have mp := b.1
    apply (Nat.pow_le_pow_left (u.trans (Nat.pow_le_pow_left (d.square (by omega)) _)) _).trans
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : 2^f ≤ n^2000000 := by
    rw [ef,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left d.1 _
  have t : 2^f+L ≤ n^2000001 := by
    have w' := u.trans (Nat.pow_le_pow_right pn (by decide : 2 ≤ 2000000))
    have t : 2*n^2000000 ≤ n^2000001 := by
      rw [pow_succ' n 2000000]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  apply (Nat.pow_le_pow_left t _).trans
  rw [← pow_mul,e]
  exact (a.pow (by decide)).trans (Nat.pow_le_pow_right (by decide) l)

theorem factorial_small {l m n J : ℕ} (a : ample l) (u : doubles l m) (v : doubles m n)
    (e : J=l^600) : J.factorial^13 ≤ n := by
  have p := a.1
  have lj := Nat.le_self_pow (by decide : 600 ≠ 0) l
  have jl : J ≤ 2^l := by rw [e];exact a.pow (by decide)
  have hp : 13*l*J ≤ m := by
    calc
      _ ≤ l*l*l^600 := by rw [e];gcongr;omega
      _ = l^602 := by ring
      _ ≤ _ := (a.pow (by decide)).trans u.1
  apply (Nat.pow_le_pow_left (J.factorial_le_pow.trans (Nat.pow_le_pow_left jl _)) _).trans
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show l*(J*13) ≤ m by rwa [show l*(J*13)=13*l*J by ring])).trans v.1

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

structure Scales where
  Y : ℕ
  n : ℕ
  m : ℕ
  l : ℕ
  U : ℕ
  J : ℕ
  f : ℕ
  L : ℕ
  P : ℕ
  H : ℕ
  Q : ℕ
  I : ℕ
  R : ℕ

structure Chosen (s : Scales) : Prop where
  an : ample s.n
  am : ample s.m
  al : ample s.l
  d1 : doubles s.m s.n
  d2 : doubles s.l s.m
  y : s.Y=2^s.n
  u : s.m^2000 ≤ s.U
  u' : s.U^20000 ≤ s.n
  j : s.J=s.l^600
  f : s.f=2000000*s.m
  l : s.L=1000000*s.n
  p : s.P=2^s.L
  h : s.H=1000000*s.m
  q : s.Q=2^s.H
  i : s.I=1000000*s.l
  r : s.R=2^s.I

theorem choose_scales (C : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, D ≤ n → ∃ s : Scales, Chosen s ∧ s.n = n ∧ C ≤ s.l := by
  obtain ⟨B,hb,a⟩ := large_enough C
  refine ⟨2^(2^B),?_⟩
  intro n hn
  let m := Nat.log 2 n
  let l := Nat.log 2 m
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have d1 : doubles m n := log_band _ np
  have hm := d1.below hn
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have d2 : doubles l m := log_band _ mp
  have hl := d2.below hm
  have hm' := hl.trans d2.lt.le
  have hn' := hm'.trans d1.lt.le
  obtain ⟨U,p,q⟩ := between_u (a _ hm') d1
  exact ⟨⟨2^n,n,m,l,U,l^600,2000000*m,1000000*n,2^(1000000*n),1000000*m,2^(1000000*m),
      1000000*l,2^(1000000*l)⟩,⟨a _ hn',a _ hm',a _ hl,d1,d2,rfl,p,q,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl⟩,rfl,hb.trans hl⟩

theorem Chosen.powers {s : Scales} (h : Chosen s) :
    s.P=s.Y^1000000 ∧ s.Q=(2^s.m)^1000000 ∧ s.R=(2^s.l)^1000000 := by
  exact ⟨by rw [h.p,h.l,h.y,mul_comm,pow_mul],by rw [h.q,h.h,mul_comm,pow_mul],
    by rw [h.r,h.i,mul_comm,pow_mul]⟩

theorem Chosen.order {s : Scales} (h : Chosen s) :
    10000000000000000 ≤ s.l ∧ s.l ≤ s.m ∧ s.m < s.n ∧
    s.l ≤ s.J ∧ s.J ≤ s.U ∧ s.U ≤ s.n ∧ s.n < s.Y ∧ s.Y ≤ s.P := by
  have l := h.al.1
  have lm := h.d2.lt.le
  have lj : s.l ≤ s.J := by rw [h.j];exact Nat.le_self_pow (by decide) _
  have ju : s.J ≤ s.U := by
    rw [h.j]
    apply (Nat.pow_le_pow_left lm _).trans
    exact (Nat.pow_le_pow_right (by omega : 0 < s.m) (by decide : 600 ≤ 2000)).trans h.u
  have un := (Nat.le_self_pow (by decide : 20000 ≠ 0) s.U).trans h.u'
  have ny : s.n < s.Y := h.y ▸ Nat.lt_two_pow_self
  have yp : s.Y ≤ s.P := by rw [h.powers.1];exact Nat.le_self_pow (by decide) _
  exact ⟨l,lm,h.d1.lt,lj,ju,un,ny,yp⟩

theorem Chosen.many {s : Scales} (h : Chosen s) :
    10000000000000000 ≤ s.J ∧ s.J ≤ s.U ∧ s.U ≤ s.n ∧ s.n ≤ s.Y ∧ s.Y ≤ s.P := by
  obtain ⟨l,_,_,lj,ju,un,ny,yp⟩ := h.order
  exact ⟨l.trans lj,ju,un,ny.le,yp⟩

theorem Chosen.small_scales {s : Scales} (h : Chosen s) :
    SmallScale s.Y s.n s.f ∧ SmallScale s.P s.L s.f ∧
    s.Q+1+(s.f^10+2) ≤ 2^s.f ∧ s.n ≤ 2^s.f := by
  have q := h.powers.2.1
  have p := h.an.mega h.l
  have nn := (p.1.trans p.2)
  obtain ⟨_,_,_,c,d⟩ := digit_bounds h.am h.d1 q h.f
  exact ⟨adjusted h.an h.am h.d1 q h.f le_rfl nn h.y,
    adjusted h.an h.am h.d1 q h.f p.1 p.2 h.p,c,d⟩

theorem Chosen.plenty {s : Scales} (h : Chosen s) :
    Plenty s.Y s.n ∧ Plenty s.P s.L ∧ Plenty s.Q s.H ∧ Plenty s.R s.I := by
  have l := h.an.mega h.l
  have j := h.am.mega h.h
  have i := h.al.mega h.i
  exact ⟨(h.an.pool le_rfl (l.1.trans l.2) h.y).1,(h.an.pool l.1 l.2 h.p).1,
    (h.am.pool j.1 j.2 h.q).1,(h.al.pool i.1 i.2 h.r).1⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

def Scales.T (s : Scales) := s.Y^200000
def Scales.W (s : Scales) := s.n^200000
def Scales.V (s : Scales) := s.U^1536
def Scales.tiles (s : Scales) := 1000000*s.U^4096

theorem raised {x c d e : ℕ} (p : 0 < x) (le : c ≤ x) (h : d+1 ≤ e) : c*x^d ≤ x^e :=
  (Nat.mul_le_mul_right _ le).trans ((pow_succ' x d).symm.trans_le (Nat.pow_le_pow_right p h))

theorem width_room {x P : ℕ} (p : 10000000000000000 ≤ x)
    (h : x^500000 ≤ P) : 128*x^200000 ≤ P ∧ 33*(384*x^200000)^2 ≤ P := by
  have xp : 0 < x := by omega
  refine ⟨(raised xp (by omega : 128 ≤ x) (by decide : 200000+1 ≤ 500000)).trans h,?_⟩
  rw [mul_pow,← mul_assoc,← pow_mul]
  exact (raised xp (by norm_num;omega) (by decide)).trans h

theorem ample.costs {x L : ℕ} (a : ample x) (e : L=1000000*x) :
    loss (L^14)^16 ≤ x^600 ∧ 8*loss (L^14) ≤ x^33 ∧ (12*loss (L^14)^2)^16 ≤ x^2000 := by
  have p := a.1
  have xp : 0 < x := by omega
  have h := a.loss_cost e
  refine ⟨?_,(Nat.mul_le_mul_left 8 h).trans (raised xp (by omega) (by decide)),?_⟩
  · apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right xp (by decide)
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul (show 12 ≤ x by omega) (Nat.pow_le_pow_left h 2)) _).trans
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right xp (by decide)

theorem Chosen.arcs {s : Scales} (h : Chosen s) : ArcScales s.P s.L s.Q s.H s.R s.I s.J s.T := by
  obtain ⟨j,u,v,w,y⟩ := h.many
  have mp := h.am.1
  have top := h.am.prev h.d1 h.powers.2.1
  have mid := h.al.prev h.d2 h.powers.2.2
  refine ⟨?_,(h.an.costs h.l).1.trans ?_,(h.am.costs h.h).1.trans ?_,?_⟩
  · rw [Scales.T,h.powers.1]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · exact (Nat.pow_le_pow_right (by omega : 0 < s.n) (by decide : 600 ≤ 500000)).trans top
  · exact (Nat.pow_le_pow_right (by omega : 0 < s.m) (by decide : 600 ≤ 500000)).trans mid
  · rw [h.j]
    exact (h.al.costs h.i).1

theorem low_room {u a b : ℕ} (h : 4 ≤ u) (e : (a+1)*4 ≤ b*3) :
    (4*u^a)^4 ≤ (u^b)^3 := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 4).trans
  rw [← pow_succ',← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) e

theorem Chosen.resolutions {s : Scales} (h : Chosen s) :
    Resolution s.P s.L s.T s.W (s.n^60000) ∧ Resolution s.Q s.H s.W s.V (s.U^780) := by
  obtain ⟨j,u,v,w,y⟩ := h.many
  have n := h.an.1
  have yp : 10000000000000000 ≤ s.Y := by omega
  have pp : s.Y^500000 ≤ s.P := by
    rw [h.powers.1]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨a,b⟩ := width_room yp pp
  obtain ⟨c,d⟩ := width_room n (h.am.prev h.d1 h.powers.2.1)
  have np : 0 < s.n := by omega
  have up : 0 < s.U := by omega
  refine ⟨⟨a,b,?_,low_room (by omega) (by decide),by unfold Scales.W;positivity,by positivity⟩,
    ⟨c,d,?_,low_room (by omega) (by decide),by unfold Scales.V;positivity,by positivity⟩⟩
  · exact (h.an.costs h.l).2.2.trans (Nat.pow_le_pow_right np (by decide : 2000 ≤ 200000))
  · exact (h.am.costs h.h).2.2.trans (h.u.trans (Nat.le_self_pow (by decide : 1536 ≠ 0) _))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

theorem record_parameters (D X : ℕ) (p : 0 < D) (h : 2^(1000000000000000*D) ≤ X) :
    ∃ n ≥ D, (2^n)^1000000000000000 ≤ X ∧ X ≤ (2^n)^10000000000000000 := by
  have b := log_band X (lt_of_lt_of_le (by positivity) h)
  have a := b.below h
  let n := Nat.log 2 X / 1000000000000000
  have dn : D ≤ n := by unfold n;omega
  refine ⟨n,dn,?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold n;omega)).trans b.1
  rw [← pow_mul]
  exact b.2.le.trans (Nat.pow_le_pow_right (by decide) (by unfold n;omega))

structure Route where
  Z : ℕ
  E : ℕ
  F : ℕ
  G : ℕ
  M : ℕ
  B : ℕ
  C : ℕ
  D : ℕ

structure Laid (s : Scales) (X : ℕ) (r : Route) : Prop where
  z : s.Y^20000000 ≤ r.Z
  e : r.E=(s.Y^50000000)^(2*2048)*r.Z
  f : r.F=s.Y^50000000*r.E
  g : r.G=s.Y^200*r.F
  m : r.M=s.Y^200*r.G
  b : r.B=(s.Y^100)^2*r.M
  c : r.C=((s.n^200)^2)^128*r.B
  d : r.D=((s.U^3)^2)^128*r.C
  lo : s.U^4*r.D ≤ X
  hi : X ≤ 2*(s.U^4*r.D)

theorem total_ratio (y n u z : ℕ) :
    u^4*(((u^3)^2)^128*(((n^200)^2)^128*((y^100)^2*(y^200*(y^200*
    (y^50000000*((y^50000000)^(2*2048)*z))))))) =
    (u^772*n^51200*y^204850000600)*z := by
  simp only [← pow_mul,← mul_assoc (y^_),← pow_add]
  rw [← mul_assoc (u^4),← pow_add]
  simp only [mul_assoc]
  rfl

theorem quotient_choice {r X z : ℕ} (p : 0 < r) (q : 0 < z) (h : r*z ≤ X) :
    ∃ a ≥ z, r*a ≤ X ∧ X ≤ 2*(r*a) := by
  have l : z ≤ X/r := (Nat.le_div_iff_mul_le p).mpr (by rwa [mul_comm])
  have u := Nat.mod_lt X p
  have m := Nat.mod_add_div X r
  refine ⟨X/r,l,Nat.mul_div_le _ _,?_⟩
  have v : r ≤ r*(X/r) := Nat.le_mul_of_pos_right _ (q.trans_le l)
  omega

theorem lay {s : Scales} {X : ℕ} (h : Chosen s) (lb : s.Y^1000000000000000 ≤ X) :
    ∃ r, Laid s X r := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have yu : 0 < s.U := by omega
  have yn : 0 < s.n := by omega
  have y : 0 < s.Y := by omega
  have hq : (s.U^772*s.n^51200*s.Y^204850000600)*s.Y^20000000 ≤ X := by
    apply le_trans _ lb
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (v.trans w) _) (Nat.pow_le_pow_left w _)))).trans
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right y (by decide)
  obtain ⟨z,a,b,c⟩ := quotient_choice (by positivity) (by positivity) hq
  rw [← total_ratio] at b c
  let e := (s.Y^50000000)^(2*2048)*z
  let f := s.Y^50000000*e
  let g := s.Y^200*f
  let m := s.Y^200*g
  let t := (s.Y^100)^2*m
  let i := ((s.n^200)^2)^128*t
  let k := ((s.U^3)^2)^128*i
  exact ⟨⟨z,e,f,g,m,t,i,k⟩,a,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b,c⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

structure PathBounds (X : ℕ) (r : Route) : Prop where
  pos : 0 < r.Z
  ze : r.Z ≤ r.E
  ef : r.E ≤ r.F
  fg : r.F ≤ r.G
  gm : r.G ≤ r.M
  mb : r.M ≤ r.B
  bc : r.B ≤ r.C
  cd : r.C ≤ r.D
  dx : r.D ≤ X
  fg1 : 384*r.E < r.F
  fg2 : 384*r.F < r.G
  fg3 : 384*r.G < r.M
  bg : 384*r.M < r.B
  endgap : 1000000*(384*r.D) < X

theorem separate_scales {x z t : ℕ} (h : 384 < x) (p : 0 < z) (e : t=x*z) :
    z ≤ t ∧ 384*z < t := by
  rw [e]
  exact ⟨Nat.le_mul_of_pos_left _ (by omega),Nat.mul_lt_mul_of_pos_right h p⟩

theorem above_base {x k n : ℕ} (h : k < x) (e : n ≠ 0) : k < x^n :=
  h.trans_le (Nat.le_self_pow e _)

theorem Laid.forward {s : Scales} {X : ℕ} {r : Route} (t : Laid s X r) (h : Chosen s) :
    PathBounds X r := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have up : 0 < s.U := by omega
  have np : 0 < s.n := by omega
  have yp : 0 < s.Y := by omega
  have y : 384 < s.Y := by omega
  have a := above_base y (by decide : 50000000 ≠ 0)
  have b := above_base y (by decide : 200 ≠ 0)
  have p := lt_of_lt_of_le (show 0 < s.Y^20000000 by positivity) t.z
  have ze : r.Z ≤ r.E := by rw [t.e];exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ef,g1⟩ := separate_scales a (p.trans_le ze) t.f
  obtain ⟨fg,g2⟩ := separate_scales b (p.trans_le (ze.trans ef)) t.g
  obtain ⟨gm,g3⟩ := separate_scales b (by omega) t.m
  obtain ⟨mb,g4⟩ := separate_scales (show 384 < (s.Y^100)^2 by rw [← pow_mul];exact b) (by omega) t.b
  have bc : r.B ≤ r.C := by rw [t.c];exact Nat.le_mul_of_pos_left _ (by positivity)
  have cd : r.C ≤ r.D := by rw [t.d];exact Nat.le_mul_of_pos_left _ (by positivity)
  have dx := (Nat.le_mul_of_pos_left r.D (show 0 < s.U^4 by positivity)).trans t.lo
  refine ⟨p,ze,ef,fg,gm,mb,bc,cd,dx,g1,g2,g3,g4,?_⟩
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (above_base (by omega : 1000000*384 < s.U)
    (by decide : 4 ≠ 0)) (by omega : 0 < r.D)).trans_le t.lo

theorem Laid.backward {s : Scales} {X : ℕ} {r : Route} (t : Laid s X r) (h : Chosen s) :
    X ≤ s.U^10000000000000000*r.D ∧ X ≤ s.U^780*r.C ∧ X ≤ s.n^60000*r.B ∧
    X ≤ s.Y^1000*r.F := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have up : 0 < s.U := by omega
  have np : 0 < s.n := by omega
  have yp : 0 < s.Y := by omega
  have d : X ≤ s.U^5*r.D := by
    apply t.hi.trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (raised up (by omega) (by decide))
  have c : X ≤ s.U^780*r.C := by
    apply d.trans
    rw [t.d,← mul_assoc,← pow_mul,← pow_mul,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right up (by decide))
  have b : X ≤ s.n^60000*r.B := by
    apply c.trans
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v _)).trans
    rw [t.c,← mul_assoc,← pow_mul,← pow_mul,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np (by decide))
  refine ⟨d.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right up (by decide))),c,b,?_⟩
  have nb : s.n^60000 ≤ s.Y := by rw [h.y];exact h.an.pow (by decide)
  apply b.trans
  apply (Nat.mul_le_mul_right _ nb).trans
  rw [t.b,t.m,t.g,← pow_mul,← mul_assoc,← pow_succ',← mul_assoc,← pow_add,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right yp (by decide))

theorem Laid.space {s : Scales} {X : ℕ} {r : Route} (t : Laid s X r) (h : Chosen s) :
    16*(384*r.E)*s.T^68 ≤ X ∧ s.J*X*s.Y^19 ≤ s.Y^10000*r.F ∧ X ≤ s.Y^50000*r.M := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have yp : 0 < s.Y := by omega
  have f := t.backward h |>.2.2.2
  obtain ⟨_,_,_,fg,gm,mb,bc,cd,dx,_⟩ := t.forward h
  refine ⟨?_,?_,f.trans (Nat.mul_le_mul (Nat.pow_le_pow_right yp (by decide)) (fg.trans gm))⟩
  · apply le_trans _ (show r.F ≤ X by omega)
    rw [t.f,Scales.T,← pow_mul,← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ (raised yp (by omega) (by decide))
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : s.J ≤ s.Y) f)).trans
  rw [← mul_assoc,← pow_succ',mul_right_comm,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right yp (by decide))

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

open Filter
end Mirror




namespace Mirror
open OMA.S_oeis_a367950 Finset

theorem cost_power {a b c w i j : ℕ} (p : 0 < w)
    (x : a ≤ w) (y : b ≤ w) (z : c ≤ w) (e : i+3 ≤ j) : a*b*c*w^i ≤ w^j := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul x y) z)).trans
  rw [show w*w*w = w^3 by ring,← pow_add]
  exact Nat.pow_le_pow_right p (by omega)

structure Prices (s : Scales) : Prop where
  rounds : s.U*s.Y*384*s.P^19 ≤ s.Y^50000000
  first : s.U*s.Y*384*s.Y^19 ≤ s.Y^50000000
  second : s.U*s.Y*384*s.Y^19 ≤ s.Y^200
  third : s.U*s.Y*384*s.Y^21 ≤ s.Y^200
  big : 76800*s.U*s.Y*s.Y^21 ≤ s.Y^100
  mid : 76800*s.U*s.n*s.n^33 ≤ s.n^200
  small : 76800*s.U*s.U*s.m^33 ≤ s.U^3
  last : s.U*s.U*384*2 ≤ s.U^4
  top : 8*loss (s.L^14) ≤ s.Y^21
  center : 8*loss (s.L^14) ≤ s.n^33
  low : 8*loss (s.H^14) ≤ s.m^33

theorem Chosen.prices {s : Scales} (h : Chosen s) : Prices s := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have mp := h.am.1
  have up : 0 < s.U := by omega
  have np : 0 < s.n := by omega
  have yp : 0 < s.Y := by omega
  have a := v.trans w
  have b {i j : ℕ} := @cost_power s.U s.Y 384 s.Y i j yp a le_rfl (by omega)
  have d := (h.an.costs h.l).2.1
  refine ⟨?_,b (by decide),b (by decide),b (by decide),
    cost_power yp (by omega) a le_rfl (by decide),
    cost_power np (by omega) v le_rfl (by decide),?_,?_,?_,d,(h.am.costs h.h).2.1⟩
  · rw [h.powers.1,← pow_mul]
    exact b (by decide)
  · rw [mul_comm 76800,mul_right_comm s.U 76800,mul_assoc (s.U*s.U)]
    have t : 76800*s.m^33 ≤ s.U :=
      (raised (by omega : 0 < s.m) (by omega) (by decide : 33+1 ≤ 2000)).trans h.u
    exact (Nat.mul_le_mul_left _ t).trans_eq (by ring)
  · rw [mul_assoc (s.U*s.U)]
    apply (Nat.mul_le_mul_left _ (by omega : 384*2 ≤ s.U)).trans
    rw [show s.U*s.U*s.U=s.U^3 by ring]
    exact Nat.pow_le_pow_right up (by decide)
  apply d.trans
  have t : s.n^33 ≤ s.Y := by rw [h.y];exact h.an.pow (by decide)
  exact t.trans (Nat.le_self_pow (by decide) _)

theorem Chosen.thresholds {s : Scales} (h : Chosen s) :
    s.J ≤ s.T ∧ s.W ≤ s.T ∧ s.J ≤ s.V ∧ s.J*s.V^2 ≤ s.tiles ∧
    0 < s.tiles ∧ s.tiles ≤ s.n ∧ (3*s.tiles)^2 ≤ s.L ∧ 3*s.tiles ≤ 2^s.f := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have up : 0 < s.U := by omega
  have a : 3*s.tiles ≤ s.U^4097 := by
    rw [Scales.tiles,← mul_assoc]
    exact raised up (by omega) (by decide)
  have b : (3*s.tiles)^2 ≤ s.n := by
    apply (Nat.pow_le_pow_left a _).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up (by decide : 4097*2 ≤ 20000)).trans h.u'
  have c := (Nat.le_self_pow (by decide : 2 ≠ 0) (3*s.tiles)).trans b
  refine ⟨(u.trans (v.trans w)).trans (Nat.le_self_pow (by decide : 200000 ≠ 0) _),
    Nat.pow_le_pow_left w _,u.trans (Nat.le_self_pow (by decide : 1536 ≠ 0) _),?_,
    by unfold Scales.tiles;positivity,by omega,b.trans (h.an.mega h.l).1,c.trans h.small_scales.2.2.2⟩
  apply (Nat.mul_le_mul_right _ u).trans
  unfold Scales.V Scales.tiles
  rw [← pow_mul,← pow_succ']
  exact (Nat.pow_le_pow_right up (by decide : 1536*2+1 ≤ 4096)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem Chosen.boundaries {s : Scales} (h : Chosen s) :
    128*s.T ≤ s.Y^20000000 ∧ s.P^17 ≤ s.Y^20000000 ∧
    s.Y^600000 ≤ s.Y^20000000 ∧ s.Y ≤ s.Y^20000000 := by
  obtain ⟨j,u,v,w,_⟩ := h.many
  have yp : 0 < s.Y := by omega
  refine ⟨raised yp (by omega) (by decide : 200000+1 ≤ 20000000),?_,
    Nat.pow_le_pow_right yp (by decide),Nat.le_self_pow (by decide) _⟩
  rw [h.powers.1,← pow_mul]
  exact Nat.pow_le_pow_right yp (by decide)

theorem Chosen.last_scale {s : Scales} {X : ℕ} (h : Chosen s) (x : s.Y^1000000000000000 ≤ X) :
    s.P^17 ≤ X/s.tiles+1 ∧ s.tiles ≤ X ∧ X/s.tiles+1 ≤ X := by
  obtain ⟨j,u,v,w,y⟩ := h.many
  have yp : 0 < s.Y := by omega
  obtain ⟨_,_,_,_,tp,tn,_⟩ := h.thresholds
  have tx : s.tiles ≤ X := tn.trans (w.trans ((Nat.le_self_pow (by decide) _).trans x))
  have a : s.P^17 ≤ X/s.tiles := by
    rw [Nat.le_div_iff_mul_le tp,h.powers.1,← pow_mul]
    apply (Nat.mul_le_mul_left _ (tn.trans w)).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right yp (by decide)).trans x
  have tj : 1 < s.tiles :=
    ((show 1 < s.U by omega).trans_le (Nat.le_self_pow (by decide : 4096 ≠ 0) _)).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨a.trans (Nat.le_add_right _ _),tx,Nat.div_lt_self (tp.trans_le tx) tj⟩

end Mirror

namespace Mirror
open OMA.S_oeis_a367950 Finset

theorem Chosen.tier {s : Scales} (h : Chosen s) :
    Tier s.P s.L s.Q s.H s.R s.I s.f := by
  obtain ⟨_,p,q,r⟩ := h.plenty
  obtain ⟨lp,up⟩ := h.an.mega h.l
  obtain ⟨lq,uq⟩ := h.am.mega h.h
  exact ⟨p,q,r,h.an.sep lp up h.p h.powers.2.1 h.d1,
    h.am.sep lq uq h.q h.powers.2.2 h.d2,h.small_scales.2.2.1,
    all_adjust h.small_scales.2.1⟩

structure Arena (s : Scales) (X : ℕ) (r : Route) : Prop where
  chosen : Chosen s
  layout : Laid s X r
  lower : s.Y^1000000000000000 ≤ X
  upper : X ≤ s.Y^10000000000000000
  stage : Stage 10000000000000000 X s.U

theorem arena_for (C : ℕ) : ∃ s X r, Arena s X r ∧ C ≤ s.l := by
  obtain ⟨D,f⟩ := choose_scales C
  obtain ⟨X,x,pk⟩ := peaks (by decide : 2 ≤ 10000000000000000) (2^(1000000000000000*(D+1)))
  obtain ⟨n,d,a,b⟩ := record_parameters _ _ (by omega) x.le
  obtain ⟨s,h,e,c⟩ := f n (by omega)
  rw [← e,← h.y] at a b
  obtain ⟨r,l⟩ := lay h a
  obtain ⟨j,u,_⟩ := h.many
  exact ⟨s,X,r,⟨h,l,a,b,pk,by decide,lt_of_le_of_lt (Nat.zero_le _) x,by omega⟩,c⟩

theorem Arena.high_margin {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r)
    {z : ℕ} (l : s.P^17 ≤ z) (w : z ≤ X) : Margin s.P s.L z := by
  have h := a.chosen
  obtain ⟨j,u,v,n,y⟩ := h.many
  obtain ⟨p,q⟩ := h.an.mega h.l
  exact margin (by omega) (by omega) (h.an.1.trans p) l
    ((w.trans a.upper).trans (Nat.pow_le_pow_left y _)) (h.an.pool p q h.p).2

theorem Arena.small_margin {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r)
    {z : ℕ} (l : r.Z ≤ z) (w : z ≤ X) : Margin s.Y s.n z := by
  have h := a.chosen
  obtain ⟨j,u,v,n,y⟩ := h.many
  obtain ⟨p,q⟩ := h.an.mega h.l
  have lb : s.Y^17 ≤ z := (Nat.pow_le_pow_right (by omega : 0 < s.Y)
    (by decide : 17 ≤ 20000000)).trans (a.layout.z.trans l)
  exact margin (by omega) (by omega) h.an.1 lb (w.trans a.upper)
    (h.an.pool le_rfl (p.trans q) h.y).2

theorem Arena.margin {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r)
    (z : ℕ) (l : r.Z ≤ z) (w : z ≤ X) : Margin s.P s.L z :=
  a.high_margin (a.chosen.boundaries.2.1.trans (a.layout.z.trans l)) w

theorem Arena.endpoint {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r) :
    Endpoint X s.tiles := by
  have h := a.chosen
  obtain ⟨l,t,w⟩ := h.last_scale a.lower
  obtain ⟨_,_,_,_,tp,_,b,c⟩ := h.thresholds
  exact last_available h.tier.top h.tier.ad (a.high_margin l w) tp t b c

theorem prepare {m b : ℕ} (mb : m ≤ b)
    (init : ∀ S : Draw, S.All (fun z => b < z ∧ Cube (sopf z)) →
      (S.map (fun z => z-m)).avg hit = 0 ∧ (S.map (fun z => z-m)).All (fun z => 0 < z)) :
    ∃ s X r, Arena s X r ∧ ∃ A : Draw, Track X s.U r.Z 0 A ∧ Rigid s.J s.T 0 A := by
  obtain ⟨c,k⟩ := scale_growth 10
  obtain ⟨s,X,r,a,u⟩ := arena_for (b+c+1)
  have h := a.chosen
  obtain ⟨l,_,_,lj,_⟩ := h.order
  have w : s.l ≤ s.J.factorial :=
    lj.trans (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl))
  have f := representatives (show 100 ≤ s.J.factorial by omega) (k _ (by omega))
  have g := factorial_small h.al h.d2 h.d1 h.j
  have y : 2^(s.J.factorial^13) ≤ s.Y := by rw [h.y];exact Nat.pow_le_pow_right (by decide) g
  exact ⟨s,X,r,a,start_path mb (by omega : b < s.J.factorial) f
    (y.trans (h.boundaries.2.2.2.trans a.layout.z)) init⟩

theorem Arena.opening {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    {A : Draw} (ht : Track X s.U r.Z 0 A) (hr : Rigid s.J s.T 0 A) :
    ∃ B : Draw, Track X s.U r.E 4096 B ∧ Strong N s.T X B ∧ Major N s.T X s.J B := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  obtain ⟨p,_,ef,fg,gm,mb,bc,cd,dx,_⟩ := t.forward h
  have d := h.tier.at_scales h.arcs a.margin
  have g := above_base (by omega : 384 < s.Y) (by decide : 50000000 ≠ 0)
  have le : (s.Y^50000000)^(2*2048)*r.Z ≤ X := by rw [← t.e];omega
  obtain ⟨B,hb,rb⟩ := rounds a.stage ht hr p g a.upper h.prices.rounds d 2048 le
  rw [← t.e] at hb
  exact ⟨B,hb,rb.on_grid hb.1 a.stage.2.2.1 h.thresholds.1 (by omega) (t.space h).1⟩

theorem Arena.buffer_at {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r)
    {z : ℕ} (l : r.Z ≤ z) (w : z ≤ X) : ∃ S, Raw S z (s.Y^19) := by
  have h := a.chosen
  have m := h.small_scales.1.2.2.1
  obtain ⟨S,b,c⟩ := buffer h.plenty.1 (all_adjust h.small_scales.1) (a.small_margin l w) (by omega)
  exact ⟨S,b,by simpa only [Nat.cast_pow] using c⟩

theorem Arena.middle {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    (gn : 4096*X ≤ N) {A : Draw} (ht : Track X s.U r.Z 0 A) (hr : Rigid s.J s.T 0 A) :
    ∃ B M : Draw, Prefix N s.T X s.J s.U r.M 4099 B M ∧ Raw M r.M (s.Y^21) := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  have yp : 0 < s.Y := by omega
  obtain ⟨p,ze,ef,fg,gm,mb,bc,cd,dx,g1,g2,g3,_⟩ := t.forward h
  obtain ⟨D,d,sg,mj⟩ := a.opening (N:=N) ht hr
  obtain ⟨B,b⟩ := a.buffer_at (z:=r.F) (by omega) (by omega)
  obtain ⟨C,c⟩ := a.buffer_at (z:=r.G) (by omega) (by omega)
  have low := h.boundaries.2.2.1.trans (t.z.trans (by omega : r.Z ≤ r.M))
  obtain ⟨M,m⟩ := split_sample h.plenty.1 (all_adjust h.small_scales.1)
    (a.small_margin (by omega : r.Z ≤ r.M) (by omega)) low
  have raw : Raw M r.M (s.Y^21) := ⟨m.1,by simpa only [Nat.cast_pow] using m.2.1⟩
  obtain ⟨_,small,short⟩ := t.space h
  have e : Rejects N s.T X (s.Y^10000) M := by
    intro k hk ho
    obtain ⟨l,w'⟩ := time_grid hk
    simpa only [Nat.cast_pow,amp] using m.outside (by omega) short l w' ho
  have pr := h.prices
  exact ⟨_,M,buffers a.stage gn (by omega) (by positivity) d sg mj b c raw e
    g1 g2 g3 (by omega)
    (Cost.raw (by omega) a.upper pr.first t.f.symm.le)
    (Cost.raw (by omega) a.upper pr.second t.g.symm.le)
    (Cost.raw (by omega) a.upper pr.third t.m.symm.le) small,raw⟩

def Scales.samples (s : Scales) (A : Draw) (Z : ℕ) : Prop := Rich A s.P s.L s.Q s.H s.R s.I Z

theorem Arena.supply {s : Scales} {X : ℕ} {r : Route} (a : Arena s X r)
    {z : ℕ} (l : r.Z ≤ z) (Y : ℕ) (zy : z ≤ Y) (yx : Y ≤ X) : ∃ S, s.samples S Y :=
  a.chosen.tier.single (a.margin Y (l.trans zy) yx)

theorem Arena.big {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    (gn : 4096*X ≤ N) {A M : Draw} (ht : Prefix N s.T X s.J s.U r.M 4099 A M)
    (raw : Raw M r.M (s.Y^21)) :
    ∃ B S : Draw, Prefix N s.T X s.J s.U r.B 4100 B S ∧ s.samples S r.B := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  obtain ⟨p,ze,ef,fg,gm,mb,bc,cd,dx,_,_,_,bg,_⟩ := t.forward h
  have yp : 0 < s.Y := by omega
  have tp : 0 < s.T := by unfold Scales.T;positivity
  have q : 128*s.T ≤ r.B := h.boundaries.1.trans (t.z.trans (by omega))
  obtain ⟨S,b⟩ := h.tier.single (a.margin r.B (by omega) (by omega))
  have wb := batch_windows b.1 b.2.2.1 h.resolutions.1 h.prices.top tp q (by omega) gn
  have wm : Window M N r.M s.T ((s.Y^21:ℕ):ℝ) :=
    raw_window (sample_fits raw.1 (by omega)) raw.2
  refine ⟨_,S,ht.step a.stage gn (by omega) tp (by omega) (by positivity) (r:=s.Y^100)
    (by positivity) bg (by omega) t.b.le wm wb (Tail.start le_rfl le_rfl _) b.1 ?_,b⟩
  exact Cost.raw (by omega) a.upper (price h.prices.big) t.b.symm.le

theorem Arena.refine_top {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    (gn : 4096*X ≤ N) {A B : Draw} (ht : Prefix N s.T X s.J s.U r.B 4100 A B)
    (b : s.samples B r.B) :
    ∃ C S : Draw, Prefix N s.T X s.J s.U r.C 4228 C S ∧ s.samples S r.C ∧
      Tail N s.T X X s.W (amp C N) := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  obtain ⟨p,ze,ef,fg,gm,mb,bc,cd,dx,_⟩ := t.forward h
  have np : 0 < s.n := by omega
  have yp : 0 < s.Y := by omega
  have tp : 0 < s.T := by unfold Scales.T;positivity
  have q : 128*s.T ≤ r.B := h.boundaries.1.trans (t.z.trans (by omega))
  have wb := batch_windows b.1 b.2.2.1 h.resolutions.1 h.prices.center tp q (by omega) gn
  have back := (t.backward h).2.2.1
  have prod := production (T:=s.T) (a.supply (by omega : r.Z ≤ r.B))
    (fun g => ⟨g.1,g.2.2.1⟩) h.resolutions.1 h.prices.center tp q back gn
  have x : X ≤ s.n^10000000000000000*r.B :=
    back.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np (by decide)))
  have gap : 384 < (s.n^200)^2 := by rw [← pow_mul];exact above_base (by omega) (by decide)
  rw [t.c]
  exact ht.batch a.stage gn (by omega) tp h.resolutions.1.pos (by omega) (by positivity)
    gap wb (Tail.start le_rfl le_rfl _) b x h.prices.mid prod (by rw [← t.c];omega)

theorem Arena.refine_mid {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    (gn : 4096*X ≤ N) {A B : Draw} (ht : Prefix N s.T X s.J s.U r.C 4228 A B)
    (b : s.samples B r.C) (tail : Tail N s.T X X s.W (amp A N)) :
    ∃ D S : Draw, Prefix N s.T X s.J s.U r.D 4356 D S ∧ s.samples S r.D ∧
      Tail N s.T X X s.V (amp D N) := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  obtain ⟨p,ze,ef,fg,gm,mb,bc,cd,dx,_⟩ := t.forward h
  have mp : 0 < s.m := lt_of_lt_of_le (by decide) h.am.1
  have up : 0 < s.U := by omega
  have wp := h.resolutions.1.pos
  have q : 128*s.W ≤ r.C := (Nat.mul_le_mul_left _ h.thresholds.2.1).trans
    (h.boundaries.1.trans (t.z.trans (by omega)))
  have wb := batch_windows b.1 b.2.2.2.1 h.resolutions.2 h.prices.low wp q (by omega) gn
  have back := (t.backward h).2.1
  have prod := production (T:=s.T) (a.supply (by omega : r.Z ≤ r.C))
    (fun g => ⟨g.1,g.2.2.2.1⟩) h.resolutions.2 h.prices.low wp q back gn
  have gap : 384 < (s.U^3)^2 := by rw [← pow_mul];exact above_base (by omega) (by decide)
  rw [t.d]
  exact ht.batch a.stage gn (by omega) wp h.resolutions.2.pos (by omega) (by positivity)
    gap wb tail b (back.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right up (by decide)))) h.prices.small prod (by rw [← t.d];omega)

theorem Arena.finish {s : Scales} {X : ℕ} {r : Route} {N : ℕ} (a : Arena s X r)
    (gn : 4096*X ≤ N) {A B : Draw} (ht : Prefix N s.T X s.J s.U r.D 4356 A B)
    (tail : Tail N s.T X X s.V (amp A N)) : False := by
  have h := a.chosen
  have t := a.layout
  obtain ⟨j,u,v,w,_⟩ := h.many
  have up : 0 < s.U := by omega
  have x := (Nat.le_self_pow (by decide) _).trans a.lower
  obtain ⟨_,_,jv,cv,_⟩ := h.thresholds
  have price' := Cost.suffix (t.backward h).1 h.prices.last t.lo
  exact ht.run.close a.stage (H:=s.U^4096) (n:=s.tiles) (by positivity) rfl a.endpoint
    (by omega) (t.forward h).endgap gn (by omega) jv cv ht.major ht.off tail price' (by omega)

theorem all_seen (m : ℕ) (hm : 0 < m) : Vis m := by
  by_contra hn
  obtain ⟨b,init⟩ := first_draw hm hn
  obtain ⟨s,X,r,a,A,ht,hr⟩ := prepare (le_max_left m b) (fun S h =>
    init S (Draw.all_imp h fun _ e => ⟨(le_max_right _ _).trans_lt e.1,e.2⟩))
  have gn : 4096*X ≤ 4096*X := le_rfl
  obtain ⟨B,M,mid,raw⟩ := a.middle gn ht hr
  obtain ⟨C,S,hc,c⟩ := a.big gn mid raw
  obtain ⟨D,T,hd,d,w⟩ := a.refine_top gn hc c
  obtain ⟨E,_,he,_,z⟩ := a.refine_mid gn hd d w
  exact a.finish gn he z

theorem permutation : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := bijective all_seen

end Mirror

#print axioms Mirror.permutation
