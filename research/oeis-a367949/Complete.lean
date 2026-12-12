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

namespace OMA.S_oeis_a367949

/-- Sum of the distinct prime factors. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- Greedy next term: least unused positive k with sopf(last + k) a perfect square.
The list holds the terms so far, most recent first. -/
noncomputable def nxt (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ IsSquare (sopf (l.headI + k))}

/-- Terms so far, most recent first; starts with a(1) = 1. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nxt (build n) :: build n

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).headI

end OMA.S_oeis_a367949

namespace Mirror
open OMA.S_oeis_a367949 Finset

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
  · unfold sopf
    rw [he,e,one_mul]



end Mirror

namespace Mirror
open OMA.S_oeis_a367949 Finset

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
    (hx : L^100 ≤ x) (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251)
    (hy : 3*x^400 ≤ y) (hy' : y ≤ 5*x^400)
    (hp : P ⊆ (x^400).primesLE) (hq : Q ⊆ (x^400).primesLE)
    (cp : x^400 ≤ L^2*P.card) (cq : x^400 ≤ L^2*Q.card) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ v < L^60, ∃ i : ℕ, (a+i)^2+v+2*x^400=y+a^2+p+q := by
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
  rw [show (a+i)^2=a^2+2*a*i+i^2 by ring]
  omega

end Mirror

namespace Mirror
open OMA.S_oeis_a367949 Finset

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

theorem root_scale {D Z : ℕ} (hz : 100 ≤ Z) (hd : Z^50200 ≤ D) :
    ∃ x : ℕ, Z^100 ≤ x ∧ x^502 ≤ D ∧ D < 2*x^502 := by
  have ex : ∃ n : ℕ, D < n^502 :=
    ⟨D+1,lt_of_lt_of_le (Nat.lt_succ_self _) (by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos D) (by decide : 1 ≤ 502))⟩
  let t := Nat.find ex
  have ht : D < t^502 := Nat.find_spec ex
  have hu : Z^100 < t := by
    by_contra! hn
    apply ht.not_ge
    exact (Nat.pow_le_pow_left hn 502).trans (by rw [← pow_mul];exact hd)
  let x := t-1
  have h1 : x < t := by unfold x;omega
  have h2 : x+1 = t := by omega
  have low : Z^100 ≤ x := by omega
  have big : 2*502 ≤ x := by
    have pos : 0 < Z := by omega
    have h : Z^2 ≤ x := (Nat.pow_le_pow_right pos (by decide : 2 ≤ 100)).trans low
    nlinarith
  refine ⟨x,low,le_of_not_gt (Nat.find_min ex h1),ht.trans_le ?_⟩
  apply le_of_mul_le_mul_right _ (by omega : 0 < x)
  rw [← h2]
  exact (root_step x 502 big).trans
    ((Nat.mul_le_mul_right _ (show x+2*502 ≤ 2*x by omega)).trans_eq (by ring))

theorem room_adjust {D Z P L : ℕ} (hl : 100 ≤ L) (hz : L ≤ Z) (hp : Z^100000 ≤ P)
    (hd : P ≤ L^3*D) (hu : D ≤ L^3*P) :
    ∃ x : ℕ, Z^100 ≤ x ∧ 2*x^502 ≤ D ∧ D < 4*x^502 ∧ L^3*x^400 < P := by
  have p : 0 < Z := by omega
  have pl : 0 < L := by omega
  have eq : Z^50200 ≤ D/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
    calc
      _ ≤ Z^3*(Z^50200*Z) := Nat.mul_le_mul (Nat.pow_le_pow_left hz _) (Nat.mul_le_mul_left _ (by omega))
      _ = Z^(3+50201) := by rw [pow_add,pow_succ Z 50200]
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
    _ < x^502 := pow_lt_pow_right₀ (by omega) (by decide)
    _ ≤ _ := (lo.trans (Nat.div_le_self _ 2)).trans hu

theorem square_center {D b x L : ℕ} (hl : 100 ≤ L) (hx : L^100 ≤ x)
    (hb : b ≤ x) (hd : 2*x^502 ≤ D) (hu : D < 4*x^502) :
    ∃ a y : ℕ, x^251 ≤ a ∧ a ≤ 2*x^251 ∧ 3*x^400 ≤ y ∧ y ≤ 5*x^400 ∧
      D+b+L^60+2*x^400=1+y+a^2 := by
  have pl : 0 < L := by omega
  have xl : L ≤ x := by simpa using (Nat.pow_le_pow_right pl (by decide : 1 ≤ 100)).trans hx
  have px : 0 < x := by omega
  have h1 : 3*x^400 ≤ x^502 := power_room px (by omega) (by decide)
  have h2 : x ≤ x^400 := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)
  have h3 : 5*x^251 ≤ x^400 := power_room px (by omega) (by decide)
  have h4 : 0 < x^251 := by positivity
  have h5 : 1 ≤ L^60 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h6 := (Nat.pow_le_pow_right pl (by decide : 60 ≤ 100)).trans hx
  have h7 : x ≤ x^251 := by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 251)
  let T := D+b-2*x^400
  let a := T.sqrt
  have lo : x^251 ≤ a := Nat.le_sqrt'.mpr (by rw [← pow_mul,show 251*2=502 by decide];unfold T;omega)
  have sa : a^2 ≤ T := Nat.sqrt_le' _
  have hi : a ≤ 2*x^251 := by
    have up : T ≤ (2*x^251)^2 := by
      rw [mul_pow,← pow_mul,show 251*2=502 by decide,show (2:ℕ)^2=4 by decide]
      unfold T
      omega
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge (sa.trans up)
  have he : T < a^2+2*a+1 := by
    rw [show a^2+2*a+1=(a+1)^2 by ring]
    exact Nat.lt_succ_sqrt' _
  unfold T at sa he
  exact ⟨a,D+b+L^60+2*x^400-(1+a^2),lo,hi,by omega,by omega,by omega⟩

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

def SmallScale (P L m : ℕ) : Prop :=
  P = 2^L ∧ 100 ≤ L ∧ 100 ≤ m ∧ m^10 ≤ 2^m ∧ L^60 ≤ 2^(12*m) ∧
    12*m*m^10 ≤ L ∧ (2^m+L)^100000 ≤ P

def Completes (P L m D : ℕ) (F : Finset ℕ) (u : ℕ) : Prop :=
  0 < u ∧ u ≤ P^3 ∧ IsSquare (D+sopf u) ∧ u.primeFactors.card ≤ m^10+2 ∧
  ∀ p ∈ u.primeFactors, p ∉ F ∧ L^3*p < P

theorem complete_square {P L m D : ℕ} {F : Finset ℕ} (h : SmallScale P L m)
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
  obtain ⟨a,y,hlo,hhi,yl,yh,rel⟩ := square_center hl hx' bl lo hi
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
    exact ⟨a+i,by rw [← sq];omega⟩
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

#print axioms Mirror.room_adjust
#print axioms Mirror.square_center
#print axioms Mirror.prime_complements
#print axioms Mirror.pick_primes
#print axioms Mirror.complete_square
