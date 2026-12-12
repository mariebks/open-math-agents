import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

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

#print axioms Shannon.scale_growth
#print axioms Shannon.binary_primes
#print axioms Shannon.primes_outside
#print axioms Shannon.Attains.enlarge
#print axioms Shannon.Attains.add_mem
#print axioms Shannon.Attains.bound
#print axioms Shannon.Strip.pair
#print axioms Shannon.grow_pairs
#print axioms Shannon.dense_pair
#print axioms Shannon.seed_strip
#print axioms Shannon.amplify_strip
#print axioms Shannon.residue_choices
#print axioms Shannon.sum_same_residue
#print axioms Shannon.get_residues
#print axioms Shannon.fill_residues
#print axioms Shannon.Strip.insert
#print axioms Shannon.double_interval
#print axioms Shannon.extend_interval
#print axioms Shannon.spare_primes
#print axioms Shannon.high_prime
#print axioms Shannon.pairs_primes
#print axioms Shannon.cost_estimates
#print axioms Shannon.initial_strip
#print axioms Shannon.residue_supply
#print axioms Shannon.consecutive_strip
#print axioms Shannon.digit_interval
