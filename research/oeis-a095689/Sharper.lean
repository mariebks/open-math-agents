import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card

/-!
# A shorter deadline for the inverse of the greedy progression-destroying permutation

Sources: https://oeis.org/A095689 and https://oeis.org/A094870
P. Hegarty, Permutations avoiding arithmetic patterns (2004), §3, DOI 10.37236/1792.

Sequence definitions from @gblacher2. The Block, Greedy, blockIndexUnique and
sequence-interface lemmas through actualGreedy are adapted from @parton69,
who credits P. Hegarty and @kazionovm (notes #700405 and #700412).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a095689.R2.lean

This file uses a capacity on the two endpoints of every positive halving edge.
-/

namespace Halving

open Finset

/-- `terms n` is the list of the first `n` terms of A094870. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    let l := terms (n + 1)
    l ++ [sInf {t : ℕ | 0 < t ∧ t ∉ l ∧ ∀ i : ℕ, 1 ≤ i → 2 * i < n + 2 →
      (t : ℤ) - (l.getD (n + 1 - i) 0 : ℤ) ≠
        (l.getD (n + 1 - i) 0 : ℤ) - (l.getD (n + 1 - 2 * i) 0 : ℤ)}]

/-- A094870(n), the last entry of `terms n` (offset 1). -/
noncomputable def A094870 (n : ℕ) : ℕ := (terms n).getLastD 0

/-- A095689(n): the index k ≥ 1 at which A094870 takes the value n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ A094870 k = n}

private def Block (b : ℕ → ℕ) (t n i : ℕ) : Prop :=
  0 < i ∧ 2*i < n ∧ 2*b (n-i)=t+b (n-2*i)

private def Greedy (b : ℕ → ℕ) : Prop :=
  ∀ n t : ℕ, 0 < n → 0 < t → t < b n →
    (∃ j ∈ Icc 1 (n-1), b j=t) ∨ ∃ i, Block b t n i

private theorem blockIndexUnique {b : ℕ → ℕ} (hinj : Function.Injective b) {t n i m j : ℕ}
    (hn : Block b t n i) (hm : Block b t m j)
    (h : n-i=m-j ∨ n-2*i=m-2*j) : n=m := by
  obtain ⟨_,hn₀,hn⟩ := hn
  obtain ⟨_,hm₀,hm⟩ := hm
  rcases h with h | h
  · have he := congrArg b h
    have hl : n-2*i=m-2*j := hinj (by omega)
    omega
  · have he := congrArg b h
    have hm : n-i=m-j := hinj (by omega)
    omega

private def allowed (n : ℕ) : Set ℕ :=
  {t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠ 
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)}

private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (allowed (n+1))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,allowed,Nat.add_sub_cancel]

private theorem termsLength (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : 0 < n
    · rw [termsAppend hn]
      simp [ih]
    · have : n=0 := by omega
      subst n
      rfl

private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (allowed n) := by
  have ht : terms n=terms (n-1)++[sInf (allowed n)] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using termsAppend (n:=n-1) (by omega)
  rw [A094870,ht]
  simp

private theorem termsEntry {n : ℕ} (i : ℕ) (hi : i < n) : (terms n).getD i 0=A094870 (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · by_cases h : i < n
      · rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [termsLength]),
          ← List.getD_eq_getElem?_getD]
        exact ih h
      · have : i=n := by omega
        subst i
        rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [termsLength]),
          termsLength,Nat.sub_self]
        simpa using (valueEq (n:=n+1) (by omega)).symm
    · have hn : n=0 := by omega
      subst n
      have hi' : i=0 := by omega
      subst i
      rfl

private theorem termMem {n : ℕ} {j : ℕ} (hj : j ∈ Icc 1 n) : A094870 j ∈ terms n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hi : j-1 < n := by omega
  have hv := termsEntry (n:=n) (j-1) hi
  rw [Nat.sub_add_cancel h₁,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)] at hv
  rw [← hv]
  exact List.getElem_mem _

private theorem termMemRev {n t : ℕ} (ht : t ∈ terms n) : ∃ j ∈ Icc 1 n, A094870 j=t := by
  obtain ⟨i,hi,hval⟩ := List.mem_iff_getElem.mp ht
  rw [termsLength] at hi
  refine ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [← termsEntry i hi,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)]
  exact hval

private theorem allowedNonempty (n : ℕ) : (allowed n).Nonempty := by
  classical
  let l := terms (n-1)
  let m := l.toFinset.sup id
  have hMax (j : ℕ) : l.getD j 0 ≤ m := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => simp
    | some x =>
      have hx : x ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? h)
      exact (Finset.le_sup (f:=id) hx : x ≤ m)
  refine ⟨2*m+1,by omega,?_,?_⟩
  · intro hin
    have hm : 2*m+1 ≤ m := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hin)
    omega
  · intro i _ _ eq
    have hM : (l.getD (n-1-i) 0:ℤ) ≤ m := by exact_mod_cast hMax (n-1-i)
    have hL : (0:ℤ) ≤ l.getD (n-1-2*i) 0 := by positivity
    change ((2*m+1:ℕ):ℤ)-(l.getD (n-1-i) 0:ℤ)=
      (l.getD (n-1-i) 0:ℤ)-(l.getD (n-1-2*i) 0:ℤ) at eq
    omega

private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ allowed n := by
  rw [valueEq hn]
  exact Nat.sInf_mem (allowedNonempty n)

private theorem positiveValue {n : ℕ} (hn : 0 < n) : 0 < A094870 n := by
  by_cases h : 2 ≤ n
  · exact (valueAllowed h).1
  · have : n=1 := by omega
    subst n
    decide

private theorem greedyInjective : Function.Injective A094870 := by
  intro i j he
  suffices h : ∀ i j, i < j → A094870 i ≠ A094870 j by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hji he.symm).elim
  intro p q hpq heq
  by_cases hp : p=0
  · subst p
    have hz : A094870 0=0 := rfl
    have hpos := positiveValue (by omega : 0 < q)
    omega
  · have hnomem := (valueAllowed (by omega : 2 ≤ q)).2.1
    exact hnomem (heq ▸ termMem (mem_Icc.mpr ⟨by omega,by omega⟩))

private theorem actualGreedy : Greedy A094870 := by
  intro n t hn ht hlt
  have h₂ : 2 ≤ n := by
    by_contra hn'
    have he : n=1 := by omega
    have hb : A094870 1=1 := rfl
    rw [he,hb] at hlt
    omega
  by_cases hused : t ∈ terms (n-1)
  · exact Or.inl (termMemRev hused)
  · right
    have hnA : t ∉ allowed n := by
      intro h
      have he := Nat.sInf_le h
      rw [← valueEq h₂] at he
      omega
    have hx : ¬∀ i : ℕ, 1 ≤ i → 2*i < n →
        (t:ℤ)-((terms (n-1)).getD (n-1-i) 0:ℤ) ≠ 
         ((terms (n-1)).getD (n-1-i) 0:ℤ)-((terms (n-1)).getD (n-1-2*i) 0:ℤ) :=
      fun h => hnA ⟨ht,hused,h⟩
    push Not at hx
    obtain ⟨i,hi,hni,hEq⟩ := hx
    rw [termsEntry (n:=n-1) (n-1-i) (by omega),
      termsEntry (n:=n-1) (n-1-2*i) (by omega),
      show n-1-i+1=n-i by omega,show n-1-2*i+1=n-2*i by omega] at hEq
    exact ⟨i,by omega,hni,by omega⟩

theorem forward_upper {n : ℕ} (hn : 0 < n) : 2 * A094870 n < 3*n := by
  let U := (Icc 1 (n-1)).image A094870
  let F := (Icc 1 ((n-1)/2)).image (fun i => 2*A094870 (n-i) - A094870 (n-2*i))
  have hs : Icc 1 (A094870 n-1) ⊆ U ∪ F := by
    intro t ht
    obtain ⟨ht,hlt⟩ := mem_Icc.mp ht
    rcases actualGreedy n t hn ht (by omega) with ⟨j,hj,hje⟩ | ⟨i,hi,hni,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,hje⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,by omega⟩)
  have h := (card_le_card hs).trans (card_union_le _ _)
  have hu : U.card ≤ (Icc 1 (n-1)).card := card_image_le
  have hf : F.card ≤ (Icc 1 ((n-1)/2)).card := card_image_le
  simp only [Nat.card_Icc] at h hu hf
  omega


/-! ## Greedy bounds for the two parities -/

noncomputable def hits (M r : ℕ) := (Icc 1 M).filter (fun i => A094870 i % 2 = r)
noncomputable def tile (M j r : ℕ) := (hits M r).filter (fun i => i%2 = j)

private theorem tile_mem {i M j r : ℕ} :
    i ∈ tile M j r ↔ 1 ≤ i ∧ i ≤ M ∧ i%2 = j ∧ A094870 i%2 = r := by
  simp only [tile,hits,mem_filter,mem_Icc]
  tauto

private lemma split2 (S : Finset ℕ) (u : ℕ → ℕ) {j k : ℕ} (hj : j < 2) (hk : k < 2)
    (hne : j ≠ k) :
    (S.filter (fun i => u i % 2 = j)).card + (S.filter (fun i => u i % 2 = k)).card =
    S.card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union,mem_filter]
    have hd : u i % 2 = j ∨ u i % 2 = k := by omega
    tauto
  · apply disjoint_left.mpr
    intro i hi hi'
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)

private lemma pair_tiles (M r : ℕ) {j k : ℕ} (hj : j < 2) (hk : k < 2) (hne : j ≠ k) :
    (tile M j r).card + (tile M k r).card = (hits M r).card :=
  split2 (hits M r) id hj hk hne

private lemma pair_hits (M : ℕ) {r s : ℕ} (hr : r < 2) (hs : s < 2) (hne : r ≠ s) :
    (hits M r).card + (hits M s).card = M := by
  have hh := split2 (Icc 1 M) A094870 hr hs hne
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact hh

private lemma same_parity_card {S : Finset ℕ} {f : ℕ → ℕ} {j M : ℕ}
    (hi : Set.InjOn f S) (hb : ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ M ∧ f i%2 = j) :
    2*S.card ≤ M+1 := by
  have hh : S.card ≤ (Icc 1 ((M+1)/2)).card := by
    apply card_le_card_of_injOn (fun i => (f i+1)/2)
    · intro i h
      obtain ⟨hp,hm,_⟩ := hb i h
      change (f i+1)/2 ∈ Icc 1 ((M+1)/2)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i h k hk he
      have he1 := (hb i h).2.2
      have he2 := (hb k hk).2.2
      change (f i+1)/2 = (f k+1)/2 at he
      exact hi h hk (by omega)
  rw [Nat.card_Icc] at hh
  omega

private lemma tile_size (M j : ℕ) {r s : ℕ} (hr : r < 2) (hs : s < 2) (hne : r ≠ s) :
    2*((tile M j r).card + (tile M j s).card) ≤ M+1 := by
  let S := (Icc 1 M).filter fun i => i%2 = j
  have hh := split2 S A094870 hr hs hne
  have htile (v : ℕ) : S.filter (fun i => A094870 i%2 = v) = tile M j v := by
    ext i
    simp only [S,mem_filter,mem_Icc,tile_mem]
    tauto
  rw [htile,htile] at hh
  rw [hh]
  apply same_parity_card (f := id) (j := j) Function.injective_id.injOn
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,h'⟩

/-- To skip v at position n, the left blocker must have the parity of n
as a position and of v as a value. -/
theorem parity_upper {M n r : ℕ} (hn : 0 < n) (hM : n ≤ M+1) (hr : r < 2) :
    A094870 n ≤ 2*((hits M r).card + (tile M (n%2) r).card) + 2 := by
  let D := range ((A094870 n-1)/2)
  let val := fun i : ℕ => 2*i+2-r
  have hu (i : ℕ) (hi : i ∈ D) : 0 < val i ∧ val i < A094870 n ∧ val i % 2 = r := by
    have hh := mem_range.mp hi
    unfold val
    omega
  let E := D.filter (fun i => val i ∈ (hits M r).image A094870)
  have hE : E.card ≤ (hits M r).card := by
    apply le_trans _ (card_image_le (s := hits M r) (f := A094870))
    apply card_le_card_of_injOn val (fun i hi => (mem_filter.mp hi).2)
    intro i _ j _ he
    unfold val at he
    omega
  have hB (i : ℕ) (hi : i ∈ D \ E) : ∃ d, Block A094870 (val i) n d := by
    obtain ⟨hiD,hiE⟩ := mem_sdiff.mp hi
    obtain ⟨hl,hh,he⟩ := hu i hiD
    rcases actualGreedy n (val i) hn hl hh with ⟨j,hj,he'⟩ | h
    · obtain ⟨hlj,huj⟩ := mem_Icc.mp hj
      exact False.elim (hiE (mem_filter.mpr ⟨hiD,mem_image.mpr ⟨j,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hlj,by omega⟩,by rwa [he']⟩,he'⟩⟩))
    · exact h
  choose! w hw using hB
  have hF : (D \ E).card ≤ (tile M (n%2) r).card := by
    apply card_le_card_of_injOn (fun i => n-2*w i)
    · intro i hi
      obtain ⟨h1,h2,h3⟩ := hw i hi
      have he := (hu i (mem_sdiff.mp hi).1).2.2
      change n-2*w i ∈ tile M (n%2) r
      exact tile_mem.mpr ⟨by omega,by omega,by omega,by omega⟩
    · intro i hi j hj he
      obtain ⟨_,h1,h2⟩ := hw i hi
      obtain ⟨_,h3,h4⟩ := hw j hj
      change n-2*w i = n-2*w j at he
      have hw' : w i = w j := by omega
      rw [hw'] at h2
      unfold val at h2 h4
      omega
  rw [card_sdiff_of_subset (show E ⊆ D from filter_subset _ _)] at hF
  unfold D at hF
  rw [card_range] at hF
  omega


def Absent (v M : ℕ) := ∀ i, 1 ≤ i → i ≤ M → A094870 i ≠ v

private theorem blocker_injection {v M : ℕ} (hv : 0 < v) (ha : Absent v M) :
    ∃ p : ℕ → ℕ, let D := (Icc 1 M).filter fun i => v < A094870 i
                 Set.InjOn p D ∧ ∀ i ∈ D, p i ∈ tile M (i%2) (v%2) := by
  let D := (Icc 1 M).filter fun i => v < A094870 i
  have hB (n : ℕ) (h : n ∈ D) : ∃ d, Block A094870 v n d := by
    obtain ⟨hi,he⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rcases actualGreedy n v hl hv he with ⟨j,hj,hje⟩|h'
    · obtain ⟨hl',hu'⟩ := mem_Icc.mp hj
      exact False.elim (ha j hl' (by omega) hje)
    · exact h'
  choose! w hw using hB
  refine ⟨fun n => n-2*w n,?_,?_⟩
  · exact fun i hi j hj he => blockIndexUnique greedyInjective (hw i hi) (hw j hj) (Or.inr he)
  · intro i hi
    have hM := (mem_Icc.mp (mem_filter.mp hi).1).2
    obtain ⟨h1,h2,h3⟩ := hw i hi
    change i-2*w i ∈ tile M (i%2) (v%2)
    exact tile_mem.mpr ⟨by omega,by omega,by omega,by omega⟩

private lemma opposite_card {M v s : ℕ} (hv : 0 < v) (ha : Absent v M)
    (hs : s < 2) (hne : v%2 ≠ s) : (hits M s).card ≤ v-1 := by
  obtain ⟨p,hpi,hp⟩ := blocker_injection hv ha
  let D := (Icc 1 M).filter fun i => v < A094870 i
  have he : D.card ≤ (hits M (v%2)).card := by
    apply card_le_card_of_injOn p _ hpi
    exact fun i hi => (mem_filter.mp (hp i hi)).1
  have hc : (Icc 1 M \ D).card ≤ (Icc 1 (v-1)).card := by
    apply card_le_card_of_injOn A094870 _ greedyInjective.injOn
    intro i hi
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi'
    have hnv := ha i hl hu
    have hh : ¬ v < A094870 i := fun h => hn (mem_filter.mpr ⟨hi',h⟩)
    exact mem_Icc.mpr ⟨positiveValue hl,by omega⟩
  rw [card_sdiff_of_subset (show D ⊆ Icc 1 M from filter_subset _ _),Nat.card_Icc,Nat.card_Icc] at hc
  have hh := pair_hits M (Nat.mod_lt v (by decide : 0 < 2)) hs hne
  omega

noncomputable def low (M j v : ℕ) := (tile M j (v%2)).filter fun i => A094870 i < v

private lemma opposite_tile {v M s : ℕ} (j : ℕ) (hv : 0 < v) (ha : Absent v M)
    (hs : s < 2) (hne : v%2 ≠ s) :
    2*(tile M j s).card ≤ 2*(low M j v).card+v := by
  obtain ⟨p,hpi,hp⟩ := blocker_injection hv ha
  let E := (tile M j s).filter fun i => v < A094870 i
  let F := (tile M j (v%2)).filter fun i => v < A094870 i
  let D := (Icc 1 M).filter fun i => v < A094870 i
  have hsub : E ∪ F ⊆ D := by
    intro i hi
    rcases mem_union.mp hi with h|h
    all_goals
      obtain ⟨hi',he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi').1).1,he⟩
  have hc : (E ∪ F).card ≤ (tile M j (v%2)).card := by
    apply card_le_card_of_injOn p _ (hpi.mono hsub)
    intro i hi
    have hh := hp i (hsub hi)
    have hij : i%2 = j := by
      rcases mem_union.mp hi with h|h <;> exact (mem_filter.mp (mem_filter.mp h).1).2
    rwa [hij] at hh
  have hd : Disjoint E F := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact hne (((tile_mem.mp (mem_filter.mp hi').1).2.2.2).symm.trans
      (tile_mem.mp (mem_filter.mp hi).1).2.2.2)
  rw [card_union_of_disjoint hd] at hc
  have hc' : tile M j (v%2) ⊆ F ∪ low M j v := by
    intro i hi
    obtain ⟨hl,hu,_⟩ := tile_mem.mp hi
    rcases lt_or_gt_of_ne (ha i hl hu) with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  have he := (card_le_card hc').trans (card_union_le _ _)
  have hl : 2*(tile M j s \ E).card ≤ v-1+1 := by
    apply same_parity_card (f := A094870) (j := s) greedyInjective.injOn
    intro i hi
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    obtain ⟨h1,h2,_,h3⟩ := tile_mem.mp hi'
    have h4 := ha i h1 h2
    have h5 : ¬ v < A094870 i := fun h => hn (mem_filter.mpr ⟨hi',h⟩)
    exact ⟨positiveValue h1,by omega,h3⟩
  rw [card_sdiff_of_subset (show E ⊆ tile M j s from filter_subset _ _)] at hl
  omega


private lemma cross_count {M j l r s : ℕ} (hjl : j ≠ l) (hs : s < 2)
    (S : Finset ℕ) (hS : S ⊆ tile M j r)
    (hb : ∀ i ∈ S, A094870 i ≤ 2*((hits M s).card + (tile M l s).card)+2) :
    (tile M l r).card + S.card ≤ (hits M s).card + (tile M l s).card + 1 := by
  have hd : Disjoint (tile M l r) S := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact hjl ((tile_mem.mp (hS hi')).2.2.1.symm.trans (tile_mem.mp hi).2.2.1)
  have hh : 2*(tile M l r ∪ S).card ≤ 2*((hits M s).card + (tile M l s).card)+2+1 := by
    apply same_parity_card (f := A094870) (j := r) greedyInjective.injOn
    intro i h
    rcases mem_union.mp h with h|h
    · obtain ⟨hi,hM,hpar,he⟩ := tile_mem.mp h
      have hu := parity_upper hi (show i ≤ M+1 by omega) hs
      rw [hpar] at hu
      exact ⟨positiveValue hi,hu,he⟩
    · obtain ⟨hi,_,_,he⟩ := tile_mem.mp (hS h)
      exact ⟨positiveValue hi,hb i h,he⟩
  rw [card_union_of_disjoint hd] at hh
  omega

private lemma position_diff (M : ℕ) {j l r s : ℕ} (hj : j < 2) (hl : l < 2)
    (hjl : j ≠ l) (hr : r < 2) (hs : s < 2) (hne : r ≠ s) :
    (tile M l r).card + (tile M l s).card ≤
      (tile M j r).card + (tile M j s).card + 1 := by
  have h₁ := pair_hits M hr hs hne
  have h₂ := pair_tiles M r hj hl hjl
  have h₃ := pair_tiles M s hj hl hjl
  have h₄ := tile_size M l hr hs hne
  omega

/-- An imbalance estimate for every prefix before a gap is filled. -/
theorem tile_balance {M v j l s : ℕ} (hj : j < 2) (hl : l < 2) (hjl : j ≠ l)
    (hs : s < 2) (hne : v%2 ≠ s) (hv : 0 < v) (ha : Absent v M) :
    6*(tile M l (v%2)).card ≤ 8*(tile M j (v%2)).card + 3*v + 6 := by
  have hr := Nat.mod_lt v (by decide : 0 < 2)
  have ht := opposite_tile j hv ha hs hne
  have hlow : (low M j v).card ≤ (tile M j (v%2)).card := card_le_card (filter_subset _ _)
  have hpos := position_diff M hj hl hjl hr hs hne
  have hcols := pair_tiles M s hj hl hjl
  have hbound : 2*(tile M l (v%2)).card ≤ v + 4*(tile M l s).card + 2 := by
    by_cases h : v ≤ 2*((hits M s).card + (tile M l s).card)+2
    · have hc := cross_count (M := M) (r := v%2) hjl hs (low M j v)
        (filter_subset _ _) (fun _ hi => ((mem_filter.mp hi).2 : _ < v).le.trans h)
      omega
    · have hc := cross_count (M := M) (r := v%2) hjl hs ∅ (empty_subset _)
        (fun _ hi => False.elim (notMem_empty _ hi))
      omega
  omega

private lemma total_bound {v M s : ℕ} (hv : 0 < v) (ha : Absent v M)
    (hs : s < 2) (hne : v%2 ≠ s) : M+1 ≤ 3*v-1 := by
  have hB := opposite_card hv ha hs hne
  have ht := pair_hits M (Nat.mod_lt v (by decide : 0 < 2)) hs hne
  have hA : 2*(hits M (v%2)).card ≤ 4*(hits M s).card+2+1 := by
    apply same_parity_card (f := A094870) (j := v%2) greedyInjective.injOn
    intro i hi
    obtain ⟨him,he⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp him
    have hu := parity_upper h1 (show i ≤ M+1 by omega) hs
    have hc : (tile M (i%2) s).card ≤ (hits M s).card := card_le_card (filter_subset _ _)
    exact ⟨positiveValue h1,by omega,he⟩
  omega


/-- If v is missing throughout a prefix, its length also constrains the maximum
of the permutation on that prefix. -/
theorem prefix_max {v M n : ℕ} (hv : 0 < v) (ha : Absent v M)
    (hn : 1 ≤ n) (hM : n ≤ M) : 17*A094870 n + 10*(M+1) ≤ 85*v := by
  let s := 1 - v%2
  let j := n%2
  let l := 1 - j
  have hr : v%2 < 2 := by omega
  have hs : s < 2 := by unfold s; omega
  have hne : v%2 ≠ s := by unfold s; omega
  have hj : j < 2 := by unfold j; omega
  have hl : l < 2 := by unfold l; omega
  have hjl : j ≠ l := by unfold l; omega
  have hB := opposite_card hv ha hs hne
  have htot := total_bound hv ha hs hne
  have hcols := pair_tiles M s hj hl hjl
  have hu : A094870 n ≤ 2*((hits M s).card + (tile M j s).card)+2 :=
    parity_upper hn (by omega) hs
  let K := (hits M s).card + (tile M l s).card
  by_cases hsmall : A094870 n ≤ 2*K+2
  · unfold K at hsmall
    omega
  have hex : ∃ i, 1 ≤ i ∧ i ≤ M ∧ i%2 = j ∧ 2*K+2 < A094870 i :=
    ⟨n,hn,hM,rfl,by omega⟩
  let t := Nat.find hex
  have ht : 1 ≤ t ∧ t ≤ M ∧ t%2 = j ∧ 2*K+2 < A094870 t := Nat.find_spec hex
  have ht' : Absent v (t-1) := fun i hi hle => ha i hi (by omega)
  have hub := parity_upper (M := t-1) ht.1 (by omega) hr
  rw [ht.2.2.1] at hub
  have hpre := pair_tiles (t-1) (v%2) hj hl hjl
  have hbal := tile_balance hj hl hjl hs hne hv ht'
  have hbound : 6*K ≤ 20*(tile (t-1) j (v%2)).card + 3*v := by omega
  have hall : (tile M l (v%2)).card + (tile (t-1) j (v%2)).card ≤ K+1 := by
    apply cross_count hjl hs
    · intro i hi
      obtain ⟨h1,h2,h3,h4⟩ := tile_mem.mp hi
      exact tile_mem.mpr ⟨h1,by omega,h3,h4⟩
    · intro i hi
      obtain ⟨h1,h2,h3,_⟩ := tile_mem.mp hi
      by_contra! h
      exact (Nat.find_min hex (show i < t by omega)) ⟨h1,by omega,h3,h⟩
  have hpos := position_diff M hl hj hjl.symm hr hs hne
  have hcols' := pair_tiles M (v%2) hj hl hjl
  have hsum := pair_hits M hr hs hne
  have hsize : M+1 ≤ 2*((tile M l (v%2)).card+(tile M l s).card)+2 := by omega
  have hlen : 10*(M+1) ≤ 17*v + 34*(tile M l s).card + 26 := by
    unfold K at hall hbound
    omega
  omega

/-! Use a shortened horizon H ≤ N, with L = 3H−2v−1.
Each vertex i with value v+x, x>0, has r=max(0,H−i) ticks left and 2x+3r ≤ L.
An edge to a later vertex halves x. Counting the time cutoffs now costs up to N−H extra terms each. Each edge is charged six units,
split between the tail and head. One incoming and one outgoing charge can
be paid simultaneously out of the capacity below. -/

def capacity (L x r : ℕ) : ℕ :=
  1 + (if 8*x ≤ L then 3 else 0) + (if 32*x ≤ L then 1 else 0) +
  (if 128*x ≤ L then 1 else 0) + (if 4*r < L then 1 else 0) +
  (if 6*r < L then 1 else 0)

def outgoing (L x r : ℕ) : ℕ :=
  if 6*r < L then
    if L < 4*x then 3 else 0
  else if 4*r < L then
    if L < 8*x then 2 else if L < 16*x then 1 else 0
  else
    if L < 16*x then 4 else if L < 32*x then 2 else if L < 64*x then 1 else 0

private theorem admissible {L x r : ℕ} (h : 2*x+3*r ≤ L) :
    outgoing L x r ≤ 6 ∧ outgoing L x r ≤ capacity L x r := by
  unfold outgoing capacity
  split_ifs <;> omega

private theorem later {L x s r : ℕ} (h : 2*x+3*r ≤ L) (hs : s ≤ r) :
    outgoing L x s ≤ outgoing L x r := by
  unfold outgoing
  split_ifs <;> omega

private theorem payment {L x r : ℕ} (h : 4*x+3*r ≤ L) :
    6 + outgoing L x r ≤ capacity L x r + outgoing L (2*x) r := by
  unfold outgoing capacity
  split_ifs <;> omega

theorem halving_charge {L x r s : ℕ} (h : 4*x+3*r ≤ L) (hs : s ≤ r) :
    6 ≤ outgoing L (2*x) r + (capacity L x s - outgoing L x s) := by
  have hm := later (L := L) (x := 2*x) (by omega) hs
  have hp := payment (L := L) (x := x) (r := s) (by omega)
  omega


private lemma sum_cut {S : Finset ℕ} {u : ℕ → ℕ} (hu : ∀ i ∈ S, 0 < u i)
    (hinj : Set.InjOn u S) {L m : ℕ} (hm : 0 < m) (c : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hp : ∀ i, P i → m*u i ≤ L) :
    m * (∑ i ∈ S, if P i then c else 0) ≤ c*L := by
  have hc : (S.filter P).card ≤ (Icc 1 (L/m)).card := by
    apply card_le_card_of_injOn u
    · intro i hi
      obtain ⟨his,hip⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨hu i his, (Nat.le_div_iff_mul_le hm).mpr
        (by rw [Nat.mul_comm]; exact hp i hip)⟩
    · exact hinj.mono (filter_subset _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have h := (Nat.le_div_iff_mul_le hm).mp hc
  rw [← sum_filter, sum_const, smul_eq_mul]
  calc
    _ = c * ((S.filter P).card * m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left c h

theorem capacity_sum {S : Finset ℕ} {x r : ℕ → ℕ} (L : ℕ)
    {u : ℕ → ℕ} {d : ℕ} (hu : ∀ i, u i ≤ r i + d)
    (hx : ∀ i ∈ S, 0 < x i) (hr : ∀ i ∈ S, 0 < u i)
    (hxi : Set.InjOn x S) (hri : Set.InjOn u S) :
    384 * (∑ i ∈ S, capacity L (x i) (r i)) ≤ 384*S.card+319*L+768*d := by
  have h1 := sum_cut (L := L) (m := 8) hx hxi (by decide) 3
    (fun i => 8*x i ≤ L) (fun _ h => h)
  have h2 := sum_cut (L := L) (m := 32) hx hxi (by decide) 1
    (fun i => 32*x i ≤ L) (fun _ h => h)
  have h3 := sum_cut (L := L) (m := 128) hx hxi (by decide) 1
    (fun i => 128*x i ≤ L) (fun _ h => h)
  have h4 := sum_cut (L := L+4*d) (m := 4) hr hri (by decide) 1
    (fun i => 4*r i < L) (fun i h => by have hh := hu i; omega)
  have h5 := sum_cut (L := L+6*d) (m := 6) hr hri (by decide) 1
    (fun i => 6*r i < L) (fun i h => by have hh := hu i; omega)
  simp only [capacity, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

private lemma sum_pullback (u : ℕ → ℕ) {f : ℕ → ℕ} {D S : Finset ℕ}
    (hf : ∀ i ∈ D, f i ∈ S) (hi : Set.InjOn f D) :
    (∑ i ∈ D, u (f i)) ≤ ∑ i ∈ S, u i := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset (image_subset_iff.mpr hf)

/-- The vertex capacities pay six units for each oriented edge. -/
theorem edge_budget {S D : Finset ℕ} {x r p q : ℕ → ℕ} (L : ℕ)
    {u : ℕ → ℕ} {d : ℕ} (hu : ∀ i, u i ≤ r i + d)
    (hx : ∀ i ∈ S, 0 < x i) (hr : ∀ i ∈ S, 0 < u i)
    (hxi : Set.InjOn x S) (hri : Set.InjOn u S)
    (hL : ∀ i ∈ S, 2*x i + 3*r i ≤ L)
    (hp : ∀ i ∈ D, p i ∈ S) (hq : ∀ i ∈ D, q i ∈ S)
    (hpi : Set.InjOn p D) (hqi : Set.InjOn q D)
    (he : ∀ i ∈ D, x (p i) = 2*x (q i) ∧ r (q i) ≤ r (p i)) :
    2304*D.card ≤ 384*S.card + 319*L + 768*d := by
  let out := fun i => outgoing L (x i) (r i)
  let rem := fun i => capacity L (x i) (r i) - out i
  have hpay (i : ℕ) (hi : i ∈ D) : 6 ≤ out (p i) + rem (q i) := by
    obtain ⟨he1,he2⟩ := he i hi
    have h := hL _ (hp i hi)
    unfold rem out
    rw [he1]
    exact halving_charge (by omega) he2
  have hsum := sum_le_sum hpay
  rw [sum_const,smul_eq_mul, sum_add_distrib] at hsum
  have hle := hsum.trans (Nat.add_le_add (sum_pullback out hp hpi) (sum_pullback rem hq hqi))
  rw [← sum_add_distrib] at hle
  have hrest : (∑ i ∈ S, (out i + rem i)) = ∑ i ∈ S, capacity L (x i) (r i) := by
    apply sum_congr rfl
    intro i hi
    exact Nat.add_sub_of_le (admissible (hL i hi)).2
  rw [hrest] at hle
  have hcap := capacity_sum L hu hx hr hxi hri
  omega



/-- If v has not been used before position N, the remaining freedom in N is bounded.
We use the maximum estimate to shorten the horizon for the halving argument. -/
private theorem omitted {v N : ℕ} (hv : 0 < v)
    (hnone : ∀ j, 0 < j → j < N → A094870 j ≠ v) :
    20844*N + 21794 ≤ 52088*v := by
  by_cases hn : N ≤ v
  · omega
  let I := Icc 1 (N-1)
  let S := I.filter (fun n => v < A094870 n)
  have hi (n : ℕ) (hn : n ∈ S) : 0 < n ∧ n < N ∧ v < A094870 n := by
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact ⟨h1,by omega,h'⟩
  have hsize : N ≤ S.card + v := by
    have hs : (I \ S).card ≤ (Icc 1 (v-1)).card := by
      apply card_le_card_of_injOn A094870 _ greedyInjective.injOn
      intro n h
      obtain ⟨hnI,hnot⟩ := mem_sdiff.mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp hnI
      have hne := hnone n hl (by omega)
      have hh : ¬ v < A094870 n := fun he => hnot (mem_filter.mpr ⟨hnI,he⟩)
      exact mem_Icc.mpr ⟨positiveValue hl,by omega⟩
    rw [card_sdiff_of_subset (show S ⊆ I from filter_subset _ _), Nat.card_Icc] at hs
    rw [Nat.card_Icc] at hs
    omega
  have hB (n : ℕ) (h : n ∈ S) : ∃ i, Block A094870 v n i := by
    obtain ⟨hl,hu,he⟩ := hi n h
    rcases actualGreedy n v hl hv he with ⟨j,hj,hje⟩|h'
    · obtain ⟨hl',hu'⟩ := mem_Icc.mp hj
      exact False.elim (hnone j hl' (by omega) hje)
    · exact h'
  choose! w hw using hB
  let p := fun n => n - 2*w n
  let q := fun n => n - w n
  have hw' (n : ℕ) (h : n ∈ S) :
      0 < p n ∧ p n < q n ∧ q n < n ∧ 2*A094870 (q n) = v + A094870 (p n) := by
    obtain ⟨h1,h2,h3⟩ := hw n h
    unfold p q
    exact ⟨by omega,by omega,by omega,h3⟩
  have hp : Set.InjOn p S := fun i hi' j hj' he =>
    blockIndexUnique greedyInjective (hw i hi') (hw j hj') (Or.inr he)
  have hq : Set.InjOn q S := fun i hi' j hj' he =>
    blockIndexUnique greedyInjective (hw i hi') (hw j hj') (Or.inl he)
  let D := S.filter fun n => v < A094870 (p n)
  have hD : D ⊆ S := filter_subset _ _
  have hfew : 2*S.card+1 ≤ 2*D.card+v := by
    have hc : (S \ D).card ≤ (Icc 1 ((v-1)/2)).card := by
      apply card_le_card_of_injOn (fun i => v - A094870 (q i))
      · intro n h
        obtain ⟨hnS,hnD⟩ := mem_sdiff.mp h
        obtain ⟨h1,h2,h3,h4⟩ := hw' n hnS
        have he := positiveValue h1
        have ht := (hi n hnS).2.1
        have hne := hnone (p n) h1 (by omega)
        have hle : ¬ v < A094870 (p n) := fun h => hnD (mem_filter.mpr ⟨hnS,h⟩)
        change v - A094870 (q n) ∈ Icc 1 ((v-1)/2)
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro n hn' m hm' he
        obtain ⟨hnS,hnD⟩ := mem_sdiff.mp hn'
        obtain ⟨hmS,hmD⟩ := mem_sdiff.mp hm'
        have he1 := (hw' n hnS).2.2.2
        have he2 := (hw' m hmS).2.2.2
        have hle : ¬ v < A094870 (p n) := fun h => hnD (mem_filter.mpr ⟨hnS,h⟩)
        have hle' : ¬ v < A094870 (p m) := fun h => hmD (mem_filter.mpr ⟨hmS,h⟩)
        change v - A094870 (q n) = v - A094870 (q m) at he
        exact hq hnS hmS (greedyInjective (by omega))
    rw [card_sdiff_of_subset hD,Nat.card_Icc] at hc
    omega
  have ha : Absent v (N-1) := fun i h1 h2 => hnone i h1 (by omega)
  let H := min N ((170*v-20*N+51)/51)
  have hHN : H ≤ N := min_le_left _ _
  have htop (i : ℕ) (h : i ∈ S) : 2*A094870 i < 3*H := by
    obtain ⟨hl,hu,_⟩ := hi i h
    have hf := forward_upper hl
    have he := prefix_max hv ha hl (by omega)
    unfold H
    omega
  have hH : 51*H + 20*N ≤ 170*v+51 := by
    have hh := total_bound (s := 1-v%2) hv ha (by omega) (by omega)
    unfold H
    omega
  have hvH : 2*v+1 ≤ 3*H := by
    have hs : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,h⟩ := hs
    have hf := htop i h
    have hh := (hi i h).2.2
    omega
  let L := 3*H-2*v-1
  let x := fun n => A094870 n - v
  let r := fun n => H-n
  let u := fun n => N-n
  have hut (i : ℕ) : u i ≤ r i + (N-H) := by unfold u r; omega
  have hx (n : ℕ) (h : n ∈ S) : 0 < x n := Nat.sub_pos_of_lt (hi n h).2.2
  have hr (n : ℕ) (h : n ∈ S) : 0 < u n := Nat.sub_pos_of_lt (hi n h).2.1
  have hxi : Set.InjOn x S := by
    intro i hi' j hj' he
    have h1 := (hi i hi').2.2
    have h2 := (hi j hj').2.2
    unfold x at he
    exact greedyInjective (by omega)
  have hri : Set.InjOn u S := by
    intro i hi' j hj' he
    have h1 := (hi i hi').2.1
    have h2 := (hi j hj').2.1
    unfold u at he
    omega
  have hL (i : ℕ) (h : i ∈ S) : 2*x i + 3*r i ≤ L := by
    obtain ⟨hl,hu,he⟩ := hi i h
    have hbound := forward_upper hl
    have hshort := htop i h
    unfold x r L
    omega
  have hstep (n : ℕ) (h : n ∈ D) : p n ∈ S ∧ q n ∈ S ∧
      x (p n) = 2*x (q n) ∧ r (q n) ≤ r (p n) := by
    obtain ⟨hnS,hg⟩ := mem_filter.mp h
    obtain ⟨h1,h2,h3,h4⟩ := hw' n hnS
    have ht := (hi n hnS).2.1
    unfold x r
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,hg⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by omega,by omega⟩
  have hb := edge_budget L hut hx hr hxi hri hL (p := p) (q := q) (D := D)
    (fun i h => (hstep i h).1) (fun i h => (hstep i h).2.1)
    (hp.mono hD) (hq.mono hD) (fun i h => (hstep i h).2.2)
  unfold L at hb
  have hlin : 1152*N+1471 ≤ 2434*v + 189*H := by omega
  omega

theorem forward_lower {n : ℕ} (hn : 0 < n) :
    20844*n + 21794 ≤ 52088*A094870 n := by
  apply omitted (positiveValue hn)
  exact fun j _ hj he => hj.ne (greedyInjective he)

theorem inverse_deadline {v : ℕ} (hv : 0 < v) :
    1 ≤ a v ∧ A094870 (a v) = v ∧ 20844*a v + 21794 ≤ 52088*v := by
  have hex : {k : ℕ | 1 ≤ k ∧ A094870 k = v}.Nonempty := by
    by_contra h
    have hbound := omitted (N := 3*v) hv (fun j hj _ he => h ⟨j,hj,he⟩)
    omega
  have hm : 1 ≤ a v ∧ A094870 (a v) = v := Nat.sInf_mem hex
  have hb := forward_lower hm.1
  rw [hm.2] at hb
  exact ⟨hm.1,hm.2,hb⟩

theorem below_five_halves {v : ℕ} (hv : 0 < v) : 2*a v < 5*v := by
  have hb := (inverse_deadline hv).2.2
  omega

end Halving
#print axioms Halving.parity_upper
#print axioms Halving.tile_balance
#print axioms Halving.prefix_max
#print axioms Halving.edge_budget
#print axioms Halving.forward_lower
#print axioms Halving.inverse_deadline
#print axioms Halving.below_five_halves

