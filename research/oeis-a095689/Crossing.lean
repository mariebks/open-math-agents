import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card

/-!
# The number of positions which have crossed a threshold early

Sources: https://oeis.org/A095689 and https://oeis.org/A094870
P. Hegarty, Permutations avoiding arithmetic patterns (2004), §3, DOI 10.37236/1792.

Sequence definitions from @gblacher2. The Block, Greedy, blockIndexUnique and
sequence-interface lemmas through actualGreedy are adapted from @parton69,
who credits P. Hegarty and @kazionovm (notes #700405 and #700412).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a095689.R2.lean

At the last crossing, there are few possible midpoint values above the threshold.
-/

namespace Crossings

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


noncomputable def high (t n : ℕ) := (Icc 1 t).filter (fun i => n < A094870 i)

private lemma narrow_middle {t v n d : ℕ} (hv : v ≤ n)
    (hd : 0 < d) (hd' : 2*d < t)
    (he : 2*A094870 (t-d) = v + A094870 (t-2*d)) (hh : n < A094870 (t-d)) :
    (2*n+3*t)/6 < t-d ∧ A094870 (t-d) ≤ (2*n+3*t-7)/4 := by
  have hu := forward_upper (n := t-2*d) (by omega)
  omega

/-- At any high crossing, every label below the threshold has been seen or is
blocked. Separate the possible blocker midpoints into three sets. -/
theorem at_high {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hc : n < A094870 t) :
    36*(high t n).card + 22*n ≤ 33*t+3 := by
  have htop := forward_upper ht
  let A := 2*n/3
  let B := (2*n+3*t)/6
  let U := max n ((3*B-1)/2)
  have hab : t/2 ≤ A ∧ A ≤ B ∧ B < t := by unfold A B; omega
  let I := Icc 1 t
  let H := high t n
  let L := I \ H
  let F := Icc (t/2+1) A
  let W := L \ Icc 1 A
  let Q := H.filter fun q => B < q ∧ A094870 q ≤ U
  let E := H.filter fun i => i ≤ B
  let g := fun q => 2*A094870 q - A094870 (q-(t-q))
  have hcover : Icc 1 n ⊆ L.image A094870 ∪ (F ∪ W ∪ Q).image g := by
    intro v hv
    obtain ⟨hv1,hvn⟩ := mem_Icc.mp hv
    rcases actualGreedy t v ht hv1 (by omega) with ⟨j,hj,hje⟩ | ⟨d,hd,hd',he⟩
    · obtain ⟨hj1,hju⟩ := mem_Icc.mp hj
      have hmem : j ∈ L := by
        refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hj1,by omega⟩,?_⟩
        intro h
        have hh : n < A094870 j := (mem_filter.mp h).2
        omega
      exact mem_union_left _ (mem_image.mpr ⟨j,hmem,hje⟩)
    · have hq : t-d ∈ I := mem_Icc.mpr ⟨by omega,by omega⟩
      refine mem_union_right _ (mem_image.mpr ⟨t-d,?_,?_⟩)
      · by_cases h : n < A094870 (t-d)
        · obtain ⟨hb,hf⟩ := narrow_middle hvn hd hd' he h
          refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,h⟩,hb,?_⟩)
          unfold U B
          omega
        · apply mem_union_left
          by_cases h' : t-d ≤ A
          · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,h'⟩)
          · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq,?_⟩,?_⟩)
            · exact fun hm => h (mem_filter.mp hm).2
            · exact fun hm => h' (mem_Icc.mp hm).2
      · unfold g
        rw [show t-d-(t-(t-d)) = t-2*d by omega]
        omega
  have hc1 := (card_le_card hcover).trans (card_union_le _ _)
  have hc2 : (L.image A094870).card ≤ L.card := card_image_le
  have hc3 : ((F ∪ W ∪ Q).image g).card ≤ (F ∪ W ∪ Q).card := card_image_le
  have hc4 := card_union_le (F ∪ W) Q
  have hc5 := card_union_le F W
  have sub : H ⊆ I := filter_subset _ _
  have hL : L.card = t - H.card := by
    unfold L I
    rw [card_sdiff_of_subset sub,Nat.card_Icc,Nat.add_sub_cancel]
  have hLI : (Icc 1 A) ⊆ L := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,?_⟩
    intro h
    have hh : n < A094870 i := (mem_filter.mp h).2
    have hu := forward_upper h1
    unfold A at h2
    omega
  have hW : W.card = L.card - A := by
    unfold W
    rw [card_sdiff_of_subset hLI,Nat.card_Icc,Nat.add_sub_cancel]
  have hWL := card_le_card hLI
  have hHI := card_le_card sub
  have hEF : H ⊆ E ∪ Icc (B+1) t := by
    intro i hi
    have hhi := (mem_Icc.mp (sub hi)).2
    rcases le_or_gt i B with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,hhi⟩)
  have hE := (card_le_card hEF).trans (card_union_le _ _)
  have hdis : Disjoint E Q := by
    apply disjoint_left.mpr
    intro i he hq
    exact not_lt_of_ge (mem_filter.mp he).2 (mem_filter.mp hq).2.1
  have hEQ : (E ∪ Q).card ≤ (Icc (n+1) U).card := by
    apply card_le_card_of_injOn A094870 _ greedyInjective.injOn
    intro i hi
    rcases mem_union.mp hi with he|hq
    · obtain ⟨h,hb⟩ := mem_filter.mp he
      have hi' := (mem_Icc.mp (sub h)).1
      have hv : n < A094870 i := (mem_filter.mp h).2
      have hx := forward_upper hi'
      refine mem_Icc.mpr ⟨hv,?_⟩
      unfold U
      omega
    · obtain ⟨h,_,hu⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨(mem_filter.mp h).2,hu⟩
  rw [card_union_of_disjoint hdis, Nat.card_Icc] at hEQ
  simp only [I,Nat.card_Icc,Nat.add_sub_cancel] at hc1 hHI hWL hE
  have hF : F.card = A - t/2 := by unfold F; rw [Nat.card_Icc]; omega
  change 36*H.card + 22*n ≤ 33*t+3
  have hUB : 12*U + 2*n ≤ 12*B + 6*n + 3*t - 3 := by unfold U B; omega
  have hUn : n ≤ U := le_max_left _ _
  omega

theorem crossing_bound {t n : ℕ} (htn : t ≤ n) (h : (high t n).Nonempty) :
    36*(high t n).card + 22*n ≤ 33*t+3 := by
  let k := (high t n).max' h
  have hm : k ∈ high t n := max'_mem _ h
  obtain ⟨hi,hk⟩ := mem_filter.mp hm
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hsub : high t n ⊆ high k n := by
    intro i h'
    obtain ⟨hi',hv'⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi').1,le_max' _ _ h'⟩,hv'⟩
  have hc := card_le_card hsub
  have hh := at_high h1 (h2.trans htn) hk
  omega

theorem diagonal (n : ℕ) : 36*(high n n).card ≤ 11*n+3 := by
  rcases (high n n).eq_empty_or_nonempty with he|h
  · rw [he,card_empty]
    omega
  · have hh := crossing_bound le_rfl h
    omega

end Crossings
#print axioms Crossings.at_high
#print axioms Crossings.crossing_bound
#print axioms Crossings.diagonal
