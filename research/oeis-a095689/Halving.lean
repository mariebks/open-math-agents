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


/-! Work just before time N, with L = 3N−2v−1.
Each vertex i with value v+x, x>0, has r=N−i ticks left and 2x+3r ≤ L.
An edge to a later vertex halves x. Each edge is charged six units,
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
    (hx : ∀ i ∈ S, 0 < x i) (hr : ∀ i ∈ S, 0 < r i)
    (hxi : Set.InjOn x S) (hri : Set.InjOn r S) :
    384 * (∑ i ∈ S, capacity L (x i) (r i)) ≤ 384*S.card+319*L := by
  have h1 := sum_cut (L := L) (m := 8) hx hxi (by decide) 3
    (fun i => 8*x i ≤ L) (fun _ h => h)
  have h2 := sum_cut (L := L) (m := 32) hx hxi (by decide) 1
    (fun i => 32*x i ≤ L) (fun _ h => h)
  have h3 := sum_cut (L := L) (m := 128) hx hxi (by decide) 1
    (fun i => 128*x i ≤ L) (fun _ h => h)
  have h4 := sum_cut (L := L) (m := 4) hr hri (by decide) 1
    (fun i => 4*r i < L) (fun _ h => h.le)
  have h5 := sum_cut (L := L) (m := 6) hr hri (by decide) 1
    (fun i => 6*r i < L) (fun _ h => h.le)
  simp only [capacity, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

private lemma sum_pullback (u : ℕ → ℕ) {f : ℕ → ℕ} {D S : Finset ℕ}
    (hf : ∀ i ∈ D, f i ∈ S) (hi : Set.InjOn f D) :
    (∑ i ∈ D, u (f i)) ≤ ∑ i ∈ S, u i := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset (image_subset_iff.mpr hf)

/-- The vertex capacities pay six units for each oriented edge. -/
theorem edge_budget {S D : Finset ℕ} {x r p q : ℕ → ℕ} (L : ℕ)
    (hx : ∀ i ∈ S, 0 < x i) (hr : ∀ i ∈ S, 0 < r i)
    (hxi : Set.InjOn x S) (hri : Set.InjOn r S)
    (hL : ∀ i ∈ S, 2*x i + 3*r i ≤ L)
    (hp : ∀ i ∈ D, p i ∈ S) (hq : ∀ i ∈ D, q i ∈ S)
    (hpi : Set.InjOn p D) (hqi : Set.InjOn q D)
    (he : ∀ i ∈ D, x (p i) = 2*x (q i) ∧ r (q i) ≤ r (p i)) :
    2304*D.card ≤ 384*S.card + 319*L := by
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
  have hcap := capacity_sum L hx hr hxi hri
  omega


/-- If v has not been used before position N, the remaining freedom in N is bounded.
This only uses injectivity, positivity, the forward upper bound and greedy blocking. -/
private theorem omitted {v N : ℕ} (hv : 0 < v)
    (hnone : ∀ j, 0 < j → j < N → A094870 j ≠ v) :
    963*N + 1471 ≤ 2434*v := by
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
  let L := 3*N-2*v-1
  let x := fun n => A094870 n - v
  let r := fun n => N-n
  have hx (n : ℕ) (h : n ∈ S) : 0 < x n := Nat.sub_pos_of_lt (hi n h).2.2
  have hr (n : ℕ) (h : n ∈ S) : 0 < r n := Nat.sub_pos_of_lt (hi n h).2.1
  have hxi : Set.InjOn x S := by
    intro i hi' j hj' he
    have h1 := (hi i hi').2.2
    have h2 := (hi j hj').2.2
    unfold x at he
    exact greedyInjective (by omega)
  have hri : Set.InjOn r S := by
    intro i hi' j hj' he
    have h1 := (hi i hi').2.1
    have h2 := (hi j hj').2.1
    unfold r at he
    omega
  have hL (i : ℕ) (h : i ∈ S) : 2*x i + 3*r i ≤ L := by
    obtain ⟨hl,hu,he⟩ := hi i h
    have hbound := forward_upper hl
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
  have hb := edge_budget L hx hr hxi hri hL (p := p) (q := q) (D := D)
    (fun i h => (hstep i h).1) (fun i h => (hstep i h).2.1)
    (hp.mono hD) (hq.mono hD) (fun i h => (hstep i h).2.2)
  unfold L at hb
  omega

theorem forward_lower {n : ℕ} (hn : 0 < n) :
    963*n + 1471 ≤ 2434*A094870 n := by
  apply omitted (positiveValue hn)
  exact fun j _ hj he => hj.ne (greedyInjective he)

theorem inverse_deadline {v : ℕ} (hv : 0 < v) :
    1 ≤ a v ∧ A094870 (a v) = v ∧ 963*a v + 1471 ≤ 2434*v := by
  have hex : {k : ℕ | 1 ≤ k ∧ A094870 k = v}.Nonempty := by
    by_contra h
    have hbound := omitted (N := 3*v) hv (fun j hj _ he => h ⟨j,hj,he⟩)
    omega
  have hm : 1 ≤ a v ∧ A094870 (a v) = v := Nat.sInf_mem hex
  have hb := forward_lower hm.1
  rw [hm.2] at hb
  exact ⟨hm.1,hm.2,hb⟩

end Halving
#print axioms Halving.forward_upper
#print axioms Halving.halving_charge
#print axioms Halving.capacity_sum
#print axioms Halving.edge_budget
#print axioms Halving.forward_lower
#print axioms Halving.inverse_deadline

