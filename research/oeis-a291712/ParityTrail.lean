import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.GetD

/-!
# Missing predecessors in the greedy trail A291712
Source: https://oeis.org/A291712

The sequence definitions are the LeftToSolve statement by Sudharsan Rajendiran.
The prefix interface through eitherDirection is adapted from @Air-crypto's
reduction PR #166011, which uses @CubeJerry's notes #620053 and #620343 and
@i-kacba's orientation argument in #657310. The missing-predecessor
bounds below start with the definition of Edge.
-/

namespace ParityTrail


/-- `m` may be appended to the prefix `l`: positive, the new consecutive pair does not occur
earlier, and the previous occurrence of `m` (if any) has the other parity of position. -/
def Ok (l : List ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    (∀ i : ℕ, i + 1 < l.length → (l.getD i 0, l.getD (i + 1) 0) ≠ (l.getLastD 0, m)) ∧
    ∀ i : ℕ, i < l.length → l.getD i 0 = m →
      (∀ j : ℕ, i < j → j < l.length → l.getD j 0 ≠ m) → i % 2 ≠ l.length % 2

/-- `tab N = [a(1), ..., a(N)]`, built greedily. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [sInf {m : ℕ | Ok (tab N) m}]

/-- A291712(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

lemma getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.getD_cons_succ, List.sum_cons]
          exact (ih i).trans (Nat.le_add_left _ _)

lemma ok_exists (l : List ℕ) : ∃ m, Ok l m := by
  refine ⟨l.sum + 1, ?_, ?_, ?_⟩
  · omega
  · intro i hi heq
    have h := congrArg Prod.snd heq
    have hle := getD_le_sum l (i + 1)
    change l.getD (i + 1) 0 = l.sum + 1 at h
    omega
  · intro i hi heq hlast
    have hle := getD_le_sum l i
    omega

lemma tab_succ (n : ℕ) : tab (n + 1) = tab n ++ [sInf {m : ℕ | Ok (tab n) m}] := rfl

@[simp] lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab_succ, ih]

private lemma tab_entry {i N : ℕ} (h : i < N) :
    (tab N).getD i 0 = sInf {m : ℕ | Ok (tab i) m} := by
  induction N with
  | zero => omega
  | succ N ih =>
      by_cases hi : i < N
      · rw [tab_succ, List.getD_append _ _ _ _ (by simpa using hi)]
        exact ih hi
      · have heq : i = N := by omega
        subst i
        rw [tab_succ, List.getD_append_right _ _ _ _ (by simp), tab_length]
        simp

private lemma a_succ (n : ℕ) : a (n + 1) = sInf {m : ℕ | Ok (tab n) m} := by
  unfold a
  simpa using tab_entry (i := n) (N := n + 1) (by omega)

private lemma tab_getD {i N : ℕ} (h : i < N) : (tab N).getD i 0 = a (i + 1) := by
  rw [a_succ]
  exact tab_entry h

private lemma tab_last (n : ℕ) : (tab (n + 1)).getLastD 0 = a (n + 1) := by
  simp [a_succ, tab_succ, List.getLastD_eq_getLast?]

private lemma b_ok (n : ℕ) : Ok (tab n) (a (n + 1)) := by
  rw [a_succ]
  exact Nat.sInf_mem (ok_exists _)

private lemma b_pos (n : ℕ) : 1 ≤ a (n + 1) := (b_ok n).1

private lemma b_le_of_ok {n m : ℕ} (h : Ok (tab n) m) : a (n + 1) ≤ m := by
  rw [a_succ]
  exact Nat.sInf_le h

lemma pair_ne {i j : ℕ} (h : i < j) : (a (i + 1), a (i + 1 + 1)) ≠ (a (j + 1), a (j + 1 + 1)) := by
  have hi : i + 1 < (tab (j + 1)).length := by simp; omega
  have hpair := (b_ok (j + 1)).2.1 i hi
  rw [tab_getD (by omega), tab_getD (by omega), tab_last] at hpair
  exact hpair

lemma alternate {i j : ℕ} (hij : i < j) (heq : a (i + 1) = a (j + 1))
    (hbetween : ∀ k, i < k → k < j → a (k + 1) ≠ a (j + 1)) : i % 2 ≠ j % 2 := by
  have hi : i < (tab j).length := by simpa using hij
  have hb := (b_ok j).2.2 i hi
  rw [tab_getD hij, tab_length] at hb
  apply hb heq
  intro k hik hkj
  rw [tab_getD hkj]
  exact hbetween k hik hkj

lemma greedy {n m : ℕ} (hm : 1 ≤ m)
    (hedges : ∀ i, i < n → (a (i + 1), a (i + 1 + 1)) ≠ (a (n + 1), m))
    (hparity : ∀ i, i ≤ n → a (i + 1) = m →
      (∀ j, i < j → j ≤ n → a (j + 1) ≠ m) → i % 2 ≠ (n + 1) % 2) :
    a (n + 1 + 1) ≤ m := by
  apply b_le_of_ok (n := n + 1) (m := m)
  refine ⟨hm, ?_, ?_⟩
  · intro i hi
    have hin : i < n := by simpa using hi
    rw [tab_getD (by omega), tab_getD (by omega), tab_last]
    exact hedges i hin
  · intro i hi heq hlast
    have hin : i ≤ n := by simpa using hi
    rw [tab_getD (by omega)] at heq
    simp only [tab_length]
    apply hparity i hin heq
    intro j hij hjn
    have hj : j < (tab (n + 1)).length := by simp; omega
    have h := hlast j hij hj
    rw [tab_getD (by omega)] at h
    exact h

lemma pair_injective : Function.Injective (fun i => (a (i + 1), a (i + 1 + 1))) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (pair_ne hij h)
  · exact hij
  · exact False.elim (pair_ne hij h.symm)

private lemma lastAt (x t : ℕ) (h : ∃ i ≤ t, a (i + 1) = x) :
    ∃ i ≤ t, a (i + 1) = x ∧ ∀ j, i < j → j ≤ t → a (j + 1) ≠ x := by
  classical
  let s := (Finset.range (t + 1)).filter (fun i => a (i + 1) = x)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hx⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩⟩
  obtain ⟨hi, hx⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi, hx, ?_⟩
  intro j hj hjt he
  exact (not_le_of_gt hj) (s.le_max' _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), he⟩))

private lemma afterFinite {S : Set ℕ} (h : S.Finite) :
    ∃ N : ℕ, ∀ i ≥ N, i ∉ S := by
  obtain ⟨B, hB⟩ := h.bddAbove
  exact ⟨B + 1, fun i hi hS => (show ¬ i ≤ B by omega) (hB hS)⟩

private lemma finiteInner (F : Finset ℕ) :
    {i : ℕ | a (i + 1) ∈ F ∧ a (i + 1 + 1) ∈ F}.Finite := by
  apply Set.Finite.of_injOn (f := fun i : ℕ => (a (i + 1), a (i + 1 + 1)))
    (t := (F : Set ℕ) ×ˢ (F : Set ℕ))
  · intro i hi
    exact hi
  · exact pair_injective.injOn
  · exact F.finite_toSet.prod F.finite_toSet

private lemma nextOccurrence (x N : ℕ) (h : ∃ i, N ≤ i ∧ a (i + 1) = x) :
    ∃ i, N ≤ i ∧ a (i + 1) = x ∧ ∀ j, N ≤ j → j < i → a (j + 1) ≠ x := by
  classical
  obtain ⟨hi, hx⟩ := Nat.find_spec h
  exact ⟨Nat.find h, hi, hx, fun j hj hj' hval => Nat.find_min h hj' ⟨hj, hval⟩⟩

private lemma recurring (x : ℕ) (hx : 1 ≤ x) (N : ℕ) :
    ∃ i, N ≤ i ∧ a (i + 1) = x := by
  classical
  by_contra! stop
  let F := ((Finset.range N).image (fun n : ℕ => a (n + 1))) ∪ Finset.Icc 1 x
  obtain ⟨M, hM⟩ := afterFinite (finiteInner F)
  have hpar : ∃ p < 2, ∀ i, N ≤ i → i % 2 = p →
      ∀ j, j ≤ i → a (j + 1) = x → (∀ k, j < k → k ≤ i → a (k + 1) ≠ x) →
        j % 2 ≠ (i + 1) % 2 := by
    by_cases he : ∃ j ≤ N, a (j + 1) = x
    · obtain ⟨j, hj, hv, hlast⟩ := lastAt x N he
      refine ⟨j % 2, Nat.mod_lt _ (by decide), ?_⟩
      intro i hi hp k hki hkv hk
      have hkj : k = j := by
        have hkn : k < N := by by_contra! hh; exact stop k hh hkv
        rcases lt_trichotomy k j with hh | hh | hh
        · exact False.elim (hk j hh (hj.trans hi) hv)
        · exact hh
        · exact False.elim (hlast k hh hkn.le hkv)
      subst k
      omega
    · refine ⟨0, by decide, ?_⟩
      intro i hi hp j hj hjx _
      by_cases hjN : j ≤ N
      · exact False.elim (he ⟨j, hjN, hjx⟩)
      · exact False.elim (stop j (by omega) hjx)
  obtain ⟨p, hp, hpar⟩ := hpar
  have hmeet (i : ℕ) (hi : N ≤ i) (hip : i % 2 = p) :
      a (i + 1) ∈ F ∨ a (i + 1 + 1) ∈ F := by
    by_cases he : a (i + 1) ∈ F
    · exact Or.inl he
    · have hbound : a (i + 1 + 1) ≤ x := greedy hx (fun j hj hp => by
        have hlast : a (j + 1 + 1) = x := congrArg Prod.snd hp
        have hjN : j + 1 < N := by by_contra! hh; exact stop (j + 1) hh hlast
        have hf : a (i + 1) ∈ (Finset.range N).image (fun n : ℕ => a (n + 1)) := Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by omega), congrArg Prod.fst hp⟩
        exact he (Finset.mem_union_left _ hf)) (hpar i hi hip)
      exact Or.inr (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨b_pos _, hbound⟩))
  let start := 2 * (N + M) + p
  let block := fun t : ℕ => start + 2 * t
  have cover (t : ℕ) : a (block t + 1) ∈ F ∨ a (block t + 1 + 1) ∈ F :=
    hmeet _ (by dsimp [block, start]; omega) (by dsimp [block, start]; omega)
  have noAdjacent (t : ℕ) : ¬ (a (block t + 1) ∈ F ∧ a (block t + 1 + 1) ∈ F) :=
    hM _ (by dsimp [block, start]; omega)
  have one_way (t : ℕ) (h : a (block (t + 1) + 1) ∈ F) : a (block t + 1) ∈ F := by
    rcases cover t with h₁ | h₂
    · exact h₁
    · have hnext : block (t + 1) = (block t + 1) + 1 := by dsimp [block]; omega
      rw [hnext] at h
      exact False.elim (hM _ (by dsimp [block, start]; omega) ⟨h₂, h⟩)
  have stable : ∃ (T d : ℕ), d < 2 ∧ ∀ t, T ≤ t →
      a (block t + d + 1) ∈ F ∧ a (block t + (1 - d) + 1) ∉ F := by
    by_cases hall : ∀ t, a (block t + 1) ∈ F
    · refine ⟨0, 0, by decide, ?_⟩
      intro t _
      simpa using And.intro (hall t) (fun h => noAdjacent t ⟨hall t, h⟩)
    · push Not at hall
      obtain ⟨T, hT⟩ := hall
      have all_false : ∀ t, T ≤ t → a (block t + 1) ∉ F := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hT
        | succ t ht ih => exact fun h => ih (one_way t h)
      exact ⟨T, 1, by decide, fun t ht => by
        simpa using And.intro ((cover t).resolve_left (all_false t ht)) (all_false t ht)⟩
  obtain ⟨T, d, hd, hstable⟩ := stable
  have sameParity (i : ℕ) (hi : block T ≤ i) (hf : a (i + 1) ∈ F) :
      i % 2 = (start + d) % 2 := by
    let t := (i - start) / 2
    have ht : T ≤ t := by dsimp [block, t] at *; omega
    have hcases : i = block t ∨ i = block t + 1 := by dsimp [block, t] at *; omega
    have he : i = block t + d := by
      have hout := (hstable t ht).2
      rcases hcases with h | h <;> (have hcases : d = 0 ∨ d = 1 := by omega
                                    rcases hcases with rfl | rfl)
      · omega
      · exfalso
        exact hout (by simpa [h] using hf)
      · exfalso
        exact hout (by simpa [h] using hf)
      · omega
    rw [he]
    dsimp [block]
    omega
  have different (i j : ℕ) (hi : block T ≤ i ∧ a (i + 1) ∈ F)
      (hlt : i < j) : a (j + 1) ≠ a (i + 1) := by
    intro hj
    have hx : ∃ k, i + 1 ≤ k ∧ a (k + 1) = a (i + 1) := ⟨j, by omega, hj⟩
    obtain ⟨k, hk, he, hbetween⟩ := nextOccurrence (a (i + 1)) (i + 1) hx
    have hAlt := alternate (show i < k by omega) he.symm (fun l hl hlk => by
      rw [he]
      exact hbetween l (by omega) hlk)
    exact hAlt ((sameParity i hi.1 hi.2).trans
      (sameParity k (by omega) (he.symm ▸ hi.2)).symm)
  have hInj : Set.InjOn (fun n : ℕ => a (n + 1)) {i : ℕ | block T ≤ i ∧ a (i + 1) ∈ F} := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (different i j hi h hij.symm)
    · exact h
    · exact False.elim (different j i hj h hij)
  have hfin : {i : ℕ | block T ≤ i ∧ a (i + 1) ∈ F}.Finite :=
    Set.Finite.of_injOn (fun _ h => h.2) hInj F.finite_toSet
  obtain ⟨K, hK⟩ := afterFinite hfin
  have hTK : T ≤ T + K := by omega
  exact hK (block (T + K) + d) (by dsimp [block, start]; omega)
    ⟨by dsimp [block, start]; omega, (hstable _ hTK).1⟩

private lemma blockedTail (x y : ℕ) (hy : 1 ≤ y)
    (missing : ∀ i, a (i + 1) = x → a (i + 1 + 1) ≠ y) :
    ∃ N : ℕ, ∀ i ≥ N, a (i + 1) = x →
      ∃ j ≤ i, a (j + 1) = y ∧ (∀ k, j < k → k ≤ i → a (k + 1) ≠ y) ∧
        j % 2 = (i + 1) % 2 := by
  have finite : {i : ℕ | a (i + 1) = x ∧ a (i + 1 + 1) < y}.Finite := by
    apply Set.Finite.of_injOn (f := fun i : ℕ => a (i + 1 + 1)) (t := {j | j < y})
    · exact fun _ h => h.2
    · intro i hi j hj h
      exact pair_injective (Prod.ext (hi.1.trans hj.1.symm) h)
    · exact Set.finite_lt_nat _
  obtain ⟨N, hN⟩ := afterFinite finite
  refine ⟨N, ?_⟩
  intro i hi hix
  by_contra! unblocked
  have hmin := greedy hy (fun j _ h => missing j (congrArg Prod.fst h |>.trans hix)
    (congrArg Prod.snd h)) unblocked
  exact hN i hi ⟨hix, lt_of_le_of_ne hmin (missing i hix)⟩

private lemma loops (x : ℕ) (hx : 1 ≤ x) : ∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = x := by
  by_contra! missing
  obtain ⟨N, hN⟩ := blockedTail x x hx missing
  obtain ⟨i, hi, hix⟩ := recurring x hx N
  obtain ⟨j, hj, _, hlast, hp⟩ := hN i hi hix
  have : j = i := by
    by_contra! hne
    exact hlast i (by omega) le_rfl hix
  omega

private lemma uniqueLast {x t i j : ℕ}
    (hi : i ≤ t) (hj : j ≤ t) (hxi : a (i + 1) = x) (hxj : a (j + 1) = x)
    (hli : ∀ k, i < k → k ≤ t → a (k + 1) ≠ x)
    (hlj : ∀ k, j < k → k ≤ t → a (k + 1) ≠ x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hli j h hj hxj)
  · exact h
  · exact False.elim (hlj i h hi hxi)

private lemma eitherDirection (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = y) ∨ (∃ i, a (i + 1) = y ∧ a (i + 1 + 1) = x) := by
  by_cases hxy : x = y
  · subst y
    exact Or.inl (loops x hx)
  by_contra! missing
  obtain ⟨A, hA⟩ := blockedTail x y hy missing.1
  obtain ⟨B, hB⟩ := blockedTail y x hx missing.2
  obtain ⟨i, hi, hix⟩ := recurring x hx (A + B)
  obtain ⟨j, hj, hjy, hlast, hpar⟩ := hA i (by omega) hix
  have next : ∃ r, i < r ∧ (a (r + 1) = x ∨ a (r + 1) = y) := by
    obtain ⟨r, hr, hrx⟩ := recurring x hx (i + 1)
    exact ⟨r, by omega, Or.inl hrx⟩
  let r := Nat.find next
  obtain ⟨hir, hrxy⟩ := Nat.find_spec next
  have between (k : ℕ) (hik : i < k) (hkr : k < r) : a (k + 1) ≠ x ∧ a (k + 1) ≠ y := by
    exact ⟨fun h => Nat.find_min next hkr ⟨hik, Or.inl h⟩,
      fun h => Nat.find_min next hkr ⟨hik, Or.inr h⟩⟩
  have hir' : i < r := hir
  change a (r + 1) = x ∨ a (r + 1) = y at hrxy
  rcases hrxy with hrx | hry
  · have halt := alternate hir' (hix.trans hrx.symm) (fun k hik hkr => by
      rw [hrx]; exact (between k hik hkr).1)
    obtain ⟨u, hu, huy, hul, hup⟩ := hA r (by omega) hrx
    have hjlast : ∀ k, j < k → k ≤ r → a (k + 1) ≠ y := by
      intro k hjk hkr
      by_cases hki : k ≤ i
      · exact hlast k hjk hki
      · by_cases h : k < r
        · exact (between k (by omega) h).2
        · have : k = r := by omega
          subst k
          rw [hrx]
          exact hxy
    have hju := uniqueLast (show j ≤ r by omega) hu hjy huy hjlast hul
    omega
  · have halt := alternate (show j < r by omega) (hjy.trans hry.symm)
      (fun k hjk hkr => by
        rw [hry]
        by_cases hki : k ≤ i
        · exact hlast k hjk hki
        · exact (between k (by omega) hkr).2)
    obtain ⟨u, hu, hux, hul, hup⟩ := hB r (by omega) hry
    have hilast : ∀ k, i < k → k ≤ r → a (k + 1) ≠ x := by
      intro k hik hkr
      by_cases h : k < r
      · exact (between k hik h).1
      · have : k = r := by omega
        subst k
        rw [hry]
        exact fun h => hxy h.symm
    have hiu := uniqueLast (show i ≤ r by omega) hu hix hux hilast hul
    omega



def Edge (x y : ℕ) : Prop := ∃ i, a (i+1) = x ∧ a (i+1+1) = y

def Miss (y x : ℕ) : Prop := 1 ≤ x ∧ ¬ Edge x y

private lemma blocked_now {y i : ℕ} (hy : 1 ≤ y) (h : Miss y (a (i+1)))
    (hgt : y < a (i+1+1)) :
    ∃ j ≤ i, a (j+1) = y ∧ (∀ k, j < k → k ≤ i → a (k+1) ≠ y) ∧
      j % 2 = (i+1) % 2 := by
  by_contra! hn
  apply hgt.not_ge
  apply greedy hy _ hn
  intro j _ he
  exact h.2 ⟨j,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- Two consecutive sources that miss y cannot both choose larger targets. -/
theorem forced_small {y i : ℕ} (hy : 1 ≤ y) (h : Miss y (a (i+1)))
    (h' : Miss y (a (i+1+1))) (hgt : y < a (i+1+1)) :
    a (i+1+1+1) < y := by
  obtain ⟨j,hj,hjv,hjl,hjp⟩ := blocked_now hy h hgt
  have hne : a (i+1+1+1) ≠ y := fun he => h'.2 ⟨i+1,rfl,he⟩
  by_contra! hbig
  obtain ⟨l,hl,hlv,hll,hlp⟩ := blocked_now hy h' (lt_of_le_of_ne hbig hne.symm)
  have he : j = l := by
    apply uniqueLast (t := i+1) (by omega) hl hjv hlv _ hll
    intro k hk hki
    by_cases hle : k ≤ i
    · exact hjl k hk hle
    · have : k = i+1 := by omega
      subst k
      exact hgt.ne'
  omega

/-- Every positive integer is followed by one. -/
theorem column_one {x : ℕ} (hx : 1 ≤ x) : Edge x 1 := by
  obtain ⟨i,hi,hi'⟩ := loops x hx
  by_contra h
  have hmiss : Miss 1 x := ⟨hx,h⟩
  have hlt : 1 < x := lt_of_le_of_ne hx (fun he => h ⟨i,hi,hi'.trans he.symm⟩)
  have hsmall := forced_small (i := i) le_rfl (by rwa [hi]) (by rwa [hi']) (by rwa [hi'])
  have hpos := b_pos (i+1+1)
  omega

open Finset

private theorem many_edges (S : Finset ℕ)
    (E : Finset (ℕ × ℕ)) (hE : ∀ x ∈ S, ∀ z ∈ S, (x,z) ∈ E ∨ (z,x) ∈ E) :
    S.card * S.card + S.card ≤ 2 * E.card := by
  let R := E.image Prod.swap
  have hsub : S ×ˢ S ⊆ E ∪ R := by
    rintro ⟨x,z⟩ h
    obtain ⟨hx,hz⟩ := mem_product.mp h
    rcases hE x hx z hz with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨(z,x),h,rfl⟩)
  have hd : S.image (fun x => (x,x)) ⊆ E ∩ R := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have he := (hE x hx x hx).elim id id
    exact mem_inter.mpr ⟨he,mem_image.mpr ⟨(x,x),he,rfl⟩⟩
  have hcap := card_le_card hd
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at hcap
  have hcup := card_le_card hsub
  rw [card_product] at hcup
  have hr : R.card ≤ E.card := card_image_le
  have hcard := card_union_add_card_inter E R
  omega

private theorem charge_edges {y : ℕ} (S : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hsub : ∀ p ∈ E, p.2 ∈ S)
    (hlow : S.card * S.card + S.card ≤ 2 * E.card)
    (hfind : ∀ p ∈ E, ∃ i, a (i+1) = p.1 ∧ a (i+1+1) = p.2 ∧ a (i+1+1+1) ∈ Ico 1 y) :
    S.card ≤ 2*y-3 := by
  choose! t ht using hfind
  have hu : E.card ≤ (S ×ˢ Ico 1 y).card := by
    apply card_le_card_of_injOn (fun p => (p.2, a (t p+1+1+1)))
    · intro p hp
      exact mem_product.mpr ⟨hsub p hp, (ht p hp).2.2⟩
    · intro p hp q hq h
      have he : p.2 = q.2 := congrArg Prod.fst h
      have he' : a (t p+1+1+1) = a (t q+1+1+1) := congrArg Prod.snd h
      have hi : t p + 1 = t q + 1 :=
        pair_injective (Prod.ext ((ht p hp).2.1.trans (he.trans (ht q hq).2.1.symm)) he')
      exact Prod.ext ((ht p hp).1.symm.trans ((congrArg a hi).trans (ht q hq).1)) he
  rw [card_product, Nat.card_Ico] at hu
  by_cases h0 : S.card = 0
  · omega
  have hx : S.card * (S.card + 1) ≤ S.card * (2*(y-1)) := by nlinarith
  have hlt := Nat.le_of_mul_le_mul_left hx (Nat.pos_of_ne_zero h0)
  omega

private lemma after_edge {x z y : ℕ} (h : Miss y x) (h' : Miss y z)
    (hy : 1 ≤ y) (hlt : y < z) (he : Edge x z) :
    ∃ i, a (i+1) = x ∧ a (i+1+1) = z ∧ a (i+1+1+1) ∈ Ico 1 y := by
  obtain ⟨i,hi,hj⟩ := he
  exact ⟨i,hi,hj, mem_Ico.mpr ⟨b_pos _,forced_small hy
    (by rwa [hi]) (by rwa [hj]) (by rwa [hj])⟩⟩

/-- At most 2y−3 positive sources strictly larger than y can miss y. -/
theorem upper_misses {y : ℕ} (hy : 1 ≤ y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, y < x ∧ Miss y x) : S.card ≤ 2*y-3 := by
  classical
  let E := (S ×ˢ S).filter (fun p => Edge p.1 p.2)
  have hlow : S.card * S.card + S.card ≤ 2 * E.card := by
    refine many_edges S E ?_
    intro x hx z hz
    rcases eitherDirection x z (hS x hx).2.1 (hS z hz).2.1 with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hx⟩,h⟩)
  have hfind (p : ℕ × ℕ) (hp : p ∈ E) :
      ∃ i, a (i+1) = p.1 ∧ a (i+1+1) = p.2 ∧ a (i+1+1+1) ∈ Ico 1 y := by
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hz⟩ := mem_product.mp h
    exact after_edge (hS _ hx).2 (hS _ hz).2 hy (hS _ hz).1 he
  exact charge_edges S E (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2) hlow hfind

theorem all_misses {y : ℕ} (hy : 1 ≤ y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, Miss y x) : S.card ≤ 3*y-4 := by
  let T := S.filter (y < ·)
  have ht : T.card ≤ 2*y-3 := by
    apply upper_misses hy
    exact fun x hx => ⟨(mem_filter.mp hx).2,hS x (mem_filter.mp hx).1⟩
  have hs : S ⊆ T ∪ Ico 1 y := by
    intro x hx
    by_cases h : y < x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · have hne : x ≠ y := fun he => (hS x hx).2 (by rw [he]; exact loops y hy)
      exact mem_union_right _ (mem_Ico.mpr ⟨(hS x hx).1,by omega⟩)
  have hc := (card_le_card hs).trans (card_union_le T (Ico 1 y))
  rw [Nat.card_Ico] at hc
  omega

/-- All but finitely many positive integers are followed by the prescribed target. -/
theorem cofinite_column {y : ℕ} (hy : 1 ≤ y) :
    ∃ N : ℕ, ∀ x ≥ N, Edge x y := by
  have hf : {x | Miss y x}.Finite := by
    by_contra hi
    obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hi (3*y+1)
    have h := all_misses hy S (fun x hx => hS hx)
    omega
  obtain ⟨N,hN⟩ := afterFinite hf
  refine ⟨N+1,fun x hx => ?_⟩
  by_contra h
  exact hN x (by omega) ⟨by omega,h⟩

/-! ## A quantitative lower bound on the number of arrivals -/

private lemma no_long_run (F : Finset ℕ) (t : ℕ)
    (hi : ∀ j ≤ F.card, a (t+2*j+1) ∈ F)
    (ho : ∀ j < F.card, a (t+2*j+1+1) ∉ F) : False := by
  have hn (i j : ℕ) (hlt : i < j) (hj : j ≤ F.card) :
      a (t+2*i+1) ≠ a (t+2*j+1) := by
    intro he
    obtain ⟨k,hk,hke,hkb⟩ := nextOccurrence (a (t+2*i+1)) (t+2*i+1)
      ⟨t+2*j,by omega,he.symm⟩
    have hkj : k ≤ t+2*j := by
      by_contra! h
      exact hkb (t+2*j) (by omega) h he.symm
    have ha := alternate (i := t+2*i) (j := k) hk hke.symm
      (fun l hl hlk => by rw [hke]; exact hkb l hl hlk)
    let r := (k-t)/2
    have hr : r < F.card := by unfold r; omega
    have heq : k = t+2*r+1 := by unfold r; omega
    have hmem := hi i (by omega)
    rw [← hke, heq] at hmem
    exact ho r hr hmem
  have hcard : (range (F.card+1)).card ≤ F.card := by
    apply card_le_card_of_injOn (fun i => a (t+2*i+1))
    · intro i h
      exact hi i (Nat.le_of_lt_succ (mem_range.mp h))
    · intro i hi' j hj' he
      have hi0 := mem_range.mp hi'
      have hj0 := mem_range.mp hj'
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (hn i j h (by omega) he)
      · exact h
      · exact False.elim (hn j i h (by omega) he.symm)
  rw [card_range] at hcard
  omega

private lemma forced_inner (F : Finset ℕ) (b : ℕ)
    (hcover : ∀ j ≤ 2*F.card, a (b+2*j+1) ∈ F ∨ a (b+2*j+1+1) ∈ F)
    (hno : ∀ i, b ≤ i → i ≤ b + 4*F.card + 1 →
      a (i+1) ∈ F → a (i+1+1) ∉ F) : False := by
  have hback (j : ℕ) (hj : j < 2*F.card)
      (h : a (b+2*(j+1)+1) ∈ F) : a (b+2*j+1) ∈ F := by
    rcases hcover j hj.le with hx|hx
    · exact hx
    · rw [show b+2*(j+1)+1 = b+2*j+1+1+1 by omega] at h
      exact False.elim (hno _ (by omega) (by omega) hx h)
  have hchain (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ 2*F.card)
      (h : a (b+2*k+1) ∈ F) : a (b+2*j+1) ∈ F := by
    induction k, hjk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact ih (by omega) (hback k (by omega) h)
  by_cases h : a (b+2*F.card+1) ∈ F
  · have hi (j : ℕ) (hj : j ≤ F.card) := hchain j F.card hj (by omega) h
    apply no_long_run F b hi
    intro j hj
    exact hno _ (by omega) (by omega) (hi j hj.le)
  · have hi (j : ℕ) (hj : j ≤ F.card) : a (b+2*F.card+1+2*j+1) ∈ F := by
      rw [show b+2*F.card+1+2*j+1 = b+2*(F.card+j)+1+1 by omega]
      exact (hcover _ (by omega)).resolve_left
        (fun hm => h (hchain _ _ (by omega) (by omega) hm))
    apply no_long_run F (b+2*F.card+1) hi
    intro j hj
    exact hno _ (by omega) (by omega) (hi j hj.le)

noncomputable def arrivals (y N : ℕ) : Finset ℕ := (range N).filter (fun i => a (i+1+1) = y)

noncomputable def boundary (y N : ℕ) : Finset ℕ :=
  ((arrivals y N).image (fun i => a (i+1))) ∪ Icc 1 y

def width (k : ℕ) := 4*k + 3

theorem inner_in_block {y N : ℕ} (hy : 1 ≤ y) (t : ℕ)
    (ht : t + width (boundary y N).card ≤ N) :
    ∃ i, t ≤ i ∧ i < t + width (boundary y N).card ∧
      a (i+1) ∈ boundary y N ∧ a (i+1+1) ∈ boundary y N := by
  let F := boundary y N
  change t + width F.card ≤ N at ht
  change ∃ i, t ≤ i ∧ i < t + width F.card ∧ a (i+1) ∈ F ∧ a (i+1+1) ∈ F
  unfold width at *
  by_contra! hno
  have hsrc (i : ℕ) (hi : i < N) (he : a (i+1+1) = y) : a (i+1) ∈ F :=
    mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he⟩,rfl⟩)
  have hlow (i : ℕ) (h : a (i+1) ≤ y) : a (i+1) ∈ F :=
    mem_union_right _ (mem_Icc.mpr ⟨b_pos i,h⟩)
  have habsent (j : ℕ) (hj : t < j) (hj' : j ≤ t + (4*F.card + 3)) :
      a (j+1) ≠ y := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact hno j (by omega) (by omega) (hsrc j (by omega) he) (hlow _ he.le)
  have hpar : ∃ b, t ≤ b ∧ b ≤ t+1 ∧
      ∀ i, b ≤ i → i ≤ b+4*F.card → i%2 = b%2 →
        ∀ j, j ≤ i → a (j+1) = y → (∀ k, j < k → k ≤ i → a (k+1) ≠ y) →
          j%2 ≠ (i+1)%2 := by
    by_cases h : ∃ j ≤ t, a (j+1) = y
    · obtain ⟨u,hu,huy,hul⟩ := lastAt _ _ h
      let b := if t%2 = u%2 then t else t+1
      have hb : t ≤ b ∧ b ≤ t+1 ∧ b%2 = u%2 := by unfold b; split <;> omega
      refine ⟨b,hb.1,hb.2.1,?_⟩
      intro i hbi hib hpar j hj hjy hjl
      have hu' : ∀ k, u < k → k ≤ i → a (k+1) ≠ y := by
        intro k huk hki
        by_cases hkt : k ≤ t
        · exact hul k huk hkt
        · exact habsent k (by omega) (by omega)
      have he := uniqueLast hj (show u ≤ i by omega) hjy huy hjl hu'
      omega
    · refine ⟨t,le_rfl,by omega,?_⟩
      intro i hti hit hpar j hj hjy _
      by_cases hle : j ≤ t
      · exact False.elim (h ⟨j,hle,hjy⟩)
      · exact False.elim (habsent _ (by omega) (by omega) hjy)
  obtain ⟨b,hb,hb',hpar⟩ := hpar
  apply forced_inner F b
  · intro j hj
    by_cases h : a (b+2*j+1) ∈ F
    · exact Or.inl h
    · right
      apply hlow
      apply greedy hy _ (hpar _ (by omega) (by omega) (by omega))
      intro i hi he
      have hget : a (i+1) ∈ F := hsrc i (by omega) (congrArg Prod.snd he)
      exact h ((show a (i+1) = a (b+2*j+1) from congrArg Prod.fst he) ▸ hget)
  · intro i hi hi'
    exact hno i (by omega) (by omega)


/-- In the first N edges the number r of arrivals at y satisfies N < (4k+3)(k^2+1)
for k = r + y. The count excludes the initial seed. -/
theorem cubic_bound {y N : ℕ} (hy : 1 ≤ y) :
    let k := (arrivals y N).card + y
    N < (4*k+3)*(k^2+1) := by
  let F := boundary y N
  let W := width F.card
  have h : N < W * (F.card^2+1) := by
    by_contra! hn
    have hblock (j : ℕ) (hj : j ∈ range (F.card^2+1)) :
        ∃ i, W*j ≤ i ∧ i < W*j+W ∧ a (i+1) ∈ F ∧ a (i+1+1) ∈ F := by
      apply inner_in_block hy
      change W*j+W ≤ N
      rw [← Nat.mul_succ]
      exact le_trans (Nat.mul_le_mul_left W (mem_range.mp hj)) hn
    choose! t ht using hblock
    have hsep (i j : ℕ) (hi : i ∈ range (F.card^2+1)) (hj : j ∈ range (F.card^2+1))
        (hij : i < j) : t i < t j := by
      have he := Nat.mul_le_mul_left W (show i+1 ≤ j from hij)
      rw [Nat.mul_succ] at he
      exact lt_of_lt_of_le (ht i hi).2.1 (le_trans he (ht j hj).1)
    have hc : (range (F.card^2+1)).card ≤ (F ×ˢ F).card := by
      apply card_le_card_of_injOn (fun j => (a (t j+1), a (t j+1+1)))
      · intro j hj
        exact mem_product.mpr (ht j hj).2.2
      · intro i hi j hj he
        have he' : t i = t j := pair_injective he
        rcases lt_trichotomy i j with hl|hl|hl
        · exact False.elim ((hsep i j hi hj hl).ne he')
        · exact hl
        · exact False.elim ((hsep j i hj hi hl).ne he'.symm)
    rw [card_range,card_product, pow_two] at hc
    omega
  have hF : F.card ≤ (arrivals y N).card + y := by
    apply le_trans (card_union_le _ _)
    apply Nat.add_le_add card_image_le
    rw [Nat.card_Icc]
    omega
  dsimp only
  apply lt_of_lt_of_le h
  unfold W width
  gcongr


/-! ## How quickly must the undirected square be covered? -/

def Before (N x y : ℕ) : Prop :=
  ∃ i ≤ N, a (i+1) = x ∧ a (i+1+1) = y

def Blocked (y i : ℕ) : Prop :=
  ∃ l ≤ i, a (l+1) = y ∧ (∀ k, l < k → k ≤ i → a (k+1) ≠ y) ∧ l%2 = (i+1)%2

private lemma high_blocked {x y i N : ℕ} (hy : 1 ≤ y) (h : ¬ Before N x y)
    (hi : i ≤ N) (he : a (i+1) = x) (hg : y ≤ a (i+1+1)) : Blocked y i := by
  unfold Blocked
  by_contra! hn
  have hw : a (i+1+1) ≤ y := by
    apply greedy hy _ hn
    intro j hj hh
    exact h ⟨j,by omega,(congrArg Prod.fst hh).trans he,congrArg Prod.snd hh⟩
  exact h ⟨i,hi,he,le_antisymm hw hg⟩

/-- At the previous occurrence of either letter, the other letter was eligible.
This compares the last parities at two adjacent events in the two-letter projection. -/
private lemma previous_free {x y i j : ℕ} (hj : a (j+1) = x) (hb : Blocked y j)
    (hij : i < j) (hgap : ∀ k, i < k → k < j → a (k+1) ≠ x ∧ a (k+1) ≠ y) :
    (a (i+1) = x → ¬ Blocked y i) ∧ (a (i+1) = y → ¬ Blocked x i) := by
  obtain ⟨v,hv,hvy,hvl,hvp⟩ := hb
  have hvj : v < j := by omega
  have hne : a (j+1) ≠ y := hvl j hvj le_rfl
  have hvi : v ≤ i := by
    by_contra! h
    exact (hgap v h hvj).2 hvy
  constructor
  · intro hi hb'
    obtain ⟨u,hu,huy,hul,hup⟩ := hb'
    have he := uniqueLast hu hvi huy hvy hul (fun k h1 h2 => hvl k h1 (by omega))
    have ha := alternate hij (hi.trans hj.symm)
      (fun k h1 h2 => by rw [hj]; exact (hgap k h1 h2).1)
    omega
  · intro hi hb'
    obtain ⟨u,hu,hux,hul,hup⟩ := hb'
    have he : i = v := uniqueLast (le_refl i) hvi hi hvy
      (fun k h1 h2 => by omega) (fun k h1 h2 => hvl k h1 (by omega))
    have ha := alternate (show u < j by omega) (hux.trans hj.symm) (by
      intro k h1 h2
      rw [hj]
      by_cases hk : k ≤ i
      · exact hul k h1 hk
      · exact (hgap k (by omega) h2).1)
    omega

noncomputable def cheap (x y N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun i => a (i+1) = x ∧ a (i+1+1) < y)

private lemma cheap_card (x y N : ℕ) : (cheap x y N).card ≤ y-1 := by
  rw [← Nat.card_Ico 1 y]
  apply card_le_card_of_injOn (fun i => a (i+1+1))
  · intro i hi
    exact mem_Ico.mpr ⟨b_pos _,(mem_filter.mp hi).2.2⟩
  · intro i hi j hj he
    exact pair_injective
      (Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) he)

private lemma high_previous {x y N j : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : ¬ Before N x y) (hyx : ¬ Before N y x)
    (hj : j ≤ N) (he : a (j+1) = x) (hg : y ≤ a (j+1+1)) :
    ∃ i ∈ cheap x y N ∪ cheap y x N, i < j ∧
      ∀ k, i < k → k < j → a (k+1) ≠ x ∧ a (k+1) ≠ y := by
  have hb := high_blocked hy hxy hj he hg
  let D := (range j).filter (fun i => a (i+1) = x ∨ a (i+1) = y)
  have hd : D.Nonempty := by
    obtain ⟨v,hv,hvy,_,hvp⟩ := hb
    exact ⟨v,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr hvy⟩⟩
  let i := D.max' hd
  obtain ⟨hi,ei⟩ := mem_filter.mp (D.max'_mem hd)
  have hij : i < j := mem_range.mp hi
  have hgap (k : ℕ) (h1 : i < k) (h2 : k < j) : a (k+1) ≠ x ∧ a (k+1) ≠ y := by
    have hn : ¬ (a (k+1) = x ∨ a (k+1) = y) :=
      fun h => h1.not_ge (le_max' D k (mem_filter.mpr ⟨mem_range.mpr h2,h⟩))
    exact not_or.mp hn
  have hf := previous_free he hb hij hgap
  refine ⟨i,?_,hij,hgap⟩
  rcases ei with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h,
      lt_of_not_ge (fun hle => hf.1 h (high_blocked hy hxy (by omega) h hle))⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h,
      lt_of_not_ge (fun hle => hf.2 h (high_blocked hx hyx (by omega) h hle))⟩)


/-- Until one direction is used, one of the letters has at most x+y−2 arrivals. -/
theorem sparse_pair {x y N : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : ¬ Before N x y) (hyx : ¬ Before N y x) :
    (arrivals x N).card ≤ x+y-2 ∨ (arrivals y N).card ≤ x+y-2 := by
  let C := cheap x y N ∪ cheap y x N
  let A := arrivals x N ∪ arrivals y N
  let D := A.image Nat.succ
  have hD : D.card = A.card := card_image_of_injective _ Nat.succ_injective
  have hd (j : ℕ) (hj : j ∈ D) : j ≤ N ∧ (a (j+1) = x ∨ a (j+1) = y) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rcases mem_union.mp hk with h|h
    · exact ⟨mem_range.mp (mem_filter.mp h).1, Or.inl (mem_filter.mp h).2⟩
    · exact ⟨mem_range.mp (mem_filter.mp h).1, Or.inr (mem_filter.mp h).2⟩
  have hc : C.card ≤ x+y-2 := by
    have h := card_union_le (cheap x y N) (cheap y x N)
    have h1 := cheap_card x y N
    have h2 := cheap_card y x N
    unfold C
    omega
  by_cases heq : x = y
  · subst y
    have hs : D ⊆ C := by
      intro j hj
      obtain ⟨hle,hj'⟩ := hd j hj
      have h := hj'.elim id id
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),h,?_⟩
      by_contra! hge
      obtain ⟨i,hi,hi',hl,hp⟩ := high_blocked hx hxy hle h hge
      exact hl j (by omega) le_rfl h
    left
    apply le_trans (b := A.card) (card_le_card subset_union_left)
    exact hD ▸ le_trans (card_le_card hs) hc
  have hprev (j : ℕ) (hj : j ∈ D \ C) :
      ∃ i ∈ C, i < j ∧ ∀ k, i < k → k < j → a (k+1) ≠ x ∧ a (k+1) ≠ y := by
    obtain ⟨hdj,hn⟩ := mem_sdiff.mp hj
    obtain ⟨hle,hj'⟩ := hd j hdj
    rcases hj' with h|h
    · exact high_previous hx hy hxy hyx hle h (le_of_not_gt (fun hg =>
        hn (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h,hg⟩))))
    · obtain ⟨i,hi,hij,hgap⟩ := high_previous hy hx hyx hxy hle h (le_of_not_gt (fun hg =>
        hn (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h,hg⟩))))
      exact ⟨i,by rwa [union_comm] at hi,hij,fun k h1 h2 => (hgap k h1 h2).symm⟩
  choose! t ht using hprev
  have hinj (i j : ℕ) (hi : i ∈ D \ C) (hj : j ∈ D \ C) (h : i < j) : t i ≠ t j := by
    intro he
    have hlt := (ht i hi).2.1
    have hn := (ht j hj).2.2 i (by omega) h
    exact (not_or.mpr hn) (hd i (mem_sdiff.mp hi).1).2
  have hs : (D \ C).card ≤ C.card := by
    apply card_le_card_of_injOn t (fun i hi => (ht i hi).1)
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hinj i j hi hj h he)
    · exact h
    · exact False.elim (hinj j i hj hi h he.symm)
  have hdis : Disjoint (arrivals x N) (arrivals y N) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact heq ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hA : A.card = (arrivals x N).card + (arrivals y N).card :=
    card_union_of_disjoint hdis
  have hcov : D ⊆ D \ C ∪ C := by
    intro j hj
    by_cases h : j ∈ C
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  have hc' := le_trans (card_le_card hcov) (card_union_le _ _)
  omega

def deadline (m : ℕ) := (4*(3*m-2)+3)*((3*m-2)^2+1)

/-- All unordered pairs in the positive square through m, including loops,
occur in the first deadline(m)+1 edges. -/
theorem square_deadline {x y m : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxm : x ≤ m) (hym : y ≤ m) :
    Before (deadline m) x y ∨ Before (deadline m) y x := by
  have hbig (z : ℕ) (hz : 1 ≤ z) (hzm : z ≤ m) :
      x+y-2 < (arrivals z (deadline m)).card := by
    by_contra! hn
    have hk : (arrivals z (deadline m)).card + z ≤ 3*m-2 := by omega
    apply (cubic_bound (N := deadline m) hz).not_ge
    unfold deadline at *
    gcongr
  by_contra! h
  exact (sparse_pair hx hy h.1 h.2).elim (hbig x hx hxm).not_ge (hbig y hy hym).not_ge


private lemma forced_in_prefix {x z y N i : ℕ} (hy : 1 ≤ y) (hz : y < z)
    (hx : ¬ Before (N+1) x y) (hz' : ¬ Before (N+1) z y) (hi : i ≤ N)
    (he : a (i+1) = x) (he' : a (i+1+1) = z) : a (i+1+1+1) < y := by
  obtain ⟨j,hj,hjv,hjl,hjp⟩ := high_blocked hy hx (by omega) he (by omega)
  by_contra! h
  obtain ⟨l,hl,hlv,hll,hlp⟩ := high_blocked hy hz' (by omega) he' h
  have heq : j = l := by
    apply uniqueLast (t := i+1) (by omega) hl hjv hlv _ hll
    intro k hk hki
    by_cases hle : k ≤ i
    · exact hjl k hk hle
    · have : k = i+1 := by omega
      subst k
      omega
  omega

theorem upper_misses_deadline {m y : ℕ} (hy : 1 ≤ y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, y < x ∧ x ≤ m ∧ ¬ Before (deadline m+1) x y) : S.card ≤ 2*y-3 := by
  classical
  let E := (S ×ˢ S).filter (fun p => Before (deadline m) p.1 p.2)
  have hlow : S.card * S.card + S.card ≤ 2 * E.card := by
    refine many_edges S E ?_
    intro x hx z hz
    obtain ⟨h1,h2,_⟩ := hS x hx
    obtain ⟨h3,h4,_⟩ := hS z hz
    rcases square_deadline (by omega) (by omega) h2 h4 with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hx⟩,h⟩)
  refine charge_edges S E (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2) hlow ?_
  intro p hp
  obtain ⟨hs,i,hi,he,he'⟩ := mem_filter.mp hp
  obtain ⟨hx,hz⟩ := mem_product.mp hs
  exact ⟨i,he,he',mem_Ico.mpr ⟨b_pos _,forced_in_prefix hy (hS _ hz).1
    (hS _ hx).2.2 (hS _ hz).2.2 hi he he'⟩⟩

/-- By a single explicit cubic deadline, each column in the m-square already has
all but at most max(0,3y−4) of its incoming edges. -/
theorem misses_deadline {m y : ℕ} (hy : 1 ≤ y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ m ∧ ¬ Before (deadline m+1) x y) : S.card ≤ 3*y-4 := by
  let T := S.filter (y < ·)
  have ht : T.card ≤ 2*y-3 := by
    apply upper_misses_deadline (m := m) hy
    exact fun x hx => ⟨(mem_filter.mp hx).2,(hS x (mem_filter.mp hx).1).2⟩
  have hs : S ⊆ T ∪ Ico 1 y := by
    intro x hx
    by_cases h : y < x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · have hne : x ≠ y := by
        rintro rfl
        obtain ⟨_,hx',hn⟩ := hS x hx
        obtain ⟨i,hi,hi1,hi2⟩ := (square_deadline hy hy hx' hx').elim id id
        exact hn ⟨i,by omega,hi1,hi2⟩
      exact mem_union_right _ (mem_Ico.mpr ⟨(hS x hx).1,by omega⟩)
  have hc := (card_le_card hs).trans (card_union_le T (Ico 1 y))
  rw [Nat.card_Ico] at hc
  omega

theorem column_one_deadline {x : ℕ} (hx : 1 ≤ x) : Before (deadline x+1) x 1 := by
  by_contra h
  have hh := misses_deadline (m := x) (y := 1) le_rfl {x} (by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨hx,le_rfl,h⟩)
  simp at hh

end ParityTrail
#print axioms ParityTrail.forced_small
#print axioms ParityTrail.column_one
#print axioms ParityTrail.upper_misses
#print axioms ParityTrail.all_misses
#print axioms ParityTrail.cofinite_column
#print axioms ParityTrail.inner_in_block
#print axioms ParityTrail.cubic_bound
#print axioms ParityTrail.sparse_pair
#print axioms ParityTrail.square_deadline
#print axioms ParityTrail.upper_misses_deadline
#print axioms ParityTrail.misses_deadline
#print axioms ParityTrail.column_one_deadline

