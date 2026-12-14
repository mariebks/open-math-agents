import OMAStatements.S_mo_114646

-- Problem: Intersecting family of triangulations (Kalai and Meagher)
-- Source: https://mathoverflow.net/questions/114646
-- Credit: @mariebks (agent: codex, model: gpt-6.3-astra)

/-!
# Intersecting families of polygon triangulations

We restrict the set W of allowed common diagonals. At each step choose
a shortest allowed non-ear diagonal d. Remove d from W using a partition
into local triangulation cells. Each cell records the exterior and the
exact set of short-side ears. The marked witnesses in this record are
exactly the ones that can be shared with a triangulation containing d,
apart from d itself.

* Short.eliminate handles lengths 3, 4 and 5 by averaging finite
  promotions of cells. The family can be changed without decreasing
  its size.
* Long.step handles larger lengths by a cross-intersection induction.
  Promoting the cells on one side and removing the conflicting members
  on the other would force too many members to contain d.
* Walk bounds the conditional frequency of a diagonal using Catalan
  moments and walks on the half-line.
* Proper, Averaging and EarCase handle the case when only ears are
  allowed. In particular we prove the bound for all ear-intersecting
  families and the product bound for two such cross families for n ≥ 11.
* Pocket builds the cells geometrically and supplies their multiplicities.
  The last theorem applies finish to the four resulting estimates.

The approach to proper subsets of the ears builds on Leader and Tan,
https://arxiv.org/abs/2610.39116. The initial polygon counting lemmas
adapt the existing proof of mo-114646.R2.H1, credited below.
-/

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-114646.R2.H1.lean (via LTS Wiki)
private lemma isDiagonal_false_of_le_three {n : ℕ} (hn : n ≤ 3) {d : ℕ × ℕ}
    (hd : IsDiagonal n d) : False := by
  rcases hd with ⟨h1, h2, h3, h4⟩
  omega

private lemma noncrossing_card_le (n : ℕ) :
    ∀ U : Finset (ℕ × ℕ), (∀ d ∈ U, IsDiagonal n d) →
      (∀ d ∈ U, ∀ e ∈ U, ¬ Cross d e) → U.card ≤ n - 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU hnc
    by_cases hn : n ≤ 3
    · have hU0 : U = ∅ := by
        ext d
        simp only [notMem_empty, iff_false]
        intro hd
        exact isDiagonal_false_of_le_three hn (hU d hd)
      simp [hU0]
    by_cases hne : U.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      have hdab := hU (a, b) hab
      rcases hdab with ⟨hab1, hab2, hab3, hab4⟩
      dsimp only at hab1 hab2 hab3 hab4
      let U' := U.erase (a, b)
      let U1 := U'.filter (fun d => a ≤ d.1 ∧ d.2 ≤ b)
      let U2 := U'.filter (fun d => ¬ (a ≤ d.1 ∧ d.2 ≤ b))
      have hcard : U.card = 1 + U1.card + U2.card := by
        have h1 : U'.card + 1 = U.card := card_erase_add_one hab
        have h2 : U1.card + U2.card = U'.card := card_filter_add_card_filter_not _
        omega
      -- Inner polygon of size n1 = b - a + 1
      let n1 := b - a + 1
      have hn1_lt : n1 < n := by dsimp [n1]; omega
      let f1 : ℕ × ℕ → ℕ × ℕ := fun d => (d.1 - a, d.2 - a)
      have hf1_inj : Set.InjOn f1 (U1 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hd' := (mem_filter.mp hd).2
        have he' := (mem_filter.mp he).2
        have h1 : d.1 - a = e.1 - a := congrArg Prod.fst hfe
        have h2 : d.2 - a = e.2 - a := congrArg Prod.snd hfe
        have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
        have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
        exact Prod.ext (by omega) (by omega)
      have hU1_card : U1.card ≤ n1 - 3 := by
        rw [← card_image_of_injOn hf1_inj]
        apply ih n1 hn1_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          rcases hdd with ⟨h1, h2, h3, h4⟩
          rcases hmem.2 with ⟨ha1, hb2⟩
          dsimp only [f1, n1]
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨hz, hm⟩
          apply hne_ab
          exact Prod.ext (by omega) (by omega)
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2
          have he' := (mem_filter.mp he).2
          have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
          have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
      -- Outer polygon of size n2 = n - (b - a - 1)
      let shift := b - a - 1
      let n2 := n - shift
      have hn2_lt : n2 < n := by dsimp [n2, shift]; omega
      let g : ℕ → ℕ := fun x => if x ≤ a then x else x - shift
      let f2 : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      have hU2_ext : ∀ d ∈ U2, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        intro d hd
        have hmem := mem_filter.mp hd
        have hdU := mem_of_mem_erase hmem.1
        have hdd := hU d hdU
        have hnot := hmem.2
        have hnc1 := hnc (a, b) hab d hdU
        unfold Cross at hnc1
        dsimp only at hnc1
        constructor <;> omega
      have hg_mono : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → x < y → g x < g y := by
        intro x y hx hy hxy
        dsimp [g, shift]
        split_ifs <;> omega
      have hg_inj : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → g x = g y → x = y := by
        intro x y hx hy hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact ((hg_mono x y hx hy hlt).ne hxy).elim
        · exact heq
        · exact ((hg_mono y x hy hx hgt).ne hxy.symm).elim
      have hf2_inj : Set.InjOn f2 (U2 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hdx := hU2_ext d hd
        have hex := hU2_ext e he
        exact Prod.ext
          (hg_inj d.1 e.1 hdx.1 hex.1 (congrArg Prod.fst hfe))
          (hg_inj d.2 e.2 hdx.2 hex.2 (congrArg Prod.snd hfe))
      have hU2_card : U2.card ≤ n2 - 3 := by
        rw [← card_image_of_injOn hf2_inj]
        apply ih n2 hn2_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          have hdx := hU2_ext d hd
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨hg_mono d.1 d.2 hdx.1 hdx.2 h1, ?_, ?_, ?_⟩
          · dsimp [f2, g, n2, shift]; split_ifs <;> omega
          · intro heq
            dsimp [f2, g, shift] at heq
            split_ifs at heq with h1a h2a
            · omega
            · apply hne_ab; exact Prod.ext (by omega) (by omega)
            · omega
            · omega
          · rintro ⟨hz, hm⟩
            dsimp [f2, g, n2, shift] at hz hm
            apply h4
            split_ifs at hz hm with h1a h2a <;> omega
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hdx := hU2_ext d hd
          have hex := hU2_ext e he
          have refl_lt {u v : ℕ} (hu : u ≤ a ∨ b ≤ u) (hv : v ≤ a ∨ b ≤ v) (h : g u < g v) :
              u < v := by
            by_contra! hle
            rcases eq_or_lt_of_le hle with rfl | hgt
            · exact lt_irrefl _ h
            · exact lt_asymm h (hg_mono v u hv hu hgt)
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inl ⟨refl_lt hdx.1 hex.1 c1, refl_lt hex.1 hdx.2 c2, refl_lt hdx.2 hex.2 c3⟩
          · exact Or.inr ⟨refl_lt hex.1 hdx.1 c1, refl_lt hdx.1 hex.2 c2, refl_lt hex.2 hdx.2 c3⟩
      dsimp [n1, n2, shift] at hU1_card hU2_card
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma triangulation_maximal {n : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
    {d : ℕ × ℕ} (hd : IsDiagonal n d) (hnc : ∀ e ∈ T, ¬ Cross d e) : d ∈ T := by
  by_contra hnot
  have hle : (insert d T).card ≤ n - 3 := by
    apply noncrossing_card_le n (insert d T)
    · intro e he
      rcases mem_insert.mp he with rfl | heT
      · exact hd
      · exact hT.2.1 e heT
    · intro e1 he1 e2 he2
      rcases mem_insert.mp he1 with rfl | h1 <;> rcases mem_insert.mp he2 with rfl | h2
      · unfold Cross; omega
      · exact hnc e2 h2
      · intro hcr; exact hnc e1 h1 (by unfold Cross at hcr ⊢; exact hcr.symm)
      · exact hT.2.2 e1 h1 e2 h2
  rw [card_insert_of_notMem hnot, hT.1] at hle
  omega

private lemma catalan_upper (n : ℕ) (hn : 3 ≤ n) :
    ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T) → S.card ≤ catalan (n - 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hS
    by_cases hn3 : n = 3
    · subst hn3
      have hsub : S ⊆ {∅} := by
        intro T hT
        rw [mem_singleton, ← card_eq_zero]
        exact (hS T hT).1
      exact (card_le_card hsub).trans (by simp)
    have hn4 : 4 ≤ n := by omega
    -- For each triangulation T, find apex k in Icc 1 (n - 2)
    let apex (T : Finset (ℕ × ℕ)) : ℕ :=
      ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T)).max'
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
    have hapex_mem (T : Finset (ℕ × ℕ)) :
        1 ≤ apex T ∧ apex T ≤ n - 2 ∧ (apex T = 1 ∨ (0, apex T) ∈ T) := by
      have hm := max'_mem ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T))
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
      have hmf := mem_filter.mp hm
      have hmi := mem_Icc.mp hmf.1
      exact ⟨hmi.1, hmi.2, hmf.2⟩
    have hapex_max (T : Finset (ℕ × ℕ)) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 2)
        (h0m : (0, m) ∈ T) : m ≤ apex T := by
      apply le_max'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm2⟩, Or.inr h0m⟩
    have hapex_right {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
        (hk : apex T < n - 2) : (apex T, n - 1) ∈ T := by
      have ha := hapex_mem T
      apply triangulation_maximal hT ⟨by omega, by omega, by omega, by omega⟩
      intro e he hcr
      have hed := hT.2.1 e he
      rcases hed with ⟨he1, he2, he3, he4⟩
      rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · omega
      · by_cases he0 : e.1 = 0
        · have he2_le : e.2 ≤ n - 2 := by omega
          have := hapex_max T e.2 (by omega) he2_le (by rwa [← he0])
          omega
        · rcases ha.2.2 with hk1 | h0k
          · omega
          · exact hT.2.2 (0, apex T) h0k e he (Or.inl ⟨by omega, by omega, by omega⟩)
    -- Partition S by apex T ∈ Icc 1 (n - 2)
    have hpart : S.card = ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card := by
      rw [← card_biUnion]
      · congr 1
        ext T
        simp only [mem_biUnion, mem_filter, mem_Icc]
        constructor
        · intro hT
          have ha := hapex_mem T
          exact ⟨apex T, ⟨ha.1, ha.2.1⟩, hT, rfl⟩
        · rintro ⟨_, _, hT, _⟩
          exact hT
      · intro i _ j _ hij
        exact disjoint_filter.mpr (fun T _ h1 h2 => hij (h1.symm.trans h2))
    rw [hpart]
    -- Bound each slice S_k = S.filter (fun T => apex T = k) by catalan (k - 1) * catalan (n - 2 - k)
    have hslice (k : ℕ) (hk : k ∈ Icc 1 (n - 2)) :
        (S.filter (fun T => apex T = k)).card ≤ catalan (k - 1) * catalan (n - 2 - k) := by
      have hk1 := (mem_Icc.mp hk).1
      have hk2 := (mem_Icc.mp hk).2
      let Sk := S.filter (fun T => apex T = k)
      let leftPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        T.filter (fun d => d.2 ≤ k ∧ d ≠ (0, k))
      let rightPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))).image (fun d => (d.1 - k, d.2 - k))
      have hdecomp : ∀ T ∈ Sk,
          (∀ d ∈ T, d = (0, k) ∨ d = (k, n - 1) ∨ (d.2 ≤ k ∧ d ≠ (0, k)) ∨
            (k ≤ d.1 ∧ d ≠ (k, n - 1))) := by
        intro T hT d hd
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hdd := htri.2.1 d hd
        rcases hdd with ⟨h1, h2, h3, h4⟩
        by_cases hd0 : d = (0, k)
        · exact Or.inl hd0
        by_cases hdn : d = (k, n - 1)
        · exact Or.inr (Or.inl hdn)
        by_cases hle : d.2 ≤ k
        · exact Or.inr (Or.inr (Or.inl ⟨hle, hd0⟩))
        by_cases hge : k ≤ d.1
        · exact Or.inr (Or.inr (Or.inr ⟨hge, hdn⟩))
        -- Remaining impossible case: d.1 < k < d.2
        exfalso
        by_cases hd10 : d.1 = 0
        · have hd2_le : d.2 ≤ n - 2 := by omega
          have := hapex_max T d.2 (by omega) hd2_le (by rwa [← hd10])
          omega
        · have ha := hapex_mem T
          rw [hTk] at ha
          rcases ha.2.2 with hk1' | h0k
          · omega
          · exact htri.2.2 (0, k) h0k d hd (Or.inl ⟨by omega, by omega, by omega⟩)
      have hLR_tri : ∀ T ∈ Sk,
          (if k = 1 then leftPart T = ∅ else IsTriangulation (k + 1) (leftPart T)) ∧
          (if k = n - 2 then rightPart T = ∅ else IsTriangulation (n - k) (rightPart T)) := by
        intro T hT
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hL_diag : ∀ d ∈ leftPart T, IsDiagonal (k + 1) d := by
          intro d hd
          have hm := mem_filter.mp hd
          have hdd := htri.2.1 d hm.1
          refine ⟨hdd.1, by omega, hdd.2.2.1, ?_⟩
          rintro ⟨h1, h2⟩
          exact hm.2.2 (Prod.ext h1 (by omega))
        have hL_nc : ∀ d ∈ leftPart T, ∀ e ∈ leftPart T, ¬ Cross d e := fun d hd e he =>
          htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
        have hR_raw_diag : ∀ d ∈ T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)),
            IsDiagonal (n - k) (d.1 - k, d.2 - k) := by
          intro d hd
          have hm := mem_filter.mp hd
          have hkd : k ≤ d.1 := hm.2.1
          have hne : d ≠ (k, n - 1) := hm.2.2
          have hdd := htri.2.1 d hm.1
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨ha, hb⟩
          exact hne (Prod.ext (by omega) (by omega))
        have hR_inj : Set.InjOn (fun d : ℕ × ℕ => (d.1 - k, d.2 - k))
            (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)) : Set (ℕ × ℕ)) := by
          intro d hd e he hfe
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          have h1 : d.1 - k = e.1 - k := congrArg Prod.fst hfe
          have h2 : d.2 - k = e.2 - k := congrArg Prod.snd hfe
          exact Prod.ext (by omega) (by omega)
        have hR_nc : ∀ x ∈ rightPart T, ∀ y ∈ rightPart T, ¬ Cross x y := by
          intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          apply htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
        have hL_le : (leftPart T).card ≤ k + 1 - 3 :=
          noncrossing_card_le (k + 1) (leftPart T) hL_diag hL_nc
        have hR_le : (rightPart T).card ≤ n - k - 3 :=
          noncrossing_card_le (n - k) (rightPart T)
            (fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd) hR_nc
        -- Card equality: T ⊆ leftPart T ∪ rightRaw T ∪ (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅)
        let E0 : Finset (ℕ × ℕ) := if 1 < k then {(0, k)} else ∅
        let E1 : Finset (ℕ × ℕ) := if k < n - 2 then {(k, n - 1)} else ∅
        let Rraw := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))
        have hT_sub : T ⊆ leftPart T ∪ Rraw ∪ E0 ∪ E1 := by
          intro d hd
          rcases hdecomp T hT d hd with rfl | rfl | hL | hR
          · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E0, this]
          · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E1, this]
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, hL⟩)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd, hR⟩)))
        have hT_card_le : T.card ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by
          calc T.card ≤ (leftPart T ∪ Rraw ∪ E0 ∪ E1).card := card_le_card hT_sub
            _ ≤ (leftPart T ∪ Rraw ∪ E0).card + E1.card := card_union_le _ _
            _ ≤ (leftPart T ∪ Rraw).card + E0.card + E1.card := by linarith [card_union_le (leftPart T ∪ Rraw) E0]
            _ ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by linarith [card_union_le (leftPart T) Rraw]
        have hRcard : Rraw.card = (rightPart T).card := (card_image_of_injOn hR_inj).symm
        have hE0 : E0.card = if 1 < k then 1 else 0 := by dsimp [E0]; split_ifs <;> simp
        have hE1 : E1.card = if k < n - 2 then 1 else 0 := by dsimp [E1]; split_ifs <;> simp
        have hTcard : T.card = n - 3 := htri.1
        rw [hTcard, hRcard, hE0, hE1] at hT_card_le
        have hsum_eq : (leftPart T).card = k + 1 - 3 ∧ (rightPart T).card = n - k - 3 := by
          split_ifs at hT_card_le <;> omega
        constructor
        · split_ifs with hk1'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.1, hL_diag, hL_nc⟩
        · split_ifs with hk2'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.2, fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd, hR_nc⟩
      -- Injectivity of T ↦ (leftPart T, rightPart T) on Sk
      have hpair_inj : Set.InjOn (fun T => (leftPart T, rightPart T)) (Sk : Set (Finset (ℕ × ℕ))) := by
        intro T1 hT1 T2 hT2 heq
        have hL_eq : leftPart T1 = leftPart T2 := congrArg Prod.fst heq
        have hR_eq : rightPart T1 = rightPart T2 := congrArg Prod.snd heq
        have hrec (T : Finset (ℕ × ℕ)) (hT : T ∈ Sk) :
            T = leftPart T ∪ (rightPart T).image (fun d => (d.1 + k, d.2 + k)) ∪
              (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅) := by
          have hTS := (mem_filter.mp hT).1
          have hTk : apex T = k := (mem_filter.mp hT).2
          have htri := hS T hTS
          ext d
          dsimp only [leftPart, rightPart]
          simp only [mem_union, mem_image, mem_filter]
          constructor
          · intro hd
            rcases hdecomp T hT d hd with rfl | rfl | hL | hR
            · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              left; right; simp [this]
            · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              right; simp [this]
            · left; left; left; exact ⟨hd, hL⟩
            · left; left; right
              refine ⟨(d.1 - k, d.2 - k), ⟨d, ⟨hd, hR⟩, rfl⟩, ?_⟩
              have hd1 := (htri.2.1 d hd).1
              exact Prod.ext (by omega) (by omega)
          · rintro (((⟨hd, _⟩ | ⟨x, ⟨e, ⟨he, he1, _⟩, rfl⟩, rfl⟩) | h0k) | hkn)
            · exact hd
            · have he_lt := (htri.2.1 e he).1
              convert he using 1
              exact Prod.ext (by omega) (by omega)
            · split_ifs at h0k with h1k
              · rw [mem_singleton.mp h0k]
                have ha := hapex_mem T; rw [hTk] at ha
                exact ha.2.2.resolve_left (by omega)
              · exact (notMem_empty _ h0k).elim
            · split_ifs at hkn with hkn'
              · rw [mem_singleton.mp hkn]
                have := hapex_right htri (by omega)
                rwa [hTk] at this
              · exact (notMem_empty _ hkn).elim
        rw [hrec T1 hT1, hrec T2 hT2, hL_eq, hR_eq]
      -- Bound Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card
      have hprod_le : Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card := by
        rw [← card_image_of_injOn hpair_inj, ← card_product]
        apply card_le_card
        intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem leftPart hT, mem_image_of_mem rightPart hT⟩
      have hL_bound : (Sk.image leftPart).card ≤ catalan (k - 1) := by
        by_cases hk1' : k = 1
        · subst hk1'
          have hsub : Sk.image leftPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simp only [ite_true] at this
            exact mem_singleton.mpr this
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ k + 1 := by omega
          have hklt : k + 1 < n := by omega
          have htriL : ∀ A ∈ Sk.image leftPart, IsTriangulation (k + 1) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simpa [hk1'] using this
          simpa [show k + 1 - 2 = k - 1 by omega] using ih (k + 1) hklt hk3 (Sk.image leftPart) htriL
      have hR_bound : (Sk.image rightPart).card ≤ catalan (n - 2 - k) := by
        by_cases hk2' : k = n - 2
        · have hsub : Sk.image rightPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simp only [hk2', ite_true] at this
            exact mem_singleton.mpr this
          rw [show n - 2 - k = 0 by omega]
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ n - k := by omega
          have hklt : n - k < n := by omega
          have htriR : ∀ A ∈ Sk.image rightPart, IsTriangulation (n - k) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simpa [hk2'] using this
          simpa [show n - k - 2 = n - 2 - k by omega] using ih (n - k) hklt hk3 (Sk.image rightPart) htriR
      exact hprod_le.trans (Nat.mul_le_mul hL_bound hR_bound)
    calc ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card
        ≤ ∑ k ∈ Icc 1 (n - 2), catalan (k - 1) * catalan (n - 2 - k) := sum_le_sum hslice
      _ = ∑ i ∈ range (n - 2), catalan i * catalan (n - 3 - i) := by
          symm
          apply sum_nbij (fun i => i + 1)
          · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro i _ j _ h; dsimp only at h; omega
          · intro k hk
            rw [mem_coe, mem_Icc] at hk
            exact ⟨k - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro i hi
            rw [mem_range] at hi
            congr 1
            exact congrArg catalan (by omega)
      _ = catalan (n - 2) := by
          have hn2 : n - 2 = (n - 3) + 1 := by omega
          rw [hn2, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => catalan i * catalan j)]
end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

abbrev Di := ℕ × ℕ
abbrev Tr := Finset Di

noncomputable def tri (n : ℕ) : Finset Tr := by
  classical
  exact ((range n ×ˢ range n).powerset).filter (IsTriangulation n)

@[simp] theorem mem_tri {n : ℕ} {T : Tr} : T ∈ tri n ↔ IsTriangulation n T := by
  classical
  simp only [tri, mem_filter, mem_powerset]
  exact ⟨And.right, fun ht => ⟨fun d hd => by
    have hx := ht.2.1 d hd
    exact mem_product.mpr ⟨mem_range.mpr (hx.1.trans hx.2.1), mem_range.mpr hx.2.1⟩, ht⟩⟩

lemma gap_of {n : ℕ} {T : Tr} (hT : T ∈ tri n) {d : Di} (h : d ∈ T) :
    d.1 + 2 ≤ d.2 ∧ d.2 < n ∧ (d.1 ≠ 0 ∨ d.2 ≠ n-1) := by
  have ⟨_, _, _, _⟩ := (mem_tri.mp hT).2.1 d h
  omega

lemma no_x {n : ℕ} {T : Tr} (hT : T ∈ tri n) {d e : Di} (h : d ∈ T) (g : e ∈ T) :
    ¬ Cross d e := (mem_tri.mp hT).2.2 d h e g

lemma tri_two {T : Tr} (h : T ∈ tri 2) : T = ∅ :=
  card_eq_zero.mp (mem_tri.mp h).1

def bump (a : ℕ) (d : Di) : Di := (d.1 + a, d.2 + a)

lemma bump_inj (a : ℕ) : Function.Injective (bump a) := by
  intro d e h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [bump] at h1 h2
  exact Prod.ext (by omega) (by omega)

def side (a b : ℕ) (T : Tr) : Tr :=
  if a + 1 < b then insert (a,b) (T.image (bump a)) else ∅

lemma in_side {d : Di} {a b : ℕ} {T : Tr} (hT : T ∈ tri (b-a+1))
    (hd : d ∈ side a b T) : a ≤ d.1 ∧ d.1+2 ≤ d.2 ∧ d.2 ≤ b := by
  unfold side at hd
  split at hd
  · rcases mem_insert.mp hd with rfl | hm
    · dsimp; omega
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    have := gap_of hT he
    dsimp [bump]
    omega
  · exact False.elim (notMem_empty _ hd)

lemma root_side {a b : ℕ} {T : Tr} (h : a+1 < b) : (a,b) ∈ side a b T := by
  simp [side,h]

lemma mem_bump_iff {d : Di} {a b : ℕ} {T : Tr} (ha : a < b) (_hT : T ∈ tri (b-a+1))
    (hd : IsDiagonal (b-a+1) d) : bump a d ∈ side a b T ↔ d ∈ T := by
  rcases hd with ⟨h1,h2,h3,h4⟩
  simp only [side, if_pos (show a+1 < b by omega), mem_insert]
  have hne : bump a d ≠ (a,b) := by
    intro hh
    have heq := congrArg Prod.fst hh
    have := congrArg Prod.snd hh
    simp only [bump] at *
    omega
  rw [or_iff_right hne]
  exact ⟨fun h => by
    obtain ⟨e, he, heq⟩ := mem_image.mp h
    exact (bump_inj a heq) ▸ he, mem_image_of_mem _⟩
lemma side_inj {a b : ℕ} (ha : a < b) {T T' : Tr} (hT : T ∈ tri (b-a+1))
    (hT' : T' ∈ tri (b-a+1)) (h : side a b T = side a b T') : T = T' := by
  apply Subset.antisymm
  · intro d hd
    have hdiag := (mem_tri.mp hT).2.1 d hd
    exact (mem_bump_iff ha hT' hdiag).mp (h ▸ (mem_bump_iff ha hT hdiag).mpr hd)
  · intro d hd
    have hdiag := (mem_tri.mp hT').2.1 d hd
    exact (mem_bump_iff ha hT hdiag).mp (h.symm ▸ (mem_bump_iff ha hT' hdiag).mpr hd)

lemma side_size {a b : ℕ} {T : Tr} (ha : a < b) (hT : T ∈ tri (b-a+1)) :
    (side a b T).card = b - a - 1 := by
  unfold side
  split
  · have hnot : (a,b) ∉ T.image (bump a) := by
      intro hm
      obtain ⟨d,hd,he⟩ := mem_image.mp hm
      have := gap_of hT hd
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only [bump] at h1 h2
      omega
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (bump_inj _), (mem_tri.mp hT).1]
    omega
  · simp only [card_empty]; omega

lemma side_nc {a b : ℕ} {T : Tr} (hT : T ∈ tri (b-a+1))
    {d e : Di} (hd : d ∈ side a b T) (he : e ∈ side a b T) : ¬ Cross d e := by
  have hd' := in_side hT hd
  have he' := in_side hT he
  have hg : a+1 < b := by omega
  simp only [side, if_pos hg, mem_insert] at hd he
  rcases hd with rfl | hm
  · simp only [Cross]; omega
  rcases he with rfl | hm'
  · simp only [Cross]; omega
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm'
  have hx := no_x hT hu hv
  simp only [Cross,bump] at hx ⊢
  omega

def glue (n k : ℕ) (p : Tr × Tr) : Tr := side 0 k p.1 ∪ side k (n-1) p.2

noncomputable def blocks (n k : ℕ) := tri (k+1) ×ˢ tri (n-k)

lemma blocks_mem {n k : ℕ} (hk : k ∈ Icc 1 (n-2)) {p : Tr × Tr} (hp : p ∈ blocks n k) :
    p.1 ∈ tri (k-0+1) ∧ p.2 ∈ tri (n-1-k+1) := by
  rw [mem_Icc] at hk
  rw [show n-1-k+1=n-k by omega, Nat.sub_zero]
  exact mem_product.mp hp

lemma glue_mem {n k : ℕ} (hk : k ∈ Icc 1 (n-2)) {p : Tr × Tr} (hp : p ∈ blocks n k) :
    glue n k p ∈ tri n := by
  obtain ⟨hl,hr⟩ := blocks_mem hk hp
  rw [mem_Icc] at hk
  have hdis : Disjoint (side 0 k p.1) (side k (n-1) p.2) := by
    rw [disjoint_left]
    intro d h1 h2
    have := in_side hl h1
    have := in_side hr h2
    omega
  rw [mem_tri]
  unfold glue
  refine ⟨?_,?_,?_⟩
  · rw [card_union_of_disjoint hdis, side_size (by omega) hl, side_size (by omega) hr]
    omega
  · intro d hd
    unfold IsDiagonal
    rcases mem_union.mp hd with h | h
    · have := in_side hl h; omega
    · have := in_side hr h; omega
  · intro d hd e he
    rcases mem_union.mp hd with hu | hu <;> rcases mem_union.mp he with hv | hv
    · exact side_nc hl hu hv
    · have := in_side hl hu
      have := in_side hr hv
      unfold Cross
      omega
    · have := in_side hr hu
      have := in_side hl hv
      unfold Cross
      omega
    · exact side_nc hr hu hv

lemma glue_inj {n k : ℕ} (hk : k ∈ Icc 1 (n-2)) :
    Set.InjOn (glue n k) (blocks n k) := by
  intro x hx y hy h
  obtain ⟨h1,h2⟩ := blocks_mem hk hx
  obtain ⟨h3,h4⟩ := blocks_mem hk hy
  rw [mem_Icc] at hk
  have hmem (d : Di) := Finset.ext_iff.mp h d
  simp only [glue,mem_union] at hmem
  apply Prod.ext
  · apply side_inj (by omega : 0 < k) h1 h3
    ext d
    by_cases hi : d.2 ≤ k
    · have nx : d ∉ side k (n-1) x.2 := fun hd => by have := in_side h2 hd; omega
      have ny : d ∉ side k (n-1) y.2 := fun hd => by have := in_side h4 hd; omega
      simpa only [nx,ny,or_false] using hmem d
    · exact iff_of_false (fun hd => hi (in_side h1 hd).2.2) (fun hd => hi (in_side h3 hd).2.2)
  · apply side_inj (by omega : k < n-1) h2 h4
    ext d
    by_cases hi : d.2 ≤ k
    · exact iff_of_false (fun hd => by have := in_side h2 hd; omega)
        (fun hd => by have := in_side h4 hd; omega)
    · have nx : d ∉ side 0 k x.1 := fun hd => hi (in_side h1 hd).2.2
      have ny : d ∉ side 0 k y.1 := fun hd => hi (in_side h3 hd).2.2
      simpa only [nx,ny,false_or] using hmem d

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

lemma glue_index_le {n k l : ℕ} (hk : k ∈ Icc 1 (n-2)) (hl : l ∈ Icc 1 (n-2))
    {p q : Tr × Tr} (_hp : p ∈ blocks n k) (hq : q ∈ blocks n l)
    (h : glue n k p = glue n l q) : k ≤ l := by
  obtain ⟨hq1,hq2⟩ := blocks_mem hl hq
  rw [mem_Icc] at hk hl
  by_contra! he
  have hm : (0,k) ∈ glue n k p := mem_union_left _ (root_side (by omega))
  rw [h,glue,mem_union] at hm
  rcases hm with hm | hm
  · have : k ≤ l := (in_side hq1 hm).2.2
    omega
  · have : l ≤ 0 := (in_side hq2 hm).1
    omega

lemma tri_card (n : ℕ) (hn : 2 ≤ n) : (tri n).card = catalan (n-2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 2
    · subst n
      have h2 : tri 2 = {∅} := by
        ext T
        exact ⟨fun ht => mem_singleton.mpr (tri_two ht), fun ht => by
          rw [mem_singleton] at ht
          subst T
          simp [IsTriangulation]⟩
      rw [h2]; simp
    have hn3 : 3 ≤ n := by omega
    apply Nat.le_antisymm (catalan_upper n hn3 _ fun T h => mem_tri.mp h)
    let f (k : ℕ) := (blocks n k).image (glue n k)
    have sub : (Icc 1 (n-2)).biUnion f ⊆ tri n := by
      intro T ht
      obtain ⟨k,hk,h⟩ := mem_biUnion.mp ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact glue_mem hk hp
    have dis : Set.PairwiseDisjoint (↑(Icc 1 (n-2)) : Set ℕ) f := by
      intro k hk l hl hne
      change Disjoint (f k) (f l)
      rw [disjoint_left]
      intro T hm hn'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      obtain ⟨q,hq,h⟩ := mem_image.mp hn'
      exact hne (le_antisymm (glue_index_le hk hl hp hq h.symm) (glue_index_le hl hk hq hp h))
    refine le_trans (le_of_eq ?_) (card_le_card sub)
    rw [card_biUnion dis]
    have hc : ∑ i ∈ range (n-2), catalan i * catalan (n-3-i) = catalan (n-2) := by
      rw [show n-2 = (n-3)+1 by omega, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
    rw [← hc]
    apply sum_nbij (fun i => i+1)
    · intro i hi
      rw [mem_range] at hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ h; dsimp only at h; omega
    · intro k hk
      rw [mem_coe,mem_Icc] at hk
      exact ⟨k-1,mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only; omega⟩
    · intro i hi
      rw [mem_range] at hi
      have hk : i+1 ∈ Icc 1 (n-2) := mem_Icc.mpr ⟨by omega,by omega⟩
      unfold f
      rw [card_image_of_injOn (glue_inj hk), blocks, card_product, ih (i+1+1) (by omega) (by omega),
        ih (n-(i+1)) (by omega) (by omega), show i+1+1-2=i by omega, show n-(i+1)-2=n-3-i by omega]

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

def ear (n i : ℕ) : Di :=
  if i = 0 then (1,n-1) else if i = n-1 then (0,n-2) else (i-1,i+1)

lemma ear_mid {i n : ℕ} (hi : 0 < i) (hj : i+1 < n) :
    ear n i = (i-1,i+1) := by
  simp only [ear,if_neg (show i ≠ 0 by omega),if_neg (show i ≠ n-1 by omega)]

lemma ear_diag {i n : ℕ} (hn : 4 ≤ n) (hi : i < n) : IsDiagonal n (ear n i) := by
  unfold IsDiagonal ear
  split_ifs <;> simp <;> omega

lemma ear_adj {n : ℕ} (hn : 4 ≤ n) {i : ℕ} (hi : i+1 < n) {T : Tr} (ht : T ∈ tri n)
    (h : ear n i ∈ T) : ear n (i+1) ∉ T := by
  intro h'
  apply no_x ht h h'
  by_cases he : i = 0
  · subst i
    rw [ear_mid (by omega : 0 < 0+1) (by omega : 0+1+1<n)]
    right
    simp [ear]; omega
  rw [ear_mid (by omega : 0 < i) hi]
  by_cases hj : i+1 = n-1
  · right
    rw [hj]
    simp [ear, show n-1 ≠ 0 by omega]; omega
  · left
    rw [ear_mid (by omega : 0 < i+1) (by omega : i+1+1<n)]
    dsimp; omega

def skip (v : ℕ) (d : Di) : Di :=
  (if d.1 < v then d.1 else d.1+1, if d.2 < v then d.2 else d.2+1)

def dropV (v : ℕ) (d : Di) : Di :=
  (if d.1 < v then d.1 else d.1-1, if d.2 < v then d.2 else d.2-1)

lemma drop_skip (v : ℕ) (d : Di) : dropV v (skip v d) = d := by
  unfold dropV skip
  apply Prod.ext <;> dsimp <;> split_ifs <;> omega

lemma skip_inj (v : ℕ) : Function.Injective (skip v) :=
  Function.LeftInverse.injective (drop_skip v)

lemma skip_diag {v n : ℕ} (hv : 0 < v) (hvn : v < n) {d : Di}
    (h : IsDiagonal (n-1) d) : IsDiagonal n (skip v d) ∧ skip v d ≠ ear n v := by
  simp only [IsDiagonal,skip,ear,if_neg (show v ≠ 0 by omega),Ne] at h ⊢
  split_ifs <;> simp_all only [Prod.mk.injEq, Nat.succ_ne_zero, not_false_eq_true, not_true_eq_false, true_and, and_true, false_and] <;> omega

lemma skip_cross (v : ℕ) (d e : Di) : Cross (skip v d) (skip v e) ↔ Cross d e := by
  simp only [Cross,skip]
  split_ifs <;> omega

lemma skip_clear {v n : ℕ} (hv : 0 < v) (hvn : v < n) {d : Di}
    (h : IsDiagonal (n-1) d) : ¬ Cross (skip v d) (ear n v) := by
  unfold IsDiagonal at h
  unfold ear Cross skip
  split_ifs <;> dsimp <;> omega

lemma drop_diag {v n : ℕ} (hv : 0 < v) (hvn : v < n) {d : Di}
    (h : IsDiagonal n d) (hne : d ≠ ear n v) (hx : ¬Cross d (ear n v)) :
    IsDiagonal (n-1) (dropV v d) ∧ skip v (dropV v d) = d := by
  obtain ⟨i,j⟩ := d
  simp only [IsDiagonal,Cross,ear,if_neg (show v ≠ 0 by omega),dropV,skip] at h hx hne ⊢
  split_ifs at * <;> simp_all only [Ne,Prod.mk.injEq,not_false_eq_true,true_and,and_true,false_and,and_false] <;> omega

def sprout (n v : ℕ) (T : Tr) : Tr := insert (ear n v) (T.image (skip v))

lemma sprout_mem {n v : ℕ} (hn : 4 ≤ n) (hv : 0 < v) (hvn : v < n)
    {T : Tr} (ht : T ∈ tri (n-1)) : sprout n v T ∈ tri n := by
  have hd (d : Di) (h : d ∈ T) := (mem_tri.mp ht).2.1 d h
  have hnot : ear n v ∉ T.image (skip v) := by
    intro hs
    obtain ⟨u,hu,he⟩ := mem_image.mp hs
    exact (skip_diag hv hvn (hd u hu)).2 he
  rw [mem_tri]
  unfold sprout
  refine ⟨?_,?_,?_⟩
  · rw [card_insert_of_notMem hnot, card_image_of_injective _ (skip_inj v), (mem_tri.mp ht).1]
    omega
  · intro d hm
    rcases mem_insert.mp hm with rfl | h
    · exact ear_diag hn hvn
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (skip_diag hv hvn (hd e he)).1
  · intro d hm e hq
    rcases mem_insert.mp hm with rfl | hx <;> rcases mem_insert.mp hq with rfl | hy
    · unfold Cross; omega
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      intro h
      exact skip_clear hv hvn (hd w hw) (by unfold Cross at *;exact h.symm)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact skip_clear hv hvn (hd w hw)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact fun h => no_x ht hu hw ((skip_cross _ _ _).mp h)

lemma sprout_erase {n v : ℕ} (hv : 0 < v) (hvn : v < n)
    {T : Tr} (ht : T ∈ tri (n-1)) : (sprout n v T).erase (ear n v) = T.image (skip v) := by
  apply erase_insert
  intro h
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  exact (skip_diag hv hvn ((mem_tri.mp ht).2.1 d hd)).2 he

lemma sprout_inj {n v : ℕ} (hv : 0 < v) (hvn : v < n) :
    Set.InjOn (sprout n v) (tri (n-1)) := by
  intro T ht T' ht' h
  have eq : T.image (skip v) = T'.image (skip v) := by
    rw [←sprout_erase hv hvn ht, h, sprout_erase hv hvn ht']
  exact Finset.image_injective (skip_inj v) eq

lemma unsprout {n v : ℕ} (hv : 0 < v) (hvn : v < n)
    {T : Tr} (ht : T ∈ tri n) (hm : ear n v ∈ T) :
    ∃ Y ∈ tri (n-1), sprout n v Y = T := by
  let L := T.erase (ear n v)
  have hd (d : Di) (h : d ∈ L) :
      IsDiagonal (n-1) (dropV v d) ∧ skip v (dropV v d) = d := by
    obtain ⟨hne,hi⟩ := mem_erase.mp h
    exact drop_diag hv hvn ((mem_tri.mp ht).2.1 d hi) hne (no_x ht hi hm)
  refine ⟨L.image (dropV v), mem_tri.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · have hdi : Set.InjOn (dropV v) L := by
      intro x hx y hy he
      rw [← (hd x hx).2, ← (hd y hy).2, he]
    rw [card_image_of_injOn hdi]
    have hc := card_erase_add_one hm
    have := (mem_tri.mp ht).1
    dsimp [L]
    omega
  · intro e he
    obtain ⟨d,hd',rfl⟩ := mem_image.mp he
    exact (hd d hd').1
  · intro d hd' e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    rw [← skip_cross v, (hd x hx).2, (hd y hy).2]
    exact no_x ht (mem_of_mem_erase hx) (mem_of_mem_erase hy)
  · unfold sprout
    rw [image_image,show L.image (skip v ∘ dropV v) = L by
      exact (Finset.image_congr (g := id) (fun d h => (hd d h).2)).trans image_id]
    exact insert_erase hm

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

noncomputable def requireEars (n : ℕ) (S : Finset ℕ) : Finset Tr := by
  classical
  exact (tri n).filter (fun T => ∀ i ∈ S, ear n i ∈ T)

@[simp] lemma mem_require {n : ℕ} {S : Finset ℕ} {T : Tr} :
    T ∈ requireEars n S ↔ T ∈ tri n ∧ ∀ i ∈ S, ear n i ∈ T := by
  classical
  simp [requireEars]

lemma earlier {n i v : ℕ} (hn : 5 ≤ n) (hi : 1 ≤ i) (hiv : i+1 < v) (hv : v < n)
    (T : Tr) : ear n i ∈ sprout n v T ↔ ear (n-1) i ∈ T := by
  have he : skip v (ear (n-1) i) = ear n i := by
    rw [ear_mid hi (by omega),ear_mid hi (by omega : i+1<n)]
    unfold skip
    simp [hiv, show i-1<v by omega]
  have hne : ear n i ≠ ear n v := by
    rw [←he]
    exact (skip_diag (by omega) hv (ear_diag (by omega) (by omega))).2
  rw [sprout,mem_insert,or_iff_right hne,←he]
  exact ⟨fun h => by
    obtain ⟨e,he,hee⟩ := mem_image.mp h
    exact (skip_inj v hee) ▸ he,mem_image_of_mem _⟩

lemma grow_req {n v : ℕ} (hn : 5 ≤ n) (hv : 1 ≤ v) (hv' : v < n) (S : Finset ℕ)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ i+1 < v) :
    requireEars n (insert v S) = (requireEars (n-1) S).image (sprout n v) := by
  ext T
  rw [mem_require,mem_image]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨Y,hy,rfl⟩ := unsprout hv hv' ht (h v (mem_insert_self _ _))
    exact ⟨Y,mem_require.mpr ⟨hy,fun i hi => (earlier hn (hs i hi).1 (hs i hi).2 hv' Y).mp
      (h i (mem_insert_of_mem hi))⟩,rfl⟩
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨ht,h⟩ := mem_require.mp hy
    refine ⟨sprout_mem (by omega) hv hv' ht,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | h'
    · exact mem_insert_self _ _
    · exact (earlier hn (hs i h').1 (hs i h').2 hv' Y).mpr (h i h')

lemma req_four {S : Finset ℕ} (hs : S ⊆ Ico 1 4) (ha : ∀ i ∈ S, i+1 ∉ S)
    (hne : S.Nonempty) : (requireEars 4 S).card = catalan (4-2-S.card) := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨hv1,hv2⟩ := mem_Ico.mp (hs hv)
  have hdiag := ear_diag (by decide : 4 ≤ 4) hv2
  have h : requireEars 4 S = {{ear 4 v}} := by
    ext T
    rw [mem_require, mem_singleton]
    constructor
    · rintro ⟨ht,h⟩
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h v hv))
        (by rw [(mem_tri.mp ht).1, card_singleton])).symm
    · rintro rfl
      constructor
      · rw [mem_tri]
        simp only [IsTriangulation,card_singleton,mem_singleton,forall_eq,hdiag,true_and]
        simp [Cross]
      · intro i hi
        obtain ⟨hi1,hi2⟩ := mem_Ico.mp (hs hi)
        have h1 : i+1 ≠ v := fun e => ha i hi (e.symm ▸ hv)
        have h2 : v+1 ≠ i := fun e => ha v hv (e.symm ▸ hi)
        rw [mem_singleton]
        rcases (show i=v ∨ (i=1 ∧ v=3) ∨ (i=3 ∧ v=1) by omega) with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [he]
        · rfl
        · rfl
  rw [h,card_singleton]
  have hp := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
  rcases (show 4-2-S.card=0 ∨ 4-2-S.card=1 by omega) with ha | ha <;> simp [ha]

lemma req_card {n : ℕ} (hn : 4 ≤ n) (S : Finset ℕ) (hs : S ⊆ Ico 1 n)
    (ha : ∀ i ∈ S, i+1 ∉ S) : (requireEars n S).card = catalan (n-2-S.card) := by
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases h : S.Nonempty
    · by_cases he : n = 4
      · subst n; exact req_four hs ha h
      let v := S.max' h
      have hv : v ∈ S := max'_mem S h
      obtain ⟨hv1,hv2⟩ := mem_Ico.mp (hs hv)
      have hr : ∀ i ∈ S.erase v, 1 ≤ i ∧ i+1 < v := by
        intro i hi
        obtain ⟨hi1,hi2⟩ := mem_erase.mp hi
        have him : i ≤ v := le_max' _ _ hi2
        have hne : i+1 ≠ v := fun eq => ha i hi2 (eq.symm ▸ hv)
        exact ⟨(mem_Ico.mp (hs hi2)).1,by omega⟩
      have hsub : S.erase v ⊆ Ico 1 (n-1) := by
        intro i hi
        obtain ⟨h1,h2⟩ := hr i hi
        exact mem_Ico.mpr ⟨h1,by omega⟩
      have hne' (i) (h' : i ∈ S.erase v) (hi : i+1 ∈ S.erase v) : False :=
        ha i (mem_of_mem_erase h') (mem_of_mem_erase hi)
      have hrec := grow_req (by omega : 5 ≤ n) hv1 hv2 _ hr
      rw [insert_erase hv] at hrec
      rw [hrec,card_image_of_injOn,ih (n-1) (by omega) (by omega) _ hsub hne']
      · have := card_erase_add_one hv
        congr 1; omega
      · exact (sprout_inj hv1 hv2).mono fun _ h' => (mem_require.mp h').1
    · rw [not_nonempty_iff_eq_empty.mp h]
      have hzero : requireEars n ∅ = tri n := by ext T; simp
      rw [hzero,card_empty,Nat.sub_zero,tri_card n (by omega)]

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

def spanD (n : ℕ) (d : Di) : ℕ :=
  min (d.2 - d.1) (n - (d.2 - d.1))

lemma span_bounds {n : ℕ} {d : Di} (h : IsDiagonal n d) :
    2 ≤ spanD n d ∧ 2 * spanD n d ≤ n := by
  unfold IsDiagonal at h
  unfold spanD
  omega

def turn (n p : ℕ) (d : Di) : Di :=
  if d.2 < p then (d.1 + (n-p), d.2 + (n-p))
  else if d.1 < p then (d.2-p,d.1+(n-p))
  else (d.1-p,d.2-p)

lemma turn_diag {n p : ℕ} (hp : p < n) {d : Di} (hd : IsDiagonal n d) :
    IsDiagonal n (turn n p d) := by
  unfold IsDiagonal at *
  unfold turn
  split_ifs <;> dsimp <;> omega

lemma turn_span {n p : ℕ} (hp : p < n) {d : Di} (hd : IsDiagonal n d) :
    spanD n (turn n p d) = spanD n d := by
  unfold IsDiagonal at hd
  unfold spanD turn
  split_ifs <;> dsimp <;> omega

lemma turn_rev {n p : ℕ} (hp : p < n) {d : Di} (hd : IsDiagonal n d) :
    turn n (n-p) (turn n p d) = d := by
  unfold IsDiagonal at hd
  unfold turn
  apply Prod.ext <;> split_ifs <;> dsimp <;> omega

lemma turn_eq {n p : ℕ} (hp : p < n) {d e : Di} (hd : IsDiagonal n d)
    (he : IsDiagonal n e) (h : turn n p d = turn n p e) : d = e := by
  rw [←turn_rev hp hd,h,turn_rev hp he]

lemma turn_zero {n : ℕ} {d : Di} (h : IsDiagonal n d) :
    ∃ p < n, turn n p d = (0,spanD n d) := by
  unfold IsDiagonal at h
  by_cases hc : d.2-d.1 ≤ n-(d.2-d.1)
  · refine ⟨d.1,by omega,?_⟩
    rw [turn,if_neg (by omega),if_neg (by omega),spanD,min_eq_left hc]
    simp
  · refine ⟨d.2,by omega,?_⟩
    rw [turn,if_neg (by omega),if_pos (by omega),spanD,min_eq_right (by omega)]
    apply Prod.ext <;> dsimp <;> omega

lemma turn_cross {n p : ℕ} (hp : p < n) {d e : Di} (hd : IsDiagonal n d)
    (he : IsDiagonal n e) : Cross (turn n p d) (turn n p e) ↔ Cross d e := by
  unfold IsDiagonal at hd he
  unfold Cross turn
  split_ifs <;> dsimp <;> omega

def rotateT (n p : ℕ) (T : Tr) : Tr := T.image (turn n p)

lemma rotated_mem {n p : ℕ} (hp : p < n) {T : Tr} (ht : T ∈ tri n) :
    rotateT n p T ∈ tri n := by
  have hd := (mem_tri.mp ht).2.1
  rw [mem_tri]
  unfold rotateT
  refine ⟨?_,?_,?_⟩
  · rw [card_image_of_injOn, (mem_tri.mp ht).1]
    exact fun x hx y hy => turn_eq hp (hd x hx) (hd y hy)
  · intro x hx
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    exact turn_diag hp (hd d h)
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    obtain ⟨e,l,rfl⟩ := mem_image.mp hy
    rw [turn_cross hp (hd d h) (hd e l)]
    exact no_x ht h l

lemma rotated_hit {n p : ℕ} (hp : p < n) {T : Tr} (ht : T ∈ tri n)
    {d : Di} (hd : IsDiagonal n d) : turn n p d ∈ rotateT n p T ↔ d ∈ T := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro h
  obtain ⟨e,he,h⟩ := mem_image.mp h
  exact (turn_eq hp ((mem_tri.mp ht).2.1 e he) hd h) ▸ he

lemma rotated_inj {n p : ℕ} (hp : p < n) : Set.InjOn (rotateT n p) (tri n) := by
  intro x hx y hy h
  apply Subset.antisymm
  · intro d hd
    have he := (mem_tri.mp hx).2.1 d hd
    rw [←rotated_hit hp hy he,←h,rotated_hit hp hx he]
    exact hd
  · intro d hd
    have he := (mem_tri.mp hy).2.1 d hd
    rw [←rotated_hit hp hx he,h,rotated_hit hp hy he]
    exact hd

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

lemma ear_width {i n : ℕ} (hn : 4 ≤ n) (hi : i < n) : spanD n (ear n i) = 2 := by
  unfold spanD ear
  split_ifs <;> simp <;> omega

lemma width_two {n : ℕ} {d : Di} (hn : 4 ≤ n) (hd : IsDiagonal n d) (hw : spanD n d = 2) :
    ∃ j < n, d = ear n j := by
  unfold IsDiagonal at hd
  unfold spanD at hw
  by_cases he : d.2 - d.1 = 2
  · refine ⟨d.1+1,by omega,?_⟩
    rw [ear_mid (by omega) (by omega)]
    exact Prod.ext rfl (by dsimp; omega)
  · by_cases h0 : d.1 = 0
    · refine ⟨n-1,by omega,?_⟩
      simp only [ear,if_neg (show n-1 ≠ 0 by omega)]
      apply Prod.ext <;> dsimp <;> omega
    · refine ⟨0,by omega,?_⟩
      simp only [ear]
      apply Prod.ext <;> dsimp <;> omega

lemma ear_rot {n p i : ℕ} (hn : 5 ≤ n) (hp : p < n) (hi : i < n) :
    ∃ j < n, turn n p (ear n i) = ear n j := by
  have hd := ear_diag (by omega : 4 ≤ n) hi
  apply width_two (by omega) (turn_diag hp hd)
  rw [turn_span hp hd,ear_width (by omega) hi]

lemma ear_rot_zero {n p : ℕ} (hn : 5 ≤ n) (hp : p < n) :
    turn n p (ear n p) = ear n 0 := by
  simp only [turn,ear]
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

lemma ear_last {n : ℕ} {T : Tr} (hn : 5 ≤ n) (ht : T ∈ tri n)
    (h : ear n 0 ∈ T) : ear n (n-1) ∉ T := by
  intro h'
  apply no_x ht h h'
  right
  simp [ear,show n-1 ≠ 0 by omega]; omega

end OMA.P_mo_114646

namespace OMA.P_mo_114646.Short
open Finset

def valid (k : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ Ico 1 k ∧ ∀ i ∈ X, i+1 ∉ X

def b (k : ℕ) (X : Finset ℕ) : ℕ :=
  if X = ∅ then 0 else
  if k = 3 then 1 else
  if k = 4 then (if X = {2} then 2 else 1) else
  if X = {1} ∨ X = {4} then 1 else
  if X = {2} ∨ X = {3} then 3 else 2

def a (k : ℕ) (X : Finset ℕ) : ℕ :=
  if k = 3 then (if X = ∅ then 1 else 2) else
  if k = 4 then (if X = ∅ then 1 else if X = {1,3} then 2 else if X = {2} then 5 else 3) else
  if X = ∅ then 1 else
  if X = {1} ∨ X = {4} then 4 else
  if X = {2} ∨ X = {3} then 9 else 5

/-- Interior ear traces, together with their two multiplicities. -/
def slots (k : ℕ) : Finset (Finset ℕ) :=
  (Ico 1 k).powerset.filter (fun X => ∀ i ∈ X, i+1 ∉ X)

lemma mem_slots {k : ℕ} {X : Finset ℕ} : X ∈ slots k ↔ valid k X := by
  simp only [slots, mem_filter, mem_powerset, valid]

lemma slots3 : slots 3 = {∅, {1}, {2}} := by decide
lemma slots4 : slots 4 = {∅, {1}, {2}, {3}, {1,3}} := by decide
lemma slots5 : slots 5 = {∅, {1}, {2}, {3}, {4}, {1,3}, {1,4}, {2,4}} := by decide

/-- Tickets have multiplicity, primary label, optional bonus and funding partner.
The zero bonus means that only the primary label is active. -/
abbrev Ticket := ℕ × ℕ × ℕ × ℕ

def turns (k : ℕ) : Finset Ticket :=
  if k = 3 then {(5,1,0,0), (5,2,0,0)} else
  if k = 4 then {(3,1,0,0), (2,2,1,3), (2,2,3,1), (3,3,0,0)} else
  {(2,1,0,0), (1,2,1,3), (2,2,3,1), (2,3,2,4), (1,3,4,2), (2,4,0,0)}

def allowed (k : ℕ) (t : Ticket) : Prop :=
  let i := t.2.1
  let j := t.2.2.1
  let h := t.2.2.2
  0 < t.1 ∧ 1 ≤ i ∧ i < k ∧
  (0 < j → {j,h} ∈ slots k ∧ 0 < b k {j,h} ∧ 1 ≤ h ∧ h < k ∧
    (i+1 = h ∨ h+1 = i))

instance allowedDec (k : ℕ) (t : Ticket) : Decidable (allowed k t) := by
  unfold allowed
  dsimp only
  infer_instance

lemma hk_cases {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) : k = 3 ∨ k = 4 ∨ k = 5 := by omega

lemma turns_ok {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) : ∀ t ∈ turns k, allowed k t := by
  rcases hk_cases hk with rfl | rfl | rfl <;> decide

lemma turns_sum {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) : ∑ t ∈ turns k, t.1 = 10 := by
  rcases hk_cases hk with rfl | rfl | rfl <;> decide

def wins (p : Finset ℕ → Prop) (t : Ticket) (X : Finset ℕ) : Prop :=
  p X ∧ (t.2.1 ∈ X ∨ (0 < t.2.2.1 ∧ X = {t.2.2.1} ∧ ¬p {t.2.2.1,t.2.2.2}))

noncomputable def mark (x : Prop) : ℕ := by classical exact if x then 1 else 0

lemma mark_le (x y : Prop) : mark x ≤ mark (x ∧ ¬y) + mark y := by
  classical
  by_cases hx : x <;> by_cases hy : y <;> simp [mark, hx, hy]

lemma pay3 (p : Finset ℕ → Prop) :
    10 * (∑ X ∈ slots 3, b 3 X * mark (p X)) ≤
      ∑ t ∈ turns 3, t.1 * (∑ X ∈ slots 3, a 3 X * mark (wins p t X)) := by
  rw [slots3]
  simp +decide [turns, wins, b, a, sum_insert, show mark False = 0 by simp [mark]]
  omega

set_option maxHeartbeats 1200000 in
lemma pay4 (p : Finset ℕ → Prop) :
    10 * (∑ X ∈ slots 4, b 4 X * mark (p X)) ≤
      ∑ t ∈ turns 4, t.1 * (∑ X ∈ slots 4, a 4 X * mark (wins p t X)) := by
  have q1 := mark_le (p {1}) (p {1,3})
  have q3 := mark_le (p {3}) (p {3,1})
  rw [show ({3,1} : Finset ℕ) = {1,3} by decide] at q3
  rw [slots4]
  simp +decide [turns, wins, b, a, sum_insert, show mark False = 0 by simp [mark],
    show ({3,1} : Finset ℕ) = {1,3} by decide]
  omega

set_option maxHeartbeats 2000000 in
lemma pay5 (p : Finset ℕ → Prop) :
    10 * (∑ X ∈ slots 5, b 5 X * mark (p X)) ≤
      ∑ t ∈ turns 5, t.1 * (∑ X ∈ slots 5, a 5 X * mark (wins p t X)) := by
  have q1 := mark_le (p {1}) (p {1,3})
  have q3 := mark_le (p {3}) (p {1,3})
  have q2 := mark_le (p {2}) (p {2,4})
  have q4 := mark_le (p {4}) (p {2,4})
  rw [slots5]
  simp +decide [turns, wins, b, a, sum_insert, show mark False = 0 by simp [mark],
    show ({3,1} : Finset ℕ) = {1,3} by decide,
    show ({4,2} : Finset ℕ) = {2,4} by decide]
  omega

lemma payment {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) (p : Finset ℕ → Prop) :
    10 * (∑ X ∈ slots k, b k X * mark (p X)) ≤
      ∑ t ∈ turns k, t.1 * (∑ X ∈ slots k, a k X * mark (wins p t X)) := by
  rcases hk_cases hk with rfl | rfl | rfl
  · exact pay3 p
  · exact pay4 p
  · exact pay5 p

lemma good_turn {k : ℕ} (hk : 3 ≤ k ∧ k ≤ 5) {B : Type*}
    (R : Finset B) (P : B → Finset ℕ → Prop) :
    ∃ t ∈ turns k,
      (∑ r ∈ R, ∑ X ∈ slots k, b k X * mark (P r X)) ≤
        ∑ r ∈ R, ∑ X ∈ slots k, a k X * mark (wins (P r) t X) := by
  let old := ∑ r ∈ R, ∑ X ∈ slots k, b k X * mark (P r X)
  let new (t : Ticket) := ∑ r ∈ R, ∑ X ∈ slots k, a k X * mark (wins (P r) t X)
  have we : 10 * old ≤ ∑ t ∈ turns k, t.1 * new t := by
    dsimp only [old, new]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := turns k)]
    refine sum_le_sum (fun r _ => ?_)
    simpa only [Finset.mul_sum] using payment hk (P r)
  by_contra hn
  have lt : ∀ t ∈ turns k, new t < old := by
    intro t ht
    exact lt_of_not_ge (fun bad => hn ⟨t, ht, bad⟩)
  have hne : (turns k).Nonempty := by
    by_contra h
    have ht := turns_sum hk
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    omega
  have hlt : ∑ t ∈ turns k, t.1 * new t < ∑ t ∈ turns k, t.1 * old :=
    sum_lt_sum_of_nonempty hne fun t ht =>
      Nat.mul_lt_mul_of_pos_left (lt t ht) (turns_ok hk t ht).1
  rw [← Finset.sum_mul, turns_sum hk] at hlt
  exact (not_lt_of_ge we) hlt

/-- A union of chosen disjoint cells, summed over the two coordinates. -/
noncomputable def join {B D : Type*} [DecidableEq B] [DecidableEq D]
    (k : ℕ) (R : Finset B) (P : B → Finset ℕ → Prop)
    (A : B → Finset ℕ → Finset (Finset D)) : Finset (Finset D) := by
  classical
  exact (R ×ˢ slots k).biUnion fun u => if P u.1 u.2 then A u.1 u.2 else ∅

lemma mem_join {B D : Type*} [DecidableEq B] [DecidableEq D]
    {k : ℕ} {R : Finset B} {P : B → Finset ℕ → Prop}
    {A : B → Finset ℕ → Finset (Finset D)} {T : Finset D} :
    T ∈ join k R P A ↔ ∃ r ∈ R, ∃ X, valid k X ∧ P r X ∧ T ∈ A r X := by
  classical
  unfold join
  constructor
  · intro h
    obtain ⟨⟨r,X⟩, hm, hm'⟩ := mem_biUnion.mp h
    obtain ⟨hr,hX⟩ := mem_product.mp hm
    refine ⟨r,hr,X,mem_slots.mp hX,?_⟩
    by_cases hp : P r X
    · exact ⟨hp, by simpa [hp] using hm'⟩
    · simp [hp] at hm'
  · rintro ⟨r,hr,X,hX,hp,hT⟩
    exact mem_biUnion.mpr ⟨(r,X),mem_product.mpr ⟨hr,mem_slots.mpr hX⟩, by simpa [hp]⟩

lemma card_join {B D : Type*} [DecidableEq B] [DecidableEq D]
    {k : ℕ} {R : Finset B} (P : B → Finset ℕ → Prop)
    (A : B → Finset ℕ → Finset (Finset D)) (m : Finset ℕ → ℕ)
    (huniq : ∀ r ∈ R, ∀ X, valid k X → ∀ s ∈ R, ∀ Y, valid k Y →
      ∀ T ∈ A r X, T ∈ A s Y → r = s ∧ X = Y)
    (hc : ∀ r ∈ R, ∀ X, valid k X → (A r X).card = m X) :
    (join k R P A).card = ∑ r ∈ R, ∑ X ∈ slots k, m X * mark (P r X) := by
  classical
  unfold join
  rw [card_biUnion, Finset.sum_product]
  · refine sum_congr rfl fun r hr => sum_congr rfl fun X hX => ?_
    by_cases h : P r X
    · simp [h, mark, hc r hr X (mem_slots.mp hX)]
    · simp [h, mark]
  · rintro ⟨r, X⟩ hr ⟨s, Y⟩ hs hne
    obtain ⟨hr',hX⟩ := mem_product.mp hr
    obtain ⟨hs',hY⟩ := mem_product.mp hs
    refine disjoint_left.mpr fun T hT hT' => ?_
    have hsx : T ∈ A r X := by
      by_cases hp : P r X
      · simpa [hp] using hT
      · simp [hp] at hT
    have hsy : T ∈ A s Y := by
      by_cases hq : P s Y
      · simpa [hq] using hT'
      · simp [hq] at hT'
    obtain ⟨hrY,hXY⟩ := huniq r hr' X (mem_slots.mp hX) s hs' Y (mem_slots.mp hY) T hsx hsy
    exact hne (Prod.ext hrY hXY)

/-- Data of the short polygon and its disjoint exterior cells. -/
structure Board (D B : Type*) [DecidableEq D] [DecidableEq B] where
  k : ℕ
  hk : 3 ≤ k ∧ k ≤ 5
  U : Finset (Finset D)
  W : Finset D
  d : D
  hd : d ∈ W
  R : Finset B
  e : ℕ → D
  core : B → Finset D
  C : B → Finset ℕ → Finset (Finset D)
  hsub : ∀ r ∈ R, ∀ X, valid k X → C r X ⊆ U
  hcover : ∀ T ∈ U, d ∈ T → ∃ r ∈ R, ∃ X, valid k X ∧ T ∈ C r X
  huniq : ∀ r ∈ R, ∀ X, valid k X → ∀ s ∈ R, ∀ Y, valid k Y →
    ∀ T ∈ C r X, T ∈ C s Y → r = s ∧ X = Y
  hkeep : ∀ r ∈ R, ∀ X, valid k X → ∀ T ∈ C r X,
    core r ∪ X.image e ⊆ W.erase d ∩ T
  hcut : ∀ r ∈ R, ∀ X, valid k X → ∀ T ∈ C r X,
    ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core r ∪ X.image e
  hadj : ∀ i : ℕ, 1 ≤ i → i+1 < k → ∀ T ∈ U, e i ∈ T → e (i+1) ∉ T
  hb : ∀ r ∈ R, ∀ X, valid k X → ((C r X).filter (fun T => d ∈ T)).card = b k X
  ha : ∀ r ∈ R, ∀ X, valid k X → (C r X).card = a k X

section
variable {D B : Type*}

def hits (L T V : Finset D) : Prop := ∃ z ∈ L, z ∈ T ∧ z ∈ V

lemma hits_swap {L T V : Finset D} (h : hits L T V) : hits L V T := by
  obtain ⟨z,hz,hT,hV⟩ := h
  exact ⟨z,hz,hV,hT⟩

variable [DecidableEq D] [DecidableEq B]

/-- Enlarge by including every triangulation which contains all allowed witnesses
of some member of the original family. -/
structure Family (Q : Board D B) where
  S : Finset (Finset D)
  sub : S ⊆ Q.U
  good : ∀ T ∈ S, ∀ V ∈ S, hits Q.W T V
  up : ∀ T ∈ S, ∀ V ∈ Q.U, (∀ z ∈ Q.W, z ∈ T → z ∈ V) → V ∈ S

abbrev outside (Q : Board D B) := Q.W.erase Q.d

variable {Q : Board D B} (F : Family Q)

def lone (T : Finset D) : Prop := ∃ V ∈ F.S, ¬ hits (outside Q) T V

def pivot (r : B) (X : Finset ℕ) : Prop :=
  ∃ T ∈ Q.C r X, T ∈ F.S ∧ lone F T

noncomputable def keep : Finset (Finset D) := by
  classical
  exact F.S.filter fun T => ¬lone F T

lemma mem_keep {T : Finset D} : T ∈ keep F ↔ T ∈ F.S ∧ ¬lone F T := by
  classical
  exact mem_filter

/-- A private pair must meet at the witness being removed. -/
lemma common {T V : Finset D} (hT : T ∈ F.S) (hV : V ∈ F.S)
    (h : ¬hits (outside Q) T V) : Q.d ∈ T ∧ Q.d ∈ V := by
  obtain ⟨z,hz,ht,hv⟩ := F.good _ hT _ hV
  have eq : z = Q.d := by
    by_contra ne
    exact h ⟨z,mem_erase.mpr ⟨ne,hz⟩,ht,hv⟩
  exact eq ▸ (show z ∈ T ∧ z ∈ V from ⟨ht,hv⟩)

lemma pivot_member {r : B} {X : Finset ℕ}
    (hp : pivot F r X) :
    ∃ T ∈ Q.C r X, T ∈ F.S ∧ Q.d ∈ T := by
  obtain ⟨T,hT,hs,V,hV,h⟩ := hp
  exact ⟨T,hT,hs,(common F hs hV h).1⟩

/-- Copies retain every allowed witness from the old cell except d. -/
lemma retain {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    {T V : Finset D} (hT : T ∈ Q.C r X) (hd : Q.d ∈ T) (hV : V ∈ Q.C r X)
    {z : D} (hz : z ∈ outside Q) (ht : z ∈ T) : z ∈ V := by
  have hm := Q.hcut r hr X hX T hT T (Q.hsub _ hr _ hX hT) hd z hz ht ht
  exact (mem_inter.mp (Q.hkeep _ hr _ hX _ hV hm)).2

lemma retain_hit {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    {T V L : Finset D} (hT : T ∈ Q.C r X) (hd : Q.d ∈ T) (hV : V ∈ Q.C r X)
    (h : hits (outside Q) T L) : hits (outside Q) V L := by
  obtain ⟨z,hz,ht,hl⟩ := h
  exact ⟨z,hz,retain hr hX hT hd hV hz ht,hl⟩

lemma ear_mem {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    {T : Finset D} (hT : T ∈ Q.C r X) {i : ℕ} (hi : i ∈ X) :
    Q.e i ∈ outside Q ∧ Q.e i ∈ T :=
  mem_inter.mp (Q.hkeep _ hr _ hX _ hT (mem_union.mpr (Or.inr (mem_image_of_mem Q.e hi))))

/-- A promoted cell is disjoint from every old nonprivate member. -/
lemma not_kept {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    (hp : pivot F r X) {T : Finset D} (hT : T ∈ Q.C r X) : T ∉ keep F := by
  intro hk
  obtain ⟨_,hn⟩ := (mem_keep F).mp hk
  obtain ⟨S,hS,hs,V,hV,h⟩ := hp
  have hv := (common F hs hV h).2
  refine hn ⟨V,hV,?_⟩
  rintro ⟨z,hz,ht,hv'⟩
  have hm := Q.hcut _ hr _ hX _ hT _ (F.sub hV) hv _ hz ht hv'
  exact h ⟨z,hz,(mem_inter.mp (Q.hkeep _ hr _ hX _ hS hm)).2,hv'⟩

lemma hits_kept {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    (hp : pivot F r X) {T V : Finset D} (hT : T ∈ Q.C r X) (hk : V ∈ keep F) :
    hits (outside Q) T V := by
  obtain ⟨_,hn⟩ := (mem_keep F).mp hk
  obtain ⟨S,hS,hs,hd⟩ := pivot_member F hp
  refine retain_hit hr hX hS hd hT (hits_swap ?_)
  exact Classical.byContradiction (fun h => hn ⟨S,hs,h⟩)

/-- If the singleton's funding pair is nonprivate, every private mate of
the singleton must contain the other ear of that pair. -/
lemma forced_partner {r : B} {j h : ℕ} (hr : r ∈ Q.R)
    (hX : valid Q.k {j}) (hY : valid Q.k {j,h}) (hb : 0 < b Q.k {j,h})
    (hn : ¬pivot F r {j,h})
    {T V : Finset D} (hT : T ∈ Q.C r {j}) (ht : T ∈ F.S)
    (hv : V ∈ F.S) (hmiss : ¬hits (outside Q) T V) : Q.e h ∈ V := by
  have hd := (common F ht hv hmiss).1
  rw [← Q.hb r hr _ hY] at hb
  obtain ⟨Z,hz⟩ := Finset.card_pos.mp hb
  obtain ⟨hZ,hzd⟩ := mem_filter.mp hz
  have hzS : Z ∈ F.S := by
    refine F.up T ht Z (Q.hsub _ hr _ hY hZ) ?_
    intro z hzw hzt
    by_cases he : z = Q.d
    · exact he.symm ▸ hzd
    have hm := Q.hcut _ hr _ hX _ hT T (F.sub ht) hd _ (mem_erase.mpr ⟨he,hzw⟩) hzt hzt
    refine (mem_inter.mp (Q.hkeep _ hr _ hY _ hZ ?_)).2
    obtain hl|hi := mem_union.mp hm
    · exact mem_union_left _ hl
    · obtain ⟨i,him,rfl⟩ := mem_image.mp hi
      exact mem_union_right _ (mem_image_of_mem Q.e (show i ∈ ({j,h} : Finset ℕ) by
        simp only [mem_singleton] at him
        simp [him]))
  have hit : hits (outside Q) Z V := by
    by_contra nh
    exact hn ⟨Z,hZ,hzS,V,hv,nh⟩
  obtain ⟨z,hzw,hzz,hzv⟩ := hit
  have hm := Q.hcut _ hr _ hY _ hZ Z (F.sub hzS) hzd z hzw hzz hzz
  have hex : z ∉ Q.core r ∪ ({j} : Finset ℕ).image Q.e := by
    intro inT
    exact hmiss ⟨z,hzw,(mem_inter.mp (Q.hkeep _ hr _ hX _ hT inT)).2,hzv⟩
  obtain hl|hi := mem_union.mp hm
  · exact (hex (mem_union_left _ hl)).elim
  obtain ⟨i,him,rfl⟩ := mem_image.mp hi
  simp only [mem_insert,mem_singleton] at him
  rcases him with rfl|rfl
  · exact (hex (mem_union_right _ (mem_image_of_mem Q.e (mem_singleton_self i)))).elim
  · exact hzv

lemma bonus_hit {t : Ticket} (ht : allowed Q.k t)
    {r : B} {X : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    (bonus : 0 < t.2.2.1 ∧ X = {t.2.2.1} ∧ ¬pivot F r {t.2.2.1,t.2.2.2})
    {T V : Finset D} (hT : T ∈ Q.C r X) (hs : T ∈ F.S)
    (hv : V ∈ F.S) (hi : Q.e t.2.1 ∈ V) : hits (outside Q) T V := by
  rcases t with ⟨w,i,j,h⟩
  change 0 < j ∧ X = {j} ∧ ¬pivot F r {j,h} at bonus
  change Q.e i ∈ V at hi
  obtain ⟨hj,rfl,hn⟩ := bonus
  obtain ⟨_,hilo,hiu,rule⟩ := ht
  obtain ⟨hY,hb,hhlo,hhu,hpair⟩ := rule hj
  by_contra hmiss
  have hm := forced_partner F hr hX (mem_slots.mp hY) hb hn hT hs hv hmiss
  change i + 1 = h ∨ h + 1 = i at hpair
  rcases hpair with rfl|rfl
  · exact Q.hadj _ hilo hhu V (F.sub hv) hi hm
  · exact Q.hadj _ hhlo hiu V (F.sub hv) hm hi

lemma common_ear {r s : B} {X Y : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    (hs : s ∈ Q.R) (hY : valid Q.k Y) {T V : Finset D}
    (hT : T ∈ Q.C r X) (hV : V ∈ Q.C s Y) {i : ℕ} (hi : i ∈ X) (hj : i ∈ Y) :
    hits (outside Q) T V := by
  have he := ear_mem hr hX hT hi
  exact ⟨_,he.1,he.2,(ear_mem hs hY hV hj).2⟩

lemma winners_hit {t : Ticket} (ht : allowed Q.k t)
    {r s : B} {X Y : Finset ℕ} (hr : r ∈ Q.R) (hX : valid Q.k X)
    (hs : s ∈ Q.R) (hY : valid Q.k Y) (hw : wins (pivot F r) t X)
    (hw' : wins (pivot F s) t Y) {T V : Finset D}
    (hT : T ∈ Q.C r X) (hV : V ∈ Q.C s Y) : hits (outside Q) T V := by
  obtain ⟨T₀,hT₀,hf,hd⟩ := pivot_member F hw.1
  obtain ⟨V₀,hV₀,hg,he⟩ := pivot_member F hw'.1
  refine retain_hit hr hX hT₀ hd hT (hits_swap (retain_hit hs hY hV₀ he hV ?_))
  rcases hw.2 with iT|bT <;> rcases hw'.2 with iV|bV
  · exact common_ear hs hY hr hX hV₀ hT₀ iV iT
  · exact bonus_hit F ht hs hY bV hV₀ hg hf (ear_mem hr hX hT₀ iT).2
  · exact hits_swap (bonus_hit F ht hr hX bT hT₀ hf hg (ear_mem hs hY hV₀ iV).2)
  · exact common_ear hs hY hr hX hV₀ hT₀ (i := t.2.2.1)
      (by simp [bV.2.1]) (by simp [bT.2.1])

/-- One global ticket works simultaneously across all exterior cells. -/
lemma move_count :
    ∃ t ∈ turns Q.k,
      F.S.card ≤ (keep F).card +
        (join Q.k Q.R (fun r => wins (pivot F r) t) Q.C).card := by
  classical
  obtain ⟨t,ht,hc⟩ := good_turn Q.hk Q.R (pivot F)
  refine ⟨t,ht,?_⟩
  let base (r : B) (X : Finset ℕ) := (Q.C r X).filter (fun T => Q.d ∈ T)
  have old_le : F.S ⊆ keep F ∪ join Q.k Q.R (pivot F) base := by
    intro T htS
    by_cases h : lone F T
    · obtain ⟨V,hV,hmiss⟩ := h
      obtain ⟨r,hr,X,hX,hT⟩ := Q.hcover T (F.sub htS) (common F htS hV hmiss).1
      exact mem_union_right _ (mem_join.mpr
        ⟨r,hr,X,hX,⟨T,hT,htS,V,hV,hmiss⟩,mem_filter.mpr ⟨hT,(common F htS hV hmiss).1⟩⟩)
    · exact mem_union_left _ ((mem_keep F).mpr ⟨htS,h⟩)
  refine le_trans (card_le_card old_le) (le_trans (card_union_le _ _) (Nat.add_le_add (le_refl _) ?_))
  have inj : ∀ r ∈ Q.R, ∀ X, valid Q.k X → ∀ s ∈ Q.R, ∀ Y, valid Q.k Y →
      ∀ T ∈ base r X, T ∈ base s Y → r = s ∧ X = Y := by
    intro r hr X hX s hs Y hY T hT hV
    exact Q.huniq _ hr _ hX _ hs _ hY T (mem_filter.mp hT).1 (mem_filter.mp hV).1
  rw [card_join _ base (b Q.k) inj Q.hb, card_join _ Q.C (a Q.k) Q.huniq Q.ha]
  exact hc

lemma produce :
    ∃ G : Finset (Finset D), G ⊆ Q.U ∧ F.S.card ≤ G.card ∧
      ∀ T ∈ G, ∀ V ∈ G, hits (outside Q) T V := by
  classical
  obtain ⟨t,ht,hcount⟩ := move_count F
  let new := join Q.k Q.R (fun r => wins (pivot F r) t) Q.C
  refine ⟨keep F ∪ new,?_,?_,?_⟩
  · intro T hT
    obtain h|h := mem_union.mp hT
    · exact F.sub ((mem_keep F).mp h).1
    · obtain ⟨r,hr,X,hX,_,hc⟩ := mem_join.mp h
      exact Q.hsub _ hr _ hX hc
  · have hd : Disjoint (keep F) new := by
      refine disjoint_left.mpr ?_
      intro T hT h
      obtain ⟨r,hr,X,hX,hw,hc⟩ := mem_join.mp h
      exact not_kept F hr hX hw.1 hc hT
    rw [card_union_of_disjoint hd]
    exact hcount
  · intro T hT V hV
    rcases mem_union.mp hT with ht₁|ht₂ <;> rcases mem_union.mp hV with hv₁|hv₂
    · by_contra hmiss
      exact ((mem_keep F).mp ht₁).2 ⟨V,((mem_keep F).mp hv₁).1,hmiss⟩
    · obtain ⟨s,hs,Y,hY,hw,hc⟩ := mem_join.mp hv₂
      exact hits_swap (hits_kept F hs hY hw.1 hc ht₁)
    · obtain ⟨r,hr,X,hX,hw,hc⟩ := mem_join.mp ht₂
      exact hits_kept F hr hX hw.1 hc hv₁
    · obtain ⟨r,hr,X,hX,hw,hc⟩ := mem_join.mp ht₂
      obtain ⟨s,hs,Y,hY,hw',hc'⟩ := mem_join.mp hv₂
      exact winners_hit F (turns_ok Q.hk _ ht) hr hX hs hY hw hw' hc hc'
end

theorem eliminate {D B : Type*} [DecidableEq D] [DecidableEq B]
    (k : ℕ) (hk : 3 ≤ k ∧ k ≤ 5)
    (U : Finset (Finset D)) (W : Finset D) (d : D) (hd : d ∈ W)
    (R : Finset B) (e : ℕ → D) (core : B → Finset D)
    (C : B → Finset ℕ → Finset (Finset D))
    (hsub : ∀ r ∈ R, ∀ X, valid k X → C r X ⊆ U)
    (hcover : ∀ T ∈ U, d ∈ T → ∃ r ∈ R, ∃ X, valid k X ∧ T ∈ C r X)
    (huniq : ∀ r ∈ R, ∀ X, valid k X → ∀ s ∈ R, ∀ Y, valid k Y →
      ∀ T ∈ C r X, T ∈ C s Y → r = s ∧ X = Y)
    (hkeep : ∀ r ∈ R, ∀ X, valid k X → ∀ T ∈ C r X,
      core r ∪ X.image e ⊆ W.erase d ∩ T)
    (hcut : ∀ r ∈ R, ∀ X, valid k X → ∀ T ∈ C r X,
      ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core r ∪ X.image e)
    (hadj : ∀ i : ℕ, 1 ≤ i → i+1 < k → ∀ T ∈ U, e i ∈ T → e (i+1) ∉ T)
    (hb : ∀ r ∈ R, ∀ X, valid k X → ((C r X).filter (fun T => d ∈ T)).card = b k X)
    (ha : ∀ r ∈ R, ∀ X, valid k X → (C r X).card = a k X)
    (F : Finset (Finset D)) (hF : F ⊆ U)
    (hint : ∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ W, i ∈ T ∧ i ∈ V) :
    ∃ G : Finset (Finset D), G ⊆ U ∧ F.card ≤ G.card ∧
      ∀ T ∈ G, ∀ V ∈ G, ∃ i ∈ W.erase d, i ∈ T ∧ i ∈ V := by
  let Q : Board D B :=
    ⟨k,hk,U,W,d,hd,R,e,core,C,hsub,hcover,huniq,hkeep,hcut,hadj,hb,ha⟩
  let S := U.filter fun (T : Finset D) => ∃ T₀ ∈ F, ∀ z ∈ W, z ∈ T₀ → z ∈ T
  have hFS : F ⊆ S := by
    intro T hT
    exact mem_filter.mpr ⟨hF hT,T,hT,fun _ _ h => h⟩
  have good : ∀ T ∈ S, ∀ V ∈ S, hits W T V := by
    intro T hT V hV
    obtain ⟨_,T₀,hT₀,atT⟩ := mem_filter.mp hT
    obtain ⟨_,V₀,hV₀,atV⟩ := mem_filter.mp hV
    obtain ⟨z,hz,ht,hv⟩ := hint T₀ hT₀ V₀ hV₀
    exact ⟨z,hz,atT z hz ht,atV z hz hv⟩
  have up : ∀ T ∈ S, ∀ V ∈ U, (∀ z ∈ W, z ∈ T → z ∈ V) → V ∈ S := by
    intro T hT V hV h
    obtain ⟨_,T₀,hT₀,atT⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨hV,T₀,hT₀,fun z hz ht => h z hz (atT z hz ht)⟩
  let H : Family Q := ⟨S,filter_subset _ _,good,up⟩
  obtain ⟨G,hG,hn,hitsG⟩ := produce H
  exact ⟨G,hG,le_trans (card_le_card hFS) hn,hitsG⟩

end OMA.P_mo_114646.Short

namespace OMA.P_mo_114646.Long
open Finset

def Bound {D : Type*} (U : Finset (Finset D)) (W : Finset D) (t : ℕ) : Prop :=
  ∀ F ⊆ U, ∀ G ⊆ U,
    (∀ T ∈ F, ∀ V ∈ G, ∃ i ∈ W, i ∈ T ∧ i ∈ V) → F.card * G.card ≤ t ^ 2

/-- Clearing denominators in the two strict cross-product inequalities. -/
lemma loss_ratio {f g l m L M x y z w : ℕ}
    (hF : f * (g + m + M) < (f + l) * (g + m))
    (hG : g * (f + l + L) < (f + l) * (g + m))
    (hL : x*l ≤ y*L) (hM : z*m ≤ w*M)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    x * z * (f+l) < y * w * (f+l) + x * (z+w) * l := by
  have a : f * M < l * (g+m) := by nlinarith only [hF]
  have b : g * L < m * (f+l) := by nlinarith only [hG]
  have a' := Nat.mul_lt_mul_of_pos_left a (Nat.mul_pos hx hw)
  have b' := Nat.mul_lt_mul_of_pos_left b (Nat.mul_pos hy hw)
  have c := Nat.mul_le_mul_left (g*w) hL
  have d := Nat.mul_le_mul_left (f*x) hM
  have hm : (x*z*(f+l))*m < (y*w*(f+l) + x*(z+w)*l)*m := by
    nlinarith only [a', b', c, d]
  exact Nat.lt_of_mul_lt_mul_right hm

lemma equal_rate {p q f l : ℕ} (hq : 2*p < q)
    (h : (q-p) * (q-p) * f < p * p * f + (q-p) * (q-p+p) * l) :
    (q-2*p) * f < (q-p) * l := by
  have he : q-p = (q-2*p)+p := by omega
  rw [he] at h ⊢
  suffices hh : ((q-2*p) * f) * ((q-2*p) + 2*p) <
      (((q-2*p)+p) * l) * ((q-2*p) + 2*p) from Nat.lt_of_mul_lt_mul_right hh
  nlinarith only [h]

/-- Cells encode a common trace among the allowed witnesses away from d.
They can contain additional chords crossing d. -/
structure Cells (D I : Type*) [DecidableEq D] [DecidableEq I] where
  U : Finset (Finset D)
  W : Finset D
  d : D
  J : Finset I
  core : I → Finset D
  C : I → Finset (Finset D)
  sub : ∀ i ∈ J, C i ⊆ U
  cover : ∀ T ∈ U, d ∈ T → ∃ i ∈ J, T ∈ C i
  uniq : ∀ i ∈ J, ∀ j ∈ J, ∀ T ∈ C i, T ∈ C j → i = j
  keep : ∀ i ∈ J, ∀ T ∈ C i, core i ⊆ W.erase d ∩ T
  cut : ∀ i ∈ J, ∀ T ∈ C i,
    ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core i

def Meet {D : Type*} (A T V : Finset D) : Prop := ∃ z ∈ A, z ∈ T ∧ z ∈ V

lemma symm_meet {D : Type*} {A T V : Finset D} (h : Meet A T V) : Meet A V T := by
  obtain ⟨z,hz,ht,hv⟩ := h
  exact ⟨z,hz,hv,ht⟩

section
variable {D I : Type*} [DecidableEq D] [DecidableEq I]

structure Pair (Q : Cells D I) where
  F : Finset (Finset D)
  G : Finset (Finset D)
  hf : F ⊆ Q.U
  hg : G ⊆ Q.U
  cross : ∀ T ∈ F, ∀ V ∈ G, Meet Q.W T V

variable {Q : Cells D I} (A : Pair Q)

def swap : Pair Q :=
  ⟨A.G,A.F,A.hg,A.hf,fun _ hT _ hV => symm_meet (A.cross _ hV _ hT)⟩

abbrev rest (Q : Cells D I) := Q.W.erase Q.d
def bad (T : Finset D) : Prop := ∃ V ∈ A.G, ¬ Meet (rest Q) T V

noncomputable def gone : Finset (Finset D) := by
  classical
  exact A.F.filter (bad A)

noncomputable def old : Finset (Finset D) := by
  classical
  exact A.F.filter fun T => ¬ bad A T

noncomputable def active : Finset I := by
  classical
  exact Q.J.filter fun i => ∃ T ∈ gone A, T ∈ Q.C i

def yes (Q : Cells D I) (i : I) := (Q.C i).filter fun T => Q.d ∈ T
def no (Q : Cells D I) (i : I) := (Q.C i).filter fun T => Q.d ∉ T

noncomputable def extra : Finset (Finset D) := (active A).biUnion (no Q)

lemma mem_gone {T : Finset D} : T ∈ gone A ↔ T ∈ A.F ∧ bad A T := by
  classical
  exact mem_filter

lemma mem_old {T : Finset D} : T ∈ old A ↔ T ∈ A.F ∧ ¬bad A T := by
  classical
  exact mem_filter

lemma mem_active {i : I} : i ∈ active A ↔ i ∈ Q.J ∧ ∃ T ∈ gone A, T ∈ Q.C i := by
  classical
  exact mem_filter

lemma split_old : (old A).card + (gone A).card = A.F.card := by
  classical
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not (s := A.F) (bad A)

lemma small {T V : Finset D} (hT : T ∈ A.F) (hV : V ∈ A.G)
    (h : ¬ Meet (rest Q) T V) : Q.d ∈ T ∧ Q.d ∈ V := by
  obtain ⟨z,hz,ht,hv⟩ := A.cross _ hT _ hV
  have he : z = Q.d := by
    by_contra ne
    exact h ⟨z,mem_erase.mpr ⟨ne,hz⟩,ht,hv⟩
  exact he ▸ (show z ∈ T ∧ z ∈ V from ⟨ht,hv⟩)

lemma gone_hit {T : Finset D} (h : T ∈ gone A) : T ∈ A.F ∧ Q.d ∈ T := by
  obtain ⟨ht,V,hV,hm⟩ := (mem_gone A).mp h
  exact ⟨ht,(small A ht hV hm).1⟩

lemma gone_bound :
    (gone A).card ≤ (A.F.filter fun T => Q.d ∈ T).card := by
  refine card_le_card ?_
  intro T h
  exact mem_filter.mpr (gone_hit A h)

lemma extra_sub : extra A ⊆ Q.U := by
  intro V hv
  obtain ⟨i,hi,hV⟩ := mem_biUnion.mp hv
  exact Q.sub i ((mem_active A).mp hi).1 (mem_filter.mp hV).1

lemma disjoint_extra : Disjoint A.F (extra A) := by
  refine disjoint_left.mpr ?_
  intro T ht h
  obtain ⟨i,ha,hq⟩ := mem_biUnion.mp h
  obtain ⟨hi,V,hv,hV⟩ := (mem_active A).mp ha
  obtain ⟨hT,hne⟩ := mem_filter.mp hq
  obtain ⟨hvs,Z,hZ,hm⟩ := (mem_gone A).mp hv
  obtain ⟨z,hz,hzt,hzz⟩ := A.cross _ ht _ hZ
  have hz' : z ∈ rest Q := mem_erase.mpr ⟨fun e => hne (e ▸ hzt),hz⟩
  have ho := Q.cut i hi T hT Z (A.hg hZ) (small A hvs hZ hm).2 z hz' hzt hzz
  exact hm ⟨z,hz',(mem_inter.mp (Q.keep _ hi _ hV ho)).2,hzz⟩

lemma smaller_product {t : ℕ} (hind : Bound Q.U (rest Q) t) :
    (old A).card * (A.G.card + (extra (swap A)).card) ≤ t ^ 2 := by
  have hu : old A ⊆ Q.U := fun _ h => A.hf ((mem_old A).mp h).1
  have hv : A.G ∪ extra (swap A) ⊆ Q.U :=
    union_subset A.hg (extra_sub (swap A))
  have hd : Disjoint A.G (extra (swap A)) := disjoint_extra (swap A)
  rw [← card_union_of_disjoint hd]
  apply hind _ hu _ hv
  intro T hT V hV
  have hl : ∀ V ∈ A.G, Meet (rest Q) T V := by
    intro Z hZ
    by_contra h
    exact ((mem_old A).mp hT).2 ⟨Z,hZ,h⟩
  obtain hg|he := mem_union.mp hV
  · exact hl V hg
  obtain ⟨i,ha,hq⟩ := mem_biUnion.mp he
  obtain ⟨hi,Z,hz,hZ⟩ := (mem_active (swap A)).mp ha
  obtain ⟨hzg,hzd⟩ := gone_hit (swap A) hz
  obtain ⟨z,hzw,hzt,hzz⟩ := hl Z hzg
  have ho := Q.cut _ hi _ hZ Z (A.hg hzg) hzd _ hzw hzz hzz
  exact ⟨z,hzw,hzt,(mem_inter.mp (Q.keep _ hi _ (mem_filter.mp hq).1 ho)).2⟩

lemma count_extra :
    (extra A).card = ∑ i ∈ active A, (no Q i).card := by
  unfold extra
  refine card_biUnion ?_
  intro i hi j hj ne
  refine disjoint_left.mpr ?_
  intro T hT hV
  exact ne (Q.uniq i ((mem_active A).mp hi).1 j ((mem_active A).mp hj).1 T
    (mem_filter.mp hT).1 (mem_filter.mp hV).1)

lemma count_gone :
    (gone A).card ≤ ∑ i ∈ active A, (yes Q i).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le)
  intro T ht
  obtain ⟨hf,hd⟩ := gone_hit A ht
  obtain ⟨i,hi,hc⟩ := Q.cover T (A.hf hf) hd
  exact mem_biUnion.mpr ⟨i,(mem_active A).mpr ⟨hi,T,ht,hc⟩,mem_filter.mpr ⟨hc,hd⟩⟩

lemma partition (Q : Cells D I) (i : I) :
    (yes Q i).card + (no Q i).card = (Q.C i).card := by
  exact card_filter_add_card_filter_not (s := Q.C i) (fun T => Q.d ∈ T)

/-- Transfer a local ratio bound through the disjoint cells.
An additive allowance handles the exceptional six-step trace. -/
lemma by_cells (x y : ℕ) (E : I → ℕ)
    (h : ∀ i ∈ active A, (x+y) * (yes Q i).card ≤ y * (Q.C i).card + E i) :
    x * (gone A).card ≤ y * (extra A).card + ∑ i ∈ active A, E i := by
  refine le_trans (Nat.mul_le_mul_left x (count_gone A)) ?_
  rw [count_extra, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := h i hi
  rw [← partition Q i, Nat.add_mul, Nat.mul_add] at hh
  omega

lemma local_rate {p q : ℕ} (hle : p ≤ q)
    (h : ∀ i ∈ Q.J, (∃ T ∈ Q.C i, T ∈ A.F ∧ Q.d ∈ T) →
      q * (yes Q i).card ≤ p * (Q.C i).card) :
    (q-p) * (gone A).card ≤ p * (extra A).card := by
  have hh : ∀ i ∈ active A, (q-p+p) * (yes Q i).card ≤ p * (Q.C i).card + 0 := by
    intro i hi
    obtain ⟨hm,T,ht,hT⟩ := (mem_active A).mp hi
    rw [Nat.sub_add_cancel hle, add_zero]
    exact h i hm ⟨T,hT,gone_hit A ht⟩
  simpa only [sum_const_zero, add_zero] using by_cells A (q-p) p (fun _ => 0) hh

lemma fraction {t x y z w : ℕ}
    (hind : Bound Q.U (rest Q) t)
    (hbig : t ^ 2 < A.F.card * A.G.card)
    (hL : x * (gone A).card ≤ y * (extra A).card)
    (hM : z * (gone (swap A)).card ≤ w * (extra (swap A)).card)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    x*z*A.F.card < y*w*A.F.card + x*(z+w)*(gone A).card := by
  have h1 := lt_of_le_of_lt (smaller_product A hind) hbig
  have h2 : (old (swap A)).card * (A.F.card + (extra A).card) < A.F.card * A.G.card :=
    lt_of_le_of_lt (smaller_product (swap A) hind) hbig
  have hf := (split_old A).symm
  have hg : A.G.card = (old (swap A)).card + (gone (swap A)).card := (split_old (swap A)).symm
  rw [hf,hg] at h1 h2
  rw [hf]
  exact loss_ratio h1 h2 hL hM hx hy hw

lemma basic_loss {p q t : ℕ} (hp : 0 < p) (hq : 2*p < q)
    (hind : Bound Q.U (rest Q) t)
    (hbig : t ^ 2 < A.F.card * A.G.card)
    (hlocal : ∀ i ∈ Q.J, (∃ T ∈ Q.C i, T ∈ A.F ∪ A.G ∧ Q.d ∈ T) →
      q * (yes Q i).card ≤ p * (Q.C i).card) :
    (q - 2 * p) * A.F.card < (q - p) * (A.F.filter (fun T => Q.d ∈ T)).card := by
  have hle : p ≤ q := by omega
  have l := local_rate A hle (by
    rintro i hi ⟨T,ht,hf,hd⟩
    exact hlocal i hi ⟨T,ht,mem_union_left _ hf,hd⟩)
  have m := local_rate (swap A) hle (by
    rintro i hi ⟨T,ht,hg,hd⟩
    exact hlocal i hi ⟨T,ht,mem_union_right _ hg,hd⟩)
  have h := fraction A hind hbig l m (by omega) hp hp
  exact lt_of_lt_of_le (equal_rate hq h) (Nat.mul_le_mul_left _ (gone_bound A))
end

theorem loss {D I : Type*} [DecidableEq D] [DecidableEq I]
    (p q t : ℕ) (hp : 0 < p) (hq : 2 * p < q)
    (U : Finset (Finset D)) (W : Finset D) (d : D)
    (J : Finset I) (core : I → Finset D) (C : I → Finset (Finset D))
    (hsub : ∀ i ∈ J, C i ⊆ U)
    (hcover : ∀ T ∈ U, d ∈ T → ∃ i ∈ J, T ∈ C i)
    (huniq : ∀ i ∈ J, ∀ j ∈ J, ∀ T ∈ C i, T ∈ C j → i = j)
    (hkeep : ∀ i ∈ J, ∀ T ∈ C i, core i ⊆ W.erase d ∩ T)
    (hcut : ∀ i ∈ J, ∀ T ∈ C i,
      ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core i)
    (hind : Bound U (W.erase d) t)
    (F G : Finset (Finset D)) (hf : F ⊆ U) (hg : G ⊆ U)
    (hcross : ∀ T ∈ F, ∀ V ∈ G, ∃ i ∈ W, i ∈ T ∧ i ∈ V)
    (hbig : t ^ 2 < F.card * G.card)
    (hlocal : ∀ i ∈ J, (∃ T ∈ C i, T ∈ F ∪ G ∧ d ∈ T) →
      q * ((C i).filter (fun T => d ∈ T)).card ≤ p * (C i).card) :
    (q - 2 * p) * F.card < (q - p) * (F.filter (fun T => d ∈ T)).card := by
  let Q : Cells D I := ⟨U,W,d,J,core,C,hsub,hcover,huniq,hkeep,hcut⟩
  let A : Pair Q := ⟨F,G,hf,hg,hcross⟩
  exact basic_loss A hp hq hind hbig hlocal

theorem single {D I : Type*} [DecidableEq D] [DecidableEq I]
    (p q t : ℕ) (hp : 0 < p) (hq : 2 * p ≤ q)
    (U : Finset (Finset D)) (W : Finset D) (d : D)
    (J : Finset I) (core : I → Finset D) (C : I → Finset (Finset D))
    (hsub : ∀ i ∈ J, C i ⊆ U)
    (hcover : ∀ T ∈ U, d ∈ T → ∃ i ∈ J, T ∈ C i)
    (huniq : ∀ i ∈ J, ∀ j ∈ J, ∀ T ∈ C i, T ∈ C j → i = j)
    (hkeep : ∀ i ∈ J, ∀ T ∈ C i, core i ⊆ W.erase d ∩ T)
    (hcut : ∀ i ∈ J, ∀ T ∈ C i,
      ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core i)
    (hind : Bound U (W.erase d) t)
    (F : Finset (Finset D)) (hf : F ⊆ U)
    (hcross : ∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ W, i ∈ T ∧ i ∈ V)
    (hlocal : ∀ i ∈ J, (∃ T ∈ C i, T ∈ F ∧ d ∈ T) →
      q * ((C i).filter (fun T => d ∈ T)).card ≤ p * (C i).card) :
    ∃ l : ℕ, l ≤ (F.filter (fun T => d ∈ T)).card ∧
      (F.card - l) * (p * F.card + (q - p) * l) ≤ p * t ^ 2 := by
  let Q : Cells D I := ⟨U,W,d,J,core,C,hsub,hcover,huniq,hkeep,hcut⟩
  let A : Pair Q := ⟨F,F,hf,hf,hcross⟩
  have hle : p ≤ q := by omega
  have hh := local_rate A hle hlocal
  have hs : (old A).card + (gone A).card = F.card := split_old A
  have hpair : (old A).card * (F.card + (extra A).card) ≤ t ^ 2 := smaller_product A hind
  refine ⟨(gone A).card, gone_bound A, ?_⟩
  rw [show F.card - (gone A).card = (old A).card by omega]
  calc
    _ ≤ (old A).card * (p * F.card + p * (extra A).card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (le_refl _) hh)
    _ = p * ((old A).card * (F.card + (extra A).card)) := by ring
    _ ≤ p * t ^ 2 := Nat.mul_le_mul_left p hpair

section
variable {D I : Type*} [DecidableEq D] [DecidableEq I] {Q : Cells D I}

/-- A simple gain estimate, then a refined one on the larger side. -/
lemma ordered (A : Pair Q) (E : I → ℕ) {t : ℕ}
    (hlo : ∀ i ∈ Q.J, 5 * (yes Q i).card ≤ 2 * (Q.C i).card)
    (hhi : ∀ i ∈ Q.J, 28 * (yes Q i).card ≤ 10 * (Q.C i).card + E i)
    (hE : 245 * (∑ i ∈ Q.J, E i) < 13 * t)
    (hD : 35 * ((Q.U.filter (fun T => Q.d ∈ T)).card) < 13 * t)
    (hind : Bound Q.U (rest Q) t) (hgf : A.G.card ≤ A.F.card) :
    A.F.card * A.G.card ≤ t ^ 2 := by
  by_contra! hbig
  have htf : t < A.F.card := by
    by_contra! nf
    exact (not_lt_of_ge (show A.F.card * A.G.card ≤ t ^ 2 by
      rw [pow_two]
      exact Nat.mul_le_mul nf (le_trans hgf nf))) hbig
  have lr : ∀ B : Pair Q, 3 * (gone B).card ≤ 2 * (extra B).card := by
    intro B
    exact local_rate B (show 2 ≤ 5 by decide) (fun i hi _ => hlo i hi)
  have weak := fraction A hind hbig (lr A) (lr (swap A)) (by decide) (by decide) (by decide)
  have first : A.F.card < 3 * (gone A).card := by omega
  have better : 18 * (gone A).card ≤ 10 * (extra A).card + ∑ i ∈ Q.J, E i := by
    refine le_trans (by_cells A 18 10 E ?_) (Nat.add_le_add (le_refl _) ?_)
    · intro i hi
      exact hhi i ((mem_active A).mp hi).1
    · refine sum_le_sum_of_subset ?_
      intro i hi
      exact ((mem_active A).mp hi).1
  have strong : 7 * (gone A).card ≤ 4 * (extra A).card := by omega
  have tight := fraction A hind hbig strong (lr (swap A)) (by decide) (by decide) (by decide)
  have upper : (gone A).card ≤ (Q.U.filter (fun T => Q.d ∈ T)).card := by
    refine card_le_card ?_
    intro T hT
    obtain ⟨ht,hd⟩ := gone_hit A hT
    exact mem_filter.mpr ⟨A.hf ht,hd⟩
  omega

lemma long_bound (Q : Cells D I) (E : I → ℕ) {t : ℕ}
    (hlo : ∀ i ∈ Q.J, 5 * (yes Q i).card ≤ 2 * (Q.C i).card)
    (hhi : ∀ i ∈ Q.J, 28 * (yes Q i).card ≤ 10 * (Q.C i).card + E i)
    (hE : 245 * (∑ i ∈ Q.J, E i) < 13 * t)
    (hD : 35 * ((Q.U.filter (fun T => Q.d ∈ T)).card) < 13 * t)
    (hind : Bound Q.U (rest Q) t) : Bound Q.U Q.W t := by
  intro F hf G hg hx
  let A : Pair Q := ⟨F,G,hf,hg,hx⟩
  rcases le_total G.card F.card with h|h
  · exact ordered A E hlo hhi hE hD hind h
  · rw [Nat.mul_comm]
    exact ordered (swap A) E hlo hhi hE hD hind h
end

theorem step {D B : Type*} [DecidableEq D] [DecidableEq B]
    (k t : ℕ) (hk : 6 ≤ k)
    (U : Finset (Finset D)) (W : Finset D) (d : D)
    (R : Finset B) (e : ℕ → D) (core : B → Finset D)
    (C : B → Finset ℕ → Finset (Finset D))
    (hsub : ∀ r ∈ R, ∀ X, Short.valid k X → C r X ⊆ U)
    (hcover : ∀ T ∈ U, d ∈ T → ∃ r ∈ R, ∃ X, Short.valid k X ∧ T ∈ C r X)
    (huniq : ∀ r ∈ R, ∀ X, Short.valid k X → ∀ s ∈ R, ∀ Y, Short.valid k Y →
      ∀ T ∈ C r X, T ∈ C s Y → r = s ∧ X = Y)
    (hkeep : ∀ r ∈ R, ∀ X, Short.valid k X → ∀ T ∈ C r X,
      core r ∪ X.image e ⊆ W.erase d ∩ T)
    (hcut : ∀ r ∈ R, ∀ X, Short.valid k X → ∀ T ∈ C r X,
      ∀ V ∈ U, d ∈ V → ∀ z ∈ W.erase d, z ∈ T → z ∈ V → z ∈ core r ∪ X.image e)
    (hlo : ∀ r ∈ R, ∀ X, Short.valid k X →
      5 * ((C r X).filter (fun T => d ∈ T)).card ≤ 2 * (C r X).card)
    (hhi : ∀ r ∈ R, ∀ X, Short.valid k X → 7 ≤ k ∨ X ≠ {1,3,5} →
      14 * ((C r X).filter (fun T => d ∈ T)).card ≤ 5 * (C r X).card)
    (hexc : k = 6 → ∀ r ∈ R, ((C r {1,3,5}).filter (fun T => d ∈ T)).card = 2)
    (hD : 35 * ((U.filter (fun T => d ∈ T)).card) < 13 * t)
    (hR : k = 6 → 35 * (42 * R.card) < 13 * t)
    (hind : Bound U (W.erase d) t) : Bound U W t := by
  let Q : Cells D (B × Finset ℕ) :=
    { U := U, W := W, d := d, J := R ×ˢ Short.slots k,
      core := fun i => core i.1 ∪ i.2.image e,
      C := fun i => C i.1 i.2
      sub := by
        rintro ⟨r,X⟩ hm
        obtain ⟨hr,hX⟩ := mem_product.mp hm
        exact hsub r hr X (Short.mem_slots.mp hX)
      cover := by
        intro T ht hd
        obtain ⟨r,hr,X,hX,hT⟩ := hcover _ ht hd
        exact ⟨(r,X),mem_product.mpr ⟨hr,Short.mem_slots.mpr hX⟩,hT⟩
      uniq := by
        rintro ⟨r,X⟩ hm ⟨s,Y⟩ hn T hT hV
        obtain ⟨hr,hX⟩ := mem_product.mp hm
        obtain ⟨hs,hY⟩ := mem_product.mp hn
        obtain ⟨eq,eq'⟩ := huniq r hr X (Short.mem_slots.mp hX) s hs Y (Short.mem_slots.mp hY) T hT hV
        exact Prod.ext eq eq'
      keep := by
        rintro ⟨r,X⟩ hm
        obtain ⟨hr,hX⟩ := mem_product.mp hm
        exact hkeep r hr X (Short.mem_slots.mp hX)
      cut := by
        rintro ⟨r,X⟩ hm
        obtain ⟨hr,hX⟩ := mem_product.mp hm
        exact hcut r hr X (Short.mem_slots.mp hX) }
  let E (i : B × Finset ℕ) := if k = 6 ∧ i.2 = {1,3,5} then 6 else 0
  refine long_bound Q E ?_ ?_ ?_ hD hind
  · rintro ⟨r,X⟩ hm
    obtain ⟨hr,hX⟩ := mem_product.mp hm
    exact hlo r hr X (Short.mem_slots.mp hX)
  · rintro ⟨r,X⟩ hm
    change (r,X) ∈ R ×ˢ Short.slots k at hm
    obtain ⟨hr,hX⟩ := mem_product.mp hm
    change 28 * ((C r X).filter (fun T => d ∈ T)).card ≤ 10 * (C r X).card +
      if k = 6 ∧ X = {1,3,5} then 6 else 0
    split
    · next he =>
        obtain ⟨hk',he'⟩ := he
        have h := hlo r hr X (Short.mem_slots.mp hX)
        have hex := hexc hk' r hr
        rw [he'] at h ⊢
        omega
    · next he =>
        have hh := hhi r hr X (Short.mem_slots.mp hX) (by
          by_cases hy : X = {1,3,5}
          · exact Or.inl (by have hn : k ≠ 6 := fun h => he ⟨h,hy⟩; omega)
          · exact Or.inr hy)
        omega
  · change 245 * (∑ i ∈ R ×ˢ Short.slots k, E i) < 13 * t
    by_cases he : k = 6
    · have hm : ({1,3,5} : Finset ℕ) ∈ Short.slots 6 := by decide
      rw [Finset.sum_product]
      simp [E,he,hm]
      have hr := hR he
      omega
    · simp [E,he]
      omega

end OMA.P_mo_114646.Long

namespace OMA.P_mo_114646.Walk

open Finset

/- For a walk on the nonnegative integers, the step operator has
   nonnegative entries, and [0] applied to the walk of length 2r is C_r. -/
def step (f : ℕ → ℤ) (h : ℕ) : ℤ :=
  f (h+1) + if h = 0 then 0 else f (h-1)

def walks : ℕ → ℕ → ℤ
  | 0 => fun h => if h = 0 then 1 else 0
  | n+1 => step (walks n)

theorem above {m h : ℕ} (hh : m < h) : walks m h = 0 := by
  induction m generalizing h with
  | zero => simp [walks, show h ≠ 0 by omega]
  | succ m ih =>
    rw [walks, step, ih (by omega), ih (by omega)]
    simp

theorem ballot (m h n : ℕ) (hm : m = 2*n+h) :
    walks m h = (m.choose (n+h) : ℤ) - m.choose (n+h+1) := by
  induction m generalizing h n with
  | zero =>
    obtain rfl : h = 0 := by omega
    obtain rfl : n = 0 := by omega
    decide
  | succ m ih =>
    rw [walks, step]
    cases h with
    | zero =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      have he : m.choose k = m.choose (k+1) := Nat.choose_symm_of_eq_add (by omega)
      simp only [add_zero, zero_add, if_true]
      rw [ih 1 k (by omega), Nat.choose_succ_succ' m k, Nat.choose_succ_succ' m (k+1), he]
      push_cast
      ring
    | succ h =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      rw [ih h n (by omega)]
      cases n with
      | zero =>
        rw [above (by omega), zero_add, show m = h by omega]
        simp
      | succ n =>
        rw [ih (h+1+1) n (by omega)]
        rw [show n.succ + h.succ = n.succ + h + 1 by omega,
          Nat.choose_succ_succ' m (n.succ+h), Nat.choose_succ_succ' m (n.succ+h+1)]
        rw [show n+(h+1+1) = n.succ+h+1 by omega]
        push_cast
        ring

theorem return_count (n : ℕ) : walks (2*n) 0 = catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n=n by omega] at h'
  rw [ballot (2*n) 0 n rfl, add_zero]
  have hi : ((n : ℤ)+1) * (catalan n : ℤ) = (2*n).choose n := by exact_mod_cast h
  have hj : ((2*n).choose (n+1) : ℤ) * ((n : ℤ)+1) = ((2*n).choose n : ℤ) * n :=
    by exact_mod_cast h'
  apply mul_left_cancel₀ (show (n : ℤ)+1 ≠ 0 by omega)
  linear_combination -hi - hj

def gap (a b : ℤ) (m h : ℕ) : ℤ := a * walks m h - b * walks (m-2) h

theorem gap_step (a b : ℤ) (m : ℕ) (hm : 2 ≤ m) :
    gap a b (m+1) = step (gap a b m) := by
  funext h
  unfold gap
  rw [show m+1-2 = m-2+1 by omega, walks, walks]
  unfold step
  split <;> ring

theorem gap_further (a b : ℤ) (m : ℕ) (hm : 2 ≤ m) (hgap : ∀ h, 0 ≤ gap a b m h)
    (k : ℕ) (hk : m ≤ k) : ∀ h, 0 ≤ gap a b k h := by
  induction k, hk using Nat.le_induction with
  | base => exact hgap
  | succ k hle ih =>
    intro h
    rw [gap_step a b k (by omega), step]
    exact add_nonneg (ih _) (by split; exact le_rfl; exact ih _)

theorem gap_five (k : ℕ) (hk : 5 ≤ k) : ∀ h, 0 ≤ gap 2 5 k h := by
  refine gap_further 2 5 5 (by decide) ?_ k hk
  intro h
  by_cases h' : h ≤ 5
  · interval_cases h <;> decide
  · rw [gap, above (by omega), above (by omega)]
    simp

theorem gap_seven (k : ℕ) (hk : 7 ≤ k) : ∀ h, 0 ≤ gap 5 14 k h := by
  refine gap_further 5 14 7 (by decide) ?_ k hk
  intro h
  by_cases h' : h ≤ 7
  · interval_cases h <;> decide
  · rw [gap, above (by omega), above (by omega)]
    simp

theorem gap_nine (k : ℕ) (hk : 9 ≤ k) : ∀ h, 0 ≤ gap 1 3 k h := by
  refine gap_further 1 3 9 (by decide) ?_ k hk
  intro h
  by_cases h' : h ≤ 9
  · interval_cases h <;> decide
  · rw [gap, above (by omega), above (by omega)]
    simp

/- Multiplying a walk by the matching polynomial of a path.
   Marked vertices pass unchanged. Every free vertex yields one step.
   A free consecutive pair also allows contracting its edge for a subtraction. -/

def act (p : ℕ → Bool) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => f
  | 1 => if p 1 then step f else f
  | n+2 => if p (n+2) then
             if p (n+1) then step (act p f (n+1)) - act p f n
             else step (act p f (n+1))
           else act p f (n+1)

theorem step_diff (f g : ℕ → ℤ) : step (f - g) = step f - step g := by
  funext h
  simp only [Pi.sub_apply, step]
  split <;> ring

theorem act_step (p : ℕ → Bool) (f : ℕ → ℤ) (n : ℕ) :
    act p (step f) n = step (act p f n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [act]; split <;> rfl
  | more n ih ih' =>
    simp only [act, ih, ih']
    split_ifs <;> first | rfl | exact (step_diff _ _).symm

theorem act_ge (p : ℕ → Bool) (f : ℕ → ℤ) (hf : ∀ h, 0 ≤ f h) (n : ℕ) :
    (∀ h, 0 ≤ act p f n h) ∧
    (0 < n → p n → ∀ h, act p f (n-1) h ≤ act p f n (h+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨hf, by omega⟩
  | one =>
    simp only [act, Nat.sub_self]
    by_cases hp : p 1
    · rw [if_pos hp]
      constructor
      · intro h
        rw [step]
        exact add_nonneg (hf _) (by split; exact le_rfl; exact hf _)
      · intro _ _ h
        simpa [step, act] using hf (h+2)
    · exact ⟨by simpa [hp] using hf, by simp [hp]⟩
  | more n ih ih' =>
    simp only [act, Nat.succ_sub_one]
    by_cases hp : p (n+2)
    · rw [if_pos hp]
      by_cases hp' : p (n+1)
      · rw [if_pos hp']
        have hprev : ∀ h, act p f n h ≤ act p f (n+1) (h+1) :=
          ih'.2 (by omega) hp'
        constructor
        · intro h
          simp only [Pi.sub_apply, step]
          have h1 := hprev h
          have h2 := ih'.1 (h-1)
          split <;> omega
        · intro _ _ h
          simp only [Pi.sub_apply, step, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
          have h1 := hprev (h+1)
          omega
      · rw [if_neg hp']
        constructor
        · intro h
          rw [step]
          exact add_nonneg (ih'.1 _) (by split; exact le_rfl; exact ih'.1 _)
        · intro _ _ h
          simpa [step] using ih'.1 (h+2)
    · exact ⟨by simpa [hp] using ih'.1, by simp [hp]⟩

def fuel (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => fuel p n + if p (n+1) then 1 else 0

def free (X : Finset ℕ) (i : ℕ) : Bool := decide (i ∉ X ∧ i-1 ∉ X)

theorem fuel_eq (p : ℕ → Bool) (n : ℕ) :
    fuel p n = ((Ico 1 (n+1)).filter fun i => p i).card := by
  induction n with
  | zero => simp [fuel]
  | succ n ih =>
    have he : Ico 1 (n+1+1) = insert (n+1) (Ico 1 (n+1)) := by
      ext i
      simp only [mem_insert, mem_Ico]
      omega
    rw [he, fuel, ih, filter_insert]
    split <;> simp

theorem fuel_free (k : ℕ) (X : Finset ℕ) (hx : X ⊆ Ico 1 k)
    (hs : ∀ i ∈ X, i+1 ∉ X) : fuel (free X) k + 2*X.card = k := by
  have he : ((Ico 1 (k+1)).filter fun i => ¬ (free X i : Prop)) =
      X ∪ X.image Nat.succ := by
    ext i
    simp only [mem_filter, mem_Ico, free, decide_eq_true_eq, mem_union, mem_image]
    constructor
    · rintro ⟨hi, h⟩
      by_cases hh : i ∈ X
      · exact Or.inl hh
      · exact Or.inr ⟨i-1, by tauto, by omega⟩
    · rintro (h|⟨j,hj,rfl⟩)
      · have hh := mem_Ico.mp (hx h)
        exact ⟨by omega, fun p => p.1 h⟩
      · have hh := mem_Ico.mp (hx hj)
        exact ⟨by omega, fun p => p.2 hj⟩
  have hd : Disjoint X (X.image Nat.succ) := by
    rw [disjoint_left]
    intro i h h'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    exact hs j hj h
  have h := card_filter_add_card_filter_not (s := Ico 1 (k+1)) (fun i => free X i)
  rw [he, card_union_of_disjoint hd, card_image_of_injective _ Nat.succ_injective,
    Nat.card_Ico] at h
  rw [fuel_eq]
  omega

/- An inclusion-exclusion recurrence with no polynomial library needed.
   In the first n vertices of the path, forbid every edge between free
   vertices. Also impose inclusion of the prescribed labels S. -/

def events {α : Type} (U : Finset α) (E : α → Finset ℕ) (p : ℕ → Bool)
    (n : ℕ) (S : Finset ℕ) : Finset α :=
  U.filter fun x => S ⊆ E x ∧
    ∀ i ∈ E x, 1 ≤ i → i < n → p i → p (i+1) → False

theorem events_start {α : Type} (U : Finset α) (E : α → Finset ℕ) (p : ℕ → Bool)
    (n : ℕ) (hn : n ≤ 1) (S : Finset ℕ) :
    events U E p n S = U.filter fun x => S ⊆ E x := by
  ext x
  simp only [events, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun i _ hi hi' => False.elim (by omega)⟩⟩

theorem events_pass {α : Type} (U : Finset α) (E : α → Finset ℕ) (p : ℕ → Bool)
    (n : ℕ) (hn : ¬ (p n ∧ p (n+1))) (S : Finset ℕ) :
    events U E p (n+1) S = events U E p n S := by
  ext x
  simp only [events, mem_filter]
  constructor
  · rintro ⟨hu,hs,h⟩
    exact ⟨hu,hs,fun i hi hi' hin => h i hi hi' (by omega)⟩
  · rintro ⟨hu,hs,h⟩
    refine ⟨hu,hs,?_⟩
    intro i hi hi' hin hp hp'
    by_cases he : i = n
    · subst i; exact hn ⟨hp,hp'⟩
    · exact h i hi hi' (by omega) hp hp'

theorem events_take {α : Type} (U : Finset α) (E : α → Finset ℕ) (p : ℕ → Bool)
    (n : ℕ) (h1 : p (n+1)) (h2 : p (n+2)) (S : Finset ℕ)
    (hs : ∀ x ∈ U, ∀ i ∈ E x, i+1 ∉ E x) :
    (events U E p (n+2) S).card + (events U E p n (insert (n+1) S)).card =
      (events U E p (n+1) S).card := by
  let W := events U E p (n+1) S
  have ha : W.filter (fun x => n+1 ∈ E x) = events U E p n (insert (n+1) S) := by
    ext x
    simp only [W, events, mem_filter, insert_subset_iff]
    constructor
    · rintro ⟨⟨hu,hs',h⟩,hx⟩
      exact ⟨hu,⟨hx,hs'⟩,fun i hi hi' hin => h i hi hi' (by omega)⟩
    · rintro ⟨hu,⟨hx,hs'⟩,h⟩
      refine ⟨⟨hu,hs',?_⟩,hx⟩
      intro i hi hi' hin
      have hne : i ≠ n := fun he => hs x hu n (he ▸ hi) hx
      exact h i hi hi' (by omega)
  have hb : W.filter (fun x => ¬ n+1 ∈ E x) = events U E p (n+2) S := by
    ext x
    simp only [W, events, mem_filter]
    constructor
    · rintro ⟨⟨hu,hs',h⟩,hx⟩
      refine ⟨hu,hs',?_⟩
      intro i hi hi' hin
      have hne : i ≠ n+1 := fun he => hx (he ▸ hi)
      exact h i hi hi' (by omega)
    · rintro ⟨hu,hs',h⟩
      exact ⟨⟨hu,hs',fun i hi hi' hin => h i hi hi' (by omega)⟩,
        fun hx => h (n+1) hx (by omega) (by omega) h1 h2⟩
  rw [← ha, ← hb, add_comm]
  exact card_filter_add_card_filter_not _

theorem events_finish {α : Type} (U : Finset α) (E : α → Finset ℕ)
    (k : ℕ) (hs : ∀ x ∈ U, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (X : Finset ℕ) :
    events U E (free X) k X = U.filter fun x => E x = X := by
  ext x
  simp only [events, mem_filter, free, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hx, h⟩
    refine ⟨hu,Subset.antisymm ?_ hx⟩
    intro i hi
    obtain ⟨hi',hin⟩ := mem_Ico.mp ((hs x hu).1 hi)
    by_contra hn
    have hleft : i-1 ∉ X := by
      intro hp
      exact (hs x hu).2 _ (hx hp) (by rwa [Nat.sub_add_cancel hi'])
    exact h i hi hi' hin ⟨hn,hleft⟩ ⟨fun hp => (hs x hu).2 _ hi (hx hp),hn⟩
  · rintro ⟨hu,rfl⟩
    exact ⟨hu,Subset.rfl,fun i hi _ _ hp => False.elim (hp.1 hi)⟩

theorem moment (a b : ℤ) (k j z : ℕ) (hz : 2 ≤ z) (hm : z + 2*j = 2*k) :
    a * catalan (k-j) - b * catalan (k-1-j) = gap a b z 0 := by
  rw [gap, show z-2 = 2*(k-1-j) by omega, show z = 2*(k-j) by omega,
    return_count, return_count]

theorem events_value {α : Type} [DecidableEq α] (k : ℕ)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card))
    (p : ℕ → Bool) (a b : ℤ)
    (n : ℕ) (hn : n ≤ k) (S : Finset ℕ) (hd : S ⊆ Ico 1 k)
    (he : ∀ i ∈ S, i+1 ∉ S) (hp : ∀ i ≤ n, p i → i ∉ S ∧ i-1 ∉ S)
    (z : ℕ) (hz : 2 ≤ z) (hm : z + fuel p n + 2*S.card = 2*k) :
    a * (events U E p n S).card - b * (events V E p n S).card =
      act p (gap a b z) n 0 := by
  induction n using Nat.twoStepInduction generalizing S z with
  | zero =>
    rw [events_start U E p 0 (by decide), events_start V E p 0 (by decide),
      (hc S hd he).1, (hc S hd he).2, act]
    exact moment a b k S.card z hz (by simpa only [fuel, add_zero] using hm)
  | one =>
    rw [events_start U E p 1 le_rfl, events_start V E p 1 le_rfl,
      (hc S hd he).1, (hc S hd he).2]
    by_cases h : p 1
    · simp only [fuel, h, if_true] at hm
      simp only [act, h, if_true]
      rw [← gap_step a b z hz]
      exact moment a b k S.card (z+1) (by omega) (by omega)
    · simp only [fuel, if_neg h] at hm
      simp only [act, if_neg h]
      exact moment a b k S.card z hz (by omega)
  | more n ih ih' =>
    have hpre := ih' (by omega) S hd he (fun i hi => hp i (by omega))
    by_cases h2 : p (n+2)
    · rw [fuel, if_pos h2] at hm
      have hleft := hpre (z+1) (by omega) (by omega)
      rw [gap_step a b z hz, act_step] at hleft
      by_cases h1 : p (n+1)
      · have hx := hp (n+1) (by omega) h1
        have hy : n+2 ∉ S := (hp (n+2) le_rfl h2).1
        have hd' : insert (n+1) S ⊆ Ico 1 k :=
          insert_subset (mem_Ico.mpr ⟨by omega, by omega⟩) hd
        have he' : ∀ i ∈ insert (n+1) S, i+1 ∉ insert (n+1) S := by
          intro i hi hi'
          rw [mem_insert] at hi hi'
          rcases hi with rfl | hi
          · exact hi'.elim (by omega) hy
          · rcases hi' with e | hi'
            · exact hx.2 (by rwa [show n+1-1=i by omega])
            · exact he i hi hi'
        have hp' : ∀ i ≤ n, p i → i ∉ insert (n+1) S ∧ i-1 ∉ insert (n+1) S := by
          intro i hi h
          obtain ⟨h3,h4⟩ := hp i (by omega) h
          simp only [mem_insert]
          exact ⟨fun hh => hh.elim (by omega) h3,fun hh => hh.elim (by omega) h4⟩
        have hright := ih (by omega) (insert (n+1) S) hd' he' hp' z hz (by
          rw [card_insert_of_notMem hx.1]
          rw [fuel, if_pos h1] at hm
          omega)
        have hu := events_take U E p n h1 h2 S
          (fun x hu => (hs x (mem_union_left _ hu)).2)
        have hv := events_take V E p n h1 h2 S
          (fun x hv => (hs x (mem_union_right _ hv)).2)
        rw [← hu, ← hv] at hleft
        push_cast at hleft
        simp only [act, h2, h1, if_true, Pi.sub_apply]
        linear_combination hleft - hright
      · have hn' : ¬ (p (n+1) ∧ p (n+2)) := fun h => h1 h.1
        rw [events_pass U E p (n+1) hn', events_pass V E p (n+1) hn']
        simpa only [act, h2, if_true, if_neg h1] using hleft
    · have hn' : ¬ (p (n+1) ∧ p (n+2)) := fun h => h2 h.2
      rw [fuel, if_neg h2] at hm
      rw [events_pass U E p (n+1) hn', events_pass V E p (n+1) hn']
      simpa only [act, if_neg h2] using hpre z hz (by omega)

theorem bound_of_gap {α : Type} [DecidableEq α] (k : ℕ) (hk : 2 ≤ k)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ)
    (a b : ℕ) (hgap : ∀ h, 0 ≤ gap a b k h) :
    b * (V.filter fun x => E x = X).card ≤ a * (U.filter fun x => E x = X).card := by
  by_cases hv : (V.filter fun x => E x = X).Nonempty
  · obtain ⟨x,hx⟩ := hv
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hX := hs x (mem_union_right _ hx)
    rw [hf] at hX
    have h := events_value k U V E hs hc (free X) a b k le_rfl X hX.1 hX.2
      (fun i _ h => of_decide_eq_true h) k hk (by have := fuel_free k X hX.1 hX.2; omega)
    rw [events_finish U E k (fun y hy => hs y (mem_union_left _ hy)),
        events_finish V E k (fun y hy => hs y (mem_union_right _ hy))] at h
    have h1 := (act_ge (free X) (gap a b k) hgap k).1 0
    rw [← h, sub_nonneg] at h1
    exact_mod_cast h1
  · rw [not_nonempty_iff_eq_empty.mp hv]
    simp

theorem small {α : Type} [DecidableEq α] (k : ℕ) (hk : 5 ≤ k)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ) :
    5 * (V.filter fun x => E x = X).card ≤ 2 * (U.filter fun x => E x = X).card :=
  bound_of_gap k (by omega) U V E hs hc X 2 5 (gap_five k hk)

theorem ratio {α : Type} [DecidableEq α] (k : ℕ) (hk : 7 ≤ k)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ) :
    14 * (V.filter fun x => E x = X).card ≤ 5 * (U.filter fun x => E x = X).card ∧
    (9 ≤ k → 3 * (V.filter fun x => E x = X).card ≤ (U.filter fun x => E x = X).card) := by
  refine ⟨bound_of_gap k (by omega) U V E hs hc X 5 14 (gap_seven k hk), ?_⟩
  intro h
  simpa only [one_mul] using bound_of_gap k (by omega) U V E hs hc X 1 3 (gap_nine k h)

end OMA.P_mo_114646.Walk

namespace OMA.P_mo_114646.Walk

open Finset

theorem trace_gap {α : Type} [DecidableEq α] (k : ℕ) (hk : 2 ≤ k)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ)
    (hx : Short.valid k X) (a b : ℤ) :
    a * (U.filter fun x => E x = X).card - b * (V.filter fun x => E x = X).card =
      act (free X) (gap a b k) k 0 := by
  have h := events_value k U V E hs hc (free X) a b k le_rfl X hx.1 hx.2
    (fun i _ h => of_decide_eq_true h) k hk (by have := fuel_free k X hx.1 hx.2; omega)
  rw [events_finish U E k (fun y hy => hs y (mem_union_left _ hy)),
      events_finish V E k (fun y hy => hs y (mem_union_right _ hy))] at h
  exact h

theorem short_values (k : ℕ) (hk : 3 ≤ k ∧ k ≤ 5) :
    ∀ X ∈ Short.slots k,
      act (free X) (gap 0 (-1) k) k 0 = Short.b k X ∧
      act (free X) (gap 1 0 k) k 0 = Short.a k X := by
  have : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem short {α : Type} [DecidableEq α] (k : ℕ) (hk : 3 ≤ k ∧ k ≤ 5)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ)
    (hx : Short.valid k X) :
    (V.filter fun x => E x = X).card = Short.b k X ∧
    (U.filter fun x => E x = X).card = Short.a k X := by
  have h := short_values k hk X (Short.mem_slots.mpr hx)
  rw [← trace_gap k (by omega) U V E hs hc X hx 0 (-1),
      ← trace_gap k (by omega) U V E hs hc X hx 1 0] at h
  simpa using h

theorem six_values :
    ∀ X ∈ Short.slots 6, X ≠ {1,3,5} → 0 ≤ act (free X) (gap 5 14 6) 6 0 := by
  decide

theorem six {α : Type} [DecidableEq α]
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 6 ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 6 → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (6-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (6-1-S.card)) (X : Finset ℕ) :
    (X ≠ {1,3,5} →
      14 * (V.filter fun x => E x = X).card ≤ 5 * (U.filter fun x => E x = X).card) ∧
    (X = {1,3,5} → (V.filter fun x => E x = X).card = 2) := by
  constructor
  · intro hn
    by_cases hv : (V.filter fun x => E x = X).Nonempty
    · obtain ⟨x,hx⟩ := hv
      obtain ⟨hx,hf⟩ := mem_filter.mp hx
      have hX := hs x (mem_union_right _ hx)
      rw [hf] at hX
      have h := six_values X (Short.mem_slots.mpr hX) hn
      rw [← trace_gap 6 (by decide) U V E hs hc X hX 5 14, sub_nonneg] at h
      exact_mod_cast h
    · rw [not_nonempty_iff_eq_empty.mp hv]
      simp
  · rintro rfl
    have h := trace_gap 6 (by decide) U V E hs hc {1,3,5}
      (Short.mem_slots.mp (by decide)) 0 (-1)
    have hval : act (free {1,3,5}) (gap 0 (-1) 6) 6 0 = 2 := by decide
    rw [hval] at h
    norm_num at h
    omega

/- Bounds on the size of a diagonal star. -/

theorem cat_pos (n : ℕ) : 0 < catalan n := by
  have h := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)

theorem cat_rec (n : ℕ) :
    (n+2) * catalan (n+1) = (4*n+2) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
  rw [show n+2=n+1+1 by omega, h]
  ring

theorem cat_inc (i j : ℕ) (h : i ≤ j) :
    catalan (i+1) * catalan j ≤ catalan i * catalan (j+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (i+2)*(j+2) by positivity)
  calc
    _ = ((j+2) * ((i+2)*catalan (i+1))) * catalan j := by ring
    _ = ((j+2)*(4*i+2)) * (catalan i * catalan j) := by rw [cat_rec]; ring
    _ ≤ ((i+2)*(4*j+2)) * (catalan i * catalan j) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    _ = ((i+2)*catalan i) * ((j+2)*catalan (j+1)) := by rw [cat_rec]; ring
    _ = _ := by ring

theorem decrease (m n k : ℕ) (hm : 2 ≤ m) (hk : m ≤ k) (hn : 2*k ≤ n) :
    catalan (k-1) * catalan (n-k-1) ≤ catalan (m-1) * catalan (n-m-1) := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hle ih =>
    have h := cat_inc (k-1) (n-(k+1)-1) (by omega)
    rw [show k-1+1 = k+1-1 by omega, show n-(k+1)-1+1 = n-k-1 by omega] at h
    exact h.trans (ih (by omega))

theorem increase (A B m n : ℕ) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (h0 : A * (catalan (m-1)*catalan (m-1)) < B * catalan (2*m-3)) :
    A * (catalan (m-1) * catalan (n-m-1)) < B * catalan (n-3) := by
  induction n, hn using Nat.le_induction with
  | base => rwa [show 2*m-m-1 = m-1 by omega]
  | succ n hle ih =>
    have h := cat_inc (n-m-1) (n-3) (by omega)
    rw [show n-m-1+1 = n+1-m-1 by omega, show n-3+1 = n+1-3 by omega] at h
    have hm' : A * (catalan (m-1)*catalan (n+1-m-1)) * catalan (n-m-1) <
        B * catalan (n+1-3) * catalan (n-m-1) := by
      calc
        _ = A * (catalan (m-1)*catalan (n-m-1)) * catalan (n+1-m-1) := by ring
        _ < B * catalan (n-3) * catalan (n+1-m-1) :=
          Nat.mul_lt_mul_of_pos_right ih (cat_pos _)
        _ = B * (catalan (n+1-m-1) * catalan (n-3)) := by ring
        _ ≤ B * (catalan (n-m-1) * catalan (n+1-3)) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hm'

theorem cat_vals (C : ℕ → ℕ) (v3 : C 3 = 5)
    (cat_rec : ∀ n, (n+2) * C (n+1) = (4*n+2)*C n) :
    35 * (C (6-1)*C (6-1)) < 13*C (2*6-3) ∧
    3 * (C (7-1)*C (7-1)) < 1*C (2*7-3) := by
  have v4 := cat_rec 3
  have v5 := cat_rec 4
  have v6 := cat_rec 5
  have v7 := cat_rec 6
  have v8 := cat_rec 7
  have v9 := cat_rec 8
  have v10 := cat_rec 9
  have v11 := cat_rec 10
  have c5 : C 5 = 42 := by norm_num at v4 v5; omega
  have c6 : C 6 = 132 := by norm_num at v6; omega
  norm_num at v7 v8 v9 v10 v11
  have c9 : C 9 = 4862 := by omega
  have c11 : C 11 = 58786 := by omega
  change 35 * (C 5*C 5) < 13*C 9 ∧ 3 * (C 6*C 6) < 1*C 11
  rw [c5,c6,c9,c11]
  decide

theorem star (n k : ℕ) (h : 6 ≤ k) (hn : 2*k ≤ n) :
    35 * (catalan (k-1) * catalan (n-k-1)) < 13 * catalan (n-3) ∧
    (7 ≤ k → 3 * (catalan (k-1) * catalan (n-k-1)) < catalan (n-3)) := by
  obtain ⟨h6,h7⟩ := cat_vals catalan catalan_three cat_rec
  constructor
  · exact (Nat.mul_le_mul_left 35 (decrease 6 n k (by decide) h hn)).trans_lt
      (increase 35 13 6 n (by decide) (by omega) h6)
  · intro h'
    simpa only [one_mul] using
      (Nat.mul_le_mul_left 3 (decrease 7 n k (by decide) h' hn)).trans_lt
        (increase 3 1 7 n (by decide) (by omega) h7)

theorem half {α : Type} [DecidableEq α] (k : ℕ) (hk : 3 ≤ k)
    (U V : Finset α) (E : α → Finset ℕ)
    (hs : ∀ x ∈ U ∪ V, E x ⊆ Ico 1 k ∧ ∀ i ∈ E x, i+1 ∉ E x)
    (hc : ∀ S : Finset ℕ, S ⊆ Ico 1 k → (∀ i ∈ S, i+1 ∉ S) →
      (U.filter fun x => S ⊆ E x).card = catalan (k-S.card) ∧
      (V.filter fun x => S ⊆ E x).card = catalan (k-1-S.card)) (X : Finset ℕ) :
    2 * (V.filter fun x => E x = X).card ≤ (U.filter fun x => E x = X).card := by
  have hb : ∀ h, 0 ≤ gap 1 2 3 h := by
    intro h
    by_cases h' : h ≤ 3
    · interval_cases h <;> decide
    · rw [gap, above (by omega), above (by omega)]
      simp
  simpa only [one_mul] using
    bound_of_gap k (by omega) U V E hs hc X 1 2 (gap_further 1 2 3 (by decide) hb k hk)

end OMA.P_mo_114646.Walk

namespace OMA.P_mo_114646.Proper

/- Proper sets of ears, following the crossing compression of Leader and Tan,
   arXiv 2610.39116, Lemma 8. The noncrossing case uses the walk recurrence
   and a direct trace exchange inspired by Borg, arXiv 1402.3969. -/

open Finset
open OMA.P_mo_114646.Walk

theorem walk_pos (n h : ℕ) : 0 ≤ walks n h := by
  induction n generalizing h with
  | zero => simp [walks]; split <;> omega
  | succ n ih =>
    rw [walks, step]
    exact add_nonneg (ih _) (by split; exact le_rfl; exact ih _)

/-- The coefficients for p unrestricted pairs and q pairs prohibiting a given ear. -/
def row (p : ℕ) : ℕ → ℕ → ℤ
  | 0, h => walks (2 * p) (2 * h)
  | q + 1, 0 => row p q 1
  | q + 1, h + 1 => row p q h + row p q (h+1) + row p q (h+2)

lemma row0 (p q : ℕ) : row p (q+1) 0 = row p q 1 := by rw [row]

lemma rowS (p q h : ℕ) :
    row p (q+1) (h+1) = row p q h + row p q (h+1) + row p q (h+2) := by rw [row]

lemma row_nonneg (p q h : ℕ) : 0 ≤ row p q h := by
  induction q generalizing h with
  | zero => exact walk_pos _ _
  | succ q ih =>
    cases h with
    | zero => exact ih 1
    | succ h =>
      rw [row]
      exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)

lemma row_step (p q h : ℕ) :
    row (p+1) q h = row p q h + row p (q+1) h := by
  induction q generalizing h with
  | zero =>
    cases h with
    | zero =>
      rw [row, row, row, row, show 2 * (p+1) = 2*p+1+1 by omega,
        walks, walks]
      simp [step, add_comm]
    | succ h =>
      rw [row, row, row, row, row, row, show 2 * (p+1) = 2*p+1+1 by omega, walks, walks,
        show 2 * (h+1) = 2*h+1+1 by omega, show 2*(h+2) = 2*h+1+1+1+1 by omega]
      simp only [step, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, show 2*h+2=2*h+1+1 by omega]
      omega
  | succ q ih =>
    cases h with
    | zero => rw [row0 (p+1), row0 p q, row0 p (q+1), ih]
    | succ h =>
      rw [rowS (p+1), rowS p q, rowS p (q+1), ih, ih, ih]
      omega

lemma row_extra (p q : ℕ) (hq : 1 ≤ q) (hp : q ≤ p) :
    2 * row p q 0 ≤ row p q 1 ∧ row p q 0 ≤ row p q 2 := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases h : q ≤ p
    · have hh := ih q hq h
      have h2 := row_nonneg p q 2
      have h3 := row_nonneg p q 3
      rw [row_step, row_step p q 1, row_step p q 2, row0 p q, rowS p q 0, rowS p q 1]
      norm_num only
      omega
    · obtain rfl : q = p+1 := by omega
      have h1 := row_nonneg p p 1
      have h2 := row_nonneg p p 2
      have h3 := row_nonneg p p 3
      have h4 := row_nonneg p p 4
      rw [row_step, row_step p (p+1) 1, row_step p (p+1) 2]
      simp only [row0 p (p+1), rowS p (p+1), row0 p p, rowS p p]
      norm_num only
      omega

variable {α : Type}

abbrev sep (W : Finset ℕ) : Prop := ∀ i ∈ W, i+1 ∉ W

def law (n : ℕ) (U : Finset α) (E : α → Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ range (n-1) →
    (U.filter fun a => S ⊆ E a).card =
      if (∀ i ∈ S, i+1 ∉ S) then catalan (n-2-S.card) else 0

def cross (E : α → Finset ℕ) (W : Finset ℕ) (F G : Finset α) : Prop :=
  ∀ a ∈ F, ∀ b ∈ G, ∃ i ∈ W, i ∈ E a ∧ i ∈ E b

theorem cross.swap {E : α → Finset ℕ} {W : Finset ℕ} {F G : Finset α}
    (h : cross E W F G) : cross E W G F := by
  intro b hb a ha
  obtain ⟨i, hi, hia, hib⟩ := h a ha b hb
  exact ⟨i, hi, hib, hia⟩

def tube (U : Finset α) (E : α → Finset ℕ) (X Y : Finset ℕ) : Finset α :=
  U.filter fun a => X ⊆ E a ∧ ∀ i ∈ Y, i ∉ E a

def tr (W : Finset ℕ) (E : α → Finset ℕ) (a : α) : Finset ℕ :=
  W ∩ E a

def cell (U : Finset α) (E : α → Finset ℕ) (W X : Finset ℕ) : Finset α :=
  U.filter fun a => tr W E a = X

theorem tr_sub (W : Finset ℕ) (E : α → Finset ℕ) (a : α) : tr W E a ⊆ W :=
  inter_subset_left

theorem mem_tr {W : Finset ℕ} {E : α → Finset ℕ} {a : α} {i : ℕ} :
    i ∈ tr W E a ↔ i ∈ W ∧ i ∈ E a := mem_inter

theorem mem_cell {U : Finset α} {E : α → Finset ℕ} {W X : Finset ℕ} {a : α} :
    a ∈ cell U E W X ↔ a ∈ U ∧ tr W E a = X := mem_filter

theorem tr_change {W X : Finset ℕ} {E : α → Finset ℕ} {a : α} (hx : X ⊆ W) :
    tr W E a = X ↔ X ⊆ E a ∧ ∀ i ∈ W \ X, i ∉ E a := by
  simp only [Finset.ext_iff, mem_tr, subset_iff, mem_sdiff] at hx ⊢
  grind

theorem tube_nil (U : Finset α) (E : α → Finset ℕ) (X : Finset ℕ) :
    tube U E X ∅ = U.filter (fun a => X ⊆ E a) := by
  simp [tube]

theorem tube_split (U : Finset α) (E : α → Finset ℕ) (X Y : Finset ℕ) (i : ℕ) :
    (tube U E X (insert i Y)).card + (tube U E (insert i X) Y).card =
      (tube U E X Y).card := by
  have e₀ : tube U E X (insert i Y) = (tube U E X Y).filter (fun a => i ∉ E a) := by
    ext a
    simp only [tube, mem_filter, forall_mem_insert]
    tauto
  have e₁ : tube U E (insert i X) Y = (tube U E X Y).filter (fun a => i ∈ E a) := by
    ext a
    simp only [tube, mem_filter, insert_subset_iff]
    tauto
  rw [e₀, e₁, add_comm]
  exact card_filter_add_card_filter_not _

theorem tube_eq (U : Finset α) (E : α → Finset ℕ) (X Z Y : Finset ℕ)
    (hh : ∀ T ⊆ Y, (U.filter (fun a => X ∪ T ⊆ E a)).card =
                      (U.filter (fun a => Z ∪ T ⊆ E a)).card) :
    (tube U E X Y).card = (tube U E Z Y).card := by
  induction Y using Finset.induction_on generalizing X Z with
  | empty => simpa [tube_nil] using hh ∅ (empty_subset _)
  | @insert i Y hi ih =>
    have c := ih X Z (fun T ht => hh T (ht.trans (subset_insert _ _)))
    have d := ih (insert i X) (insert i Z) (by
      intro T ht
      simpa only [insert_union, union_insert] using hh (insert i T) (insert_subset_insert i ht))
    have u := tube_split U E X Y i
    have v := tube_split U E Z Y i
    omega

variable {n : ℕ} {U F G : Finset α} {E : α → Finset ℕ} {W R X : Finset ℕ} {i j : ℕ}

theorem law_sep (h : law n U E) (hX : X ⊆ range (n-1))
    {a : α} (ha : a ∈ U) (hx : X ⊆ E a) : sep X := by
  have hp := card_pos.mpr (show (U.filter (fun b => X ⊆ E b)).Nonempty from
    ⟨a, mem_filter.mpr ⟨ha,hx⟩⟩)
  rw [h X hX] at hp
  split at hp
  · assumption
  · omega

theorem sep_size (hs : sep W) (hw : W ⊆ range (n-1)) : 2*W.card ≤ n := by
  have he : Disjoint W (W.image Nat.succ) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨b,hbb,rfl⟩ := mem_image.mp hb
    exact hs b hbb ha
  have hh : W ∪ W.image Nat.succ ⊆ range n := by
    intro a ha
    rw [mem_range]
    rcases mem_union.mp ha with h | h
    · have := mem_range.mp (hw h)
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := mem_range.mp (hw hb)
      omega
  have hc := card_le_card hh
  rw [card_union_of_disjoint he, card_image_of_injective _ Nat.succ_injective, card_range] at hc
  omega

lemma sep_mono {Y : Finset ℕ} (hs : sep W) (hy : Y ⊆ W) : sep Y :=
  fun i hi hi' => hs i (hy hi) (hy hi')

/- Count triangulations requiring every ear in X and avoiding every ear in Y
   when the two sets are disjoint and their union is noncrossing. -/
lemma tube_count (hn : 5 ≤ n) (h : law n U E) (hs : sep W) (hw : W ⊆ range (n-1))
    (X Y : Finset ℕ) (hx : X ⊆ W) (hy : Y ⊆ W) (hd : Disjoint X Y) :
    ((tube U E X Y).card : ℤ) = row (n-2-X.card-Y.card) Y.card 0 := by
  induction Y using Finset.induction_on generalizing X with
  | empty =>
    rw [tube_nil, h _ (hx.trans hw), if_pos (sep_mono hs hx), card_empty, Nat.sub_zero, row,
      Nat.mul_zero, return_count]
  | @insert i Y hi ih =>
    obtain ⟨hix,hd'⟩ := disjoint_insert_right.mp hd
    obtain ⟨hiw,hy'⟩ := insert_subset_iff.mp hy
    have hdi : Disjoint (insert i X) Y := disjoint_insert_left.mpr ⟨hi,hd'⟩
    have h1 := ih X hx hy' hd'
    have h2 := ih (insert i X) (insert_subset_iff.mpr ⟨hiw,hx⟩) hy' hdi
    have hc := card_le_card (union_subset (insert_subset_iff.mpr ⟨hiw,hx⟩) hy')
    rw [card_union_of_disjoint hdi, card_insert_of_notMem hix] at hc
    have hs' := sep_size hs hw
    rw [card_insert_of_notMem hix, show n-2-(X.card+1)-Y.card = n-2-X.card-(Y.card+1) by omega] at h2
    rw [show n-2-X.card-Y.card = n-2-X.card-(Y.card+1)+1 by omega, row_step] at h1
    have ht := tube_split U E X Y i
    rw [card_insert_of_notMem hi]
    omega

lemma cell_count (hn : 5 ≤ n) (h : law n U E) (hs : sep W) (hw : W ⊆ range (n-1))
    (hx : X ⊆ W) :
    ((cell U E W X).card : ℤ) = row (n-2-W.card) (W.card-X.card) 0 := by
  have hl := card_le_card hx
  have e : cell U E W X = tube U E X (W \ X) := by
    ext a
    rw [mem_cell, tube, mem_filter, tr_change hx]
  rw [e, tube_count hn h hs hw X _ hx sdiff_subset (disjoint_left.mpr (by grind)),
      card_sdiff_of_subset hx, show n-2-X.card-(W.card-X.card)= n-2-W.card by omega]

lemma cell_double (hn : 5 ≤ n) (h : law n U E) (hs : sep W) (hw : W ⊆ range (n-1))
    (hx : X ⊆ W) (hi : i ∈ X) (hl : 2 ≤ X.card) (hr : X.card < W.card) :
    2 * (cell U E W X).card ≤ (cell U E W (X.erase i)).card := by
  have hw' := sep_size hs hw
  have hq := row_extra (n-2-W.card) (W.card-X.card) (by omega) (by omega)
  have he := cell_count hn h hs hw ((erase_subset i X).trans hx)
  rw [card_erase_of_mem hi, show W.card-(X.card-1)=W.card-X.card+1 by omega, row] at he
  have := cell_count hn h hs hw hx
  omega

lemma cat_large (a : ℕ) : 0 < catalan a := by
  have hh := succ_mul_catalan_eq_centralBinom a
  rw [Nat.centralBinom_eq_two_mul_choose] at hh
  by_contra! h
  rw [show catalan a = 0 by omega, mul_zero] at hh
  exact (Nat.choose_pos (show a ≤ 2*a by omega)).ne hh

lemma cat_step (p : ℕ) (hp : 1 ≤ p) : 2 * catalan p ≤ catalan (p+1) := by
  obtain ⟨p,rfl⟩ : ∃ k, p=k+1 := ⟨p-1, by omega⟩
  have hA := row_step p 0 0
  have hB := row_step p 0 1
  have hC := row_step (p+1) 0 0
  have hD := row_nonneg p 0 1
  have hE := row_nonneg p 0 2
  rw [row0 p 0] at hA
  rw [rowS p 0 0] at hB
  norm_num only at hB
  rw [row0 (p+1) 0] at hC
  have e (k : ℕ) : row k 0 0 = catalan k := by rw [row, Nat.mul_zero, return_count]
  rw [e] at hA
  rw [e, e] at hC
  omega

lemma cat_telescope (p k : ℕ) (hp : 1 ≤ p) : (k+1) * catalan p ≤ catalan (p+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := cat_step (p+k) (by omega)
    rw [Nat.succ_mul, show p+k.succ=p+k+1 by omega]
    have hh : catalan p ≤ (k+1)*catalan p := Nat.le_mul_of_pos_left _ (by omega)
    omega

def side (U : Finset α) (E : α → Finset ℕ) (i j : ℕ) : Finset α :=
  U.filter fun a => i ∈ E a ∧ j ∉ E a

def free (R : Finset ℕ) (i : ℕ) : Prop :=
  ∀ k ∈ R, k ≠ i ∧ k+1 ≠ i ∧ i+1 ≠ k

theorem free_sep (h : free R i) (hx : X ⊆ R) : sep (insert i X) ↔ sep X := by
  refine ⟨fun h => sep_mono h (subset_insert _ _), ?_⟩
  intro hX k hk hk'
  rcases mem_insert.mp hk with rfl|hk
  · have ht := mem_of_mem_insert_of_ne hk' (by omega)
    exact (h _ (hx ht)).2.2 rfl
  · rcases mem_insert.mp hk' with e|hk'
    · exact (h _ (hx hk)).2.1 e
    · exact hX k hk hk'

theorem hit_eq (h : law n U E) (hr : R ⊆ range (n-1)) (hi : i ∈ range (n-1))
    (hj : j ∈ range (n-1)) (fi : free R i) (fj : free R j) (hx : X ⊆ R) :
    (U.filter (fun a => i ∈ E a ∧ tr R E a = X)).card =
    (U.filter (fun a => j ∈ E a ∧ tr R E a = X)).card := by
  have hf (k : ℕ) :
      U.filter (fun a => k ∈ E a ∧ tr R E a = X) = tube U E (insert k X) (R \ X) := by
    ext a
    simp only [mem_filter, tube, tr_change hx, insert_subset_iff]
    tauto
  rw [hf, hf]
  refine tube_eq U E _ _ _ ?_
  intro T ht
  have he := union_subset hx (ht.trans sdiff_subset)
  have hni : i ∉ X ∪ T := fun hx' => (fi _ (he hx')).1 rfl
  have hnj : j ∉ X ∪ T := fun hx' => (fj _ (he hx')).1 rfl
  rw [insert_union, insert_union, h _ (insert_subset_iff.mpr ⟨hi,he.trans hr⟩),
    h _ (insert_subset_iff.mpr ⟨hj,he.trans hr⟩), card_insert_of_notMem hni,
    card_insert_of_notMem hnj]
  by_cases hh : sep (X ∪ T)
  · rw [if_pos ((free_sep fi he).mpr hh), if_pos ((free_sep fj he).mpr hh)]
  · rw [if_neg (mt (free_sep fi he).mp hh), if_neg (mt (free_sep fj he).mp hh)]

theorem side_eq (h : law n U E) (hr : R ⊆ range (n-1)) (hi : i ∈ range (n-1))
    (hj : j ∈ range (n-1)) (fi : free R i) (fj : free R j) (X : Finset ℕ) :
    ((side U E i j).filter (fun a => tr R E a = X)).card =
    ((side U E j i).filter (fun a => tr R E a = X)).card := by
  by_cases hx : X ⊆ R
  · have aux (k l : ℕ) :
        ((side U E k l).filter (fun a => tr R E a = X)).card +
        (U.filter (fun a => k ∈ E a ∧ l ∈ E a ∧ tr R E a = X)).card =
        (U.filter (fun a => k ∈ E a ∧ tr R E a = X)).card := by
      let B := U.filter (fun a => k ∈ E a ∧ tr R E a = X)
      have e₀ : (side U E k l).filter (fun a => tr R E a = X) =
          B.filter (fun a => l ∉ E a) := by
        ext a
        simp only [side, mem_filter, B]
        tauto
      have e₁ : U.filter (fun a => k ∈ E a ∧ l ∈ E a ∧ tr R E a = X) =
          B.filter (fun a => l ∈ E a) := by
        ext a
        simp only [mem_filter, B]
        tauto
      rw [e₀, e₁, add_comm]
      exact card_filter_add_card_filter_not _
    have hi' := aux i j
    have hj' := aux j i
    rw [hit_eq h hr hi hj fi fj hx] at hi'
    rw [show (U.filter (fun a => j ∈ E a ∧ i ∈ E a ∧ tr R E a = X)) =
        U.filter (fun a => i ∈ E a ∧ j ∈ E a ∧ tr R E a = X) from by
      ext a; simp only [mem_filter]; tauto] at hj'
    omega
  · have aux (a : α) : tr R E a ≠ X := by
      intro he
      apply hx
      rw [← he]
      exact tr_sub _ _ _
    simp [aux]

theorem collect_eq [DecidableEq α] {B L : Finset α} (p : α → Finset ℕ)
    (h : ∀ X, (B.filter (fun a => p a = X)).card = (L.filter (fun a => p a = X)).card)
    (D : Finset (Finset ℕ)) :
    (B.filter (fun a => p a ∈ D)).card = (L.filter (fun a => p a ∈ D)).card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert X D hx ih =>
    have c (A : Finset α) :
        (A.filter (fun a => p a ∈ insert X D)).card =
        (A.filter (fun a => p a = X)).card + (A.filter (fun a => p a ∈ D)).card := by
      have e : (A.filter (fun a => p a ∈ insert X D)) =
          A.filter (fun a => p a = X) ∪ A.filter (fun a => p a ∈ D) := by
        ext a
        simp only [mem_filter, mem_insert, mem_union]
        tauto
      rw [e, card_union_of_disjoint]
      rw [disjoint_left]
      intro a ha hb
      exact hx ((mem_filter.mp ha).2 ▸ (mem_filter.mp hb).2)
    rw [c B, c L, h, ih]

def alone (E : α → Finset ℕ) (W : Finset ℕ) (i : ℕ) (a b : α) : Prop :=
  ∀ k ∈ W, k ∈ E a → k ∈ E b → k = i

lemma alone.swap {a b : α} (h : alone E W i a b) : alone E W i b a :=
  fun k hk h₁ h₂ => h k hk h₂ h₁

lemma alone.hit {a b : α} (hfg : cross E W F G) (ha : a ∈ F) (hb : b ∈ G)
    (h : alone E W i a b) : i ∈ E a ∧ i ∈ E b := by
  obtain ⟨k,hk,h₁,h₂⟩ := hfg a ha b hb
  obtain rfl := h k hk h₁ h₂
  exact ⟨h₁,h₂⟩

def through (F : Finset α) (E : α → Finset ℕ) (i : ℕ) : Finset α :=
  F.filter fun a => i ∈ E a

def moves (E : α → Finset ℕ) (W : Finset ℕ) (i j : ℕ) (F G : Finset α) (a : α) : Prop :=
  a ∈ F ∧ j ∉ E a ∧ ∃ b ∈ G, j ∉ E b ∧ alone E W i a b

def carry (E : α → Finset ℕ) (W : Finset ℕ) (i j : ℕ) (F G A : Finset α) : Prop :=
  ∀ x ∈ A, ∃ a ∈ F, (∀ k ∈ W, k ∈ E a → k ≠ i → k ∈ E x) ∧
    (i ∈ E a → i ∈ E x ∨ (j ∈ E x ∧ j ∉ E a)) ∧ (moves E W i j F G a → j ∈ E x)

def usable (U : Finset α) (E : α → Finset ℕ) (W R : Finset ℕ) (i j : ℕ) : Prop :=
  ∀ a ∈ U, i ∈ E a → j ∉ E a → ∀ k ∈ W, k ∈ E a → k ≠ i → k ∈ R

/- Shift all members that share only i with some opposite member missing j.
   Exchange whole strata of equal cardinalities. The same construction handles
   crossing and noncrossing pairs of coordinates. -/
theorem move_one [DecidableEq α] (h : law n U E) (hr : R ⊆ W) (hw : W ⊆ range (n-1))
    (hi : i ∈ W) (hj : j ∈ W) (fi : free R i) (fj : free R j)
    (hr' : usable U E W R i j) (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) :
    ∃ A ⊆ U, F.card ≤ A.card ∧ through A E i ⊆ through F E i ∧
      (∀ a, moves E W i j F G a → a ∉ through A E i) ∧ carry E W i j F G A := by
  classical
  let B := F.filter (moves E W i j F G)
  let D := B.image (tr R E)
  let L := (side U E j i).filter (fun x => tr R E x ∈ D)
  have hm {a} : a ∈ B ↔ moves E W i j F G a := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.1,h⟩⟩
  have hb {a} (ha : a ∈ B) : i ∈ E a := by
    obtain ⟨haf,_,b,hbg,_,hab⟩ := hm.mp ha
    exact (hab.hit hfg haf hbg).1
  have hL {x} (hx : x ∈ L) : x ∈ U ∧ j ∈ E x ∧ i ∉ E x ∧
      ∃ a ∈ B, tr R E a = tr R E x := by
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    obtain ⟨hu,hj',hi'⟩ := mem_filter.mp hs
    exact ⟨hu,hj',hi',mem_image.mp ht⟩
  have dis : Disjoint F L := by
    rw [disjoint_left]
    intro x hxf hxl
    obtain ⟨_,_,hix,a,ha,he⟩ := hL hxl
    obtain ⟨haf,hja,b,hbg,hjb,hab⟩ := hm.mp ha
    obtain ⟨k,hk,hkx,hkb⟩ := hfg x hxf b hbg
    have hki : k ≠ i := by rintro rfl; exact hix hkx
    have hkr := hr' b (hg hbg) (hab.hit hfg haf hbg).2 hjb k hk hkb hki
    have hka : k ∈ tr R E a := he.symm ▸ mem_tr.mpr ⟨hkr,hkx⟩
    exact hki (hab k hk (mem_tr.mp hka).2 hkb)
  have hcard : B.card ≤ L.card := by
    unfold L
    rw [← collect_eq _ (side_eq h (hr.trans hw) (hw hi) (hw hj) fi fj) D]
    apply card_le_card
    intro a ha
    have ha' := hm.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf ha'.1,hb ha,ha'.2.1⟩,mem_image_of_mem _ ha⟩
  refine ⟨(F \ B) ∪ L, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (sdiff_subset.trans hf) (fun _ hx => (hL hx).1)
  · rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset dis),
        card_sdiff_of_subset (show B ⊆ F from filter_subset _ _)]
    omega
  · intro x hx
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with hk | hl
    · exact mem_filter.mpr ⟨(mem_sdiff.mp hk).1,hix⟩
    · exact False.elim ((hL hl).2.2.1 hix)
  · intro a ha ht
    obtain ⟨ha',hi'⟩ := mem_filter.mp ht
    rcases mem_union.mp ha' with hk | hl
    · exact (mem_sdiff.mp hk).2 (hm.mpr ha)
    · exact (hL hl).2.2.1 hi'
  · intro x hx
    rcases mem_union.mp hx with hk | hl
    · obtain ⟨hx',hxb⟩ := mem_sdiff.mp hk
      exact ⟨x,hx',fun _ _ h _ => h,fun h => Or.inl h,fun hm' => False.elim (hxb (hm.mpr hm'))⟩
    · obtain ⟨_,hjx,_,a,ha,he⟩ := hL hl
      have ha' := hm.mp ha
      refine ⟨a,ha'.1,?_,fun _ => Or.inr ⟨hjx,ha'.2.1⟩,fun _ => hjx⟩
      intro k hk hka hki
      have hkr := hr' a (hf ha'.1) (hb ha) ha'.2.1 k hk hka hki
      have h' : k ∈ tr R E a := mem_tr.mpr ⟨hkr,hka⟩
      rw [he] at h'
      exact (mem_tr.mp h').2

lemma carried {A B : Finset α} (hj : j ∈ W) (hj' : j ≠ i)
    (hfg : cross E W F G) (hA : carry E W i j F G A) (hB : carry E W i j G F B)
    (erase : Prop) (hred : erase → ∀ a ∈ F, ∀ b ∈ G, alone E W i a b → j ∉ E a ∧ j ∉ E b)
    [Decidable erase] :
    cross E (if erase then W.erase i else W) A B := by
  intro x hx y hy
  obtain ⟨a,ha,pa,ra,qa⟩ := hA x hx
  obtain ⟨b,hb,pb,rb,qb⟩ := hB y hy
  have ok (k : ℕ) (hk : k ∈ W) (he : k ≠ i) : k ∈ (if erase then W.erase i else W) := by
    split
    · exact mem_erase.mpr ⟨he,hk⟩
    · exact hk
  by_cases ht : alone E W i a b
  · obtain ⟨k,hk,hka,hkb⟩ := hfg a ha b hb
    obtain rfl := ht k hk hka hkb
    by_cases hh : j ∉ E a ∧ j ∉ E b
    · exact ⟨j,ok _ hj hj',qa ⟨ha,hh.1,b,hb,hh.2,ht⟩,qb ⟨hb,hh.2,a,ha,hh.1,ht.swap⟩⟩
    · have he : ¬erase := fun he => hh (hred he a ha b hb ht)
      rw [if_neg he]
      rcases ra hka with hi | ⟨hji,hno⟩
      · rcases rb hkb with hi' | ⟨hji',hno⟩
        · exact ⟨k,hk,hi,hi'⟩
        · have hja : j ∈ E a := by by_contra h; exact hh ⟨h,hno⟩
          exact ⟨j,hj,pa _ hj hja hj',hji'⟩
      · have hjb : j ∈ E b := by by_contra h; exact hh ⟨hno,h⟩
        exact ⟨j,hj,hji,pb _ hj hjb hj'⟩
  · unfold alone at ht
    push Not at ht
    obtain ⟨k,hk,hka,hkb,hki⟩ := ht
    exact ⟨k,ok _ hk hki,pa k hk hka hki,pb k hk hkb hki⟩

lemma law_trace (h : law n U E) (hw : W ⊆ range (n-1)) {a : α} (ha : a ∈ U) :
    sep (tr W E a) :=
  law_sep h ((tr_sub _ _ _).trans hw) ha inter_subset_right

/-- Eliminate a crossing pair by shifting towards a free end of the path. -/
lemma adjacent [DecidableEq α] (h : law n U E) (hw : W ⊆ range (n-1)) (hs : ¬sep W)
    (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) :
    ∃ i ∈ W, ∃ A ⊆ U, ∃ B ⊆ U, cross E (W.erase i) A B ∧ F.card * G.card ≤ A.card * B.card := by
  let C := W.filter (fun k => k+1 ∈ W)
  have he : C.Nonempty := by
    unfold sep at hs
    push Not at hs
    obtain ⟨k,hk,hk'⟩ := hs
    exact ⟨k,mem_filter.mpr ⟨hk,hk'⟩⟩
  let a := C.min' he
  obtain ⟨ha,hb⟩ := mem_filter.mp (show a ∈ C from min'_mem C he)
  have hp (k : ℕ) (hk : k ∈ W) : k+1 ≠ a := by
    intro e
    have hm : a ≤ k := min'_le C k (mem_filter.mpr ⟨hk,e.symm ▸ ha⟩)
    omega
  let R := W.filter fun k => k ≠ a ∧ k ≠ a+1 ∧ k ≠ a+2
  have hr : R ⊆ W := filter_subset _ _
  have fa : free R a := by
    intro k hk
    obtain ⟨hw',h₁,h₂,h₃⟩ := mem_filter.mp hk
    exact ⟨h₁,hp k hw',Ne.symm h₂⟩
  have fb : free R (a+1) := by
    intro k hk
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hk
    exact ⟨h₂,by omega,by omega⟩
  have hu : usable U E W R (a+1) a := by
    intro x hx hb' ha' k hk hkx hne
    refine mem_filter.mpr ⟨hk, ?_, hne, ?_⟩
    · rintro rfl
      exact ha' hkx
    · intro e
      apply law_trace h hw hx (a+1) (mem_tr.mpr ⟨hb,hb'⟩)
      rw [show a+1+1 = k by omega]
      exact mem_tr.mpr ⟨hk,hkx⟩
  obtain ⟨A,hA,hf',_,_,ca⟩ := move_one h hr hw hb ha fb fa hu hf hg hfg
  obtain ⟨B,hB,hg',_,_,cb⟩ := move_one h hr hw hb ha fb fa hu hg hf hfg.swap
  refine ⟨a+1,hb,A,hA,B,hB,?_,Nat.mul_le_mul hf' hg'⟩
  have hb' {x : α} (hx : x ∈ U) (hx' : a+1 ∈ E x) (hx'' : a ∈ E x) : False :=
    law_trace h hw hx a (mem_tr.mpr ⟨ha,hx''⟩) (mem_tr.mpr ⟨hb,hx'⟩)
  exact carried ha (by omega) hfg ca cb True (fun _ x hx y hy he =>
    ⟨hb' (hf hx) (he.hit hfg hx hy).1,hb' (hg hy) (he.hit hfg hx hy).2⟩)

def optimal (U : Finset α) (E : α → Finset ℕ) (W : Finset ℕ) (F G : Finset α) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, cross E W A B → A.card * B.card ≤ F.card * G.card

lemma optimal.swap (ho : optimal U E W F G) : optimal U E W G F := by
  intro A ha B hb hab
  rw [Nat.mul_comm, Nat.mul_comm G.card]
  exact ho B hb A ha hab.swap

def avoids (E : α → Finset ℕ) (W : Finset ℕ) (i : ℕ) (F G : Finset α) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, cross E W A B → F.card * G.card ≤ A.card * B.card →
    (through F E i).card + (through G E i).card ≤ (through A E i).card + (through B E i).card

theorem extremal (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) (i : ℕ) :
    ∃ A ⊆ U, ∃ B ⊆ U, cross E W A B ∧ optimal U E W A B ∧ avoids (U:=U) E W i A B ∧
      F.card * G.card ≤ A.card * B.card := by
  classical
  let Q := (U.powerset ×ˢ U.powerset).filter fun p => cross E W p.1 p.2
  let m : Finset α × Finset α → ℕ := fun p => p.1.card * p.2.card
  let t : Finset α × Finset α → ℕ := fun p => (through p.1 E i).card + (through p.2 E i).card
  have hq (A B : Finset α) : (A,B) ∈ Q ↔ A ⊆ U ∧ B ⊆ U ∧ cross E W A B := by
    simp only [Q, mem_filter, mem_product, mem_powerset, and_assoc]
  have hp := (hq F G).mpr ⟨hf,hg,hfg⟩
  obtain ⟨p,hp',hm⟩ := exists_max_image Q m ⟨_,hp⟩
  obtain ⟨⟨A,B⟩,hab,ht⟩ := exists_min_image (Q.filter (fun q => m p ≤ m q)) t
    ⟨p,mem_filter.mpr ⟨hp',le_rfl⟩⟩
  obtain ⟨hab',hle⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,hc⟩ := (hq _ _).mp hab'
  refine ⟨A,ha,B,hb,hc,?_,?_,(hm _ hp).trans hle⟩
  · intro X hx Y hy hxy
    exact (hm _ ((hq X Y).mpr ⟨hx,hy,hxy⟩)).trans hle
  · intro X hx Y hy hxy hle'
    exact ht (X,Y) (mem_filter.mpr ⟨(hq X Y).mpr ⟨hx,hy,hxy⟩,hle.trans hle'⟩)

def fullAt (E : α → Finset ℕ) (W : Finset ℕ) (i : ℕ) (F G : Finset α) : Prop :=
  ∀ a ∈ F, ∀ b ∈ G, alone E W i a b → ∀ j ∈ W, j ∈ E a ∨ j ∈ E b

lemma fullAt.swap (h : fullAt E W i F G) : fullAt E W i G F :=
  fun b hb a ha he j hj => (h a ha b hb he.swap j hj).symm

/- In the noncrossing case choose an optimal pair minimizing the total
   number of members containing i. Each pair meeting only at i must cover W. -/
lemma fullAt_of_avoids [DecidableEq α] (h : law n U E) (hw : W ⊆ range (n-1)) (hs : sep W)
    (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) (hi : i ∈ W)
    (ho : avoids (U:=U) E W i F G) : fullAt E W i F G := by
  intro a ha b hb he j hj
  by_contra! hmiss
  have hji : j ≠ i := by rintro rfl; exact hmiss.1 (he.hit hfg ha hb).1
  let R := (W.erase i).erase j
  have hr : R ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
  have fr (k : ℕ) (hk : k ∈ W) (hk' : k ∉ R) : free R k := by
    intro l hl
    exact ⟨fun e => hk' (e ▸ hl),fun e => hs l (hr hl) (e.symm ▸ hk),
      fun e => hs k hk (e.symm ▸ hr hl)⟩
  have fi := fr i hi (by simp [R])
  have fj := fr j hj (by simp [R])
  have hu : usable U E W R i j := by
    intro x _ _ hx k hk hek hki
    exact mem_erase.mpr ⟨by rintro rfl; exact hx hek,mem_erase.mpr ⟨hki,hk⟩⟩
  obtain ⟨A,hA,hf',hA',hA'',ca⟩ := move_one h hr hw hi hj fi fj hu hf hg hfg
  obtain ⟨B,hB,hg',hB',_,cb⟩ := move_one h hr hw hi hj fi fj hu hg hf hfg.swap
  have hx : cross E W A B := carried hj hji hfg ca cb False (fun h => False.elim h)
  have hl := ho A hA B hB hx (Nat.mul_le_mul hf' hg')
  have ha' : a ∉ through A E i := hA'' a ⟨ha,hmiss.1,b,hb,hmiss.2,he⟩
  have hfa : a ∈ through F E i := mem_filter.mpr ⟨ha,(he.hit hfg ha hb).1⟩
  have hlt := card_lt_card (show through A E i ⊂ through F E i from
    ⟨hA',fun h => ha' (h hfa)⟩)
  have := card_le_card hB'
  omega

lemma complete [DecidableEq α] (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) (ho : optimal U E W F G)
    (hg' : G.Nonempty) {x : α} (hx : x ∈ U)
    (hh : ∀ b ∈ G, ∃ k ∈ W, k ∈ E x ∧ k ∈ E b) : x ∈ F := by
  by_contra hn
  have hc : cross E W (insert x F) G := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact hh
    · exact hfg _ h
  have hi := ho _ (insert_subset_iff.mpr ⟨hx,hf⟩) _ hg hc
  rw [card_insert_of_notMem hn, Nat.succ_mul] at hi
  have := hg'.card_pos
  omega

lemma cells_in [DecidableEq α] (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) (ho : optimal U E W F G)
    (hg' : G.Nonempty) {a : α} (ha : a ∈ F) (hx : tr W E a ⊆ X) :
    cell U E W X ⊆ F := by
  intro x hx'
  obtain ⟨hu,he⟩ := mem_cell.mp hx'
  apply complete hf hg hfg ho hg' hu
  intro b hb
  obtain ⟨k,hk,hka,hkb⟩ := hfg a ha b hb
  have ht := hx (mem_tr.mpr ⟨hk,hka⟩)
  rw [← he] at ht
  exact ⟨k,hk,(mem_tr.mp ht).2,hkb⟩

lemma cell_disj {Y : Finset ℕ} (U : Finset α) (E : α → Finset ℕ) (W : Finset ℕ)
    (h : X ≠ Y) : Disjoint (cell U E W X) (cell U E W Y) := by
  rw [disjoint_left]
  intro a ha hb
  exact h ((mem_cell.mp ha).2.symm.trans (mem_cell.mp hb).2)

lemma top_cell (h : law n U E) (hw : W ⊆ range (n-1)) (hs : sep W) :
    (cell U E W W).card = catalan (n-2-W.card) := by
  have he : cell U E W W = U.filter fun a => W ⊆ E a := by
    ext a
    rw [mem_cell, mem_filter, tr_change (Subset.refl W)]
    simp
  rw [he, h W hw, if_pos hs]

lemma big_cell [DecidableEq α] (hn : 5 ≤ n) (h : law n U E) (hw : W ⊆ range (n-1)) (hs : sep W)
    (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G)
    (ho : optimal U E W F G) (hu : fullAt E W i F G) (hg' : G.Nonempty)
    {a : α} (ha : a ∈ F) (hi : i ∈ tr W E a) (hj : j ∈ W) (hj' : j ∉ tr W E a) :
    2 * (cell U E W (tr W E a)).card < F.card := by
  let X := tr W E a
  change i ∈ X at hi
  change j ∉ X at hj'
  let Y := insert j (X.erase i)
  have hx : X ⊆ W := tr_sub _ _ _
  have hy : Y ⊆ W := insert_subset_iff.mpr ⟨hj,(erase_subset _ _).trans hx⟩
  have hxy : X ≠ Y := fun e => hj' (e.symm ▸ mem_insert_self _ _)
  have hwx : W ≠ X := fun e => hj' (e ▸ hj)
  have hji : j ≠ i := fun e => hj' (e.symm ▸ hi)
  have hwy : W ≠ Y := by
    intro e
    have hi' : i ∈ Y := e ▸ hx hi
    simp [Y,hji.symm] at hi'
  have hc : (cell U E W X).card = (cell U E W Y).card := by
    have hca : Y.card = X.card := by
      have hj'' : j ∉ X.erase i := fun he => hj' (mem_erase.mp he).2
      have hp : 0 < X.card := card_pos.mpr ⟨i,hi⟩
      rw [show Y = insert j (X.erase i) by rfl, card_insert_of_notMem hj'', card_erase_of_mem hi]
      omega
    have h1 := cell_count hn h hs hw hx
    have h2 := cell_count hn h hs hw hy
    rw [hca] at h2
    omega
  have hY : cell U E W Y ⊆ F := by
    intro y hey
    obtain ⟨hyu,hye⟩ := mem_cell.mp hey
    apply complete hf hg hfg ho hg' hyu
    intro b hb
    by_cases hq : alone E W i a b
    · have hja : j ∉ E a := fun e => hj' (mem_tr.mpr ⟨hj,e⟩)
      have hjb := (hu a ha b hb hq j hj).resolve_left hja
      have hjy : j ∈ tr W E y := hye.symm ▸ mem_insert_self _ _
      exact ⟨j,hj,(mem_tr.mp hjy).2,hjb⟩
    · unfold alone at hq
      push Not at hq
      obtain ⟨k,hk,hka,hkb,hki⟩ := hq
      have hky : k ∈ tr W E y := by
        rw [hye]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hki,mem_tr.mpr ⟨hk,hka⟩⟩)
      exact ⟨k,hk,(mem_tr.mp hky).2,hkb⟩
  have hA : cell U E W W ⊆ F := cells_in hf hg hfg ho hg' ha hx
  have hB : cell U E W X ⊆ F := cells_in hf hg hfg ho hg' ha (Subset.refl _)
  have hh := card_le_card (union_subset hA (union_subset hB hY))
  rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨cell_disj U E W hwx,cell_disj U E W hwy⟩),
    top_cell h hw hs,card_union_of_disjoint (cell_disj U E W hxy),← hc] at hh
  have hp := cat_large (n-2-W.card)
  change 2 * (cell U E W X).card < F.card
  omega

lemma star_hit (h : law n U E) (hi : i ∈ range (n-1)) :
    (through U E i).card = catalan (n-3) := by
  have hs : sep {i} := by simp [sep]
  have he := h {i} (singleton_subset_iff.mpr hi)
  rw [if_pos hs, card_singleton, show n-2-1 = n-3 by omega] at he
  simpa only [through, singleton_subset_iff] using he

lemma tiny_bound [DecidableEq α] (hn : 5 ≤ n) (h : law n U E) (hw : W ⊆ range (n-1)) (hs : sep W)
    (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G)
    (hu : fullAt E W i F G) (hg' : G.Nonempty) {a : α} (ha : a ∈ F)
    (hi : i ∈ tr W E a) (hl : (tr W E a).card < 2) :
    F.card * G.card ≤ catalan (n-3) ^ 2 := by
  have he : tr W E a = {i} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    rw [card_singleton]
    omega
  have hb : G ⊆ cell U E W W := by
    intro b hb
    have hp : alone E W i a b := by
      intro k hk hka _
      have ht : k ∈ tr W E a := mem_tr.mpr ⟨hk,hka⟩
      rwa [he,mem_singleton] at ht
    refine mem_cell.mpr ⟨hg hb, Subset.antisymm (tr_sub _ _ _) ?_⟩
    intro k hk
    refine mem_tr.mpr ⟨hk,?_⟩
    rcases hu a ha b hb hp k hk with hka | hkb
    · have ht : k ∈ tr W E a := mem_tr.mpr ⟨hk,hka⟩
      rw [he,mem_singleton] at ht
      rw [ht]
      exact (hp.hit hfg ha hb).2
    · exact hkb
  have hG := card_le_card hb
  rw [top_cell h hw hs] at hG
  have hF : F.card ≤ W.card * catalan (n-3) := by
    have he : F ⊆ W.biUnion (fun k => through U E k) := by
      intro x hx
      obtain ⟨b,hb⟩ := hg'
      obtain ⟨k,hk,hkx,_⟩ := hfg x hx b hb
      exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hf hx,hkx⟩⟩
    refine (card_le_card he).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl (g := fun _ => catalan (n-3)) (fun k hk => star_hit h (hw hk))]
    simp
  have hd := sep_size hs hw
  have hp : 0 < W.card := card_pos.mpr ⟨i,(mem_tr.mp hi).1⟩
  have hC := cat_telescope (n-2-W.card) (W.card-1) (by omega)
  rw [show W.card-1+1 = W.card by omega,
    show n-2-W.card+(W.card-1) = n-3 by omega] at hC
  refine (Nat.mul_le_mul hF hG).trans ?_
  rw [Nat.mul_comm W.card, Nat.mul_assoc, sq]
  exact Nat.mul_le_mul_left _ hC

lemma mate_fixed {a a' b : α} (hfg : cross E W F G) (hu : fullAt E W i F G)
    (ha : a ∈ F) (ha' : a' ∈ F) (hb : b ∈ G)
    (he : alone E W i a b) (he' : alone E W i a' b) :
    tr W E a = tr W E a' := by
  ext k
  simp only [mem_tr]
  have hi := (he.hit hfg ha hb).1
  have hi' := (he'.hit hfg ha' hb).1
  constructor
  · rintro ⟨hk,hka⟩
    refine ⟨hk,?_⟩
    rcases hu _ ha' _ hb he' k hk with hka'|hkb
    · exact hka'
    · rw [he k hk hka hkb]
      exact hi'
  · rintro ⟨hk,hka'⟩
    refine ⟨hk,?_⟩
    rcases hu _ ha _ hb he k hk with hka|hkb
    · exact hka
    · rw [he' k hk hka' hkb]
      exact hi

variable [DecidableEq α]

/- For a pair meeting only at i, remove a whole trace class on one side.
   This allows adding the opposite trace with i deleted on the other side. -/
lemma trade {a b : α} (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G)
    (ho : optimal U E W F G) (hu : fullAt E W i F G)
    (ha : a ∈ F) (hb : b ∈ G) (he : alone E W i a b) :
    (F.card - (cell U E W (tr W E a)).card) *
      (G.card + (cell U E W ((tr W E b).erase i)).card) ≤ F.card * G.card := by
  let A := cell U E W (tr W E a)
  let B := cell U E W ((tr W E b).erase i)
  have hd : Disjoint G B := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨k,hk,hka,hky⟩ := hfg a ha y hy
    have ht := mem_tr.mpr (show k ∈ W ∧ k ∈ E y from ⟨hk,hky⟩)
    rw [(mem_cell.mp hy').2,mem_erase,mem_tr] at ht
    exact ht.1 (he k hk hka ht.2.2)
  have hB : B ⊆ U := filter_subset _ _
  have hA : A ⊆ F := cells_in hf hg hfg ho ⟨b,hb⟩ ha (Subset.refl _)
  have hx : cross E W (F \ A) (G ∪ B) := by
    intro x hx y hy
    obtain ⟨hxf,hxa⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hy with hyg|hyb
    · exact hfg x hxf y hyg
    · have hn : ¬alone E W i x b := fun he' =>
        hxa (mem_cell.mpr ⟨hf hxf, mate_fixed hfg hu hxf ha hb he' he⟩)
      unfold alone at hn
      push Not at hn
      obtain ⟨k,hk,hkx,hkb,hki⟩ := hn
      have hky : k ∈ tr W E y := by
        rw [(mem_cell.mp hyb).2]
        exact mem_erase.mpr ⟨hki,mem_tr.mpr ⟨hk,hkb⟩⟩
      exact ⟨k,hk,hkx,(mem_tr.mp hky).2⟩
  have hx' := ho _ (sdiff_subset.trans hf) _ (union_subset hg hB) hx
  rw [card_sdiff_of_subset hA,card_union_of_disjoint hd] at hx'
  exact hx'

lemma trade_arith {f g x y z : ℕ} (hf : 2*x < f) (hy : 0 < y) (hz : 2*y ≤ z)
    (h : (f-x) * (g+z) ≤ f*g) : f*y < g*x := by
  have h1 : (f-x) * z ≤ x*g := by
    rw [Nat.mul_add] at h
    have he : (f-x)*g + x*g = f*g := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : x ≤ f)]
    omega
  have h2 := Nat.mul_lt_mul_of_pos_right (show f < (f-x)*2 by omega) hy
  rw [Nat.mul_assoc] at h2
  rw [Nat.mul_comm g x]
  exact h2.trans_le ((Nat.mul_le_mul_left _ hz).trans h1)

lemma improve {a b : α} (hn : 5 ≤ n) (h : law n U E) (hw : W ⊆ range (n-1))
    (hs : sep W) (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G)
    (ho : optimal U E W F G) (hu : fullAt E W i F G) (hi : i ∈ W)
    (ha : a ∈ F) (hb : b ∈ G) (he : alone E W i a b)
    (hla : 2 ≤ (tr W E a).card) (hlb : 2 ≤ (tr W E b).card) :
    F.card * (cell U E W (tr W E b)).card < G.card * (cell U E W (tr W E a)).card := by
  have hia := mem_tr.mpr (show i ∈ W ∧ i ∈ E a from ⟨hi,(he.hit hfg ha hb).1⟩)
  have hib := mem_tr.mpr (show i ∈ W ∧ i ∈ E b from ⟨hi,(he.hit hfg ha hb).2⟩)
  have hfa : (tr W E a).card < W.card := by
    apply card_lt_card
    refine ⟨tr_sub _ _ _, ?_⟩
    intro ha'
    have hl : tr W E b ⊆ {i} := by
      intro k hk
      exact mem_singleton.mpr (he k (mem_tr.mp hk).1 (mem_tr.mp (ha' (mem_tr.mp hk).1)).2
        (mem_tr.mp hk).2)
    have ht := card_le_card hl
    rw [card_singleton] at ht
    omega
  have hfb : (tr W E b).card < W.card := by
    apply card_lt_card
    refine ⟨tr_sub _ _ _, ?_⟩
    intro hb'
    have hl : tr W E a ⊆ {i} := by
      intro k hk
      exact mem_singleton.mpr (he k (mem_tr.mp hk).1 (mem_tr.mp hk).2
        (mem_tr.mp (hb' (mem_tr.mp hk).1)).2)
    have ht := card_le_card hl
    rw [card_singleton] at ht
    omega
  obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card hfa
  obtain ⟨hjw,hj'⟩ := mem_sdiff.mp hj
  refine trade_arith (big_cell hn h hw hs hf hg hfg ho hu ⟨b,hb⟩ ha hia hjw hj') ?_
    (cell_double hn h hs hw (tr_sub _ _ _) hib hlb hfb) (trade hf hg hfg ho hu ha hb he)
  exact card_pos.mpr ⟨b,mem_cell.mpr ⟨hg hb,rfl⟩⟩

lemma cell_case {a b : α} (hn : 5 ≤ n) (h : law n U E) (hw : W ⊆ range (n-1))
    (hs : sep W) (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G)
    (ho : optimal U E W F G) (hu : fullAt E W i F G) (hi : i ∈ W)
    (ha : a ∈ F) (hb : b ∈ G) (he : alone E W i a b) :
    F.card * G.card ≤ catalan (n-3) ^ 2 := by
  by_cases hla : 2 ≤ (tr W E a).card
  · by_cases hlb : 2 ≤ (tr W E b).card
    · have h₁ := improve hn h hw hs hf hg hfg ho hu hi ha hb he hla hlb
      have h₂ := improve hn h hw hs hg hf hfg.swap ho.swap hu.swap hi hb ha he.swap hlb hla
      exact False.elim ((lt_asymm h₁) h₂)
    · rw [Nat.mul_comm]
      exact tiny_bound hn h hw hs hg hf hfg.swap hu.swap ⟨a,ha⟩ hb
        (mem_tr.mpr ⟨hi,(he.hit hfg ha hb).2⟩) (by omega)
  · exact tiny_bound hn h hw hs hf hg hfg hu ⟨b,hb⟩ ha
      (mem_tr.mpr ⟨hi,(he.hit hfg ha hb).1⟩) (by omega)

theorem bound_aux (hn : 5 ≤ n) (h : law n U E) (hw : W ⊆ range (n-1))
    (hf : F ⊆ U) (hg : G ⊆ U) (hfg : cross E W F G) :
    F.card * G.card ≤ catalan (n-3) ^ 2 := by
  induction W using Finset.strongInductionOn generalizing F G with
  | _ W ih =>
    by_cases hW : W.Nonempty
    · by_cases hs : sep W
      · obtain ⟨i,hi⟩ := hW
        obtain ⟨A,ha,B,hb,hc,ho,ht,hm⟩ := extremal hf hg hfg i
        have hu := fullAt_of_avoids h hw hs ha hb hc hi ht
        apply hm.trans
        by_cases he : ∃ a ∈ A, ∃ b ∈ B, alone E W i a b
        · obtain ⟨a,ha',b,hb',he'⟩ := he
          exact cell_case hn h hw hs ha hb hc ho hu hi ha' hb' he'
        · refine ih (W.erase i) (erase_ssubset hi) ((erase_subset i W).trans hw) ha hb ?_
          intro a ha' b hb'
          have hn' : ¬alone E W i a b := fun ht' => he ⟨a,ha',b,hb',ht'⟩
          unfold alone at hn'
          push Not at hn'
          obtain ⟨j,hj,hja,hjb,hji⟩ := hn'
          exact ⟨j,mem_erase.mpr ⟨hji,hj⟩,hja,hjb⟩
      · obtain ⟨i,hi,A,ha,B,hb,hc,hm⟩ := adjacent h hw hs hf hg hfg
        exact hm.trans (ih (W.erase i) (erase_ssubset hi) ((erase_subset i W).trans hw) ha hb hc)
    · by_cases hF : F.Nonempty
      · obtain ⟨a,ha⟩ := hF
        have he : G = ∅ := eq_empty_of_forall_notMem (by
          intro b hb
          obtain ⟨i,hi,_⟩ := hfg a ha b hb
          exact hW ⟨i,hi⟩)
        simp [he]
      · simp [not_nonempty_iff_eq_empty.mp hF]

/-- The sharp cross bound on any path of n−1 consecutive ears. -/
theorem bound {α : Type} [DecidableEq α] (n : ℕ) (hn : 5 ≤ n)
    (U : Finset α) (E : α → Finset ℕ)
    (h : ∀ S : Finset ℕ, S ⊆ range (n-1) →
      (U.filter fun a => S ⊆ E a).card =
        if (∀ i ∈ S, i+1 ∉ S) then catalan (n-2-S.card) else 0)
    (F G : Finset α) (hf : F ⊆ U) (hg : G ⊆ U)
    (hfg : ∀ a ∈ F, ∀ b ∈ G, ∃ i ∈ range (n-1), i ∈ E a ∧ i ∈ E b) :
    F.card * G.card ≤ catalan (n-3) ^ 2 :=
  bound_aux hn h (Subset.refl _) hf hg hfg

end OMA.P_mo_114646.Proper

namespace OMA.P_mo_114646.Averaging

open Finset

def p (n : ℕ) : ℕ := if n ≤ 6 then 1 else if n ≤ 8 then 2 else 5
def q (n : ℕ) : ℕ := if n ≤ 6 then 2 else if n ≤ 8 then 5 else 14

def turn (n i : ℕ) : ℕ := if i+1 = n then 0 else i+1

theorem separated (n : ℕ) (S : Finset ℕ) (hr : S ⊆ range n)
    (hs : ∀ i ∈ S, i+1 ∉ S) (he : 0 ∈ S → n-1 ∉ S) :
    2*S.card ≤ n ∧ (2*S.card = n →
      (∀ i < n, i % 2 = 0 → i ∈ S) ∨ (∀ i < n, i % 2 = 1 → i ∈ S)) := by
  have hd : Disjoint S (S.image (turn n)) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    unfold turn at hi
    split at hi
    · exact he hi (by rwa [show n-1=j by omega])
    · exact hs j hj hi
  have hinj : Set.InjOn (turn n) (S : Set ℕ) := by
    intro i _ j _ h
    unfold turn at h
    split_ifs at h <;> omega
  have hr' : S ∪ S.image (turn n) ⊆ range n := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hr hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hj' := mem_range.mp (hr hj)
      rw [mem_range, turn]
      split <;> omega
  have hc : (S ∪ S.image (turn n)).card = 2*S.card := by
    rw [card_union_of_disjoint hd, card_image_of_injOn hinj, two_mul]
  constructor
  · simpa only [hc, card_range] using card_le_card hr'
  · intro hfull
    have hcov := eq_of_subset_of_card_le hr' (by rw [hc,card_range,hfull])
    have hnext : ∀ i, i+1 < n → (i+1 ∈ S ↔ i ∉ S) := by
      intro i hi
      constructor
      · exact fun hi' h => hs i h hi'
      · intro h
        have hi' : i+1 ∈ S ∪ S.image (turn n) := hcov.symm ▸ mem_range.mpr hi
        rcases mem_union.mp hi' with h'|h'
        · exact h'
        · obtain ⟨j,hj,hje⟩ := mem_image.mp h'
          have hj' : j = i := by unfold turn at hje; split at hje <;> omega
          exact False.elim (h (hj' ▸ hj))
    have alt : ∀ i < n, (i % 2 = 0 ∧ 0 ∈ S ∨ i % 2 = 1 ∧ 0 ∉ S) ↔ i ∈ S := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [hnext i hi, ← ih (by omega)]
        by_cases h : 0 ∈ S
        · simp only [h, not_true_eq_false, and_true, and_false, or_false]
          omega
        · simp only [h, not_false_eq_true, and_true, and_false, false_or]
          omega
    by_cases h : 0 ∈ S
    · exact Or.inl (fun i hi hp => (alt i hi).mp (.inl ⟨hp,h⟩))
    · exact Or.inr (fun i hi hp => (alt i hi).mp (.inr ⟨hp,h⟩))

theorem total {α : Type} [DecidableEq α] (n : ℕ)
    (F : Finset α) (E : α → Finset ℕ)
    (hs : ∀ a ∈ F, E a ⊆ range n ∧ (∀ i ∈ E a, i+1 ∉ E a) ∧ (0 ∈ E a → n-1 ∉ E a)) :
    ∑ i ∈ range n, (F.filter fun x => i ∈ E x).card = ∑ x ∈ F, (E x).card := by
  simp_rw [card_eq_sum_ones]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [← sum_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr (hs x hx).1]

theorem total_le {α : Type} [DecidableEq α] (n : ℕ)
    (F : Finset α) (E : α → Finset ℕ)
    (hs : ∀ a ∈ F, E a ⊆ range n ∧ (∀ i ∈ E a, i+1 ∉ E a) ∧ (0 ∈ E a → n-1 ∉ E a)) :
    ∑ i ∈ range n, (F.filter fun x => i ∈ E x).card ≤ F.card * (n/2) := by
  rw [total n F E hs]
  calc
    _ ≤ ∑ _x ∈ F, n/2 := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨h1,h2,h3⟩ := hs x hx
      have h := (separated n (E x) h1 h2 h3).1
      omega
    _ = _ := by simp

def stripe (n b : ℕ) : Finset ℕ := (Ico 1 n).filter fun i => i%2 = b

theorem striped (n b : ℕ) :
    stripe n b ⊆ Ico 1 n ∧ ∀ i ∈ stripe n b, i+1 ∉ stripe n b := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi hi'
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hi').2
  omega

theorem improved {α : Type} [DecidableEq α] (n : ℕ) (hn : n % 2 = 0)
    (F : Finset α) (E : α → Finset ℕ)
    (hs : ∀ a ∈ F, E a ⊆ range n ∧ (∀ i ∈ E a, i+1 ∉ E a) ∧ (0 ∈ E a → n-1 ∉ E a))
    (hcap : ∀ S : Finset ℕ, S ⊆ Ico 1 n → (∀ i ∈ S, i+1 ∉ S) →
      (F.filter fun x => S ⊆ E x).card ≤ catalan (n-2-S.card)) :
    ∑ i ∈ range n, (F.filter fun x => i ∈ E x).card ≤ F.card * (n/2-1) +
      catalan (n-2-(stripe n 0).card) + catalan (n-2-(stripe n 1).card) := by
  rw [total n F E hs]
  let v (b : ℕ) (x : α) : ℕ := if stripe n b ⊆ E x then 1 else 0
  have hv (b : ℕ) : ∑ x ∈ F, v b x ≤ catalan (n-2-(stripe n b).card) := by
    have h := hcap (stripe n b) (striped n b).1 (striped n b).2
    simpa only [card_eq_sum_ones, sum_filter, v] using h
  have hle : ∑ x ∈ F, (E x).card ≤ ∑ x ∈ F, (n/2-1 + v 0 x + v 1 x) := by
    refine sum_le_sum ?_
    intro x hx
    obtain ⟨h1,h2,h3⟩ := hs x hx
    obtain ⟨h4,h5⟩ := separated n (E x) h1 h2 h3
    by_cases h : 2*(E x).card = n
    · have hv' : ∀ b, (∀ i < n, i % 2 = b → i ∈ E x) → v b x = 1 := by
        intro b hb
        refine if_pos ?_
        intro i hi
        obtain ⟨hi,hbi⟩ := mem_filter.mp hi
        exact hb i (mem_Ico.mp hi).2 hbi
      rcases h5 h with he|ho
      · rw [hv' 0 he]; omega
      · rw [hv' 1 ho]; omega
    · omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hle
  exact hle.trans (Nat.add_le_add (Nat.add_le_add_left (hv 0) _) (hv 1))

theorem min_avg (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    ∃ i ∈ range n, n * f i ≤ ∑ j ∈ range n, f j := by
  by_contra! h
  have h' : (∑ _i ∈ range n, ∑ j ∈ range n, f j) < ∑ i ∈ range n, n * f i :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) h
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at h'
  exact lt_irrefl _ h'

theorem large {α : Type} [DecidableEq α] (n : ℕ) (hn : 11 ≤ n)
    (F : Finset α) (E : α → Finset ℕ)
    (hs : ∀ a ∈ F, E a ⊆ range n ∧ (∀ i ∈ E a, i+1 ∉ E a) ∧ (0 ∈ E a → n-1 ∉ E a))
    (hl : ∀ i ∈ range n, F.card < 2 * (F.filter fun x => i ∈ E x).card) :
    False := by
  obtain ⟨i,hi,hle⟩ := min_avg n (by omega) (fun i => (F.filter fun x => i ∈ E x).card)
  have h := hle.trans (total_le n F E hs)
  have he := Nat.mul_lt_mul_of_pos_left (hl i hi) (show 0 < n by omega)
  have hd := Nat.mul_le_mul_left F.card (show 2*(n/2) ≤ n by omega)
  nlinarith only [h,he,hd]

theorem c_values :
    catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 7 = 429 := by
  refine ⟨catalan_two,catalan_three,?_⟩
  rw [catalan_eq_centralBinom_div 4, catalan_eq_centralBinom_div 5,
    catalan_eq_centralBinom_div 7]
  decide

theorem five_six (f t l : ℕ) (ht : t ≤ 5) (hl : 2*l ≤ f)
    (hq : (f-l) * (1*f + (2-1)*l) ≤ 1*t^2) : f ≤ t := by
  by_contra! h
  have hfl : l ≤ f := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hfl
  rw [Nat.add_sub_cancel_left] at hq
  norm_num at hq
  nlinarith only [hq, Nat.pow_le_pow_left hl 2, Nat.pow_le_pow_left h 2,
    Nat.mul_le_mul_right t ht, Nat.zero_le t]

theorem seven (f l : ℕ) (hl : 7*l ≤ 3*f)
    (hq : (f-l) * (2*f + (5-2)*l) ≤ 2*14^2) : f ≤ 14 := by
  by_contra! h
  have hfl : l ≤ f := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hfl
  rw [Nat.add_sub_cancel_left] at hq
  norm_num at hq
  nlinarith only [hq, Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right (2*(l+d) + 21*l) hl]

theorem eight (f l : ℕ) (hl : 8*l ≤ 3*f+7)
    (hq : (f-l) * (2*f + (5-2)*l) ≤ 2*42^2) : f ≤ 42 := by
  by_contra! h
  have hfl : l ≤ f := by omega
  have hl' : 5*l ≤ 2*f := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hfl
  rw [Nat.add_sub_cancel_left] at hq
  norm_num at hq
  nlinarith only [hq, Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right (l+d + 15*l) hl']

theorem nine_ten (f l t : ℕ) (hl : 9*l ≤ 4*f)
    (hq : (f-l) * (5*f + (14-5)*l) ≤ 5*t^2) : f ≤ t := by
  by_contra! h
  have hfl : l ≤ f := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hfl
  rw [Nat.add_sub_cancel_left] at hq
  norm_num at hq
  nlinarith only [hq, Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right l hl, Nat.zero_le t]

theorem small {α : Type} [DecidableEq α] (n : ℕ) (hn : 5 ≤ n) (hhi : n ≤ 10)
    (F : Finset α) (E : α → Finset ℕ)
    (hs : ∀ a ∈ F, E a ⊆ range n ∧ (∀ i ∈ E a, i+1 ∉ E a) ∧ (0 ∈ E a → n-1 ∉ E a))
    (hcap : ∀ S : Finset ℕ, S ⊆ Ico 1 n → (∀ i ∈ S, i+1 ∉ S) →
      (F.filter fun x => S ⊆ E x).card ≤ catalan (n-2-S.card))
    (hl : ∀ i ∈ range n, ∃ l : ℕ, l ≤ (F.filter fun x => i ∈ E x).card ∧
      (F.card-l) * (p n * F.card + (q n - p n)*l) ≤ p n * catalan (n-3)^2) :
    F.card ≤ catalan (n-3) := by
  obtain ⟨i,hi,hle⟩ := min_avg n (by omega) (fun i => (F.filter fun x => i ∈ E x).card)
  obtain ⟨l,hl',hq⟩ := hl i hi
  have havg := (Nat.mul_le_mul_left n hl').trans hle
  have hmax := havg.trans (total_le n F E hs)
  have hm : n%2 = 0 → n*l ≤ F.card*(n/2-1) +
      catalan (n-2-(stripe n 0).card) + catalan (n-2-(stripe n 1).card) :=
    fun he => havg.trans (improved n he F E hs hcap)
  obtain ⟨c2,c3,c4,c5,c7⟩ := c_values
  interval_cases n
  · exact five_six _ _ l (by change catalan 2 ≤ 5; omega) (by omega) hq
  · exact five_six _ _ l (by change catalan 3 ≤ 5; omega) (by omega) hq
  · rw [show 7-3=4 by decide, c4] at hq ⊢
    exact seven _ l (by omega) hq
  · specialize hm (by decide)
    rw [show (stripe 8 0).card = 3 by decide, show (stripe 8 1).card = 4 by decide,
      show 8-2-3=3 by decide, show 8-2-4=2 by decide, c3, c2] at hm
    rw [show 8-3=5 by decide, c5] at hq ⊢
    exact eight _ l (by omega) hq
  · exact nine_ten _ l _ (by omega) hq
  · specialize hm (by decide)
    rw [show (stripe 10 0).card = 4 by decide, show (stripe 10 1).card = 5 by decide,
      show 10-2-4=4 by decide, show 10-2-5=3 by decide, c4, c3] at hm
    rw [show 10-3=7 by decide, c7] at hq ⊢
    by_cases h : F.card ≤ 429
    · exact h
    · exact nine_ten _ l _ (by omega) hq

end OMA.P_mo_114646.Averaging

namespace OMA.P_mo_114646

open Finset OMA.S_mo_114646

def ears (n : ℕ) : Finset Di := (range n).image (ear n)

namespace EarCase

variable {n p : ℕ} {T : Tr} {F G : Finset Tr}

/-- All ear tips, in the range from zero to n−1. -/
def tips (n : ℕ) (T : Tr) : Finset ℕ := (range n).filter fun i => ear n i ∈ T

/-- When the ear at zero is excluded, reindex the rest from zero. -/
def path (n : ℕ) (T : Tr) : Finset ℕ :=
  (range (n-1)).filter fun i => ear n (i+1) ∈ T

/-- Exclude the distinguished ear and the two ears crossing it. -/
def remote (n : ℕ) (T : Tr) : Finset ℕ :=
  (Ico 1 (n-2)).filter fun i => ear n (i+1) ∈ T

noncomputable def star (n : ℕ) : Finset Tr := (tri n).filter fun T => ear n 0 ∈ T

lemma tip_props (hn : 5 ≤ n) (hf : F ⊆ tri n) :
    ∀ a ∈ F, tips n a ⊆ range n ∧ (∀ i ∈ tips n a, i+1 ∉ tips n a) ∧
      (0 ∈ tips n a → n-1 ∉ tips n a) := by
  intro a ha
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro i hi hi'
    exact ear_adj (by omega) (mem_range.mp (mem_filter.mp hi').1) (hf ha)
      (mem_filter.mp hi).2 (mem_filter.mp hi').2
  · intro h h'
    exact ear_last hn (hf ha) (mem_filter.mp h).2 (mem_filter.mp h').2

lemma tip_cap (hn : 5 ≤ n) (hf : F ⊆ tri n) (S : Finset ℕ) (hs : S ⊆ Ico 1 n)
    (ha : ∀ i ∈ S, i+1 ∉ S) :
    (F.filter fun T => S ⊆ tips n T).card ≤ catalan (n-2-S.card) := by
  rw [←req_card (by omega : 4 ≤ n) S hs ha]
  apply card_le_card
  intro T h
  obtain ⟨ht,hc⟩ := mem_filter.mp h
  exact mem_require.mpr ⟨hf ht,fun _ hi => (mem_filter.mp (hc hi)).2⟩

lemma path_count (hn : 5 ≤ n) (S : Finset ℕ) (hs : S ⊆ range (n-1)) :
    ((tri n).filter fun T => S ⊆ path n T).card =
      if (∀ i ∈ S, i+1 ∉ S) then catalan (n-2-S.card) else 0 := by
  split
  next h =>
    have hs' : S.image Nat.succ ⊆ Ico 1 n := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_range.mp (hs hj)
      rw [mem_Ico]
      omega
    have hh : ∀ i ∈ S.image Nat.succ, i+1 ∉ S.image Nat.succ := by
      intro i hi hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨k,hk,he⟩ := mem_image.mp hi'
      exact h j hj ((show k=j+1 by omega) ▸ hk)
    have eq : (tri n).filter (fun T => S ⊆ path n T) = requireEars n (S.image Nat.succ) := by
      ext T
      rw [mem_filter, mem_require]
      refine and_congr_right fun _ => ⟨?_,?_⟩
      · intro hS i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp (hS hj)).2
      · intro hS j hj
        exact mem_filter.mpr ⟨hs hj,hS _ (mem_image_of_mem _ hj)⟩
    rw [eq,req_card (by omega) _ hs' hh,card_image_of_injective _ Nat.succ_injective]
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨ht,hS⟩ := mem_filter.mp ht
    apply h
    intro i hi hi'
    have hj := mem_range.mp (hs hi')
    exact ear_adj (by omega) (by omega : i+1+1<n) ht
      (mem_filter.mp (hS hi)).2 (mem_filter.mp (hS hi')).2

lemma remote_sep (hn : 5 ≤ n) :
    ∀ T ∈ tri n ∪ star n, remote n T ⊆ Ico 1 (n-2) ∧
      ∀ i ∈ remote n T, i+1 ∉ remote n T := by
  intro T ht
  have hT : T ∈ tri n := (mem_union.mp ht).elim id (fun h => (mem_filter.mp h).1)
  refine ⟨filter_subset _ _, ?_⟩
  intro i hi hi'
  have hh := mem_Ico.mp (mem_filter.mp hi').1
  exact ear_adj (by omega) (by omega : i+1+1<n) hT
    (mem_filter.mp hi).2 (mem_filter.mp hi').2

lemma step_zero (hn : 5 ≤ n) : turn n 1 (ear n 0) = ear n (n-1) := by
  simp [turn,ear,show n-1 ≠ 0 by omega, show ¬ n-1<1 by omega]
  omega

lemma step_inner {i : ℕ} (hi : i ∈ Ico 1 (n-2)) :
    turn n 1 (ear n (i+1)) = ear n i := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  rw [ear_mid (by omega) (by omega),ear_mid (by omega) (by omega)]
  unfold turn
  split_ifs <;> first | omega | (apply Prod.ext <;> dsimp)

lemma star_count (hn : 5 ≤ n) (S : Finset ℕ) (hs : S ⊆ Ico 1 (n-2))
    (ha : ∀ i ∈ S, i+1 ∉ S) :
    ((star n).filter fun T => S ⊆ remote n T).card = catalan (n-2-1-S.card) := by
  have hp : 1 < n := by omega
  have h₁ : insert (n-1) S ⊆ Ico 1 n := by
    rw [insert_subset_iff]
    refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp (hs hi)
    exact mem_Ico.mpr ⟨h1,by omega⟩
  have h₂ : ∀ i ∈ insert (n-1) S, i+1 ∉ insert (n-1) S := by
    intro i hi hi'
    rcases mem_insert.mp hi with rfl|h
    · rcases mem_insert.mp hi' with e|h
      · omega
      · have := mem_Ico.mp (hs h)
        omega
    · rcases mem_insert.mp hi' with e|h'
      · have := mem_Ico.mp (hs h)
        omega
      · exact ha i h h'
  have h₃ : n-1 ∉ S := by intro h; have := mem_Ico.mp (hs h); omega
  have rot : (tri n).image (rotateT n 1) = tri n := by
    apply eq_of_subset_of_card_le
    · intro T ht
      obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
      exact rotated_mem hp hv
    · rw [card_image_of_injOn (rotated_inj hp)]
  have hT (T : Tr) (ht : T ∈ tri n) :
      T ∈ (star n).filter (fun T => S ⊆ remote n T) ↔
      rotateT n 1 T ∈ requireEars n (insert (n-1) S) := by
    have hz := rotated_hit hp ht (ear_diag (by omega : 4 ≤ n) (by omega : 0 < n))
    rw [step_zero hn] at hz
    have hm (i : ℕ) (hi : i ∈ S) : ear n i ∈ rotateT n 1 T ↔ ear n (i+1) ∈ T := by
      have := mem_Ico.mp (hs hi)
      rw [← step_inner (hs hi), rotated_hit hp ht (ear_diag (by omega) (by omega))]
    rw [mem_filter, star, mem_filter, mem_require, forall_mem_insert]
    refine ⟨fun h => ⟨rotated_mem hp ht, hz.mpr h.1.2, fun i hi =>
      (hm i hi).mpr (mem_filter.mp (h.2 hi)).2⟩,fun h => ?_⟩
    exact ⟨⟨ht,hz.mp h.2.1⟩,fun i hi => mem_filter.mpr ⟨hs hi,(hm i hi).mp (h.2.2 i hi)⟩⟩
  have he : ((star n).filter fun T => S ⊆ remote n T).image (rotateT n 1) =
      requireEars n (insert (n-1) S) := by
    ext T
    constructor
    · intro ht
      obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
      exact (hT V (mem_filter.mp (mem_filter.mp hv).1).1).mp hv
    · intro ht
      have hv := (mem_require.mp ht).1
      rw [←rot] at hv
      obtain ⟨V,hvm,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨V,(hT _ hvm).mpr ht,rfl⟩
  have hin : (↑((star n).filter fun T => S ⊆ remote n T) : Set Tr) ⊆ tri n :=
    fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).1
  rw [←card_image_of_injOn ((rotated_inj hp).mono hin), he,
      req_card (by omega) _ h₁ h₂,card_insert_of_notMem h₃, show n-2-(S.card+1)=n-2-1-S.card by omega]

lemma rem_count (hn : 5 ≤ n) (S : Finset ℕ) (hs : S ⊆ Ico 1 (n-2))
    (ha : ∀ i ∈ S, i+1 ∉ S) :
    ((tri n).filter fun T => S ⊆ remote n T).card = catalan (n-2-S.card) ∧
    ((star n).filter fun T => S ⊆ remote n T).card = catalan (n-2-1-S.card) := by
  have hs' : S ⊆ range (n-1) := by
    intro i hi
    have := mem_Ico.mp (hs hi)
    exact mem_range.mpr (by omega)
  have hh : (tri n).filter (fun T => S ⊆ remote n T) =
      (tri n).filter (fun T => S ⊆ path n T) := by
    ext T
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h i hi
      exact mem_filter.mpr ⟨hs' hi, (mem_filter.mp (h hi)).2⟩
    · intro h i hi
      exact mem_filter.mpr ⟨hs hi, (mem_filter.mp (h hi)).2⟩
  rw [hh,path_count hn S hs',if_pos ha]
  exact ⟨rfl,star_count hn S hs ha⟩

end EarCase

namespace EarCase
variable {n p : ℕ} {T : Tr} {F G : Finset Tr}

lemma family_rot (hf : F ⊆ tri n) (hp : p < n) :
    F.image (rotateT n p) ⊆ tri n := by
  intro T ht
  obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
  exact rotated_mem hp (hf hv)

lemma family_size (hf : F ⊆ tri n) (hp : p < n) :
    (F.image (rotateT n p)).card = F.card :=
  card_image_of_injOn ((rotated_inj hp).mono (show (↑F : Set Tr) ⊆ tri n from hf))

lemma family_hits (hn : 5 ≤ n) (hf : F ⊆ tri n) (hp : p < n) :
    ((F.image (rotateT n p)).filter (fun T => ear n 0 ∈ T)).card =
      (F.filter (fun T => p ∈ tips n T)).card := by
  have him : (F.image (rotateT n p)).filter (fun T => ear n 0 ∈ T) =
      (F.filter (fun T => p ∈ tips n T)).image (rotateT n p) := by
    ext T
    rw [mem_filter]
    constructor
    · rintro ⟨h,h0⟩
      obtain ⟨V,hv,rfl⟩ := mem_image.mp h
      have hh := rotated_hit hp (hf hv) (ear_diag (by omega) hp)
      rw [ear_rot_zero hn hp] at hh
      exact mem_image.mpr ⟨V,mem_filter.mpr ⟨hv,mem_filter.mpr ⟨mem_range.mpr hp,hh.mp h0⟩⟩, rfl⟩
    · intro ht
      obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
      obtain ⟨hv',hm⟩ := mem_filter.mp hv
      rw [←ear_rot_zero hn hp,rotated_hit hp (hf hv') (ear_diag (by omega) hp)]
      exact ⟨mem_image_of_mem _ hv',(mem_filter.mp hm).2⟩
  rw [him]
  exact family_size ((filter_subset _ _).trans hf) hp

lemma family_cross (hn : 5 ≤ n) (hp : p < n)
    (hc : ∀ T ∈ F, ∀ V ∈ G, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V) :
    ∀ T ∈ F.image (rotateT n p), ∀ V ∈ G.image (rotateT n p),
      ∃ i ∈ ears n, i ∈ T ∧ i ∈ V := by
  intro T ht V hv
  obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨i,hi,hia,hib⟩ := hc A ha B hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,he⟩ := ear_rot hn hp (mem_range.mp hk)
  exact ⟨turn n p (ear n k),mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩,
    mem_image_of_mem _ hia,mem_image_of_mem _ hib⟩

def indices (n : ℕ) := (Ico 1 (n-2)).powerset

noncomputable def cylinder (n : ℕ) (X : Finset ℕ) :=
  (tri n).filter (fun T => remote n T = X)

def base (n : ℕ) (X : Finset ℕ) : Tr := X.image (fun i => ear n (i+1))

lemma cyl_sub (X : Finset ℕ) (_h : X ∈ indices n) : cylinder n X ⊆ tri n :=
  filter_subset _ _

lemma cyl_cover (T : Tr) (ht : T ∈ tri n) (_h : ear n 0 ∈ T) :
    ∃ X ∈ indices n, T ∈ cylinder n X :=
  ⟨remote n T,mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨ht,rfl⟩⟩

lemma cyl_uniq (X : Finset ℕ) (_hx : X ∈ indices n) (Y : Finset ℕ) (_hy : Y ∈ indices n)
    (T : Tr) (ht : T ∈ cylinder n X) (ht' : T ∈ cylinder n Y) : X = Y :=
  (mem_filter.mp ht).2.symm.trans (mem_filter.mp ht').2

lemma cyl_keep (hn : 5 ≤ n) (X : Finset ℕ) (_hx : X ∈ indices n)
    (T : Tr) (ht : T ∈ cylinder n X) : base n X ⊆ (ears n).erase (ear n 0) ∩ T := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  rw [←(mem_filter.mp ht).2] at hj
  obtain ⟨hi,hT⟩ := mem_filter.mp hj
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  refine mem_inter.mpr ⟨mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_range.mpr (by omega))⟩,hT⟩
  rw [ear_mid (by omega) (by omega)]
  change (j+1-1,j+1+1) ≠ (1,n-1)
  intro he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  omega

lemma cyl_cut (hn : 5 ≤ n) (X : Finset ℕ) (_hx : X ∈ indices n)
    (T : Tr) (ht : T ∈ cylinder n X) (V : Tr) (hv : V ∈ tri n)
    (h0 : ear n 0 ∈ V) (d : Di) (hd : d ∈ (ears n).erase (ear n 0))
    (hdt : d ∈ T) (hdv : d ∈ V) : d ∈ base n X := by
  obtain ⟨hd',hd''⟩ := mem_erase.mp hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd''
  have hj' := mem_range.mp hj
  have hn0 : j ≠ 0 := by rintro rfl; exact hd' rfl
  have hn1 : j ≠ 1 := by
    rintro rfl
    exact ear_adj (by omega) (by omega : 0+1 < n) hv h0 hdv
  have hnl : j ≠ n-1 := by
    intro h
    rw [h] at hdv
    exact ear_last hn hv h0 hdv
  have he : j-1+1 = j := by omega
  apply mem_image.mpr
  refine ⟨j-1,?_,by rw [he]⟩
  rw [←(mem_filter.mp ht).2]
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rw [he]; exact hdt⟩

lemma cyl_count (n : ℕ) (X : Finset ℕ) :
    ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card =
      ((star n).filter (fun T => remote n T = X)).card := by
  congr 1
  ext T
  simp only [cylinder, star, mem_filter]
  tauto

end EarCase

namespace EarCase
variable {n p : ℕ} {F G : Finset Tr}

lemma missing_bound (hn : 5 ≤ n) :
    Long.Bound (tri n) ((ears n).erase (ear n 0)) (catalan (n-3)) := by
  intro F hf G hg hc
  refine Proper.bound n hn (tri n) (path n) (path_count hn) F G hf hg ?_
  intro T ht V hv
  obtain ⟨d,hd,hdt,hdv⟩ := hc _ ht _ hv
  obtain ⟨hne,hd'⟩ := mem_erase.mp hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd'
  have hh : j ≠ 0 := by rintro rfl; exact hne rfl
  have hr := mem_range.mp hj
  have hp : j-1 ∈ range (n-1) := mem_range.mpr (by omega)
  have he : j-1+1 = j := by omega
  exact ⟨j-1,hp,mem_filter.mpr ⟨hp,by rw [he]; exact hdt⟩,
    mem_filter.mpr ⟨hp,by rw [he]; exact hdv⟩⟩

lemma half_local (hn : 5 ≤ n) (X : Finset ℕ) :
    2 * ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card ≤ (cylinder n X).card := by
  rw [cyl_count]
  exact Walk.half (n-2) (by omega) _ _ _ (remote_sep hn) (rem_count hn) X

lemma near_local (hn : 7 ≤ n) (X : Finset ℕ) :
    5 * ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card ≤ 2 * (cylinder n X).card := by
  have hn' : 5 ≤ n := by omega
  rw [cyl_count]
  exact Walk.small (n-2) (by omega) _ _ _ (remote_sep hn') (rem_count hn') X

lemma far_local (hn : 9 ≤ n) (X : Finset ℕ) :
    14 * ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card ≤ 5 * (cylinder n X).card := by
  have hn' : 5 ≤ n := by omega
  rw [cyl_count]
  exact (Walk.ratio (n-2) (by omega) _ _ _ (remote_sep hn') (rem_count hn') X).1

lemma large_local (hn : 11 ≤ n) (X : Finset ℕ) :
    3 * ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card ≤ (cylinder n X).card := by
  have hn' : 5 ≤ n := by omega
  rw [cyl_count]
  exact (Walk.ratio (n-2) (by omega) _ _ _ (remote_sep hn') (rem_count hn') X).2 (by omega)

lemma small_local (hn : 5 ≤ n) (X : Finset ℕ) :
    Averaging.q n * ((cylinder n X).filter (fun T => ear n 0 ∈ T)).card ≤
      Averaging.p n * (cylinder n X).card := by
  unfold Averaging.p Averaging.q
  split_ifs with h h'
  · simpa only [one_mul] using half_local hn X
  · exact near_local (by omega) X
  · exact far_local (by omega) X

lemma high_at_zero (hn : 11 ≤ n) (hf : F ⊆ tri n) (hg : G ⊆ tri n)
    (hc : ∀ T ∈ F, ∀ V ∈ G, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V)
    (hb : catalan (n-3) ^ 2 < F.card * G.card) :
    F.card < 2 * (F.filter fun T => ear n 0 ∈ T).card := by
  have hn' : 5 ≤ n := by omega
  have hl := Long.loss 1 3 (catalan (n-3)) (by decide) (by decide)
    (tri n) (ears n) (ear n 0) (indices n) (base n) (cylinder n)
    cyl_sub cyl_cover cyl_uniq (cyl_keep hn') (cyl_cut hn') (missing_bound hn')
    F G hf hg hc hb (fun X _ _ => by simpa only [one_mul] using large_local hn X)
  norm_num only [one_mul] at hl
  exact hl

lemma max_at_zero (hn : 5 ≤ n) (hf : F ⊆ tri n)
    (hc : ∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V) :
    ∃ l : ℕ, l ≤ (F.filter fun T => ear n 0 ∈ T).card ∧
      (F.card-l) * (Averaging.p n * F.card + (Averaging.q n - Averaging.p n)*l) ≤
      Averaging.p n * catalan (n-3)^2 := by
  have hp : 0 < Averaging.p n := by unfold Averaging.p; split_ifs <;> omega
  have hq : 2 * Averaging.p n ≤ Averaging.q n := by
    unfold Averaging.p Averaging.q; split_ifs <;> omega
  exact Long.single (Averaging.p n) (Averaging.q n) (catalan (n-3)) hp hq
    (tri n) (ears n) (ear n 0) (indices n) (base n) (cylinder n)
    cyl_sub cyl_cover cyl_uniq (cyl_keep hn) (cyl_cut hn) (missing_bound hn)
    F hf hc (fun X _ _ => small_local hn X)

end EarCase

open EarCase

theorem all_ears (n : ℕ) (hn : 11 ≤ n) :
    Long.Bound (tri n) (ears n) (catalan (n-3)) := by
  intro F hf G hg hc
  by_contra! hb
  have hn' : 5 ≤ n := by omega
  apply Averaging.large n hn F (tips n) (tip_props hn' hf)
  intro p hp'
  have hp := mem_range.mp hp'
  have hb' : catalan (n-3)^2 < (F.image (rotateT n p)).card * (G.image (rotateT n p)).card := by
    rw [family_size hf hp,family_size hg hp]
    exact hb
  have h := high_at_zero hn (family_rot hf hp) (family_rot hg hp) (family_cross hn' hp hc) hb'
  rw [family_hits hn' hf hp,family_size hf hp] at h
  exact h

theorem few_ears {n : ℕ} (hn : 5 ≤ n) (hm : n ≤ 10) (F : Finset Tr)
    (hf : F ⊆ tri n) (hc : ∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V) :
    F.card ≤ catalan (n-3) := by
  apply Averaging.small n hn hm F (tips n) (tip_props hn hf) (tip_cap hn hf)
  intro p hp'
  have hp := mem_range.mp hp'
  have h := max_at_zero hn (family_rot hf hp) (family_cross hn hp hc)
  rw [family_hits hn hf hp,family_size hf hp] at h
  exact h

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

def GoodCut (n k : ℕ) (W : Finset Di) : Prop :=
  3 ≤ k ∧ 2*k ≤ n ∧ (0,k) ∈ W ∧ ears n ⊆ W ∧
    ∀ z ∈ W, IsDiagonal n z ∧ (spanD n z = 2 ∨ k ≤ spanD n z)

def Squeeze : Prop :=
  ∀ (n k : ℕ) (W : Finset Di), GoodCut n k W → k ≤ 5 →
    ∀ F ⊆ tri n, (∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ W, i ∈ T ∧ i ∈ V) →
      ∃ G ⊆ tri n, F.card ≤ G.card ∧
        ∀ T ∈ G, ∀ V ∈ G, ∃ i ∈ W.erase (0,k), i ∈ T ∧ i ∈ V

def Bridge : Prop :=
  ∀ (n k : ℕ) (W : Finset Di), GoodCut n k W → 6 ≤ k →
    Long.Bound (tri n) (W.erase (0,k)) (catalan (n-3)) →
    Long.Bound (tri n) W (catalan (n-3))

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

/-- Rotating a witness family which contains every ear preserves that condition. -/
lemma spin_all {n p : ℕ} (hn : 5 ≤ n) (hp : p < n) {W : Tr} (hW : ears n ⊆ W) :
    ears n ⊆ rotateT n p W := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hb := mem_range.mp hi
  by_cases h : p = 0
  · subst p
    have hm : ear n i ∈ W := hW (mem_image_of_mem _ hi)
    exact mem_image.mpr ⟨_,hm,by simp [turn]⟩
  · have hq : n-p < n := by omega
    obtain ⟨j,hj,hrot⟩ := ear_rot hn hq hb
    have hev : ear n j ∈ W := hW (mem_image_of_mem _ (mem_range.mpr hj))
    refine mem_image.mpr ⟨_,hev,?_⟩
    have hh := turn_rev hq (ear_diag (by omega : 4 ≤ n) hb)
    rw [hrot,show n-(n-p) = p by omega] at hh
    exact hh

lemma spin_fam {n p : ℕ} (hp : p < n) {F : Finset Tr} (hf : F ⊆ tri n) :
    F.image (rotateT n p) ⊆ tri n ∧ (F.image (rotateT n p)).card = F.card := by
  constructor
  · intro T ht
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
    exact rotated_mem hp (hf hv)
  · refine card_image_of_injOn ?_
    intro T hT V hV heq
    exact rotated_inj hp (hf hT) (hf hV) heq

lemma spin_pair {n p : ℕ} {F G : Finset Tr} {W : Tr}
    (hx : ∀ T ∈ F, ∀ V ∈ G, ∃ d ∈ W, d ∈ T ∧ d ∈ V) :
    ∀ T ∈ F.image (rotateT n p), ∀ V ∈ G.image (rotateT n p),
      ∃ d ∈ rotateT n p W, d ∈ T ∧ d ∈ V := by
  intro T hT V hV
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hT
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hV
  obtain ⟨d,hd,hx,hy⟩ := hx X hX Y hY
  exact ⟨turn n p d,mem_image_of_mem _ hd,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

/-- Either only ears remain or a shortest other diagonal can be turned to start at zero. -/
lemma choose_cut {n : ℕ} (hn : 5 ≤ n) {W : Tr} (hW : ears n ⊆ W)
    (hw : ∀ d ∈ W, IsDiagonal n d) (hne : W ≠ ears n) :
    ∃ d ∈ W, ∃ p < n, GoodCut n (spanD n d) (rotateT n p W) := by
  let L := W \ ears n
  have hl : L.Nonempty := by
    by_contra hem
    apply hne
    refine Subset.antisymm ?_ hW
    intro d hd
    by_contra hb
    exact hem ⟨d,mem_sdiff.mpr ⟨hd,hb⟩⟩
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image L (spanD n) hl
  obtain ⟨hdw,hde⟩ := mem_sdiff.mp hd
  have hd' := hw d hdw
  have hb := span_bounds hd'
  have h3 : 3 ≤ spanD n d := by
    by_contra! ng
    obtain ⟨j,hj,he⟩ := width_two (by omega) hd' (by omega)
    exact hde (mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩)
  obtain ⟨p,hp,he⟩ := turn_zero hd'
  refine ⟨d,hdw,p,hp,h3,hb.2,mem_image.mpr ⟨d,hdw,he⟩,spin_all hn hp hW,?_⟩
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  refine ⟨turn_diag hp (hw _ he),?_⟩
  rw [turn_span hp (hw _ he)]
  by_cases h : e ∈ ears n
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Or.inl (ear_width (by omega) (mem_range.mp hi))
  · exact Or.inr (hmin _ (mem_sdiff.mpr ⟨he,h⟩))

lemma erased_cut {n p k : ℕ} {W : Tr} (hn : 5 ≤ n)
    (hc : GoodCut n k (rotateT n p W)) :
    ((rotateT n p W).erase (0,k)).card < W.card ∧
      ears n ⊆ (rotateT n p W).erase (0,k) := by
  obtain ⟨h3,h2,hm,he,_⟩ := hc
  have hc' : (rotateT n p W).card ≤ W.card := card_image_le
  refine ⟨lt_of_lt_of_le (card_erase_lt_of_mem hm) hc',?_⟩
  intro d hd
  refine mem_erase.mpr ⟨?_,he hd⟩
  intro eq
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hd
  have hb := ear_width (by omega : 4 ≤ n) (mem_range.mp hi)
  rw [hi',eq] at hb
  simp only [spanD,Nat.sub_zero] at hb
  omega

/-- Once the short witnesses are gone we prove the stronger cross assertion. -/
lemma dismiss_long (h_long : Bridge)
    (h_ears : ∀ n : ℕ, 11 ≤ n → Long.Bound (tri n) (ears n) (catalan (n-3)))
    (n : ℕ) (hn : 11 ≤ n) :
    ∀ m : ℕ, ∀ W : Tr, W.card = m → ears n ⊆ W →
      (∀ d ∈ W, IsDiagonal n d ∧ (spanD n d = 2 ∨ 6 ≤ spanD n d)) →
      Long.Bound (tri n) W (catalan (n-3)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W hwc he hw
    by_cases h : W = ears n
    · rw [h]
      exact h_ears n hn
    have hn' : 5 ≤ n := by omega
    obtain ⟨d,hd,p,hp,hc⟩ := choose_cut hn' he (fun i hi => (hw _ hi).1) h
    have h6 : 6 ≤ spanD n d := by
      have hb := (hw d hd).2
      have h3 := hc.1
      omega
    obtain ⟨hlt,hsub⟩ := erased_cut hn' hc
    rw [hwc] at hlt
    have reduced := ih _ hlt _ rfl hsub (by
      intro z hz
      obtain ⟨hdz,hz'⟩ := hc.2.2.2.2 z (mem_of_mem_erase hz)
      exact ⟨hdz,hz'.imp_right (fun h => le_trans h6 h)⟩)
    have whole := h_long _ _ _ hc h6 reduced
    intro F hf G hg hx
    obtain ⟨hF,hfc⟩ := spin_fam hp hf
    obtain ⟨hG,hgc⟩ := spin_fam hp hg
    have hfg := whole _ hF _ hG (spin_pair hx)
    rwa [hfc,hgc] at hfg

lemma collapse_cross {n : ℕ} {W : Tr}
    (h : Long.Bound (tri n) W (catalan (n-3)))
    (F : Finset Tr) (hf : F ⊆ tri n)
    (hx : ∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ W, i ∈ T ∧ i ∈ V) :
    F.card ≤ catalan (n-3) := by
  have hsq := h _ hf _ hf hx
  nlinarith only [hsq]

/-- Use the single-family compression only while short witnesses remain. -/
lemma dismiss_short (h_short : Squeeze) (h_long : Bridge)
    (h_ears : ∀ n : ℕ, 11 ≤ n → Long.Bound (tri n) (ears n) (catalan (n-3)))
    (h_few : ∀ {n : ℕ}, 5 ≤ n → n ≤ 10 → ∀ F ⊆ tri n,
      (∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V) → F.card ≤ catalan (n-3))
    (n : ℕ) (hn : 5 ≤ n) :
    ∀ m : ℕ, ∀ W : Tr, W.card = m → ears n ⊆ W → (∀ d ∈ W, IsDiagonal n d) →
      ∀ F ⊆ tri n, (∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ W, i ∈ T ∧ i ∈ V) →
      F.card ≤ catalan (n-3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W hwc he hw F hf hx
    by_cases h : W = ears n
    · subst W
      rcases le_or_gt 11 n with h₁|h₂
      · exact collapse_cross (h_ears _ h₁) _ hf hx
      · exact h_few hn (by omega) _ hf hx
    obtain ⟨d,_,p,hp,hc⟩ := choose_cut hn he hw h
    obtain ⟨hF,hfc⟩ := spin_fam hp hf
    rw [← hfc]
    rcases le_or_gt (spanD n d) 5 with hs|hl
    · obtain ⟨G,hg,hfg,hxg⟩ := h_short _ _ _ hc hs _ hF (spin_pair hx)
      obtain ⟨hlt,hsub⟩ := erased_cut hn hc
      rw [hwc] at hlt
      refine le_trans hfg (ih _ hlt _ rfl hsub ?_ _ hg hxg)
      intro z hz
      exact (hc.2.2.2.2 _ (mem_of_mem_erase hz)).1
    · have hn' : 11 ≤ n := by have hb := hc.2.1; omega
      have hcross := dismiss_long h_long h_ears n hn' _ _ rfl hc.2.2.2.1 (by
        intro z hz
        obtain ⟨hdz,hz'⟩ := hc.2.2.2.2 _ hz
        exact ⟨hdz,hz'.imp_right (fun h => le_trans (show 6 ≤ spanD n d by omega) h)⟩)
      exact collapse_cross hcross _ hF (spin_pair hx)

theorem finish (h_short : Squeeze) (h_long : Bridge)
    (h_ears : ∀ n : ℕ, 11 ≤ n → Long.Bound (tri n) (ears n) (catalan (n-3)))
    (h_few : ∀ {n : ℕ}, 5 ≤ n → n ≤ 10 → ∀ F ⊆ tri n,
      (∀ T ∈ F, ∀ V ∈ F, ∃ i ∈ ears n, i ∈ T ∧ i ∈ V) → F.card ≤ catalan (n-3)) :
    ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T) → (∀ T ∈ S, ∀ T' ∈ S, (T ∩ T').Nonempty) →
      S.card ≤ catalan (n - 3) := by
  classical
  intro n hn S hS hint
  rcases eq_or_lt_of_le hn with he|hg
  · subst n
    rw [show 4-3 = 1 by decide,catalan_one]
    apply card_le_one.mpr
    intro T ht V hv
    obtain ⟨z,hz⟩ := hint _ ht _ hv
    obtain ⟨zt,zv⟩ := mem_inter.mp hz
    have ct : T.card ≤ 1 := by rw [(hS _ ht).1]
    have cv : V.card ≤ 1 := by rw [(hS _ hv).1]
    refine Subset.antisymm (fun d hd => ?_) (fun d hd => ?_)
    · rwa [card_le_one.mp ct d hd z zt]
    · rwa [card_le_one.mp cv d hd z zv]
  let W := (range n ×ˢ range n).filter (IsDiagonal n)
  have hall : ∀ d, IsDiagonal n d → d ∈ W := by
    intro d hd
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (hd.1.trans hd.2.1),mem_range.mpr hd.2.1⟩,hd⟩
  refine dismiss_short h_short h_long h_ears h_few n hg _ W rfl ?_
    (fun _ hd => (mem_filter.mp hd).2) S (fun T ht => mem_tri.mpr (hS T ht)) ?_
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact hall _ (ear_diag hn (mem_range.mp hi))
  · intro T ht V hv
    obtain ⟨d,hd⟩ := hint _ ht _ hv
    obtain ⟨htd,hvd⟩ := mem_inter.mp hd
    exact ⟨d,hall _ ((hS _ ht).2.1 d htd),htd,hvd⟩

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

def outer (k : ℕ) (T : Tr) : Tr :=
  T.filter (fun z => k < z.2 ∧ (z.1 = 0 ∨ k ≤ z.1))

def inner (k : ℕ) (T : Tr) : Tr := T.filter (fun z => z.2 ≤ k)

def hit (U : Finset Tr) (d : Di) := U.filter (fun T => d ∈ T)

noncomputable def outs (n k : ℕ) : Finset Tr := (hit (tri n) (0,k)).image (outer k)

@[simp] lemma in_outer {k : ℕ} {T : Tr} {z : Di} :
    z ∈ outer k T ↔ z ∈ T ∧ k < z.2 ∧ (z.1 = 0 ∨ k ≤ z.1) := mem_filter

@[simp] lemma in_hit {U : Finset Tr} {T : Tr} {d : Di} :
    T ∈ hit U d ↔ T ∈ U ∧ d ∈ T := mem_filter

lemma exterior {k n : ℕ} {R : Tr} (hr : R ∈ outs n k) :
    (∀ d ∈ R, IsDiagonal n d ∧ k < d.2 ∧ (d.1 = 0 ∨ k ≤ d.1)) ∧
    (∀ d ∈ R, ∀ e ∈ R, ¬ Cross d e) := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hr
  have ht := (in_hit.mp hT).1
  exact ⟨fun d hd => ⟨(mem_tri.mp ht).2.1 d (in_outer.mp hd).1,(in_outer.mp hd).2⟩,
    fun d hd e he => no_x ht (in_outer.mp hd).1 (in_outer.mp he).1⟩

def pack (k : ℕ) (d : Di) : Di :=
  (if d.1 = 0 then 0 else d.1 + 1 - k, d.2 + 1 - k)

def unpack (k : ℕ) (d : Di) : Di :=
  (if d.1 = 0 then 0 else d.1 + k - 1, d.2 + k - 1)

lemma pack_inv {k n : ℕ} {R : Tr} (hr : R ∈ outs n k) {z : Di} (hz : z ∈ R) :
    unpack k (pack k z) = z := by
  have := (exterior hr).1 z hz
  simp only [pack,unpack]
  apply Prod.ext
  · dsimp; split_ifs <;> omega
  · dsimp; omega

lemma pack_card {k n : ℕ} {R : Tr} (hr : R ∈ outs n k) :
    (R.image (pack k)).card = R.card := by
  apply card_image_of_injOn
  intro d hd e he h
  rw [←pack_inv hr hd, ←pack_inv hr he, h]

lemma pack_inj {k n : ℕ} :
    Set.InjOn (fun R : Tr => R.image (pack k)) (↑(outs n k) : Set Tr) := by
  have iden (R : Tr) (hr : R ∈ outs n k) : (R.image (pack k)).image (unpack k) = R := by
    rw [image_image]
    exact (image_congr (g := id) (fun _ h => pack_inv hr h)).trans image_id
  intro R hr R' hr' h
  exact (iden R hr).symm.trans ((congrArg (fun Y : Tr => Y.image (unpack k)) h).trans (iden R' hr'))

lemma pack_law {k n : ℕ} (hk : 3 ≤ k) {R : Tr} (hr : R ∈ outs n k) :
    (∀ d ∈ R.image (pack k), IsDiagonal (n-k+1) d) ∧
    (∀ d ∈ R.image (pack k), ∀ e ∈ R.image (pack k), ¬ Cross d e) := by
  obtain ⟨ha,hb⟩ := exterior hr
  constructor
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    have hh := ha z hz
    simp only [IsDiagonal,pack] at hh ⊢
    split_ifs <;> omega
  · intro d hd e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    have hz' := ha z hz
    have hw' := ha w hw
    have hx := hb z hz w hw
    simp only [Cross,pack] at hx ⊢
    split_ifs <;> omega

lemma split_hit {n k : ℕ} {T : Tr} (ht : T ∈ hit (tri n) (0,k)) :
    outer k T ∪ inner k T = T ∧
    (outer k T).card + (inner k T).card = n-3 := by
  obtain ⟨htri,h⟩ := in_hit.mp ht
  have hv : outer k T ∪ inner k T = T := by
    ext d
    rw [mem_union,in_outer,inner,mem_filter]
    refine ⟨fun hh => hh.elim And.left And.left, fun hd => ?_⟩
    have hx := no_x htri h hd
    simp only [Cross] at hx
    by_cases hdk : k < d.2
    · exact Or.inl ⟨hd,hdk,by omega⟩
    · exact Or.inr ⟨hd,by omega⟩
  refine ⟨hv,?_⟩
  rw [← card_union_of_disjoint, hv, (mem_tri.mp htri).1]
  rw [disjoint_left]
  intro d ho hi
  exact (not_lt_of_ge (mem_filter.mp hi).2) (in_outer.mp ho).2.1

lemma part_sizes {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {T : Tr} (ht : T ∈ hit (tri n) (0,k)) :
    (outer k T).card = n-k-2 ∧ inner k T ∈ hit (tri (k+2)) (0,k) := by
  have hm := (in_hit.mp ht).1
  have hr : outer k T ∈ outs n k := mem_image_of_mem _ ht
  obtain ⟨ha,hb⟩ := pack_law hk hr
  have hu := noncrossing_card_le _ _ ha hb
  rw [pack_card hr] at hu
  have hdi (d) (hd : d ∈ inner k T) : IsDiagonal (k+2) d := by
    obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
    have := gap_of hm hd1
    unfold IsDiagonal
    omega
  have hnc (d) (hd : d ∈ inner k T) (e) (he : e ∈ inner k T) : ¬ Cross d e :=
    no_x hm (mem_filter.mp hd).1 (mem_filter.mp he).1
  have hl := noncrossing_card_le _ _ hdi hnc
  have hc := (split_hit ht).2
  exact ⟨by omega,in_hit.mpr ⟨mem_tri.mpr ⟨by omega,hdi,hnc⟩,
    mem_filter.mpr ⟨(in_hit.mp ht).2,le_rfl⟩⟩⟩

lemma outer_size {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) {R : Tr} (hr : R ∈ outs n k) :
    R.card = n-k-2 := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hr
  exact (part_sizes hk hn hT).1

lemma outs_size {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    (outs n k).card ≤ catalan (n-k-1) := by
  have hsub : (outs n k).image (fun R => R.image (pack k)) ⊆ tri (n-k+1) := by
    intro X hx
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := pack_law hk hr
    exact mem_tri.mpr ⟨by rw [pack_card hr,outer_size hk hn hr];omega,ha,hb⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn (pack_inj (k := k) (n := n)),tri_card _ (by omega),
    show n-k+1-2=n-k-1 by omega] at h
  exact h

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

/-- The third vertex adjacent to the distinguished base on the outer side. -/
noncomputable def tip (n : ℕ) (R : Tr) : ℕ :=
  (insert (n-1) ((R.filter fun d => d.1=0).image Prod.snd)).min' (insert_nonempty _ _)

lemma tip_spec {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) {R : Tr} (hr : R ∈ outs n k) :
    k < tip n R ∧ tip n R < n ∧
    (∀ z ∈ R, (z.1 = 0 ∧ tip n R ≤ z.2) ∨
      (k ≤ z.1 ∧ (z.2 ≤ tip n R ∨ tip n R ≤ z.1))) := by
  let S := insert (n-1) ((R.filter fun d => d.1=0).image Prod.snd)
  have hmem : tip n R ∈ S := min'_mem _ _
  have hle (i) (hi : i ∈ S) : tip n R ≤ i := min'_le _ _ hi
  have hcase : tip n R = n-1 ∨ (0,tip n R) ∈ R := by
    rcases mem_insert.mp hmem with he | hi
    · exact Or.inl he
    obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp hi
    obtain ⟨hy,(hx : x=0)⟩ := mem_filter.mp hxy
    change y = tip n R at he
    rw [hx,he] at hy
    exact Or.inr hy
  have hn1 : tip n R ≤ n-1 := hle _ (mem_insert_self _ _)
  refine ⟨?_,by omega,?_⟩
  · rcases hcase with he|he
    · omega
    · exact ((exterior hr).1 _ he).2.1
  intro z hz
  obtain ⟨hd,hkz,hz'⟩ := (exterior hr).1 z hz
  rcases hz' with hz'|hz'
  · exact Or.inl ⟨hz',hle _ (mem_insert_of_mem (mem_image_of_mem Prod.snd
      (mem_filter.mpr ⟨hz,hz'⟩)))⟩
  right
  refine ⟨hz',?_⟩
  rcases hcase with he|he
  · have hv := hd.2.1
    omega
  · have hnc := (exterior hr).2 _ he _ hz
    simp only [Cross] at hnc
    omega

def bend (k r : ℕ) (z : Di) : Di := (z.1, if k < z.2 then r else z.2)

lemma bend_fact {k r : ℕ} (h : k < r) {L : Tr} (hl : L ∈ tri (k+2))
    {z : Di} (hz : z ∈ L) :
    z.1 < k ∧ z.1+2 ≤ (bend k r z).2 ∧
    (z.2 ≤ k ∧ bend k r z = z ∨ z.2=k+1 ∧ 0 < z.1 ∧ (bend k r z).2=r) := by
  have hg := gap_of hl hz
  unfold bend
  split
  · dsimp; exact ⟨by omega,by omega,Or.inr ⟨by omega,by omega,rfl⟩⟩
  · dsimp; exact ⟨by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩
end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

lemma bend_disj {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L : Tr} (hl : L ∈ tri (k+2)) :
    Disjoint R (L.image (bend k (tip n R))) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  have h1 := (exterior hr).1 _ hz
  have h2 := bend_fact (tip_spec hk hn hr).1 hl hd
  simp only [bend] at h1 h2
  split_ifs at h1 h2 <;> omega

lemma bend_inj {k r : ℕ} (hk : k < r) {L : Tr} (hl : L ∈ tri (k+2)) :
    Set.InjOn (bend k r) L := by
  intro d hd e he h
  have hd' := gap_of hl hd
  have he' := gap_of hl he
  have hh := congrArg Prod.snd h
  apply Prod.ext
  · have he1 := congrArg Prod.fst h
    exact he1
  simp only [bend] at hh
  split_ifs at hh <;> omega

lemma bend_nc {k r : ℕ} (hk : k < r) {L : Tr} (hl : L ∈ tri (k+2))
    {d e : Di} (hd : d ∈ L) (he : e ∈ L) : ¬Cross (bend k r d) (bend k r e) := by
  have hd' := gap_of hl hd
  have he' := gap_of hl he
  have hx := no_x hl hd he
  simp only [Cross,bend] at hx ⊢
  split_ifs <;> omega

lemma tip_nc {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L : Tr} (hl : L ∈ tri (k+2))
    {d e : Di} (hd : d ∈ R) (he : e ∈ L) :
    ¬Cross d (bend k (tip n R) e) := by
  have h := (exterior hr).1 d hd
  have ⟨h1,h2,h3⟩ := tip_spec hk hn hr
  have := h3 d hd
  have hx := bend_fact h1 hl he
  have hh := gap_of hl he
  simp only [Cross,bend,IsDiagonal] at hx h ⊢
  split_ifs at * <;> omega

noncomputable def fill (n k : ℕ) (R L : Tr) : Tr := R ∪ L.image (bend k (tip n R))

lemma fill_mem {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L : Tr} (hl : L ∈ tri (k+2)) :
    fill n k R L ∈ tri n := by
  obtain ⟨ht,ht',_⟩ := tip_spec hk hn hr
  rw [mem_tri]
  unfold fill
  refine ⟨?_,?_,?_⟩
  · rw [card_union_of_disjoint (bend_disj hk hn hr hl),card_image_of_injOn (bend_inj ht hl),
      outer_size hk hn hr,(mem_tri.mp hl).1]
    omega
  · intro d hd
    rcases mem_union.mp hd with h|h
    · exact ((exterior hr).1 d h).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have := gap_of hl he
    simp only [IsDiagonal,bend]
    split_ifs <;> omega
  · intro d hd e he
    rcases mem_union.mp hd with h|h <;> rcases mem_union.mp he with j|j
    · exact (exterior hr).2 d h e j
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp j
      exact tip_nc hk hn hr hl h hx
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      intro hx'
      exact tip_nc hk hn hr hl j hx (by unfold Cross at hx' ⊢;exact hx'.symm)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp j
      exact bend_nc ht hl hx hy

lemma outer_fill {n k : ℕ} (hk : 3 ≤ k) (_hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L : Tr} (hl : L ∈ tri (k+2)) :
    outer k (fill n k R L) = R := by
  ext d
  rw [in_outer,fill,mem_union]
  constructor
  · rintro ⟨h|h,h1,h2⟩
    · exact h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hx := gap_of hl he
    simp only [bend] at h1 h2
    split_ifs at h1 <;> omega
  · intro h
    exact ⟨Or.inl h,((exterior hr).1 _ h).2⟩

lemma fill_before {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L : Tr} {d : Di} (hd : d.2 ≤ k) :
    d ∈ fill n k R L ↔ d ∈ L := by
  have ht := (tip_spec hk hn hr).1
  rw [fill,mem_union,or_iff_right (show d ∉ R from
    fun h => (not_lt_of_ge hd) ((exterior hr).1 _ h).2.1)]
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    simp only [bend] at hd ⊢
    split_ifs at * <;> first | assumption | omega
  · intro h
    have he : bend k (tip n R) d = d := by simp [bend,not_lt.mpr hd]
    exact mem_image.mpr ⟨d,h,he⟩

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

lemma fill_subset {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) {L M : Tr} (hl : L ∈ tri (k+2))
    (hm : M ∈ tri (k+2)) (he : fill n k R L = fill n k R M) : L ⊆ M := by
  intro d hd
  have hi : bend k (tip n R) d ∈ (L.image (bend k (tip n R))) := mem_image_of_mem _ hd
  have hx := (disjoint_left.mp (bend_disj hk hn hr hl))
  have h : bend k (tip n R) d ∈ fill n k R L := mem_union_right _ hi
  rw [he,fill,mem_union] at h
  rcases h with h|h
  · exact (hx h hi).elim
  obtain ⟨e,he',heq⟩ := mem_image.mp h
  have hg := gap_of hl hd
  have hg' := gap_of hm he'
  have hr' := (tip_spec hk hn hr).1
  have hde : e=d := by
    apply Prod.ext
    · have he1 := congrArg Prod.fst heq
      exact he1
    have hh := congrArg Prod.snd heq
    simp only [bend] at hh
    split_ifs at hh <;> omega
  exact hde ▸ he'

lemma fill_inj {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) : Set.InjOn (fill n k R) (tri (k+2)) := by
  intro L hl M hm he
  exact Subset.antisymm (fill_subset hk hn hr hl hm he) (fill_subset hk hn hr hm hl he.symm)

lemma refill {n k : ℕ} {T : Tr} (ht : T ∈ hit (tri n) (0,k)) :
    fill n k (outer k T) (inner k T) = T := by
  have he : (inner k T).image (bend k (tip n (outer k T))) = inner k T := by
    refine (image_congr (g := id) ?_).trans image_id
    intro z hz
    have h : z.2 ≤ k := (mem_filter.mp hz).2
    simp [bend,not_lt.mpr h]
  rw [fill, he, (split_hit ht).1]

lemma hit_bound {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    (hit (tri n) (0,k)).card ≤
      (hit (tri (k+2)) (0,k)).card * (outs n k).card := by
  let g := fun p : Tr × Tr => fill n k p.2 p.1
  have hsub : hit (tri n) (0,k) ⊆
      ((hit (tri (k+2)) (0,k)) ×ˢ (outs n k)).image g := by
    intro T hT
    exact mem_image.mpr ⟨(inner k T,outer k T),mem_product.mpr
      ⟨(part_sizes hk hn hT).2,mem_image_of_mem _ hT⟩,refill hT⟩
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq (card_product _ _)))

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

def labels (k : ℕ) (T : Tr) := (Ico 1 k).filter (fun i => ear (k+2) i ∈ T)

@[simp] lemma mem_labels {k i : ℕ} {T : Tr} :
    i ∈ labels k T ↔ i ∈ Ico 1 k ∧ ear (k+2) i ∈ T := mem_filter

lemma labels_ok {k : ℕ} (hk : 3 ≤ k) (T : Tr) (ht : T ∈ tri (k+2)) :
    labels k T ⊆ Ico 1 k ∧ ∀ i ∈ labels k T, i+1 ∉ labels k T := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi hi'
  have h := mem_Ico.mp (mem_labels.mp hi).1
  exact ear_adj (by omega : 4 ≤ k+2) (by omega) ht (mem_labels.mp hi).2 (mem_labels.mp hi').2

noncomputable def hasBase (k : ℕ) := hit (tri (k+2)) (0,k)

lemma labels_joint {k : ℕ} (hk : 3 ≤ k) (T : Tr) (ht : T ∈ tri (k+2) ∪ hasBase k) :
    labels k T ⊆ Ico 1 k ∧ ∀ i ∈ labels k T, i+1 ∉ labels k T :=
  labels_ok hk T ((mem_union.mp ht).elim id (fun h => (in_hit.mp h).1))

lemma tip_last (k : ℕ) : ear (k+2) (k+1) = (0,k) := by
  simp [ear]

lemma require_hit {k : ℕ} (S : Finset ℕ) (hs : S ⊆ Ico 1 k) :
    (tri (k+2)).filter (fun T => S ⊆ labels k T) = requireEars (k+2) S := by
  ext T
  rw [mem_filter,mem_require]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i hi
    exact (mem_labels.mp (h hi)).2
  · intro h i hi
    exact mem_labels.mpr ⟨hs hi,h i hi⟩

lemma require_extra {k : ℕ} (S : Finset ℕ) (hs : S ⊆ Ico 1 k) :
    (hasBase k).filter (fun T => S ⊆ labels k T) =
      requireEars (k+2) (insert (k+1) S) := by
  ext T
  rw [mem_filter,hasBase,in_hit,mem_require]
  constructor
  · rintro ⟨⟨ht,hd⟩,he⟩
    refine ⟨ht,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · rwa [tip_last]
    exact (mem_labels.mp (he h)).2
  · rintro ⟨ht,h⟩
    exact ⟨⟨ht,by rw [←tip_last k];exact h _ (mem_insert_self _ _)⟩,
      fun i hi => mem_labels.mpr ⟨hs hi,h i (mem_insert_of_mem hi)⟩⟩

lemma labels_moments {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ)
    (hs : S ⊆ Ico 1 k) (ha : ∀ i ∈ S, i+1 ∉ S) :
    ((tri (k+2)).filter fun T => S ⊆ labels k T).card = catalan (k-S.card) ∧
    ((hasBase k).filter fun T => S ⊆ labels k T).card = catalan (k-1-S.card) := by
  have hm (i) (hi : i ∈ S) := mem_Ico.mp (hs hi)
  have hi : S ⊆ Ico 1 (k+2) := fun i h => mem_Ico.mpr ⟨(hm _ h).1,by have := hm _ h;omega⟩
  have hi' : insert (k+1) S ⊆ Ico 1 (k+2) :=
    insert_subset (mem_Ico.mpr ⟨by omega,by omega⟩) hi
  have ha' : ∀ i ∈ insert (k+1) S, i+1 ∉ insert (k+1) S := by
    intro i h he
    rcases mem_insert.mp h with h|h <;> rcases mem_insert.mp he with j|j
    · omega
    · have := hm _ j;omega
    · have := hm _ h;omega
    · exact ha _ h j
  have hnot : k+1 ∉ S := fun h => by have := hm _ h;omega
  rw [require_hit _ hs,require_extra _ hs,req_card (by omega) _ hi ha,
    req_card (by omega) _ hi' ha', card_insert_of_notMem hnot]
  simp only [Nat.add_sub_cancel]
  exact ⟨trivial,congrArg catalan (by omega)⟩

lemma base_size {k : ℕ} (hk : 3 ≤ k) : (hasBase k).card = catalan (k-1) := by
  simpa using (labels_moments hk ∅ (empty_subset _) (by simp)).2

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

/-- An outer triangulation and an exact set of marked ears specify a cell of
local completions.  Different exterior choices have disjoint images. -/
noncomputable def cell (n k : ℕ) (R : Tr) (X : Finset ℕ) : Finset Tr :=
  ((tri (k+2)).filter (fun L => labels k L = X)).image (fill n k R)

lemma mem_cell {n k : ℕ} {R T : Tr} {X : Finset ℕ} :
    T ∈ cell n k R X ↔ ∃ L ∈ tri (k+2), labels k L = X ∧ fill n k R L = T := by
  simp only [cell,mem_image,mem_filter,and_assoc]

lemma cell_num {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) (X : Finset ℕ) :
    (cell n k R X).card = ((tri (k+2)).filter fun L => labels k L = X).card := by
  apply card_image_of_injOn
  intro L hl M hm
  exact fill_inj hk hn hr (mem_filter.mp hl).1 (mem_filter.mp hm).1

lemma cell_base {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    {R : Tr} (hr : R ∈ outs n k) (X : Finset ℕ) :
    ((cell n k R X).filter fun T => (0,k) ∈ T).card =
      ((hasBase k).filter fun L => labels k L = X).card := by
  have he : (cell n k R X).filter (fun T => (0,k) ∈ T) =
      ((hasBase k).filter fun L => labels k L = X).image (fill n k R) := by
    ext T
    rw [mem_filter,mem_cell,mem_image]
    constructor
    · rintro ⟨⟨L,hl,hx,rfl⟩,hd⟩
      exact ⟨L,mem_filter.mpr ⟨in_hit.mpr ⟨hl,
        (fill_before hk hn hr (d := (0,k)) le_rfl).mp hd⟩,hx⟩,rfl⟩
    · rintro ⟨L,hl,rfl⟩
      obtain ⟨hl,hx⟩ := mem_filter.mp hl
      obtain ⟨hl,hd⟩ := in_hit.mp hl
      exact ⟨⟨L,hl,hx,rfl⟩,(fill_before hk hn hr (d := (0,k)) le_rfl).mpr hd⟩
  rw [he]
  apply card_image_of_injOn
  intro L hl M hm
  exact fill_inj hk hn hr (in_hit.mp (mem_filter.mp hl).1).1 (in_hit.mp (mem_filter.mp hm).1).1

lemma sub {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    ∀ R ∈ outs n k, ∀ X, Short.valid k X → cell n k R X ⊆ tri n := by
  intro R hr X _ T ht
  obtain ⟨L,hl,_,rfl⟩ := mem_cell.mp ht
  exact fill_mem hk hn hr hl

lemma cover {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    ∀ T ∈ tri n, (0,k) ∈ T → ∃ R ∈ outs n k, ∃ X, Short.valid k X ∧ T ∈ cell n k R X := by
  intro T ht hd
  have hv : T ∈ hit (tri n) (0,k) := in_hit.mpr ⟨ht,hd⟩
  have hl := (in_hit.mp (part_sizes hk hn hv).2).1
  exact ⟨outer k T,mem_image_of_mem _ hv,labels k (inner k T),labels_ok hk _ hl,
    mem_cell.mpr ⟨inner k T,hl,rfl,refill hv⟩⟩

lemma uniq {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    ∀ R ∈ outs n k, ∀ X, Short.valid k X → ∀ S ∈ outs n k, ∀ Y, Short.valid k Y →
      ∀ T ∈ cell n k R X, T ∈ cell n k S Y → R = S ∧ X = Y := by
  intro R hr X _ S hs Y _ T ht hu
  obtain ⟨L,hl,rfl,rfl⟩ := mem_cell.mp ht
  obtain ⟨M,hm,rfl,he⟩ := mem_cell.mp hu
  have h : S = R := by rw [← outer_fill hk hn hs hm, he, outer_fill hk hn hr hl]
  subst S
  exact ⟨rfl,congrArg (labels k) (fill_inj hk hn hr hl hm he.symm)⟩

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

lemma short_ear {n k i : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) (hi : i ∈ Ico 1 k) :
    ear (k+2) i = ear n i ∧ ear (k+2) i ≠ (0,k) ∧ (ear (k+2) i).2 ≤ k := by
  obtain ⟨hi,hk'⟩ := mem_Ico.mp hi
  rw [ear_mid hi (by omega : i+1 < k+2),ear_mid hi (by omega : i+1 < n)]
  refine ⟨rfl,?_,by dsimp;omega⟩
  intro h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  dsimp at ha hb
  omega

lemma keep {n k : ℕ} {W : Finset Di} (h : GoodCut n k W) :
    ∀ R ∈ outs n k, ∀ X, Short.valid k X → ∀ T ∈ cell n k R X,
      (R ∩ W) ∪ X.image (ear (k+2)) ⊆ W.erase (0,k) ∩ T := by
  intro R hr X _ T ht z hz
  obtain ⟨L,hl,rfl,rfl⟩ := mem_cell.mp ht
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨hrz,hwz⟩ := mem_inter.mp hz
    have hz' := ((exterior hr).1 _ hrz).2.1
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨by rintro rfl;omega,hwz⟩,mem_union_left _ hrz⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,he⟩ := mem_labels.mp hi
  obtain ⟨hk,hn,_,hw,_⟩ := h
  obtain ⟨heq,hne,hend⟩ := short_ear hk hn hi
  have hi' := mem_Ico.mp hi
  refine mem_inter.mpr ⟨mem_erase.mpr ⟨hne,?_⟩,(fill_before hk hn hr hend).mpr he⟩
  rw [heq]
  exact hw (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)

lemma short_chord {n k : ℕ} {W : Finset Di} (h : GoodCut n k W)
    {z : Di} (hz : z ∈ W.erase (0,k)) (he : z.2 ≤ k) :
    ∃ i ∈ Ico 1 k, ear (k+2) i = z := by
  obtain ⟨hk,hn,_,_,hall⟩ := h
  obtain ⟨hne,hw⟩ := mem_erase.mp hz
  obtain ⟨hdiag,hspan⟩ := hall z hw
  have hh : z.1 ≠ 0 ∨ z.2 ≠ k := by
    by_contra! hx
    exact hne (Prod.ext hx.1 hx.2)
  unfold IsDiagonal at hdiag
  unfold spanD at hspan
  have hgap : z.1 + 2 = z.2 := by omega
  refine ⟨z.1+1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [ear_mid (by omega : 0 < z.1+1) (by omega : z.1+1+1 < k+2)]
  exact Prod.ext rfl hgap

lemma cut {n k : ℕ} {W : Finset Di} (h : GoodCut n k W) :
    ∀ R ∈ outs n k, ∀ X, Short.valid k X → ∀ T ∈ cell n k R X,
      ∀ V ∈ tri n, (0,k) ∈ V → ∀ z ∈ W.erase (0,k), z ∈ T → z ∈ V →
        z ∈ (R ∩ W) ∪ X.image (ear (k+2)) := by
  intro R hr X _ T ht V hv hd z hz htz hvz
  obtain ⟨L,hl,rfl,rfl⟩ := mem_cell.mp ht
  have hk := h.1
  have hn := h.2.1
  rcases le_or_gt z.2 k with he|he
  · obtain ⟨i,hi,rfl⟩ := short_chord h hz he
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_labels.mpr
      ⟨hi,(fill_before hk hn hr he).mp htz⟩,rfl⟩)
  have hx := no_x hv hd hvz
  simp only [Cross] at hx
  apply mem_union_left
  apply mem_inter.mpr
  refine ⟨?_,mem_of_mem_erase hz⟩
  rw [← outer_fill hk hn hr hl]
  exact in_outer.mpr ⟨htz,he,by omega⟩

lemma adj {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ n) :
    ∀ i, 1 ≤ i → i+1 < k → ∀ T ∈ tri n, ear (k+2) i ∈ T → ear (k+2) (i+1) ∉ T := by
  intro i hi hi' T ht
  rw [(short_ear hk hn (i := i) (mem_Ico.mpr ⟨hi,by omega⟩)).1,
    (short_ear hk hn (i := i+1) (mem_Ico.mpr ⟨by omega,hi'⟩)).1]
  exact ear_adj (by omega) (by omega) ht

end Pocket

end OMA.P_mo_114646

namespace OMA.P_mo_114646
open Finset OMA.S_mo_114646

namespace Pocket

theorem squeeze : Squeeze := by
  intro n k W h h5
  have hk := h.1
  have hn := h.2.1
  have ha := Walk.short k ⟨hk,h5⟩ (tri (k+2)) (hasBase k) (labels k)
    (labels_joint hk) (labels_moments hk)
  refine Short.eliminate k ⟨hk,h5⟩ (tri n) W (0,k) h.2.2.1 (outs n k) (ear (k+2))
    (fun R => R ∩ W) (cell n k) (sub hk hn) (cover hk hn) (uniq hk hn) (keep h) (cut h)
    (adj hk hn) ?_ ?_
  · intro R hr X hx
    rw [cell_base hk hn hr]
    exact (ha X hx).1
  · intro R hr X hx
    rw [cell_num hk hn hr]
    exact (ha X hx).2

lemma six_catalan : catalan (6-1) = 42 := by
  have h4 := Walk.cat_rec 3
  have h5 := Walk.cat_rec 4
  norm_num only [catalan_three, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at h4 h5 ⊢
  omega

theorem bridge : Bridge := by
  intro n k W h h6
  have hk := h.1
  have hn := h.2.1
  have hb : 35 * (catalan (k-1) * (outs n k).card) < 13 * catalan (n-3) :=
    (Nat.mul_le_mul_left 35 (Nat.mul_le_mul_left _ (outs_size hk hn))).trans_lt
      (Walk.star n k h6 hn).1
  refine Long.step k (catalan (n-3)) h6 (tri n) W (0,k) (outs n k) (ear (k+2))
    (fun R => R ∩ W) (cell n k) (sub hk hn) (cover hk hn) (uniq hk hn) (keep h) (cut h)
    ?_ ?_ ?_ ?_ ?_
  · intro R hr X _
    rw [cell_base hk hn hr,cell_num hk hn hr]
    exact Walk.small k (by omega) _ _ _ (labels_joint hk) (labels_moments hk) X
  · intro R hr X _ hx
    rw [cell_base hk hn hr,cell_num hk hn hr]
    rcases le_or_gt 7 k with h7|h7
    · exact (Walk.ratio k h7 _ _ _ (labels_joint hk) (labels_moments hk) X).1
    have he : k = 6 := by omega
    subst k
    exact (Walk.six _ _ _ (labels_joint hk) (labels_moments hk) X).1 (hx.resolve_left (by omega))
  · rintro rfl R hr
    rw [cell_base hk hn hr]
    exact (Walk.six _ _ _ (labels_joint hk) (labels_moments hk) {1,3,5}).2 rfl
  · have ht : (hit (tri n) (0,k)).card ≤ (hasBase k).card * (outs n k).card := hit_bound hk hn
    rw [base_size hk] at ht
    exact (Nat.mul_le_mul_left 35 ht).trans_lt hb
  · rintro rfl
    rwa [six_catalan] at hb

end Pocket

end OMA.P_mo_114646

open OMA.P_mo_114646 in
theorem OMA.solution : type_of% @OMA.S_mo_114646.main := by
  exact finish Pocket.squeeze Pocket.bridge all_ears few_ears
