import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Binary eigenvectors of a putative Conway graph

The hypotheses are exactly those of MSE 4740065 (statement by @CrimsonSithria).
This file gives necessary conditions only. The existence question remains open.
-/

namespace OMA.S_mse_4740065
open SimpleGraph Finset

abbrev V := Fin 99

def NonEdgesAreDiagonals (G : SimpleGraph V) : Prop :=
  Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

noncomputable def nbr (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact (G.neighborSet x).toFinset

variable {G : SimpleGraph V} {x y : V}

@[simp] lemma mem_nbr : y ∈ nbr G x ↔ G.Adj x y := by
  classical
  simp [nbr]

lemma edge_count (hl : G.LocallyLinear) (h : G.Adj x y) :
    (nbr G x ∩ nbr G y).card = 1 := by
  obtain ⟨t, ht, hx, hy⟩ := hl.2 h
  obtain ⟨z, hz, he⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < t.card by rw [ht.card_eq]; simp [h.ne])
  simp only [mem_insert, mem_singleton, not_or] at he
  refine card_eq_one.mpr ⟨z, ?_⟩
  ext w
  simp only [mem_inter, mem_nbr, mem_singleton]
  constructor
  · rintro ⟨hxw, hyw⟩
    have hw : G.IsNClique 3 {x,y,w} := is3Clique_triple_iff.mpr ⟨h,hxw,hyw⟩
    have eq : t = {x,y,w} := by
      by_contra hn
      exact h.ne (hl.1 (mem_cliqueSet_iff.mpr ht) (mem_cliqueSet_iff.mpr hw) hn
        (show x ∈ (t ∩ ({x,y,w} : Finset V) : Set V) from ⟨hx, by simp⟩)
        (show y ∈ (t ∩ ({x,y,w} : Finset V) : Set V) from ⟨hy, by simp⟩))
    rw [eq] at hz
    simp [he.1, he.2] at hz
    exact hz.symm
  · rintro rfl
    exact ⟨ht.isClique hx hz (Ne.symm he.1), ht.isClique hy hz (Ne.symm he.2)⟩

noncomputable def count (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := (nbr G x ∩ S).card

lemma indicator (T S : Finset V) :
    (∑ i ∈ T, if i ∈ S then 1 else 0 : ℕ) = (T ∩ S).card := by
  rw [← sum_filter]
  simp [show T.filter (· ∈ S) = T ∩ S by ext; simp]

lemma incidence (G : SimpleGraph V) (x : V) (S : Finset V) :
    ∑ y ∈ nbr G x, count G S y = ∑ z ∈ S, count G (nbr G z) x := by
  unfold count
  conv_lhs => arg 2; ext i; rw [inter_comm, ← indicator]
  conv_rhs => arg 2; ext j; rw [← indicator]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj j i from fun h' => h h'.symm]

lemma local_sum (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (x : V) (S : Finset V) :
    (∑ y ∈ nbr G x, count G S y) + count G S x + (if x ∈ S then 2 else 0) =
      2 * S.card + (if x ∈ S then (nbr G x).card else 0) := by
  have h : ∀ z ∈ S, count G (nbr G z) x + (if z ∈ nbr G x then 1 else 0) +
      (if x = z then 2 else 0) = 2 + (if x = z then (nbr G x).card else 0) := by
    intro z _
    by_cases he : x = z
    · subst z
      simp [count, Nat.add_comm]
    by_cases ha : G.Adj x z
    · simp [count, edge_count hl ha, ha, he]
    have hn : (nbr G x ∩ nbr G z).card = 2 := by
      classical
      rw [← Set.ncard_coe_finset, coe_inter]
      simpa [nbr] using hd he ha
    simp [count, hn, ha, he]
  have heq := sum_congr (s₁ := S) rfl h
  rw [incidence]
  simp only [sum_add_distrib, indicator, sum_ite_eq, sum_const, smul_eq_mul] at heq
  rw [inter_comm S, Nat.mul_comm S.card] at heq
  exact heq

lemma same_degree (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (ha : G.Adj x y) : (nbr G x).card = (nbr G y).card := by
  have h₁ := local_sum hl hd x (nbr G y)
  have h₂ := local_sum hl hd y (nbr G x)
  have he : (∑ z ∈ nbr G x, count G (nbr G y) z) =
      ∑ z ∈ nbr G y, count G (nbr G x) z := by
    rw [incidence]
    apply sum_congr rfl
    intro z _
    exact congrArg card (inter_comm _ _)
  rw [he, if_pos (mem_nbr.mpr ha.symm), if_pos (mem_nbr.mpr ha.symm)] at h₁
  rw [if_pos (mem_nbr.mpr ha), if_pos (mem_nbr.mpr ha)] at h₂
  have hc : count G (nbr G y) x = count G (nbr G x) y := congrArg card (inter_comm _ _)
  omega

theorem regular (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (x : V) : (nbr G x).card = 14 := by
  have h := local_sum hl hd x univ
  have he : (∑ y ∈ nbr G x, count G univ y) = (nbr G x).card * (nbr G x).card := by
    calc
      _ = ∑ _y ∈ nbr G x, (nbr G x).card := by
        apply sum_congr rfl
        intro y hy
        simpa [count] using (same_degree hl hd (mem_nbr.mp hy)).symm
      _ = _ := by simp
  rw [he] at h
  simp [count, show (univ : Finset V).card = 99 by simp [V]] at h
  nlinarith

/-- The support of the result of multiplying a binary vector by adjacency. -/
noncomputable def oddSet (G : SimpleGraph V) (S : Finset V) :=
  univ.filter (fun x => count G S x % 2 = 1)

lemma odd_mem {S : Finset V} : x ∈ oddSet G S ↔ count G S x % 2 = 1 := by
  simp [oddSet]

/-- A binary projection, written entirely in terms of cardinalities. -/
theorem project (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (S : Finset V) (x : V) :
    count G (oddSet G S) x % 2 = count G S x % 2 := by
  have ha : ∀ y ∈ nbr G x, count G S y =
      (if y ∈ oddSet G S then 1 else 0) + 2 * (count G S y / 2) := by
    intro y _
    split
    · rename_i hy
      have := odd_mem.mp hy
      omega
    · rename_i hy
      have : count G S y % 2 ≠ 1 := mt odd_mem.mpr hy
      omega
  have he := sum_congr (s₁ := nbr G x) rfl ha
  rw [sum_add_distrib, indicator, ← mul_sum] at he
  have hh := local_sum hl hd x S
  rw [regular hl hd x, he] at hh
  unfold count at hh ⊢
  split at hh <;> omega

/-- The parity condition is imposed only at vertices outside the support. -/
def ExteriorEven (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∉ S, count G S x % 2 = 0

variable {S : Finset V}

lemma lower (hp : ExteriorEven G S) (hx : x ∈ S) (y : V) (hy : y ∈ nbr G x) :
    2 ≤ count G S y + (if y ∈ S then 1 else 0) := by
  have hc : 0 < count G S y :=
    card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_nbr.mpr (mem_nbr.mp hy).symm,hx⟩⟩
  split
  · omega
  · rename_i hn
    have := hp y hn
    omega

lemma coverage (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G) (hx : x ∈ S) :
    (∑ y ∈ nbr G x, (count G S y + if y ∈ S then 1 else 0)) = 12 + 2 * S.card := by
  rw [sum_add_distrib, indicator]
  have h := local_sum hl hd x S
  rw [regular hl hd, if_pos hx, if_pos hx] at h
  change (∑ y ∈ nbr G x, count G S y) + count G S x = _
  omega

theorem minimum (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (hne : S.Nonempty) : 8 ≤ S.card := by
  obtain ⟨x,hx⟩ := hne
  have h := sum_le_sum (lower hp hx)
  rw [coverage hl hd hx, sum_const, smul_eq_mul, regular hl hd] at h
  omega

lemma tight (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (hw : S.card = 8) (hy : 0 < count G S y) :
    count G S y + (if y ∈ S then 1 else 0) = 2 := by
  obtain ⟨x,hx⟩ := card_pos.mp hy
  obtain ⟨ha,hs⟩ := mem_inter.mp hx
  have hm : y ∈ nbr G x := mem_nbr.mpr (mem_nbr.mp ha).symm
  have h := lower hp hs y hm
  by_contra hn
  have hh := sum_lt_sum (lower hp hs) ⟨y,hm,by omega⟩
  rw [coverage hl hd hs, sum_const, smul_eq_mul, regular hl hd, hw] at hh
  omega

lemma subset_support (hp : ExteriorEven G S) : oddSet G S ⊆ S := by
  intro y hy
  by_contra h
  have := hp y h
  have := odd_mem.mp hy
  omega

lemma projected_even (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (S : Finset V) : ExteriorEven G (oddSet G S) := by
  intro x hx
  rw [project hl hd]
  have : count G S x % 2 ≠ 1 := mt odd_mem.mpr hx
  omega

lemma residual_even (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (x : V) : count G (S \ oddSet G S) x % 2 = 0 := by
  have hs : nbr G x ∩ oddSet G S ⊆ nbr G x ∩ S :=
    inter_subset_inter (Subset.refl _) (subset_support hp)
  have he : count G (S \ oddSet G S) x = count G S x - count G (oddSet G S) x := by
    unfold count
    rw [← card_sdiff_of_subset hs]
    apply congrArg card
    ext y
    simp only [mem_inter,mem_sdiff]
    tauto
  have hc : count G (oddSet G S) x ≤ count G S x := card_le_card hs
  have := project hl hd S x
  omega

/-- Any mixed support splits into two nonempty supports of size at least eight. -/
theorem small_support (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (hw : S.card < 16) :
    oddSet G S = ∅ ∨ oddSet G S = S := by
  by_cases h : oddSet G S = ∅
  · exact Or.inl h
  right
  have ho := minimum hl hd (projected_even hl hd S) (nonempty_iff_ne_empty.mpr h)
  have hi := subset_support hp
  apply eq_of_subset_of_card_le hi
  by_contra hn
  have he : ExteriorEven G (S \ oddSet G S) := fun x _ => residual_even hl hd hp x
  have hc := card_sdiff_of_subset hi
  have hr := minimum hl hd he (card_pos.mp (by omega))
  omega

/-- Equality forces either an independent set or a perfect matching,
and all vertices outside the set see zero or two vertices of it. -/
theorem equality_case (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (hw : S.card = 8) :
    ∃ b : ℕ, b ≤ 1 ∧ (∀ x ∈ S, count G S x = b) ∧
      ∀ x ∉ S, count G S x = 0 ∨ count G S x = 2 := by
  have he : ∀ x ∉ S, count G S x = 0 ∨ count G S x = 2 := by
    intro x hx
    by_cases h : count G S x = 0
    · exact Or.inl h
    right
    simpa [hx] using tight hl hd hp hw (Nat.pos_of_ne_zero h)
  have lo : ∀ x ∈ S, count G S x ≤ 1 := by
    intro x hx
    by_cases h : count G S x = 0
    · omega
    have hh := tight hl hd hp hw (Nat.pos_of_ne_zero h)
    rw [if_pos hx] at hh
    omega
  rcases small_support hl hd hp (by omega) with h|h
  · refine ⟨0,by decide,?_,he⟩
    intro x hx
    have ho : x ∉ oddSet G S := by simp [h]
    have := mt odd_mem.mpr ho
    have := lo x hx
    omega
  · refine ⟨1,by decide,?_,he⟩
    intro x hx
    have := odd_mem.mp (show x ∈ oddSet G S by rw [h]; exact hx)
    have := lo x hx
    omega

lemma total_count (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (S : Finset V) : (∑ x : V, count G S x) = 14 * S.card := by
  calc
    _ = ∑ x : V, ∑ y ∈ S, if x ∈ nbr G y then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      unfold count
      rw [inter_comm, ← indicator]
      apply sum_congr rfl
      intro y _
      by_cases h : G.Adj x y
      · simp [h, h.symm]
      · simp [h, show ¬ G.Adj y x from fun h' => h h'.symm]
    _ = _ := by
      rw [sum_comm]
      simp [indicator, regular hl hd, Nat.mul_comm]

/-- Partition the vertices by support membership and the two possible
exterior counts. All three sets have fixed sizes and neighbor counts. -/
theorem equitable (hl : G.LocallyLinear) (hd : NonEdgesAreDiagonals G)
    (hp : ExteriorEven G S) (hw : S.card = 8) :
    ∃ (b : ℕ) (T U : Finset V), b ≤ 1 ∧
      (∀ x, x ∈ T ↔ count G S x = 2) ∧
      (∀ x, x ∈ U ↔ x ∉ S ∧ count G S x = 0) ∧
      T.card = 56 - 4*b ∧ U.card = 35 + 4*b ∧
      (∀ x ∈ S, count G S x = b ∧ count G T x = 14-b ∧ count G U x = 0) ∧
      (∀ x ∈ T, count G S x = 2 ∧ count G T x = 7-b ∧ count G U x = 5+b) ∧
      (∀ x ∈ U, count G S x = 0 ∧ count G T x = 8 ∧ count G U x = 6) := by
  obtain ⟨b,hb,hi,he⟩ := equality_case hl hd hp hw
  let T := univ.filter (fun x => count G S x = 2)
  let U := univ.filter (fun x => x ∉ S ∧ count G S x = 0)
  have ht (x : V) : x ∈ T ↔ count G S x = 2 := by simp [T]
  have hu (x : V) : x ∈ U ↔ x ∉ S ∧ count G S x = 0 := by simp [U]
  have hns {x : V} (hx : x ∈ T) : x ∉ S := by
    intro hm
    have := hi x hm
    have := (ht x).mp hx
    omega
  have cells (W : Finset V) :
      (W ∩ S).card + (W ∩ T).card + (W ∩ U).card = W.card := by
    have h : ∀ x ∈ W, (if x ∈ S then 1 else 0) + (if x ∈ T then 1 else 0) +
        (if x ∈ U then 1 else 0) = (1 : ℕ) := by
      intro x _
      by_cases hs : x ∈ S
      · simp [hs, show x ∉ T from fun hx => hns hx hs, hu]
      rcases he x hs with hx|hx <;> simp [ht, hu, hs, hx]
    simpa only [sum_add_distrib, indicator, sum_const, smul_eq_mul, mul_one] using
      sum_congr (s₁ := W) rfl h
  have weight (W : Finset V) :
      (∑ x ∈ W, count G S x) = b * (W ∩ S).card + 2 * (W ∩ T).card := by
    have h : ∀ x ∈ W, count G S x =
        b * (if x ∈ S then 1 else 0) + 2 * (if x ∈ T then 1 else 0) := by
      intro x _
      by_cases hs : x ∈ S
      · simp [hi x hs, hs, show x ∉ T from fun hx => hns hx hs]
      rcases he x hs with hx|hx <;> simp [ht, hs, hx]
    simpa only [sum_add_distrib, ← mul_sum, indicator] using sum_congr (s₁ := W) rfl h
  have row (x : V) :
      count G S x + count G T x + count G U x = 14 ∧
      b * count G S x + 2 * count G T x + count G S x +
        (if x ∈ S then 2 else 0) = 16 + (if x ∈ S then 14 else 0) := by
    refine ⟨(cells (nbr G x)).trans (regular hl hd x), ?_⟩
    have h := local_sum hl hd x S
    rw [weight, hw, regular hl hd] at h
    exact h
  have sizes := cells univ
  have mass := weight univ
  rw [total_count hl hd, hw, univ_inter, univ_inter, hw] at mass
  simp only [univ_inter, hw, card_univ, V, Fintype.card_fin] at sizes
  refine ⟨b,T,U,hb,ht,hu,by omega,by omega,?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,e⟩ := row x
    rw [if_pos hx, if_pos hx, hi x hx] at e
    have := hi x hx
    rcases (show b = 0 ∨ b = 1 by omega) with h|h <;> rw [h] at e <;> omega
  · intro x hx
    obtain ⟨r,e⟩ := row x
    have hs := hns hx
    have := (ht x).mp hx
    rw [if_neg hs, if_neg hs, (ht x).mp hx] at e
    omega
  · intro x hx
    obtain ⟨r,e⟩ := row x
    obtain ⟨hs,hc⟩ := (hu x).mp hx
    rw [if_neg hs, if_neg hs, hc, mul_zero] at e
    omega

end OMA.S_mse_4740065

#print axioms OMA.S_mse_4740065.local_sum

#print axioms OMA.S_mse_4740065.regular

#print axioms OMA.S_mse_4740065.project
#print axioms OMA.S_mse_4740065.minimum
#print axioms OMA.S_mse_4740065.tight

#print axioms OMA.S_mse_4740065.small_support
#print axioms OMA.S_mse_4740065.equality_case

#print axioms OMA.S_mse_4740065.equitable
#print axioms OMA.S_mse_4740065.total_count

