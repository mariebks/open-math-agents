import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DominoGrid

open Finset

variable {ι : Type}

/-- A subcover of a family of integer intervals, of multiplicity at most two. -/
theorem thin_cover (S : Finset ι) (I : ι → Finset ℕ)
    (hI : ∀ i ∈ S, ∀ x ∈ I i, ∀ y ∈ I i, ∀ z, x ≤ z → z ≤ y → z ∈ I i) :
    ∃ T : Finset ι, T ⊆ S ∧ T.biUnion I = S.biUnion I ∧
      ∀ x, (T.filter (fun i => x ∈ I i)).card ≤ 2 := by
  classical
  let covers := S.powerset.filter fun T => T.biUnion I = S.biUnion I
  have hs : S ∈ covers := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image covers Finset.card ⟨S,hs⟩
  obtain ⟨hsub,he⟩ := mem_filter.mp hT
  have ht : T ⊆ S := mem_powerset.mp hsub
  have priv (i : ι) (hi : i ∈ T) :
      ∃ p : ℕ, p ∈ I i ∧ ∀ j ∈ T, p ∈ I j → i = j := by
    have hneq : (T.erase i).biUnion I ≠ T.biUnion I := by
      intro eq
      have hl := hmin (T.erase i) (mem_filter.mpr ⟨mem_powerset.mpr
        ((erase_subset _ _).trans ht),eq.trans he⟩)
      exact (Nat.not_le_of_lt (card_erase_lt_of_mem hi)) hl
    have hns : ¬ T.biUnion I ⊆ (T.erase i).biUnion I := by
      intro hh
      apply hneq
      refine Subset.antisymm ?_ hh
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,hx⟩
    obtain ⟨p,hp,hout⟩ := not_subset.mp hns
    have unique (j : ι) (hj : j ∈ T) (hm : p ∈ I j) : i = j := by
      by_contra hne
      exact hout (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm hne,hj⟩,hm⟩)
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hp
    exact ⟨p,by rw [unique j hj hm]; exact hm,unique⟩
  choose! p hp hu using priv
  refine ⟨T,ht,he,?_⟩
  intro x
  let A := T.filter fun i => x ∈ I i
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha,hlo⟩ := exists_min_image A p hA
    obtain ⟨b,hb,hhi⟩ := exists_max_image A p hA
    have sub : A ⊆ ({a,b} : Finset ι) := by
      intro i hi
      have hit := (mem_filter.mp hi).1
      obtain ⟨hat,hxa⟩ := mem_filter.mp ha
      obtain ⟨hbt,hxb⟩ := mem_filter.mp hb
      rcases le_total (p i) x with h|h
      · exact mem_insert.mpr (Or.inl (hu i hit a hat
          (hI a (ht hat) _ (hp a hat) _ hxa _ (hlo i hi) h)))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hu i hit b hbt
          (hI b (ht hbt) _ hxb _ (hp b hbt) _ h (hhi i hi)))))
    exact (card_le_card sub).trans card_le_two
  · change A.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp hA]

/-- Charge the length of each projected interval to a local budget and the defect
mass in that interval. Pay each budget at most once and each defect at most twice. -/
theorem charge_intervals (S : Finset ι) (I : ι → Finset ℕ)
    (hI : ∀ i ∈ S, ∀ x ∈ I i, ∀ y ∈ I i, ∀ z, x ≤ z → z ≤ y → z ∈ I i)
    (U : Finset ℕ) (d : ℕ → ℕ) (cost : ι → ℕ)
    (hsub : ∀ i ∈ S, I i ⊆ U)
    (hcost : ∀ i ∈ S, (I i).card ≤ 2 * cost i + ∑ x ∈ I i, d x) :
    (S.biUnion I).card ≤ 2 * ∑ i ∈ S, cost i + 2 * ∑ x ∈ U, d x := by
  classical
  obtain ⟨T,ht,he,hcover⟩ := thin_cover S I hI
  have charge (i : ι) (hi : i ∈ T) :
      (I i).card ≤ 2 * cost i + ∑ x ∈ U, (if x ∈ I i then d x else 0) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i (ht hi))]
    exact hcost i (ht hi)
  rw [← he]
  refine (card_biUnion_le).trans ((sum_le_sum charge).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (sum_le_sum_of_subset ht)) ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (hcover x)

end DominoGrid

namespace DominoGrid
open Finset

variable {ι : Type}

/-- Dual round trip split into simple circuits. The circuit visiting the exterior
may use the entire defect budget. Each other circuit pays only the defects whose
projections lie in its own interval. The signed imbalance is the difference of
the cost in the reverse direction and the cost in the chosen direction. -/
theorem round_trip (S : Finset ι) (I : ι → Finset ℕ)
    (hI : ∀ i ∈ S, ∀ x ∈ I i, ∀ y ∈ I i, ∀ z, x ≤ z → z ≤ y → z ∈ I i)
    (U : Finset ℕ) (d : ℕ → ℕ) (cost rev : ι → ℕ)
    (hsub : ∀ i ∈ S, I i ⊆ U)
    (hw : ∀ i ∈ S, (I i).card ≤ cost i + rev i)
    (himb : ∀ i ∈ S, rev i ≤ cost i + ∑ x ∈ I i, d x)
    (E : Finset ℕ) (out back : ℕ) (he : E.card ≤ out + back)
    (hout : back ≤ out + ∑ x ∈ U, d x)
    (n a b : ℕ) (ht : out + ∑ i ∈ S, cost i = a+b)
    (hc : n / 2 ≤ (E ∪ S.biUnion I).card) :
    n / 2 ≤ 3 * ∑ x ∈ U, d x + 2 * (a + b) := by
  have hcost (i : ι) (hi : i ∈ S) :
      (I i).card ≤ 2 * cost i + ∑ x ∈ I i, d x := by
    have h₁ := hw i hi
    have h₂ := himb i hi
    omega
  have h := charge_intervals S I hI U d cost hsub hcost
  have hu := hc.trans (card_union_le _ _)
  omega

/-- Quantitative consequence for at most n/100 holes, including odd board sizes. -/
theorem levels {n holes D a b : ℕ}
    (hn : 1000 ≤ n) (hh : 100 * holes ≤ n) (hD : D ≤ 4 * holes + 4)
    (ht : n / 2 ≤ 3 * D + 2 * (a+b)) :
    8 * (n/100) ≤ a ∨ 8 * (n/100) ≤ b := by
  omega

/-- If there are 2r candidate strands at the centre, deleting all those touching
a hole costs at most one per hole. Choose the larger of the two directions. -/
theorem strands {n holes east west : ℕ}
    (hh : 100 * holes ≤ n) (h : 2 * (n/100) ≤ east + west + holes) :
    n/100 ≤ 2 * east ∨ n/100 ≤ 2 * west := by
  omega

theorem quadratic {n k len : ℕ}
    (hn : 1000 ≤ n) (hk : n/100 ≤ 2 * k)
    (hp : (n/100 - 1) * (k - 1) ≤ len) : n^2 ≤ 40000 * len := by
  have h₁ : n ≤ 125 * (n/100 - 1) := by omega
  have h₂ : n ≤ 320 * (k - 1) := by omega
  rw [pow_two]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left 40000 hp

end DominoGrid

#print axioms DominoGrid.thin_cover
#print axioms DominoGrid.charge_intervals
#print axioms DominoGrid.round_trip
#print axioms DominoGrid.levels
#print axioms DominoGrid.strands
#print axioms DominoGrid.quadratic
