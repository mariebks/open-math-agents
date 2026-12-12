import PolyBase

namespace PolyOrder
open Finset OMA.S_mo_510284

theorem rect_card (r : ℕ × ℕ) : (rectangle r).card = r.1 * r.2 := by
  have inj : Function.Injective (fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ))) := by
    intro a b hab
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst hab))
      (Int.ofNat_inj.mp (congrArg Prod.snd hab))
  unfold rectangle
  rw [card_image_of_injective _ inj]
  change (range r.1 ×ˢ range r.2).card = _
  rw [card_product, card_range, card_range]

/-- Count the bottom strip in full and only the part of the left strip above it. -/
theorem strip_area {s : Finset (Finset Cell)} {r : ℕ × ℕ} {d A : ℕ}
    (h : d ≤ r.2) (ha : ∀ q ∈ s, q.card = A)
    (hd : ∀ q ∈ s, ∀ u ∈ s, q ≠ u → Disjoint q u)
    (hin : ∀ q ∈ s, ∀ z ∈ q, z ∈ rectangle r ∧ (z.1 < (d : ℤ) ∨ z.2 < (d : ℤ))) :
    s.card * A + d * d ≤ d * (r.1 + r.2) := by
  let up : Cell → Cell := fun z => (z.1, z.2 + (d : ℤ))
  have cover : s.biUnion id ⊆ rectangle (r.1, d) ∪ (rectangle (d, r.2 - d)).image up := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := mem_biUnion.mp hz
    obtain ⟨hb, hs⟩ := hin q hq z hzq
    obtain ⟨hx₀, hx, hy₀, hy⟩ := mem_board.mp hb
    apply mem_union.mpr
    by_cases low : z.2 < (d : ℤ)
    · exact Or.inl (mem_board.mpr ⟨hx₀, hx, hy₀, low⟩)
    · refine Or.inr (mem_image.mpr ⟨(z.1, z.2 - (d : ℤ)), ?_, ?_⟩)
      · apply mem_board.mpr
        exact ⟨hx₀, hs.resolve_right low, by omega, by omega⟩
      · simp [up]
  have disj : (s : Set (Finset Cell)).PairwiseDisjoint id := by
    intro q hq u hu hne
    exact hd q hq u hu hne
  have bound : s.card * A ≤ r.1 * d + d * (r.2 - d) := by
    calc
      s.card * A = ∑ q ∈ s, q.card := (sum_const_nat (s := s) (f := card) ha).symm
      _ = (s.biUnion id).card := (card_biUnion disj).symm
      _ ≤ (rectangle (r.1, d) ∪ (rectangle (d, r.2 - d)).image up).card :=
        card_le_card cover
      _ ≤ (rectangle (r.1, d)).card + ((rectangle (d, r.2 - d)).image up).card :=
        card_union_le _ _
      _ ≤ (rectangle (r.1, d)).card + (rectangle (d, r.2 - d)).card :=
        Nat.add_le_add_left card_image_le _
      _ = _ := by rw [rect_card, rect_card]
  refine (Nat.add_le_add_right bound (d * d)).trans ?_
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel h, Nat.mul_comm r.1 d, Nat.mul_add]

end PolyOrder

#print axioms PolyOrder.rect_card
#print axioms PolyOrder.strip_area
