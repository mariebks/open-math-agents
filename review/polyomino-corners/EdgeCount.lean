import PolyBase

namespace PolyOrder
open Finset OMA.S_mo_510284

/- Enumerate the cells of one side and inject them into the union of the
corresponding tile edges. Only coverage is needed for this inequality. -/
private theorem side_covered {r : ℕ × ℕ} {tiles : Finset (Finset Cell)}
    (hc : tiles.biUnion id = rectangle r) {n : ℕ} {g : Finset Cell → Finset Cell}
    (f : ℕ → Cell) (hf : Function.Injective f)
    (hb : ∀ i < n, f i ∈ rectangle r)
    (hg : ∀ i (q : Finset Cell), f i ∈ q → f i ∈ g q) :
    n ≤ ∑ q ∈ tiles, (g q).card := by
  calc
    n = (range n).card := (card_range n).symm
    _ ≤ (tiles.biUnion g).card := by
      refine card_le_card_of_injOn f ?_ hf.injOn
      intro i hi
      have h := hb i (mem_range.mp hi)
      rw [← hc] at h
      obtain ⟨q, hq, hiq⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨q, hq, hg i q hiq⟩
    _ ≤ _ := card_biUnion_le

private theorem opposite_edges (f : Bool → Finset Cell) {e : ℕ}
    (hs : ¬ ((f false).Nonempty ∧ (f true).Nonempty))
    (he : ∀ a, (f a).card ≤ e) :
    (f false).card + (f true).card ≤ e ∧
      ((f false).card + (f true).card = 0 ∨ ∃ a, (f a).Nonempty) := by
  rcases (f false).eq_empty_or_nonempty with h | h
  · refine ⟨by simpa [h] using he true, ?_⟩
    rcases (f true).eq_empty_or_nonempty with k | k
    · exact Or.inl (by simp [h, k])
    · exact Or.inr ⟨true, k⟩
  · have k : f true = ∅ := not_nonempty_iff_eq_empty.mp (fun t => hs ⟨h, t⟩)
    exact ⟨by simpa [k] using he false, Or.inr ⟨false, h⟩⟩

private def cornerCredit (r : ℕ × ℕ) (e : ℕ) (a b : Bool) (q : Finset Cell) : ℕ :=
  if corner r a b ∈ q then e else 0

private theorem tile_edges {r : ℕ × ℕ} {q : Finset Cell} {e : ℕ}
    (ho : Owns r q) (hs : Short r q) (he : Bound r q e) :
    (edgeX r false q).card + (edgeX r true q).card +
      ((edgeY r false q).card + (edgeY r true q).card) ≤
    e + cornerCredit r e false false q + cornerCredit r e false true q +
      cornerCredit r e true false q + cornerCredit r e true true q := by
  obtain ⟨hx, tx⟩ := opposite_edges (fun a => edgeX r a q) hs.1 he.1
  obtain ⟨hy, ty⟩ := opposite_edges (fun b => edgeY r b q) hs.2 he.2
  rcases tx with zx | ⟨a, xa⟩
  · omega
  rcases ty with zy | ⟨b, yb⟩
  · omega
  have h : cornerCredit r e a b q = e := if_pos (ho a b xa yb)
  cases a <;> cases b <;> omega

private theorem corner_once {r : ℕ × ℕ} {tiles : Finset (Finset Cell)} {e : ℕ}
    (hd : ∀ q ∈ tiles, ∀ u ∈ tiles, q ≠ u → Disjoint q u) (a b : Bool) :
    (∑ q ∈ tiles, cornerCredit r e a b q) ≤ e := by
  have h : (tiles.filter (fun q => corner r a b ∈ q)).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq u hu
    obtain ⟨hqt, hqc⟩ := mem_filter.mp hq
    obtain ⟨hut, huc⟩ := mem_filter.mp hu
    by_contra hne
    exact disjoint_left.mp (hd q hqt u hut hne) hqc huc
  unfold cornerCredit
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
  exact (Nat.mul_le_mul_right e h).trans (Nat.one_mul e).le

theorem edge_count {r : ℕ × ℕ} {tiles : Finset (Finset Cell)} {e : ℕ}
    (h1 : 0 < r.1) (h2 : 0 < r.2) (hc : tiles.biUnion id = rectangle r)
    (hd : ∀ q ∈ tiles, ∀ u ∈ tiles, q ≠ u → Disjoint q u)
    (ho : ∀ q ∈ tiles, Owns r q) (hs : ∀ q ∈ tiles, Short r q)
    (he : ∀ q ∈ tiles, Bound r q e) :
    2 * (r.1 + r.2) ≤ (tiles.card + 4) * e := by
  have hx (a : Bool) : r.2 ≤ ∑ q ∈ tiles, (edgeX r a q).card := by
    refine side_covered hc (g := edgeX r a)
      (fun i => (if a then (r.1 : ℤ) - 1 else 0, ↑i)) ?_ ?_ ?_
    · intro i j hij
      exact Int.ofNat_inj.mp (congrArg Prod.snd hij)
    · intro i hi
      apply mem_board.mpr
      cases a <;> simp <;> omega
    · intro i q hi
      exact mem_filter.mpr ⟨hi, rfl⟩
  have hy (b : Bool) : r.1 ≤ ∑ q ∈ tiles, (edgeY r b q).card := by
    refine side_covered hc (g := edgeY r b)
      (fun i => (↑i, if b then (r.2 : ℤ) - 1 else 0)) ?_ ?_ ?_
    · intro i j hij
      exact Int.ofNat_inj.mp (congrArg Prod.fst hij)
    · intro i hi
      apply mem_board.mpr
      cases b <;> simp <;> omega
    · intro i q hi
      exact mem_filter.mpr ⟨hi, rfl⟩
  have h := Finset.sum_le_sum (s := tiles)
    (fun q hq => tile_edges (ho q hq) (hs q hq) (he q hq))
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at h
  have hc' := corner_once (r := r) (e := e) hd
  have h00 := hc' false false
  have h01 := hc' false true
  have h10 := hc' true false
  have h11 := hc' true true
  have hx0 := hx false
  have hx1 := hx true
  have hy0 := hy false
  have hy1 := hy true
  rw [Nat.add_mul]
  omega

end PolyOrder

#print axioms PolyOrder.edge_count
