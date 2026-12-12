import Perimeter

namespace PolyOrder
open Finset OMA.S_mo_510284

/-- A size bound on the tile and each exposed face, in any orientation.
Translation puts the supporting line in question at coordinate zero. -/
def Limits (p : Finset Cell) (d e : ℕ) : Prop :=
  ∀ q, Rigid p q → (∀ w ∈ q, 0 ≤ w.1 ∧ 0 ≤ w.2) →
    (q.filter (fun w => w.1 = 0)).card ≤ e ∧
    (q.filter (fun w => w.2 = 0)).card ≤ e ∧
    ∀ w ∈ q, ∀ v ∈ q, w.1 - v.1 < (d : ℤ) ∧ w.2 - v.2 < (d : ℤ)

theorem rigid_card {p q : Finset Cell} (h : Rigid p q) : q.card = p.card := by
  obtain ⟨s,a,b,o,rfl⟩ := h
  apply card_image_of_injective
  rintro ⟨x,y⟩ ⟨z,t⟩ he
  cases s <;> cases a <;> cases b <;>
    simp [place,Prod.ext_iff] at he ⊢ <;> omega

open scoped Classical

def touching (tiles : Finset (Finset Cell)) (g : Finset Cell → Finset Cell) :=
  tiles.filter fun q => (g q).Nonempty

theorem touched {tiles : Finset (Finset Cell)} {n e : ℕ}
    (g : Finset Cell → Finset Cell) (f : ℕ → Cell) (hf : Function.Injective f)
    (h : ∀ i < n, ∃ q ∈ tiles, f i ∈ g q) (bound : ∀ q ∈ tiles, (g q).card ≤ e) :
    n ≤ (touching tiles g).card * e := by
  let v := touching tiles g
  have h₀ : n ≤ (v.biUnion g).card := by
    conv_lhs => rw [← card_range n]
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    obtain ⟨q,hq,hz⟩ := h i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,_,hz⟩,hz⟩
  refine h₀.trans (card_biUnion_le.trans ?_)
  have h₁ : ∑ q ∈ v, (g q).card ≤ ∑ _q ∈ v, e :=
    sum_le_sum (fun q hq => bound q (mem_filter.mp hq).1)
  simpa only [sum_const,Nat.nsmul_eq_mul,v] using h₁

def belt (r : ℕ × ℕ) (tiles : Finset (Finset Cell)) :=
  touching tiles (edgeX r false) ∪ touching tiles (edgeY r false)

theorem belt_count {r : ℕ × ℕ} {tiles : Finset (Finset Cell)} {e : ℕ}
    (h1 : 0 < r.1) (h2 : 0 < r.2)
    (hc : tiles.biUnion id = rectangle r)
    (hd : ∀ i ∈ tiles, ∀ j ∈ tiles, i ≠ j → Disjoint i j)
    (ho : ∀ q ∈ tiles, Owns r q)
    (he : ∀ q ∈ tiles, (edgeX r false q).card ≤ e ∧ (edgeY r false q).card ≤ e) :
    r.1 + r.2 ≤ ((belt r tiles).card + 1) * e := by
  let L := touching tiles (edgeX r false)
  let B := touching tiles (edgeY r false)
  have hl : r.2 ≤ L.card * e := by
    refine touched _ (fun i => (0,↑i)) ?_ ?_ (fun q hq => (he q hq).1)
    · intro i j h
      exact Int.ofNat_inj.mp (congrArg Prod.snd h)
    intro i hi
    have h : (0, (i : ℤ)) ∈ rectangle r := mem_board.mpr (by simp; omega)
    rw [← hc] at h
    obtain ⟨q,hq,hm⟩ := mem_biUnion.mp h
    exact ⟨q,hq,mem_filter.mpr ⟨hm,rfl⟩⟩
  have hb : r.1 ≤ B.card * e := by
    refine touched _ (fun i => (↑i,0)) ?_ ?_ (fun q hq => (he q hq).2)
    · intro i j h
      exact Int.ofNat_inj.mp (congrArg Prod.fst h)
    intro i hi
    have h : ((i : ℤ),0) ∈ rectangle r := mem_board.mpr (by simp; omega)
    rw [← hc] at h
    obtain ⟨q,hq,hm⟩ := mem_biUnion.mp h
    exact ⟨q,hq,mem_filter.mpr ⟨hm,rfl⟩⟩
  have both (q) (h : q ∈ L ∩ B) : q ∈ tiles ∧ corner r false false ∈ q := by
    obtain ⟨l,b⟩ := mem_inter.mp h
    have hq := (mem_filter.mp l).1
    exact ⟨hq,ho q hq false false (mem_filter.mp l).2 (mem_filter.mp b).2⟩
  have single : (L ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq u hu
    obtain ⟨qi,qz⟩ := both q hq
    obtain ⟨ui,uz⟩ := both u hu
    by_contra h
    exact disjoint_left.mp (hd q qi u ui h) qz uz
  have count : L.card + B.card ≤ (L ∪ B).card + 1 := by
    have := card_union_add_card_inter L B
    omega
  have h := Nat.mul_le_mul_right e count
  rw [Nat.add_mul] at h
  change r.1 + r.2 ≤ ((L ∪ B).card + 1) * e
  omega

end PolyOrder
#print axioms PolyOrder.rigid_card
#print axioms PolyOrder.belt_count
