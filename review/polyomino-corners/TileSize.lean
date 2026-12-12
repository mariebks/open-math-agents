import PolyBase

namespace PolyOrder
open Finset OMA.S_mo_510284

private theorem signed_gap (a : Bool) (o x y : ℤ) :
    ((o + (if a then -x else x)) - (o + (if a then -y else y))).natAbs =
      (x - y).natAbs := by
  apply Int.natAbs_eq_natAbs_iff.mpr
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem place_gaps (f : ℕ → ℕ → ℕ) (hf : ∀ x y, f x y = f y x)
    (s a b : Bool) (o x y : Cell) :
    f ((place s a b o x).1 - (place s a b o y).1).natAbs
      ((place s a b o x).2 - (place s a b o y).2).natAbs =
    f (x.1 - y.1).natAbs (x.2 - y.2).natAbs := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  cases s <;> simp only [place, Bool.false_eq_true, ↓reduceIte, signed_gap]
  exact hf _ _

private def tileAdj (p : Finset Cell) (x y : {c : Cell // c ∈ p}) : Prop :=
  (x.val.1 - y.val.1).natAbs + (x.val.2 - y.val.2).natAbs = 1

theorem rigid_poly {p q : Finset Cell} (hp : IsPolyomino p) (h : Rigid p q) :
    IsPolyomino q := by
  obtain ⟨s, a, b, o, rfl⟩ := h
  let g := place s a b o
  let send : {c : Cell // c ∈ p} → {c : Cell // c ∈ p.image g} :=
    fun x => ⟨g x.val, mem_image_of_mem g x.property⟩
  refine ⟨hp.1.image g, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
  refine Relation.ReflTransGen.lift (r := tileAdj p) (p := tileAdj (p.image g))
    send ?_ ⟨v, hv⟩ ⟨w, hw⟩ (hp.2 _ _)
  intro i j hij
  exact (place_gaps (· + ·) Nat.add_comm s a b o i.val j.val).trans hij

private def tileGap (x y : Cell) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

private theorem place_gap (s a b : Bool) (o x y : Cell) :
    tileGap (place s a b o x) (place s a b o y) = tileGap x y :=
  place_gaps max Nat.max_comm s a b o x y

private theorem small_gap {d : ℕ} {x y : Cell}
    (hx : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 < (d : ℤ) ∧ x.2 < (d : ℤ))
    (hy : 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 < (d : ℤ) ∧ y.2 < (d : ℤ)) :
    tileGap x y < d := by
  apply Nat.max_lt.mpr
  constructor <;> omega

/-- A copy meeting both axes bounds the diameter from below by each coordinate
of each of its cells. A copy strictly within those bounds is impossible. -/
theorem not_inside {p q u : Finset Cell} (hp : p.Nonempty) (hq : Rigid p q)
    (hu : Rigid p u) (hn : (∃ w ∈ q, w.1 = 0) ∧ (∃ w ∈ q, w.2 = 0))
    (h : ∀ z ∈ u, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ (∃ w ∈ q, z.1 < w.1) ∧
      (∃ w ∈ q, z.2 < w.2)) : False := by
  obtain ⟨s, a, b, o, rfl⟩ := hq
  obtain ⟨t, c, e, l, rfl⟩ := hu
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
    exists_max_image (p.product p) (fun z => tileGap z.1 z.2) (hp.product hp)
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  let d := tileGap x y
  have bound : ∀ v ∈ p.image (place s a b o), ∀ w ∈ p.image (place s a b o),
      tileGap v w ≤ d := by
    intro v hv w hw
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
    obtain ⟨w', hw', rfl⟩ := mem_image.mp hw
    rw [place_gap]
    exact hmax (v', w') (mem_product.mpr ⟨hv', hw'⟩)
  obtain ⟨⟨vx, hvx, hzx⟩, ⟨vy, hvy, hzy⟩⟩ := hn
  have inside : ∀ z ∈ p.image (place t c e l),
      0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 < (d : ℤ) ∧ z.2 < (d : ℤ) := by
    intro z hz
    obtain ⟨h₁, h₂, ⟨wx, hwx, hxw⟩, ⟨wy, hwy, hyw⟩⟩ := h z hz
    have bx : (wx.1 - vx.1).natAbs ≤ d :=
      (Nat.le_max_left _ _).trans (bound wx hwx vx hvx)
    have by' : (wy.2 - vy.2).natAbs ≤ d :=
      (Nat.le_max_right _ _).trans (bound wy hwy vy hvy)
    exact ⟨h₁, h₂, by omega, by omega⟩
  have bad := small_gap (inside _ (mem_image_of_mem (place t c e l) hx))
    (inside _ (mem_image_of_mem (place t c e l) hy))
  rw [place_gap] at bad
  exact (Nat.lt_irrefl d) bad

end PolyOrder

#print axioms PolyOrder.rigid_poly
#print axioms PolyOrder.not_inside
