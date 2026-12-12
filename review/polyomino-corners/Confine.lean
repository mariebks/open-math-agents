import Crossing
import TileSize

namespace PolyOrder
open Finset OMA.S_mo_510284

theorem on_component {u : Finset Cell} (hu : IsPolyomino u)
    (f : Cell → ℤ)
    (right : ∀ x y, (x+1,y) ∈ u → f (x,y) = f (x+1,y))
    (up : ∀ x y, (x,y) ∈ u → (x,y+1) ∈ u → f (x,y) = f (x,y+1))
    {a b : Cell} (ha : a ∈ u) (hb : b ∈ u) : f a = f b := by
  have move (v w : {c : Cell // c ∈ u}) (s : Adj v.val w.val) :
      f v.val = f w.val := by
    obtain ⟨⟨x,y⟩,v₀⟩ := v
    obtain ⟨⟨t,z⟩,w₀⟩ := w
    simp only [Adj] at s
    change f (x,y) = f (t,z)
    have alt : (t = x+1 ∧ z = y) ∨ (x = t+1 ∧ y = z) ∨
        (t = x ∧ z = y+1) ∨ (x = t ∧ y = z+1) := by omega
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact right _ _ w₀
    · exact (right _ _ v₀).symm
    · exact up _ _ v₀ w₀
    · exact (up _ _ w₀ v₀).symm
  have go (w : {c : Cell // c ∈ u}) (path : Relation.ReflTransGen
      (fun i j : {c : Cell // c ∈ u} => Adj i.val j.val) ⟨a,ha⟩ w) : f a = f w.val := by
    induction path with
    | refl => rfl
    | @tail v w _ s ih => exact ih.trans (move v w s)
  exact go ⟨b,hb⟩ (hu.2 ⟨a,ha⟩ ⟨b,hb⟩)

/-- A path between the positive axes confines the component of the origin
strictly below its top row and strictly to the left of its last column. -/
theorem confines {q u : Finset Cell} (hq : IsPolyomino q) (hu : IsPolyomino u)
    (nn : ∀ w ∈ q, 0 ≤ w.1 ∧ 0 ≤ w.2) (un : ∀ z ∈ u, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hd : Disjoint q u) (hz : (0,0) ∈ u)
    (hx : ∃ w ∈ q, w.1 = 0) (hy : ∃ w ∈ q, w.2 = 0) :
    ∀ z ∈ u, (∃ w ∈ q, z.1 < w.1) ∧ (∃ w ∈ q, z.2 < w.2) := by
  obtain ⟨a,ha,ax⟩ := hx
  obtain ⟨b,hb,by₀⟩ := hy
  have notin {z : Cell} (h : z ∈ u) : z ∉ q := fun m => disjoint_left.mp hd m h
  obtain ⟨f,fo,fr,fu,fz⟩ := ray_count hq nn (notin hz) ha hb
  have ay : 0 < a.2 := by
    have ay₀ := (nn a ha).2
    have : a.2 ≠ 0 := fun e => notin hz ((show a = (0,0) from Prod.ext ax e) ▸ ha)
    omega
  have fo' : f (0,0) = -1 := by simpa [above,by₀,ay] using fo
  have right (x y : ℤ) (h : (x+1,y) ∈ u) := fr x y (notin h)
  have up (x y : ℤ) (g : (x,y) ∈ u) (h : (x,y+1) ∈ u) : f (x,y) = f (x,y+1) := by
    have e := fu x y (notin h)
    -- We only use this identity for cells in the nonnegative quadrant.
    have hpos : 0 ≤ x := (un _ h).1
    have hypos : 0 ≤ y := (un _ g).2
    simp only [mark,ax,by₀] at e
    split_ifs at e <;> omega
  intro z h
  have nz : f z ≠ 0 := by
    have he := on_component hu f right up hz h
    omega
  constructor
  · by_contra miss
    exact nz (fz z (Or.inl (fun w hw => le_of_not_gt (fun e => miss ⟨w,hw,e⟩))))
  · by_contra miss
    exact nz (fz z (Or.inr (fun w hw => le_of_not_gt (fun e => miss ⟨w,hw,e⟩))))

end PolyOrder
#print axioms PolyOrder.on_component
#print axioms PolyOrder.confines
