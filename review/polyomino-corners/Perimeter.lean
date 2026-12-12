import Confine
import EdgeCount

namespace PolyOrder
open Finset OMA.S_mo_510284

def reflectAt (r : ℕ × ℕ) (a b : Bool) : Cell → Cell :=
  place false a b (corner r a b)

theorem reflect_rigid {p q : Finset Cell} (h : Rigid p q) (r : ℕ × ℕ) (a b : Bool) :
    Rigid p (q.image (reflectAt r a b)) := by
  obtain ⟨s,c,d,o,rfl⟩ := h
  refine ⟨s,xor a c,xor b d,reflectAt r a b o,?_⟩
  rw [image_image]
  apply congrArg (fun f => p.image f)
  funext z
  let w := corner r a b
  change place false a b w (place s c d o z) = place s (xor a c) (xor b d) (place false a b w o) z
  apply Prod.ext
  · cases a <;> cases c <;> simp [place] <;> omega
  · cases b <;> cases d <;> simp [place] <;> omega

theorem owns_corner {p q : Finset Cell} {r : ℕ × ℕ} {tiles : Finset (Finset Cell)}
    (hp : IsPolyomino p) (h1 : 0 < r.1) (h2 : 0 < r.2)
    (hc : tiles.biUnion id = rectangle r)
    (hd : ∀ i ∈ tiles, ∀ j ∈ tiles, i ≠ j → Disjoint i j)
    (hm : ∀ i ∈ tiles, Rigid p i) (hq : q ∈ tiles) : Owns r q := by
  intro a b hx hy
  let f := reflectAt r a b
  have nn (i) (hi : i ∈ tiles) (z) (hz : z ∈ image f i) : 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    obtain ⟨w, hw,rfl⟩ := mem_image.mp hz
    have hw' : w ∈ rectangle r := hc ▸ mem_biUnion.mpr ⟨i,hi,hw⟩
    have := mem_board.mp hw'
    cases a <;> cases b <;> simp [f,reflectAt,place,corner] <;> omega
  have corner_mem : corner r a b ∈ rectangle r := by
    rw [mem_board]
    cases a <;> cases b <;> simp [corner] <;> omega
  rw [← hc] at corner_mem
  obtain ⟨u,hu,hz⟩ := mem_biUnion.mp corner_mem
  change corner r a b ∈ u at hz
  by_contra missing
  have hne : q ≠ u := fun e => missing (e.symm ▸ hz)
  have qr : Rigid p (q.image f) := reflect_rigid (hm q hq) r a b
  have ur : Rigid p (u.image f) := reflect_rigid (hm u hu) r a b
  have fx : ∃ w ∈ q.image f, w.1 = 0 := by
    obtain ⟨w,hw⟩ := hx
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    refine ⟨f w,mem_image_of_mem _ hw,?_⟩
    cases a <;> simp [f,reflectAt,place,corner] at e ⊢ <;> omega
  have fy : ∃ w ∈ q.image f, w.2 = 0 := by
    obtain ⟨w,hw⟩ := hy
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    refine ⟨f w,mem_image_of_mem _ hw,?_⟩
    cases b <;> simp [f,reflectAt,place,corner] at e ⊢ <;> omega
  have uz : (0,0) ∈ u.image f := by
    refine mem_image.mpr ⟨_,hz,?_⟩
    cases a <;> cases b <;> simp [f,reflectAt,place,corner]
  have dis : Disjoint (q.image f) (u.image f) := by
    apply disjoint_left.mpr
    intro z hq' hu'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
    obtain ⟨w,hw,e⟩ := mem_image.mp hu'
    have eq : w = v := by
      apply Prod.ext
      · have g := congrArg Prod.fst e
        cases a <;> simp [f,reflectAt,place] at g <;> omega
      · have g := congrArg Prod.snd e
        cases b <;> simp [f,reflectAt,place] at g <;> omega
    exact disjoint_left.mp (hd q hq u hu hne) hv (eq ▸ hw)
  have small := confines (rigid_poly hp qr) (rigid_poly hp ur) (nn q hq) (nn u hu) dis uz fx fy
  exact not_inside hp.1 qr ur ⟨fx,fy⟩
    (fun z h => ⟨(nn u hu z h).1,(nn u hu z h).2,small z h⟩)

theorem perimeter {p : Finset Cell} {r : ℕ × ℕ} {tiles : Finset (Finset Cell)} {e : ℕ}
    (hp : IsPolyomino p) (h1 : 0 < r.1) (h2 : 0 < r.2)
    (hc : tiles.biUnion id = rectangle r)
    (hd : ∀ i ∈ tiles, ∀ j ∈ tiles, i ≠ j → Disjoint i j)
    (hm : ∀ i ∈ tiles, Rigid p i)
    (hs : ∀ i ∈ tiles, Short r i)
    (he : ∀ i ∈ tiles, Bound r i e) :
    2 * (r.1 + r.2) ≤ (tiles.card + 4) * e :=
  edge_count h1 h2 hc hd (fun _ h => owns_corner hp h1 h2 hc hd hm h) hs he

end PolyOrder
#print axioms PolyOrder.reflect_rigid
#print axioms PolyOrder.owns_corner
#print axioms PolyOrder.perimeter
