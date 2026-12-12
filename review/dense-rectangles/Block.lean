import Triples

/-!
# Three shelves from a cyclic triple

For a positive triple (a,b,c) of sum d+1, cut the shelf of height a
at width a+b-1 = d-c.  Both pieces are at least as wide as they are
tall.  Folding the width around d recovers the cut, hence the triple.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectangleDoubling.Dense
open Finset

theorem decode {d : ℕ} {u v : Triple} (hu : Good d u) (hv : Good d v)
    {w : ℕ} (h : u.1 = v.1)
    (a : w = u.1+u.2.1-1 ∨ w+(u.1+u.2.1-1) = 2*d)
    (b : w = v.1+v.2.1-1 ∨ w+(v.1+v.2.1-1) = 2*d) : u = v := by
  unfold Good at hu hv
  have he : u.1+u.2.1-1 = v.1+v.2.1-1 := by omega
  clear a b
  exact Prod.ext h (Prod.ext (by omega) (by omega))

private theorem stackShelves {x y W H K : ℕ} {S T : Finset Rect}
    (hS : Tiling ⟨x,y,W,H⟩ S) (hT : Tiling ⟨x,y+H,W,K⟩ T) :
    Tiling ⟨x,y,W,H+K⟩ (S ∪ T) ∧ Disjoint S T := by
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro r hr hs
    have h₁ := hS.1.1 r hr
    have h₂ := hT.1.1 r hs
    simp only [Rect.positive, Rect.fits] at h₁ h₂
    omega
  have cross : ∀ r ∈ S, ∀ s ∈ T, Disjoint r.cells s.cells := by
    intro r hr s hs
    have h₁ := (hS.1.1 r hr).2
    have h₂ := (hT.1.1 s hs).2
    apply disjoint_left.mpr
    intro p hp hq
    simp only [Rect.fits, Rect.mem_cells] at h₁ h₂ hp hq
    omega
  refine ⟨Packing.tiling_of_area ?_ ?_, hd⟩
  · constructor
    · intro r hr
      rcases mem_union.mp hr with hr | hr
      · obtain ⟨hp,hf⟩ := hS.1.1 r hr
        refine ⟨hp,?_⟩
        simp only [Rect.fits] at hf ⊢
        omega
      · obtain ⟨hp,hf⟩ := hT.1.1 r hr
        refine ⟨hp,?_⟩
        simp only [Rect.fits] at hf ⊢
        omega
    · intro r hr s hs hne
      change r ∈ S ∪ T at hr
      change s ∈ S ∪ T at hs
      rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
      · exact hS.1.2 hr hs hne
      · exact cross r hr s hs
      · exact (cross s hs r hr).symm
      · exact hT.1.2 hr hs hne
  · rw [sum_union hd, hS.area, hT.area]
    exact (Nat.mul_add W H K).symm

private def ShelfTile (d : ℕ) (u : Triple) (r : Rect) : Prop :=
  r.h < d ∧ r.h ≤ r.w ∧ r.w < 2*d ∧ r.h = u.1 ∧
    (r.w = u.1+u.2.1-1 ∨ r.w+(u.1+u.2.1-1) = 2*d)

private theorem shelf {d : ℕ} (x y : ℕ) {u : Triple} (hu : Good d u) :
    ∃ S : Finset Rect, Tiling ⟨x,y,2*d,u.1⟩ S ∧ S.card = 2 ∧
      (∑ r ∈ S, (r.w+r.h)) = 2*d+2*u.1 ∧
      (∀ r ∈ S, ShelfTile d u r) ∧
      ∀ r ∈ S, ∀ s ∈ S, r.w = s.w → r = s := by
  let q := u.1+u.2.1-1
  let L : Rect := ⟨x,y,q,u.1⟩
  let R : Rect := ⟨x+q,y,2*d-q,u.1⟩
  unfold Good at hu
  have hq : u.1 ≤ q ∧ q < d := by dsimp [q]; omega
  have hsum : q+(2*d-q) = 2*d := by omega
  have hne : L.w ≠ R.w := by dsimp [L,R]; omega
  have hn : L ∉ ({R} : Finset Rect) :=
    fun h => hne (congrArg Rect.w (mem_singleton.mp h))
  refine ⟨{L,R},Packing.tiling_of_area ?_ ?_,?_,?_,?_,?_⟩
  · constructor
    · intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp only [Rect.positive,Rect.fits,L,R] <;> omega
    · intro r hr s hs hneq
      change r ∈ ({L,R} : Finset Rect) at hr
      change s ∈ ({L,R} : Finset Rect) at hs
      simp only [mem_insert,mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      all_goals try exact False.elim (hneq rfl)
      all_goals
        apply disjoint_left.mpr
        intro p hp hv
        simp only [Rect.mem_cells,L,R] at hp hv
        omega
  · rw [sum_insert hn, sum_singleton]
    change q*u.1 + (2*d-q)*u.1 = 2*d*u.1
    rw [← Nat.add_mul,hsum]
  · rw [card_insert_of_notMem hn,card_singleton]
  · rw [sum_insert hn,sum_singleton]
    dsimp only [L,R]
    omega
  · intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · dsimp only [ShelfTile,L]
      exact ⟨by omega,hq.1,by omega,rfl,Or.inl rfl⟩
    · dsimp only [ShelfTile,R]
      exact ⟨by omega,by omega,by omega,rfl,Or.inr ((Nat.add_comm (2*d-q) q).trans hsum)⟩
  · intro r hr s hs hw
    simp only [mem_insert,mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · rfl
    · exact False.elim (hne hw)
    · exact False.elim (hne hw.symm)
    · rfl

private theorem recoverShelf {d : ℕ} {u v : Triple} (hu : Good d u) (hv : Good d v)
    {r s : Rect} (hr : ShelfTile d u r) (hs : ShelfTile d v s)
    (hw : r.w = s.w) (hh : r.h = s.h) : u = v := by
  obtain ⟨_,_,_,h₁,a⟩ := hr
  obtain ⟨_,_,_,h₂,b⟩ := hs
  rw [hw] at a
  exact decode hu hv (h₁.symm.trans (hh.trans h₂)) a b

theorem block (d x y : ℕ) (u : Triple) (hu : Good d u) (ho : (orbit u).card = 3) :
    ∃ S : Finset Rect, Tiling ⟨x,y,2*d,d+1⟩ S ∧ DifferentShapes S ∧ S.card = 6 ∧
      (∑ r ∈ S, (r.w + r.h)) = 8*d+2 ∧
      ∀ r ∈ S, r.h < d ∧ r.h ≤ r.w ∧ r.w < 2*d ∧
        ∃ v ∈ orbit u, r.h = v.1 ∧
          (r.w = v.1+v.2.1-1 ∨ r.w + (v.1+v.2.1-1) = 2*d) := by
  have hv := good_rot u hu
  have hw := good_rot (rot u) hv
  have huv := (card_orbit_iff u).mp ho
  have hwu : rot (rot u) ≠ u := fun he => huv (congrArg rot he)
  have hvw : rot u ≠ rot (rot u) := fun he => hwu (congrArg rot he)
  have he : u.1 + (rot u).1 + (rot (rot u)).1 = d+1 := hu.2.2.2
  obtain ⟨A,tA,cA,sA,bA,iA⟩ := shelf x y hu
  obtain ⟨B,tB,cB,sB,bB,iB⟩ := shelf x (y+u.1) hv
  obtain ⟨C,tC,cC,sC,bC,iC⟩ := shelf x (y+(u.1+(rot u).1)) hw
  obtain ⟨tAB,dAB⟩ := stackShelves tA tB
  obtain ⟨tABC,dABC⟩ := stackShelves tAB tC
  rw [he] at tABC
  have bounds : ∀ r ∈ A ∪ B ∪ C, r.h < d ∧ r.h ≤ r.w ∧ r.w < 2*d ∧
      ∃ v ∈ orbit u, r.h = v.1 ∧
        (r.w = v.1+v.2.1-1 ∨ r.w + (v.1+v.2.1-1) = 2*d) := by
    intro r hr
    simp only [mem_union] at hr
    rcases hr with (hr | hr) | hr
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := bA r hr
      exact ⟨h₁,h₂,h₃,u,by simp [orbit],h₄⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := bB r hr
      exact ⟨h₁,h₂,h₃,rot u,by simp [orbit],h₄⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := bC r hr
      exact ⟨h₁,h₂,h₃,rot (rot u),by simp [orbit],h₄⟩
  refine ⟨A ∪ B ∪ C,tABC,?_,?_,?_,bounds⟩
  · intro r hr s hs hne
    have inj : r.w = s.w → r.h = s.h → False := by
      intro h₁ h₂
      simp only [mem_union] at hr hs
      rcases hr with (hr | hr) | hr <;> rcases hs with (hs | hs) | hs
      · exact hne (iA r hr s hs h₁)
      · exact huv (recoverShelf hu hv (bA r hr) (bB s hs) h₁ h₂)
      · exact hwu (recoverShelf hu hw (bA r hr) (bC s hs) h₁ h₂).symm
      · exact huv (recoverShelf hv hu (bB r hr) (bA s hs) h₁ h₂).symm
      · exact hne (iB r hr s hs h₁)
      · exact hvw (recoverShelf hv hw (bB r hr) (bC s hs) h₁ h₂)
      · exact hwu (recoverShelf hw hu (bC r hr) (bA s hs) h₁ h₂)
      · exact hvw (recoverShelf hw hv (bC r hr) (bB s hs) h₁ h₂).symm
      · exact hne (iC r hr s hs h₁)
    refine ⟨fun h => inj h.1 h.2,?_⟩
    rintro ⟨h₁,h₂⟩
    have hrw := (bounds r hr).2.1
    have hsw := (bounds s hs).2.1
    exact inj (by omega) (by omega)
  · rw [card_union_of_disjoint dABC,card_union_of_disjoint dAB,cA,cB,cC]
  · rw [sum_union dABC,sum_union dAB,sA,sB,sC]
    omega

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.decode
#print axioms RectangleDoubling.Dense.block
