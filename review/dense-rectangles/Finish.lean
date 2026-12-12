import Parts

/-!
Extend a tiled core to the full width by one tall rectangle.  The
remaining horizontal bands have width n, larger than either side of
every tile already in place.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectangleDoubling.Dense
open Finset

theorem finish {n W H d k t cost : ℕ} {S : Finset Rect}
    (hd : 2 ≤ d) (hW : 0 < W) (hw : W+2*d ≤ n) (hh : d+1 < H)
    (ht : 0 < t) (ht6 : t ≤ 6) (hn : H+21 ≤ n)
    (hs : Tiling ⟨0,0,W,H⟩ S) (hdiff : DifferentShapes S) (hc : S.card = k)
    (hcost : (∑ r ∈ S, (r.w+r.h)) ≤ cost) (hshort : ∀ r ∈ S, r.h ≤ d+1) :
    ∃ U : Finset Rect, Tiling (square n) U ∧ DifferentShapes U ∧
      U.card = k+1+t ∧ (∑ r ∈ U, (r.w+r.h)) ≤ cost+9*n := by
  let R : Rect := ⟨W,0,n-W,H⟩
  have pR : R.positive := by simp only [Rect.positive,R]; omega
  have pS : Part S := ⟨fun r hr => (hs.1.1 r hr).1,hs.1.2,hdiff⟩
  have right : ∀ r ∈ S, ∀ s ∈ ({R} : Finset Rect), Compatible r s := by
    intro r hr s hmem
    obtain rfl := mem_singleton.mp hmem
    have fit := (hs.1.1 r hr).2
    have short := hshort r hr
    simp only [Rect.fits] at fit
    constructor
    · apply separate
      exact Or.inl (show r.x+r.w ≤ W by omega)
    · simp only [distShape,R]
      omega
  obtain ⟨pA,dA⟩ := pS.join (Part.single R pR) right
  have low : ∀ r ∈ S ∪ {R}, r.x+r.w ≤ n ∧ r.w < n ∧ r.y+r.h ≤ H := by
    intro r hr
    rcases mem_union.mp hr with hr | hr
    · have fit := (hs.1.1 r hr).2
      simp only [Rect.fits] at fit
      omega
    · rw [mem_singleton.mp hr]
      dsimp only [R]
      omega
  have enough : t*(t+1) ≤ 2*(n-H) := by
    have h : t*(t+1) ≤ 6*7 := Nat.mul_le_mul ht6 (by omega)
    omega
  obtain ⟨T,pT,cT,aT,sT,bT⟩ := bands t n H (n-H) ht (by omega) enough
  have top : ∀ r ∈ S ∪ {R}, ∀ s ∈ T, Compatible r s := by
    intro r hr s hmem
    have a := low r hr
    have b := bT s hmem
    constructor
    · apply separate
      exact Or.inr (Or.inr (Or.inl (a.2.2.trans b.2.2.1)))
    · unfold distShape
      omega
  obtain ⟨pU,dU⟩ := pA.join pT top
  refine ⟨S ∪ {R} ∪ T,Packing.tiling_of_area ?_ ?_,pU.diff,?_,?_⟩
  · refine ⟨?_,pU.sep⟩
    intro r hr
    refine ⟨pU.pos r hr,?_⟩
    simp only [Rect.fits,square]
    rcases mem_union.mp hr with hr | hr
    · have := low r hr
      omega
    · have := bT r hr
      omega
  · rw [sum_union dU,sum_union dA,hs.area,sum_singleton,aT]
    change W*H + (n-W)*H + n*(n-H) = n*n
    rw [← Nat.add_mul,Nat.add_sub_of_le (show W ≤ n by omega),
      ← Nat.mul_add,Nat.add_sub_of_le (show H ≤ n by omega)]
  · rw [card_union_of_disjoint dU,card_union_of_disjoint dA,hc,card_singleton,cT]
  · rw [sum_union dU,sum_union dA,sum_singleton,sT]
    dsimp only [R]
    have htn := Nat.mul_le_mul_right n ht6
    omega

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.finish
