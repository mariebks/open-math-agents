import ProfilePieces

/-!
# Matching strip constructions for every height

Use b batches of the four-tile blocks and f columns with widths
1,2,...,f, adding any unused width to the last column. The slab
above the strip completes the square. All shape tests allow rotations.
-/
namespace RectangleDoubling.Profile
open Finset

private theorem oneCol (x W H : ℕ) (hp : 0 < W) (hh : 0 < H) :
    Tiling ⟨x,0,W,H⟩ {⟨x,0,W,H⟩} := by
  apply Packing.tiling_of_area
  · constructor
    · intro r hr
      rw [mem_singleton.mp hr]
      exact ⟨⟨hp,hh⟩,le_rfl,le_rfl,le_rfl,le_rfl⟩
    · intro r hr s hs hne
      exact False.elim (hne ((mem_singleton.mp hr).trans (mem_singleton.mp hs).symm))
  · simp

private theorem poles (f x z W H : ℕ) (hh : 0 < H) (hz : 0 < z)
    (hn : (f+1)*(2*z+f) ≤ 2*W) :
    ∃ S : Finset Rect, Tiling ⟨x,0,W,H⟩ S ∧ DifferentShapes S ∧ S.card=f+1 ∧
      (∀ r ∈ S, r.h=H ∧ z ≤ r.w) ∧
      (∑ r ∈ S, (r.w+r.h)) = W + (f+1)*H := by
  induction f generalizing x z W with
  | zero =>
    have h : z ≤ W := by nlinarith
    refine ⟨{⟨x,0,W,H⟩},oneCol x W H (by omega) hh,?_,by simp,?_,by simp⟩
    · intro r hr s hs hne
      exact False.elim (hne ((mem_singleton.mp hr).trans (mem_singleton.mp hs).symm))
    · intro r hr
      rw [mem_singleton.mp hr]
      exact ⟨rfl,h⟩
  | succ f ih =>
    have hzW : z ≤ W := by
      have hx : 2*z ≤ (f+1+1)*(2*z+(f+1)) := by
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have he : W-z+z=W := by omega
    have hn' : (f+1)*(2*(z+1)+f) ≤ 2*(W-z) := by nlinarith
    obtain ⟨T,ht,hd,hc,hb,hs⟩ := ih (x+z) (z+1) (W-z) (by omega) hn'
    let c : Rect := ⟨x,0,z,H⟩
    have hjoin := joinTiling (oneCol x z H hz hh) ht
    rw [show z+(W-z)=W by omega] at hjoin
    refine ⟨{c} ∪ T,hjoin.1,?_,?_,?_,?_⟩
    · intro r hr s hs hne
      simp only [mem_union,mem_singleton] at hr hs
      rcases hr with hr|hr <;> rcases hs with hs|hs
      · exact False.elim (hne (hr.trans hs.symm))
      · subst r
        obtain ⟨h₁,h₂⟩ := hb s hs
        simp only [c]
        omega
      · subst s
        obtain ⟨h₁,h₂⟩ := hb r hr
        simp only [c]
        omega
      · exact hd r hr s hs hne
    · rw [card_union_of_disjoint hjoin.2,card_singleton,hc]
      omega
    · intro r hr
      rcases mem_union.mp hr with hr|hr
      · rw [mem_singleton.mp hr]
        exact ⟨rfl,le_rfl⟩
      · obtain ⟨h₁,h₂⟩ := hb r hr
        exact ⟨h₁,by omega⟩
    · rw [sum_union hjoin.2,sum_singleton,hs]
      simp only [c]
      nlinarith

def span (H b : ℕ) := (H-1)*b*(2*H+4*b+1)
def cost (m H b : ℕ) := H*(m-2)+(H-1)*b*(4*b+1)

theorem fill {n m H b f : ℕ} (hh : 2 ≤ H) (hf : 1 ≤ f)
    (hm : m = 1 + f + (H-1)*(4*b))
    (hn : f*(f+1) + 2*span H b ≤ 2*n) :
    ∃ S : Finset Rect, Tiling ⟨0,0,n,H⟩ S ∧ DifferentShapes S ∧ S.card+1=m ∧
      (∑ r ∈ S, (r.w+r.h)) = n + H + cost m H b := by
  let L := span H b
  obtain ⟨T,ht,hd,hc,hb,hs⟩ := blocks H b hh
  change Tiling ⟨0,0,L,H⟩ T at ht
  change (∑ r ∈ T, (r.w+r.h)) = 2*L + 2*H*(H-1)*b at hs
  have hL : L ≤ n := by dsimp only [L]; omega
  have hn' : (f-1+1)*(2*1+(f-1)) ≤ 2*(n-L) := by
    rw [show f-1+1=f by omega,show 2*1+(f-1)=f+1 by omega]
    unfold L
    omega
  obtain ⟨F,hF,hD,hC,hB,hS⟩ := poles (f-1) (0+L) 1 (n-L) H (by omega) (by decide) hn'
  rw [show f-1+1=f by omega] at hC hS
  obtain ⟨htt,hdis⟩ := joinTiling ht hF
  rw [Nat.add_sub_of_le hL] at htt
  refine ⟨T ∪ F,htt,?_,?_,?_⟩
  · intro r hr s hs hne
    rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp hs with hs|hs
    · exact hd r hr s hs hne
    · obtain ⟨h₁,h₂,_⟩ := hb r hr
      have := (hB s hs).1
      omega
    · obtain ⟨h₁,h₂,_⟩ := hb s hs
      have := (hB r hr).1
      omega
    · exact hD r hr s hs hne
  · rw [card_union_of_disjoint hdis,hC,hc]
    omega
  · rw [sum_union hdis,hs,hS]
    have he := Nat.sub_add_cancel hL
    unfold cost
    rw [show m-2 = f-1+(H-1)*(4*b) by omega]
    have hf' := congrArg (fun x => H*x) (show f-1+1=f by omega)
    change n-L+(H-1)*b*(2*H+4*b+1)=n at he
    change 2*((H-1)*b*(2*H+4*b+1))+2*H*(H-1)*b+(n-L+f*H) = _
    nlinarith only [he,hf']

/-- The numerical width budget suffices for an actual tiling. -/
theorem upper {n m H b f : ℕ} (hh : 2 ≤ H) (hf : 1 ≤ f)
    (hm : m = 1 + f + (H-1)*(4*b)) (hwide : 2*H < n)
    (hn : f*(f+1) + 2*span H b ≤ 2*n) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card=m ∧
      wall (square n) S = (n:ℤ)+cost m H b := by
  obtain ⟨T,ht,hd,hc,hs⟩ := fill hh hf hm hn
  let R : Rect := ⟨0,H,n,n-H⟩
  have hbound : ∀ r ∈ T, r.h ≤ H ∧ r.y+r.h ≤ H := by
    intro r hr
    have hh' := (ht.1.1 r hr).2
    simp only [Rect.fits] at hh'
    omega
  have hnm : R ∉ T := by
    intro hr
    have h := (hbound R hr).1
    change n-H ≤ H at h
    omega
  have hsep : ∀ r ∈ T, Disjoint R.cells r.cells := by
    intro r hr
    have := (hbound r hr).2
    apply disjoint_left.mpr
    intro x hx hy
    simp only [Rect.mem_cells,R] at hx hy
    omega
  refine ⟨insert R T,?_,?_,(card_insert_of_notMem hnm).trans hc,?_⟩
  · apply Packing.tiling_of_area
    · constructor
      · intro r hr
        rcases mem_insert.mp hr with hr|hr
        · subst r
          simp only [R,square,Rect.positive,Rect.fits]
          omega
        · obtain ⟨h₁,h₂⟩ := ht.1.1 r hr
          refine ⟨h₁,?_⟩
          simp only [Rect.fits,square] at h₂ ⊢
          omega
      · intro r hr s hs hne
        rcases mem_insert.mp hr with hr|hr <;> rcases mem_insert.mp hs with hs|hs
        · exact False.elim (hne (hr.trans hs.symm))
        · rw [hr]; exact hsep s hs
        · rw [hs]; exact (hsep r hr).symm
        · exact ht.1.2 hr hs hne
    · rw [sum_insert hnm,ht.area]
      change n*(n-H)+n*H=n*n
      rw [← mul_add,Nat.sub_add_cancel (by omega)]
  · intro r hr s hs hne
    rcases mem_insert.mp hr with hr|hr <;> rcases mem_insert.mp hs with hs|hs
    · exact False.elim (hne (hr.trans hs.symm))
    · have := (hbound s hs).1
      rw [hr]
      simp only [R]
      omega
    · have := (hbound r hr).1
      rw [hs]
      simp only [R]
      omega
    · exact hd r hr s hs hne
  · unfold wall
    rw [sum_insert hnm,hs]
    simp only [R,square]
    omega

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.fill
#print axioms RectangleDoubling.Profile.upper
