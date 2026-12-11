import RectangleDoubling

/-!
Each group of four consecutive widths gives one four-tile rectangle for
each interior cut height. Joining these rectangles uses all four widths
at every height below H, exactly once.
-/

open Finset
open scoped BigOperators

namespace RectangleDoubling.Profile

/-- Join two tilings along a vertical edge, retaining disjointness for sums. -/
theorem joinTiling {x W V H : ℕ} {S T : Finset Rect}
    (hS : Tiling ⟨x,0,W,H⟩ S) (hT : Tiling ⟨x+W,0,V,H⟩ T) :
    Tiling ⟨x,0,W+V,H⟩ (S ∪ T) ∧ Disjoint S T := by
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
    intro a ha hb
    simp only [Rect.fits, Rect.mem_cells] at h₁ h₂ ha hb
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
    exact (Nat.add_mul W V H).symm

private theorem emptyStrip (x H : ℕ) : Tiling ⟨x,0,0,H⟩ ∅ := by
  apply Packing.tiling_of_area
  · constructor
    · simp
    · intro r hr
      change r ∈ (∅ : Finset Rect) at hr
      simp at hr
  · simp

private theorem joinShapes {H : ℕ} {S T : Finset Rect}
    (dS : DifferentShapes S) (dT : DifferentShapes T)
    (bounds : ∀ r ∈ S ∪ T, r.h < H ∧ H < r.w)
    (diff : ∀ r ∈ S, ∀ s ∈ T, r.w = s.w → r.h = s.h → False) :
    DifferentShapes (S ∪ T) := by
  intro r hr s hs hne
  constructor
  · rintro ⟨hw,hh⟩
    rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
    · exact (dS r hr s hs hne).1 ⟨hw,hh⟩
    · exact diff r hr s hs hw hh
    · exact diff s hs r hr hw.symm hh.symm
    · exact (dT r hr s hs hne).1 ⟨hw,hh⟩
  · rintro ⟨hw,_⟩
    exact (ne_of_gt (lt_trans (bounds s hs).1 (bounds r hr).2)) hw

private def quad (x H p j : ℕ) : Finset Rect :=
  {⟨x,0,p,j⟩, ⟨x+p,0,p+3,j⟩, ⟨x,j,p+1,H-j⟩, ⟨x+p+1,j,p+2,H-j⟩}

private theorem quadSum (x H p j : ℕ) (f : Rect → ℕ) :
    (∑ r ∈ quad x H p j, f r) =
      f ⟨x,0,p,j⟩ + (f ⟨x+p,0,p+3,j⟩ +
        (f ⟨x,j,p+1,H-j⟩ + f ⟨x+p+1,j,p+2,H-j⟩)) := by
  unfold quad
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  all_goals
    simp only [mem_insert, mem_singleton, Rect.mk.injEq]
    omega

private theorem quadTiling (x H p j : ℕ) (hp : H < p) (hj : 0 < j) (hj' : j < H) :
    Tiling ⟨x,0,2*p+3,H⟩ (quad x H p j) := by
  apply Packing.tiling_of_area
  · constructor
    · intro r hr
      simp only [quad, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp only [Rect.positive, Rect.fits] <;> omega
    · intro r hr s hs hne
      change r ∈ quad x H p j at hr
      change s ∈ quad x H p j at hs
      simp only [quad, mem_insert, mem_singleton] at hr hs
      rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl
      all_goals try exact False.elim (hne rfl)
      all_goals
        apply disjoint_left.mpr
        intro a ha hb
        simp only [Rect.mem_cells] at ha hb
        omega
  · rw [quadSum]
    calc
      _ = (2*p+3)*(j+(H-j)) := by ring
      _ = (2*p+3)*H := by rw [Nat.add_sub_of_le hj'.le]

private theorem quadShapes (x H p j : ℕ) (hp : H < p) (hj : j < H) :
    DifferentShapes (quad x H p j) := by
  intro r hr s hs hne
  simp only [quad, mem_insert, mem_singleton] at hr hs
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl
  all_goals try exact False.elim (hne rfl)
  all_goals constructor <;> rintro ⟨hw,hh⟩ <;> dsimp at hw hh <;> omega

/-- Recover the cut height from the two dimensions of any tile in this group. -/
private def cut (H p : ℕ) (r : Rect) : ℕ :=
  if r.w = p ∨ r.w = p+3 then r.h else H-r.h

private theorem quadBounds (x H p j : ℕ) (hj : 0 < j) (hj' : j < H) :
    ∀ r ∈ quad x H p j, r.h < H ∧ p ≤ r.w ∧ r.w ≤ p+3 ∧ cut H p r = j := by
  intro r hr
  simp only [quad, mem_insert, mem_singleton] at hr
  have hn₁ : ¬ (p+1 = p ∨ p+1 = p+3) := by omega
  have hn₂ : ¬ (p+2 = p ∨ p+2 = p+3) := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨hj',le_rfl,by dsimp; omega,by simp [cut]⟩
  · exact ⟨hj',by dsimp; omega,le_rfl,by simp [cut]⟩
  · exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,
      by simp only [cut,if_neg hn₁,Nat.sub_sub_self hj'.le]⟩
  · exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,
      by simp only [cut,if_neg hn₂,Nat.sub_sub_self hj'.le]⟩

private theorem batch (x H p n : ℕ) (hp : H < p) (hn : n < H) :
    ∃ S : Finset Rect, Tiling ⟨x,0,n*(2*p+3),H⟩ S ∧ DifferentShapes S ∧
      S.card = n*4 ∧ (∀ r ∈ S, r.h < H ∧ p ≤ r.w ∧ r.w ≤ p+3 ∧ cut H p r ≤ n) ∧
      (∑ r ∈ S, (r.w+r.h)) = 2*(n*(2*p+3)) + 2*H*n := by
  induction n with
  | zero =>
    refine ⟨∅, by simpa using emptyStrip x H, ?_⟩
    simp [DifferentShapes]
  | succ n ih =>
    obtain ⟨S,ht,hd,hc,hb,hs⟩ := ih (by omega)
    let y := x + n*(2*p+3)
    have hq := quadTiling y H p (n+1) hp (by omega) hn
    have bq := quadBounds y H p (n+1) (by omega) hn
    obtain ⟨hu,hu'⟩ := joinTiling ht hq
    have bu : ∀ r ∈ S ∪ quad y H p (n+1),
        r.h < H ∧ p ≤ r.w ∧ r.w ≤ p+3 ∧ cut H p r ≤ n+1 := by
      intro r hr
      rcases mem_union.mp hr with hr | hr
      · obtain ⟨a,b,c,d⟩ := hb r hr
        exact ⟨a,b,c,le_trans d (Nat.le_succ n)⟩
      · obtain ⟨a,b,c,d⟩ := bq r hr
        exact ⟨a,b,c,d.le⟩
    refine ⟨S ∪ quad y H p (n+1), by rw [Nat.succ_mul n]; exact hu, ?_, ?_, bu, ?_⟩
    · apply joinShapes (H := H) hd (quadShapes y H p (n+1) hp hn)
      · intro r hr
        exact ⟨(bu r hr).1, lt_of_lt_of_le hp (bu r hr).2.1⟩
      · intro r hr s hs hw hh
        have cr := (hb r hr).2.2.2
        have cs := (bq s hs).2.2.2
        unfold cut at cr cs
        rw [hw,hh,cs] at cr
        omega
    · have cq : (quad y H p (n+1)).card = 4 := by
        simpa using quadSum y H p (n+1) (fun _ => 1)
      rw [card_union_of_disjoint hu', hc, cq, Nat.succ_mul n]
    · rw [sum_union hu', hs, quadSum, Nat.succ_mul n (2*p+3), Nat.mul_succ (2*H) n]
      dsimp only
      omega

/-- A strip of four widths per group, using each nonfull height at each width. -/
theorem blocks (H b : ℕ) (hh : 2 ≤ H) :
    ∃ S : Finset Rect, Tiling ⟨0,0,(H-1)*b*(2*H+4*b+1),H⟩ S ∧
      DifferentShapes S ∧ S.card = (H-1)*(4*b) ∧
      (∀ r ∈ S, r.h < H ∧ H < r.w ∧ r.w ≤ H+4*b) ∧
      (∑ r ∈ S, (r.w+r.h)) = 2*((H-1)*b*(2*H+4*b+1)) + 2*H*(H-1)*b := by
  induction b with
  | zero =>
    refine ⟨∅, by simpa using emptyStrip 0 H, ?_⟩
    simp [DifferentShapes]
  | succ b ih =>
    obtain ⟨S,ht,hd,hc,hb,hs⟩ := ih
    let W := (H-1)*b*(2*H+4*b+1)
    let p := H+4*b+1
    obtain ⟨T,tt,td,tc,tb,ts⟩ := batch (0+W) H p (H-1) (by unfold p; omega) (by omega)
    obtain ⟨hu,hu'⟩ := joinTiling ht tt
    have hw : (H-1)*b.succ*(2*H+4*b.succ+1) = W+(H-1)*(2*p+3) := by
      unfold W p
      rw [Nat.succ_eq_add_one]
      ring
    have bu : ∀ r ∈ S ∪ T, r.h < H ∧ H < r.w ∧ r.w ≤ H+4*(b+1) := by
      intro r hr
      rcases mem_union.mp hr with hr | hr
      · have h := hb r hr
        omega
      · obtain ⟨a,d,e,_⟩ := tb r hr
        unfold p at d e
        omega
    refine ⟨S ∪ T, by rw [hw]; exact hu, ?_, ?_, bu, ?_⟩
    · apply joinShapes (H := H) hd td
      · intro r hr
        exact ⟨(bu r hr).1,(bu r hr).2.1⟩
      · intro r hr s hs he _
        have h₁ := (hb r hr).2.2
        have h₂ := (tb s hs).2.1
        unfold p at h₂
        omega
    · rw [card_union_of_disjoint hu', hc, tc]
      ring
    · rw [sum_union hu', hs, ts, hw]
      unfold W
      ring

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.joinTiling
#print axioms RectangleDoubling.Profile.blocks
