import RectangleDoubling

namespace RectangleDoubling.Profile
open Finset

/- A column meets either a full-height tile or two distinct shorter tiles,
   one at each end. Count a full-height tile twice. -/
private theorem column_weight {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hb : 0 < B.h) {x : ℕ} (hx : x ∈ Ico B.x (B.x + B.w)) :
    2 ≤ 2 * ((S.filter (fun r => r.h = B.h)).filter (fun r => r.crossesX x)).card +
      ((S.filter (fun r => r.h ≠ B.h)).filter (fun r => r.crossesX x)).card := by
  by_cases hf : ∃ r ∈ S, r.h = B.h ∧ r.crossesX x
  · obtain ⟨r,hr,he,hx'⟩ := hf
    have hc : 0 < ((S.filter (fun t => t.h = B.h)).filter (fun t => t.crossesX x)).card :=
      card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,he⟩,hx'⟩⟩
    omega
  have hp : (x,B.y) ∈ B.cells := by
    simp only [Rect.mem_cells,mem_Ico] at hx ⊢
    omega
  have hq : (x,B.y+B.h-1) ∈ B.cells := by
    simp only [Rect.mem_cells,mem_Ico] at hx ⊢
    omega
  obtain ⟨r,hr,hpr⟩ := ht.cover hp
  obtain ⟨s,hs,hqs⟩ := ht.cover hq
  have hrx : r.crossesX x :=
    ⟨((Rect.mem_cells r _).mp hpr).1,((Rect.mem_cells r _).mp hpr).2.1⟩
  have hsx : s.crossesX x :=
    ⟨((Rect.mem_cells s _).mp hqs).1,((Rect.mem_cells s _).mp hqs).2.1⟩
  have hrh : r.h ≠ B.h := fun he => hf ⟨r,hr,he,hrx⟩
  have hsh : s.h ≠ B.h := fun he => hf ⟨s,hs,he,hsx⟩
  have hne : r ≠ s := by
    intro he
    subst s
    have hfit := (ht.1.1 r hr).2
    simp only [Rect.mem_cells,Rect.fits] at hpr hqs hfit
    omega
  have hsub : {r,s} ⊆ (S.filter (fun t => t.h ≠ B.h)).filter (fun t => t.crossesX x) := by
    intro t ht'
    simp only [mem_insert,mem_singleton] at ht'
    rcases ht' with rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hrh⟩,hrx⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hsh⟩,hsx⟩
  have hc : 2 ≤ ((S.filter (fun t => t.h ≠ B.h)).filter (fun t => t.crossesX x)).card := by
    simpa [hne] using card_le_card hsub
  omega

theorem widths {B : Rect} {S : Finset Rect} (ht : Tiling B S) (hb : 0 < B.h) :
    2 * B.w ≤ 2 * (∑ r ∈ S.filter (fun r => r.h = B.h), r.w) +
      (∑ r ∈ S.filter (fun r => r.h ≠ B.h), r.w) := by
  have hfull := ht.1.subset (filter_subset (fun r : Rect => r.h = B.h) S)
  have hshort := ht.1.subset (filter_subset (fun r : Rect => r.h ≠ B.h) S)
  rw [hfull.width_sum,hshort.width_sum,mul_sum,← sum_add_distrib]
  calc
    2 * B.w = ∑ _x ∈ Ico B.x (B.x+B.w), 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun _ hx => column_weight ht hb hx)

theorem no_full {B : Rect} {S : Finset Rect} (ht : Tiling B S) (hb : 0 < B.h)
    (hw : 0 < B.w) (hf : ∀ r ∈ S, r.h ≠ B.h) : (B.w : ℤ) ≤ wall B S := by
  have hsmall : ∀ r ∈ S, r.h < B.h := by
    intro r hr
    have hfit := (ht.1.1 r hr).2
    have hne := hf r hr
    unfold Rect.fits at hfit
    omega
  have hw' := ht.1.width_lower 2 (fun _ hx => ht.column_two hb hsmall hx)
  have ht' := ht.transpose
  have hh' := ht'.1.width_lower 1 (fun _ hx => ht'.column_one hw hx)
  rw [sum_width_transpose,one_mul] at hh'
  change B.h ≤ ∑ r ∈ S, r.h at hh'
  unfold wall
  rw [sum_add_distrib]
  omega

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.widths
#print axioms RectangleDoubling.Profile.no_full
