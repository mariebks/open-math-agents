import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert
import Mathlib.Data.Finset.Max

/-!
# The rectangle doubling law

A complete proof of Conjecture 20 (every feasible parameter), together with
an extended range, in Diego Lago Gómez, arXiv:2607.15894v1 (July 2026).

`rectangle_doubling` proves the attained minimum for actual finite rectangular
tilings, with dimension pairs distinct up to rotation. `doubling_extended`
strengthens the lower endpoint. `no_four_in_three` proves the excluded endpoint
infeasible. No three-dimensional reduction is assumed in these theorems.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Submitted by GitHub user mariebks with Codex assistance.
-/

/-! ## Rectangles -/

open Finset
open scoped BigOperators

namespace RectangleDoubling

structure Rect where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ
  deriving DecidableEq

def Rect.cells (r : Rect) : Finset (ℕ × ℕ) :=
  Ico r.x (r.x + r.w) ×ˢ Ico r.y (r.y + r.h)

def Rect.positive (r : Rect) : Prop := 0 < r.w ∧ 0 < r.h

def Rect.fits (r B : Rect) : Prop :=
  B.x ≤ r.x ∧ r.x + r.w ≤ B.x + B.w ∧
  B.y ≤ r.y ∧ r.y + r.h ≤ B.y + B.h

def Packing (B : Rect) (S : Finset Rect) : Prop :=
  (∀ r ∈ S, r.positive ∧ r.fits B) ∧
  (S : Set Rect).Pairwise (fun r s => Disjoint r.cells s.cells)

def Tiling (B : Rect) (S : Finset Rect) : Prop :=
  Packing B S ∧ S.biUnion Rect.cells = B.cells

def DifferentShapes (S : Finset Rect) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, r ≠ s →
    ¬ (r.w = s.w ∧ r.h = s.h) ∧ ¬ (r.w = s.h ∧ r.h = s.w)

def wall (B : Rect) (S : Finset Rect) : ℤ :=
  (∑ r ∈ S, (r.w + r.h : ℕ)) - (B.w : ℤ) - (B.h : ℤ)

def square (n : ℕ) : Rect := ⟨0,0,n,n⟩

@[simp] theorem Rect.mem_cells (r : Rect) (p : ℕ × ℕ) :
    p ∈ r.cells ↔ r.x ≤ p.1 ∧ p.1 < r.x+r.w ∧
      r.y ≤ p.2 ∧ p.2 < r.y+r.h := by
  simp [Rect.cells, and_assoc]

@[simp] theorem Rect.card_cells (r : Rect) : r.cells.card = r.w * r.h := by
  simp [Rect.cells]

theorem Rect.cells_subset {r B : Rect} (h : r.fits B) : r.cells ⊆ B.cells := by
  intro p hp
  simp only [Rect.mem_cells] at hp ⊢
  rcases h with ⟨hx,hx',hy,hy'⟩
  omega

theorem Packing.area_le {B : Rect} {S : Finset Rect} (h : Packing B S) :
    (∑ r ∈ S, r.w*r.h) ≤ B.w*B.h := by
  have hc : (S.biUnion Rect.cells).card = ∑ r ∈ S, r.cells.card :=
    card_biUnion h.2
  simp only [Rect.card_cells] at hc
  rw [← Rect.card_cells B, ← hc]
  apply card_le_card
  intro p hp
  rcases mem_biUnion.mp hp with ⟨r,hr,hp⟩
  exact Rect.cells_subset (h.1 r hr).2 hp

theorem Tiling.area {B : Rect} {S : Finset Rect} (h : Tiling B S) :
    (∑ r ∈ S, r.w*r.h) = B.w*B.h := by
  have hc := card_biUnion h.1.2
  rw [h.2] at hc
  simpa using hc.symm

theorem Tiling.cover {B : Rect} {S : Finset Rect} (h : Tiling B S)
    {p : ℕ × ℕ} (hp : p ∈ B.cells) : ∃ r ∈ S, p ∈ r.cells := by
  rw [← h.2] at hp
  exact mem_biUnion.mp hp

end RectangleDoubling

/-! ## Erosion -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def Rect.erode (r : Rect) : Rect := ⟨r.x+1,r.y+1,r.w-2,r.h-2⟩

theorem Rect.erode_subset (r : Rect) : r.erode.cells ⊆ r.cells := by
  intro p hp
  simp only [Rect.mem_cells, Rect.erode] at hp ⊢
  omega

theorem Rect.erode_subset_outer {r B : Rect} (hf : r.fits B)
    (hw : 2 ≤ B.w) (hh : 2 ≤ B.h) : r.erode.cells ⊆ B.erode.cells := by
  intro p hp
  simp only [Rect.mem_cells, Rect.erode] at hp ⊢
  rcases hf with ⟨hx,hx',hy,hy'⟩
  omega

theorem Packing.eroded_area {B : Rect} {S : Finset Rect}
    (h : Packing B S) (hw : 2 ≤ B.w) (hh : 2 ≤ B.h) :
    (∑ r ∈ S, (r.w-2)*(r.h-2)) ≤ (B.w-2)*(B.h-2) := by
  have hd : (S : Set Rect).Pairwise
      (fun r s => Disjoint r.erode.cells s.erode.cells) := by
    intro r hr s hs hne
    exact (h.2 hr hs hne).mono r.erode_subset s.erode_subset
  have hc := card_biUnion hd
  simp only [Rect.card_cells, Rect.erode] at hc
  rw [← hc]
  change _ ≤ B.erode.w * B.erode.h
  rw [← Rect.card_cells B.erode]
  apply card_le_card
  intro p hp
  rcases mem_biUnion.mp hp with ⟨r,hr,hp⟩
  exact Rect.erode_subset_outer (h.1 r hr).2 hw hh hp

theorem signed_area_le (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ((a:ℤ)-2)*((b:ℤ)-2) ≤ ((a-2)*(b-2):ℕ) +
      (if a=1 ∧ b=1 then (1:ℤ) else 0) := by
  by_cases h1 : a=1
  · subst a
    by_cases h2 : b=1
    · subst b; norm_num
    · have : 2 ≤ b := by omega
      simp [h2]
      omega
  · have ha2 : 2 ≤ a := by omega
    by_cases h2 : b=1
    · subst b
      simp [h1]
      omega
    · have hb2 : 2 ≤ b := by omega
      simp [h1, Nat.cast_mul, Int.ofNat_sub ha2, Int.ofNat_sub hb2]

theorem DifferentShapes.unit_count {S : Finset Rect} (h : DifferentShapes S) :
    (S.filter (fun r => r.w=1 ∧ r.h=1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  rcases mem_filter.mp hr with ⟨hr,hrw,hrh⟩
  rcases mem_filter.mp hs with ⟨hs,hsw,hsh⟩
  by_contra hne
  exact (h r hr s hs hne).1 ⟨hrw.trans hsw.symm,hrh.trans hsh.symm⟩

/-- The perimeter inequality for a full rectangle packing with at most one unit square. -/
theorem erosion_lower {B : Rect} {S : Finset Rect}
    (h : Packing B S) (hw : 2 ≤ B.w) (hh : 2 ≤ B.h)
    (ha : (∑ r ∈ S, r.w*r.h) = B.w*B.h)
    (hu : (S.filter (fun r => r.w=1 ∧ r.h=1)).card ≤ 1) :
    2*(S.card:ℤ)-2 ≤ wall B S := by
  have he := h.eroded_area hw hh
  have hs : (∑ r ∈ S, ((r.w:ℤ)-2)*((r.h:ℤ)-2)) ≤
      ((B.w:ℤ)-2)*((B.h:ℤ)-2)+1 := by
    calc
      _ ≤ ∑ r ∈ S, (((r.w-2)*(r.h-2):ℕ):ℤ) +
          ∑ r ∈ S, (if r.w=1 ∧ r.h=1 then (1:ℤ) else 0) := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro r hr
        exact signed_area_le r.w r.h (h.1 r hr).1.1 (h.1 r hr).1.2
      _ = ((∑ r ∈ S, (r.w-2)*(r.h-2):ℕ):ℤ) +
          ((S.filter (fun r => r.w=1 ∧ r.h=1)).card:ℤ) := by
        simp [sum_boole]
      _ ≤ (((B.w-2)*(B.h-2):ℕ):ℤ)+1 := by exact_mod_cast Nat.add_le_add he hu
      _ = _ := by rw [Nat.cast_mul, Int.ofNat_sub hw, Int.ofNat_sub hh]; norm_num
  have ha' : (∑ r ∈ S, (r.w:ℤ)*(r.h:ℤ)) = (B.w:ℤ)*(B.h:ℤ) := by
    exact_mod_cast ha
  have hi : (∑ r ∈ S, ((r.w:ℤ)-2)*((r.h:ℤ)-2)) -
      ((B.w:ℤ)-2)*((B.h:ℤ)-2) = 4*((S.card:ℤ)-1)-2*wall B S := by
    have ht : ∀ r : Rect, ((r.w:ℤ)-2)*((r.h:ℤ)-2) =
        (r.w:ℤ)*(r.h:ℤ)-2*((r.w:ℤ)+(r.h:ℤ))+4 := by intro r; ring
    simp_rw [ht]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [ha']
    simp only [wall, Nat.cast_sum, Nat.cast_add, sum_add_distrib]
    ring
  omega

theorem Tiling.wall_lower {B : Rect} {S : Finset Rect}
    (h : Tiling B S) (hd : DifferentShapes S) (hw : 2≤B.w) (hh : 2≤B.h) :
    2*(S.card:ℤ)-2 ≤ wall B S :=
  erosion_lower h.1 hw hh h.area hd.unit_count

end RectangleDoubling

/-! ## Projection -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def Rect.crossesX (r : Rect) (x : ℕ) : Prop := r.x ≤ x ∧ x<r.x+r.w
instance (r : Rect) (x : ℕ) : Decidable (r.crossesX x) := inferInstanceAs (Decidable (_ ∧ _))

theorem Packing.width_sum {B : Rect} {S : Finset Rect} (h : Packing B S) :
    (∑ r ∈ S, r.w) =
      ∑ x ∈ Ico B.x (B.x+B.w), (S.filter (fun r => r.crossesX x)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have he : (Ico B.x (B.x+B.w)).filter r.crossesX = Ico r.x (r.x+r.w) := by
    ext x
    have hf := (h.1 r hr).2
    simp only [mem_filter, mem_Ico, Rect.crossesX, Rect.fits] at hf ⊢
    omega
  rw [← sum_filter, he]
  simp

theorem Packing.width_lower {B : Rect} {S : Finset Rect} (h : Packing B S)
    (k : ℕ) (hc : ∀ x ∈ Ico B.x (B.x+B.w),
      k ≤ (S.filter (fun r => r.crossesX x)).card) :
    k*B.w ≤ ∑ r ∈ S, r.w := by
  rw [h.width_sum]
  calc
    k*B.w = ∑ _x ∈ Ico B.x (B.x+B.w), k := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum hc

theorem Tiling.column_one {B : Rect} {S : Finset Rect} (h : Tiling B S)
    (hb : 0<B.h) {x : ℕ} (hx : x ∈ Ico B.x (B.x+B.w)) :
    1 ≤ (S.filter (fun r => r.crossesX x)).card := by
  have hp : (x,B.y) ∈ B.cells := by
    simp only [Rect.mem_cells, mem_Ico] at hx ⊢
    omega
  obtain ⟨r,hr,hp⟩ := h.cover hp
  have hm : r ∈ S.filter (fun r => r.crossesX x) := by
    have hh := (Rect.mem_cells r _).mp hp
    exact mem_filter.mpr ⟨hr,hh.1,hh.2.1⟩
  exact card_pos.mpr ⟨r,hm⟩

theorem Tiling.column_two {B : Rect} {S : Finset Rect} (h : Tiling B S)
    (hb : 0<B.h) (hn : ∀ r ∈ S, r.h < B.h)
    {x : ℕ} (hx : x ∈ Ico B.x (B.x+B.w)) :
    2 ≤ (S.filter (fun r => r.crossesX x)).card := by
  have hp : (x,B.y) ∈ B.cells := by
    simp only [Rect.mem_cells, mem_Ico] at hx ⊢; omega
  have hq : (x,B.y+B.h-1) ∈ B.cells := by
    simp only [Rect.mem_cells, mem_Ico] at hx ⊢; omega
  obtain ⟨r,hr,hpr⟩ := h.cover hp
  obtain ⟨s,hs,hqs⟩ := h.cover hq
  have hne : r ≠ s := by
    intro he
    subst s
    have hh := hn r hr
    have hf := (h.1.1 r hr).2
    simp only [Rect.mem_cells, Rect.fits] at hpr hqs hf
    omega
  have hsub : {r,s} ⊆ S.filter (fun t => t.crossesX x) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with ht | ht
    · rw [ht]
      exact mem_filter.mpr ⟨hr,(Rect.mem_cells r _).mp hpr |>.1,
        (Rect.mem_cells r _).mp hpr |>.2.1⟩
    · rw [ht]
      exact mem_filter.mpr ⟨hs,(Rect.mem_cells s _).mp hqs |>.1,
        (Rect.mem_cells s _).mp hqs |>.2.1⟩
  have hc := card_le_card hsub
  simpa [hne] using hc

end RectangleDoubling

/-! ## Symmetry -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def Rect.transpose (r : Rect) : Rect := ⟨r.y,r.x,r.h,r.w⟩
@[simp] theorem Rect.transpose_transpose (r : Rect) : r.transpose.transpose=r := by cases r; rfl
theorem Rect.transpose_injective : Function.Injective Rect.transpose := by
  intro r s h
  have := congrArg Rect.transpose h
  simpa using this
@[simp] theorem Rect.mem_transpose (r : Rect) (p : ℕ × ℕ) :
    p ∈ r.transpose.cells ↔ (p.2,p.1) ∈ r.cells := by
  simp only [Rect.mem_cells, Rect.transpose]
  tauto

theorem Tiling.transpose {B : Rect} {S : Finset Rect} (h : Tiling B S) :
    Tiling B.transpose (S.image Rect.transpose) := by
  constructor
  · constructor
    · intro r hr
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
      have hp := (h.1.1 s hs).1
      have hf := (h.1.1 s hs).2
      simp only [Rect.positive, Rect.fits, Rect.transpose] at hp hf ⊢
      tauto
    · intro r hr s hs hne
      obtain ⟨u,hu,he⟩ := mem_image.mp hr
      obtain ⟨v,hv,hf⟩ := mem_image.mp hs
      subst r; subst s
      apply disjoint_left.mpr
      intro p hp hq
      exact disjoint_left.mp (h.1.2 hu hv (fun he => hne (congrArg Rect.transpose he)))
        ((Rect.mem_transpose u p).mp hp) ((Rect.mem_transpose v p).mp hq)
  · ext p
    simp only [mem_biUnion, mem_image, exists_exists_and_eq_and, Rect.mem_transpose]
    have hh := congrArg (fun s : Finset (ℕ×ℕ) => (p.2,p.1) ∈ s) h.2
    simpa only [mem_biUnion] using Iff.of_eq hh

@[simp] theorem card_transpose (S : Finset Rect) :
    (S.image Rect.transpose).card = S.card := card_image_of_injective _ Rect.transpose_injective

@[simp] theorem wall_transpose (B : Rect) (S : Finset Rect) :
    wall B.transpose (S.image Rect.transpose) = wall B S := by
  unfold wall
  rw [sum_image]
  · simp only [Rect.transpose]
    simp_rw [Nat.add_comm]
    omega
  · exact fun _ _ _ _ h => Rect.transpose_injective h

theorem DifferentShapes.transpose {S : Finset Rect} (h : DifferentShapes S) :
    DifferentShapes (S.image Rect.transpose) := by
  intro r hr s hs hne
  obtain ⟨u,hu,he⟩ := mem_image.mp hr
  obtain ⟨v,hv,hf⟩ := mem_image.mp hs
  subst r; subst s
  have hd := h u hu v hv (fun he => hne (congrArg Rect.transpose he))
  simp only [Rect.transpose]
  tauto

theorem Rect.separation {r s : Rect} (hr : r.positive) (hs : s.positive)
    (hd : Disjoint r.cells s.cells) :
    r.x+r.w ≤ s.x ∨ s.x+s.w ≤ r.x ∨ r.y+r.h ≤ s.y ∨ s.y+s.h ≤ r.y := by
  by_contra hn
  push Not at hn
  rcases hr with ⟨hrw,hrh⟩
  rcases hs with ⟨hsw,hsh⟩
  have hp : (max r.x s.x,max r.y s.y) ∈ r.cells := by
    simp only [Rect.mem_cells]
    omega
  have hq : (max r.x s.x,max r.y s.y) ∈ s.cells := by
    simp only [Rect.mem_cells]
    omega
  exact disjoint_left.mp hd hp hq

end RectangleDoubling

/-! ## DistinctWidths -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

theorem distinct_positive_sum (s : Finset ℕ) (hp : ∀ x ∈ s, 0<x) :
    s.card*(s.card+1) ≤ 2*∑ x ∈ s, x := by
  revert hp
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    intro hp
    have hpa : 0<a := hp a (mem_insert_self _ _)
    have hps : ∀ x ∈ s, 0<x := fun x hx => hp x (mem_insert_of_mem hx)
    have hi := ih hps
    have ha : a ∉ s := by intro h; have := hmax a h; omega
    have hsub : s ⊆ Ico 1 a := by
      intro x hx
      exact mem_Ico.mpr ⟨hps x hx,hmax x hx⟩
    have hc := card_le_card hsub
    simp only [Nat.card_Ico] at hc
    have hca : s.card+1≤a := by omega
    rw [card_insert_of_notMem ha, sum_insert ha]
    nlinarith

theorem strip_distinct_widths {B : Rect} {S : Finset Rect}
    (hp : Packing B S) (hd : DifferentShapes S) (hb : B.h=1)
    (ha : (∑ r ∈ S, r.w*r.h) = B.w*B.h) :
    S.card*(S.card+1) ≤ 2*B.w := by
  have hh : ∀ r ∈ S, r.h=1 := by
    intro r hr
    have hf := (hp.1 r hr).2
    have hpos := (hp.1 r hr).1.2
    unfold Rect.fits at hf
    omega
  have hinj : ∀ r ∈ S, ∀ s ∈ S, r.w=s.w → r=s := by
    intro r hr s hs he
    by_contra hne
    exact (hd r hr s hs hne).1 ⟨he,(hh r hr).trans (hh s hs).symm⟩
  have hc : (S.image Rect.w).card=S.card := card_image_iff.mpr hinj
  have hw : (∑ x ∈ S.image Rect.w, x) = B.w := by
    rw [sum_image hinj]
    have ha' : (∑ r ∈ S, r.w*r.h) = ∑ r ∈ S, r.w := by
      apply sum_congr rfl
      intro r hr
      rw [hh r hr,mul_one]
    simpa [ha',hb] using ha
  have hs := distinct_positive_sum (S.image Rect.w) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (hp.1 r hr).1.1)
  simpa [hc,hw] using hs

end RectangleDoubling

/-! ## Strip -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

theorem Packing.subset {B : Rect} {S T : Finset Rect} (h : Packing B S) (ht : T ⊆ S) :
    Packing B T := by
  constructor
  · exact fun r hr => h.1 r (ht hr)
  · exact fun _ hr _ hs hne => h.2 (ht hr) (ht hs) hne

theorem DifferentShapes.subset {S T : Finset Rect} (h : DifferentShapes S) (ht : T ⊆ S) :
    DifferentShapes T := fun r hr s hs hne => h r (ht hr) s (ht hs) hne

theorem Packing.vertical_split {n : ℕ} {S : Finset Rect} (hp : Packing (square n) S)
    {r s : Rect} (hr : r ∈ S) (hs : s ∈ S) (hne : r≠s) (hw : r.w=n) :
    s.y+s.h ≤ r.y ∨ r.y+r.h ≤ s.y := by
  have hsep := Rect.separation (hp.1 r hr).1 (hp.1 s hs).1 (hp.2 hr hs hne)
  have hfr := (hp.1 r hr).2
  have hfs := (hp.1 s hs).2
  have hps := (hp.1 s hs).1.1
  simp only [Rect.fits,square] at hfr hfs
  omega

def remainder (n : ℕ) (r : Rect) : Rect :=
  ⟨0,if r.y=0 then r.h else 0,n,n-r.h⟩

theorem Tiling.remainder_packing {n : ℕ} {S : Finset Rect} (h : Tiling (square n) S)
    {r : Rect} (hr : r ∈ S) (hw : r.w=n) (he : r.y=0 ∨ r.y+r.h=n) :
    Packing (remainder n r) (S.erase r) := by
  constructor
  · intro s hs
    have hmem := (mem_erase.mp hs).2
    have hne : r≠s := Ne.symm (mem_erase.mp hs).1
    refine ⟨(h.1.1 s hmem).1,?_⟩
    have hsplit := h.1.vertical_split hr hmem hne hw
    have hfs := (h.1.1 s hmem).2
    have hfr := (h.1.1 r hr).2
    have hpos := (h.1.1 s hmem).1
    simp only [Rect.fits,square] at hfs hfr
    unfold Rect.fits remainder
    split_ifs with hy
    · simp only
      rcases hpos with ⟨hw',hh'⟩
      omega
    · simp only
      rcases hpos with ⟨hw',hh'⟩
      omega
  · exact (h.1.subset (erase_subset r S)).2

theorem Tiling.remainder_area {n : ℕ} {S : Finset Rect} (h : Tiling (square n) S)
    {r : Rect} (hr : r ∈ S) (hw : r.w=n) :
    (∑ s ∈ S.erase r, s.w*s.h) = (remainder n r).w*(remainder n r).h := by
  have hs := sum_erase_add S (fun s : Rect => s.w*s.h) hr
  have ha := h.area
  have hf := (h.1.1 r hr).2
  simp only [Rect.fits,square] at hf
  simp only [square] at ha
  rw [ha,hw] at hs
  simp only [remainder]
  have ht : n-r.h+r.h=n := Nat.sub_add_cancel (by omega)
  nlinarith

theorem Tiling.remainder_wall {n : ℕ} {S : Finset Rect} (h : Tiling (square n) S)
    {r : Rect} (hr : r ∈ S) (hw : r.w=n) :
    wall (square n) S = (n:ℤ)+wall (remainder n r) (S.erase r) := by
  have hs := sum_erase_add S (fun s : Rect => s.w+s.h) hr
  have hf := (h.1.1 r hr).2
  simp only [Rect.fits,square] at hf
  have ht : n-r.h+r.h=n := Nat.sub_add_cancel (by omega)
  have hs' : ((∑ s ∈ S.erase r, (s.w+s.h):ℕ):ℤ)+(r.w+r.h:ℕ) =
      ((∑ s ∈ S, (s.w+s.h):ℕ):ℤ) := by exact_mod_cast hs
  have ht' : ((n-r.h:ℕ):ℤ)+(r.h:ℤ)=n := by exact_mod_cast ht
  simp only [wall,square,remainder]
  rw [hw] at hs'
  push_cast at hs'
  omega

theorem Tiling.edge_lower {n : ℕ} {S : Finset Rect} (h : Tiling (square n) S)
    (hd : DifferentShapes S) (hn : 2≤n) (hm : 3≤S.card)
    (htri : 2*n < S.card*(S.card-1))
    {r : Rect} (hr : r ∈ S) (hw : r.w=n) (he : r.y=0 ∨ r.y+r.h=n) :
    (n:ℤ)+2*(S.card:ℤ)-4 ≤ wall (square n) S := by
  let B := remainder n r
  let U := S.erase r
  have hp : Packing B U := h.remainder_packing hr hw he
  have ha : (∑ s ∈ U, s.w*s.h)=B.w*B.h := h.remainder_area hr hw
  have hc : U.card+1=S.card := by
    dsimp [U]
    exact card_erase_add_one hr
  have hpos : 0<B.h := by
    have hu : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨s,hs⟩ := hu
    have hf := (hp.1 s hs).2
    have hh := (hp.1 s hs).1.2
    unfold Rect.fits at hf
    omega
  have hdu : DifferentShapes U := hd.subset (erase_subset r S)
  have hb : 2≤B.h := by
    by_contra hh
    have heq : B.h=1 := by omega
    have hew := strip_distinct_widths hp hdu heq ha
    have hbw : B.w=n := rfl
    rw [hbw] at hew
    have hcm : U.card=S.card-1 := by omega
    have hc1 : S.card-1+1=S.card := by omega
    rw [hcm,hc1] at hew
    nlinarith
  have hl := erosion_lower hp (show 2≤B.w from hn) hb ha hdu.unit_count
  rw [h.remainder_wall hr hw]
  change _ ≤ (n:ℤ)+wall B U
  have hc' : (U.card:ℤ)+1=S.card := by exact_mod_cast hc
  omega

end RectangleDoubling

/-! ## SquareLower -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

@[simp] theorem sum_width_transpose (S : Finset Rect) :
    (∑ r∈S.image Rect.transpose,r.w) = ∑ r∈S,r.h := by
  rw [sum_image]
  · rfl
  · exact fun _ _ _ _ h => Rect.transpose_injective h

theorem Tiling.width_one {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hn : 0<n) : n ≤ ∑ r∈S,r.w := by
  simpa [square] using h.1.width_lower 1 (fun x hx => h.column_one hn hx)

theorem Tiling.height_one {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hn : 0<n) : n ≤ ∑ r∈S,r.h := by
  have ht : Tiling (square n) (S.image Rect.transpose) := by
    simpa [square,Rect.transpose] using h.transpose
  simpa using ht.width_one hn

theorem Tiling.width_two {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hn : 0<n) (hh : ∀ r∈S,r.h<n) :
    2*n ≤ ∑ r∈S,r.w := by
  exact h.1.width_lower 2 (fun x hx => h.column_two hn hh hx)

theorem Tiling.height_two {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hn : 0<n) (hh : ∀ r∈S,r.w<n) :
    2*n ≤ ∑ r∈S,r.h := by
  have ht : Tiling (square n) (S.image Rect.transpose) := by
    simpa [square,Rect.transpose] using h.transpose
  have hd : ∀ r∈S.image Rect.transpose,r.h<n := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact hh s hs
  simpa using ht.width_two hn hd

theorem wall_square (n : ℕ) (S : Finset Rect) :
    wall (square n) S = ((∑ r∈S,r.w):ℤ)+((∑ r∈S,r.h):ℤ)-2*n := by
  simp only [wall,square,sum_add_distrib,Nat.cast_add,Nat.cast_sum]
  ring

theorem Tiling.column_three {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) {r : Rect} (hr : r∈S) (hw : r.w=n)
    (hy : 0<r.y) (he : r.y+r.h<n)
    {x : ℕ} (hx : x∈Ico 0 n) :
    3 ≤ (S.filter (fun t => t.crossesX x)).card := by
  have hn : 0<n := by omega
  have hfr := (h.1.1 r hr).2
  simp only [Rect.fits,square] at hfr
  have hxr : r.crossesX x := by
    simp only [Rect.crossesX,mem_Ico] at hx ⊢
    omega
  obtain ⟨a,ha,hpa⟩ := h.cover (p:=(x,0)) (by
    simp only [Rect.mem_cells,square,mem_Ico] at hx ⊢
    omega)
  obtain ⟨b,hb,hpb⟩ := h.cover (p:=(x,n-1)) (by
    simp only [Rect.mem_cells,square,mem_Ico] at hx ⊢
    omega)
  have hma := (Rect.mem_cells a _).mp hpa
  have hmb := (Rect.mem_cells b _).mp hpb
  have hra : r≠a := by intro hh; subst a; omega
  have hrb : r≠b := by intro hh; subst b; omega
  have hab : a≠b := by
    intro hh
    subst b
    have hs := h.1.vertical_split hr ha hra hw
    omega
  have hs : {r,a,b} ⊆ S.filter (fun t => t.crossesX x) := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with ht | ht | ht
    · rw [ht]; exact mem_filter.mpr ⟨hr,hxr⟩
    · rw [ht]; exact mem_filter.mpr ⟨ha,hma.1,hma.2.1⟩
    · rw [ht]; exact mem_filter.mpr ⟨hb,hmb.1,hmb.2.1⟩
  have hc := card_le_card hs
  simpa [hra,hrb,hab] using hc

theorem Tiling.interior_lower {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) {r : Rect} (hr : r∈S) (hw : r.w=n)
    (hy : 0<r.y) (he : r.y+r.h<n) :
    (2*n:ℤ) ≤ wall (square n) S := by
  have hn : 0<n := by omega
  have hx := h.1.width_lower 3 (fun x hx => h.column_three hr hw hy he (by simpa [square] using hx))
  have hz := h.height_one hn
  have hx' : (3*n:ℤ) ≤ ((∑ r∈S,r.w):ℤ) := by exact_mod_cast hx
  have hz' : (n:ℤ) ≤ ((∑ r∈S,r.h):ℤ) := by exact_mod_cast hz
  rw [wall_square]
  omega

theorem Tiling.full_width_lower {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hd : DifferentShapes S) (hn : 2≤n)
    (hm : 3≤S.card) (hs : 2*S.card≤n+4) (ht : 2*n<S.card*(S.card-1))
    {r : Rect} (hr : r∈S) (hw : r.w=n) :
    (n:ℤ)+2*(S.card:ℤ)-4 ≤ wall (square n) S := by
  by_cases he : r.y=0 ∨ r.y+r.h=n
  · exact h.edge_lower hd hn hm ht hr hw he
  · have hf := (h.1.1 r hr).2
    simp only [Rect.fits,square] at hf
    have hy : 0<r.y := by omega
    have hy' : r.y+r.h<n := by omega
    have hl := h.interior_lower hr hw hy hy'
    omega

theorem Tiling.square_lower {n : ℕ} {S : Finset Rect}
    (h : Tiling (square n) S) (hd : DifferentShapes S) (hn : 2≤n)
    (hm : 3≤S.card) (hs : 2*S.card≤n+4) (ht : 2*n<S.card*(S.card-1)) :
    (n:ℤ)+2*(S.card:ℤ)-4 ≤ wall (square n) S := by
  by_cases hx : ∃ r∈S,r.w=n
  · obtain ⟨r,hr,hw⟩ := hx
    exact h.full_width_lower hd hn hm hs ht hr hw
  by_cases hy : ∃ r∈S,r.h=n
  · obtain ⟨r,hr,hh⟩ := hy
    have hT : Tiling (square n) (S.image Rect.transpose) := by
      simpa [square,Rect.transpose] using h.transpose
    have hL := hT.full_width_lower hd.transpose hn (by simpa using hm)
      (by simpa using hs) (by simpa using ht) (mem_image_of_mem Rect.transpose hr) hh
    have hw : wall (square n) (S.image Rect.transpose)=wall (square n) S := by
      simpa [square,Rect.transpose] using wall_transpose (square n) S
    simpa [hw] using hL
  have hwidth : ∀ r∈S,r.w<n := by
    intro r hr
    have hf := (h.1.1 r hr).2
    have hh : r.w≠n := fun he => hx ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hheight : ∀ r∈S,r.h<n := by
    intro r hr
    have hf := (h.1.1 r hr).2
    have hh : r.h≠n := fun he => hy ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hw := h.width_two (by omega) hheight
  have hh := h.height_two (by omega) hwidth
  have hw' : (2*n:ℤ) ≤ ((∑ r∈S,r.w):ℤ) := by exact_mod_cast hw
  have hh' : (2*n:ℤ) ≤ ((∑ r∈S,r.h):ℤ) := by exact_mod_cast hh
  rw [wall_square]
  omega

end RectangleDoubling

/-! ## Columns -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def column (x w : ℕ) : Rect := ⟨x,0,w,2⟩
def columns : List ℕ → ℕ → Finset Rect
  | [], _ => ∅
  | w::ws, x => insert (column x w) (columns ws (x+w))

theorem columns_bounds (ws : List ℕ) (x : ℕ) (hp : ∀ w ∈ ws, 0<w) :
    ∀ r ∈ columns ws x, 0<r.w ∧ x≤r.x ∧ r.x+r.w≤x+ws.sum ∧ r.y=0 ∧ r.h=2 := by
  induction ws generalizing x with
  | nil => simp [columns]
  | cons w ws ih =>
    intro r hr
    have hw : 0<w := hp w (by simp)
    have hws : ∀ t∈ws,0<t := fun t ht => hp t (by simp [ht])
    simp only [columns, mem_insert] at hr
    rcases hr with hr | hr
    · subst r
      change 0<w ∧ x≤x ∧ x+w≤x+(w+ws.sum) ∧ (0:ℕ)=0 ∧ (2:ℕ)=2
      exact ⟨hw,le_rfl,by omega,rfl,rfl⟩
    · have hh := ih (x+w) hws r hr
      simp only [List.sum_cons]
      omega

theorem columns_not_mem (ws : List ℕ) (x w : ℕ) (hw : 0<w)
    (hp : ∀ t∈ws,0<t) : column x w ∉ columns ws (x+w) := by
  intro h
  have hh := columns_bounds ws (x+w) hp (column x w) h
  simp only [column] at hh
  omega

theorem columns_card (ws : List ℕ) (x : ℕ) (hp : ∀ w∈ws,0<w) :
    (columns ws x).card=ws.length := by
  induction ws generalizing x with
  | nil => simp [columns]
  | cons w ws ih =>
    have hw : 0<w := hp w (by simp)
    have hws : ∀ t∈ws,0<t := fun t ht => hp t (by simp [ht])
    simp only [columns,card_insert_of_notMem (columns_not_mem ws x w hw hws),List.length_cons]
    rw [ih (x+w) hws]

theorem columns_sum (ws : List ℕ) (x : ℕ) (hp : ∀ w∈ws,0<w) :
    (∑ r∈columns ws x,r.w)=ws.sum := by
  induction ws generalizing x with
  | nil => simp [columns]
  | cons w ws ih =>
    have hw : 0<w := hp w (by simp)
    have hws : ∀ t∈ws,0<t := fun t ht => hp t (by simp [ht])
    rw [columns,sum_insert (columns_not_mem ws x w hw hws),ih (x+w) hws]
    rfl

theorem columns_width_mem (ws : List ℕ) (x : ℕ) {r : Rect} (hr : r∈columns ws x) :
    r.w∈ws := by
  induction ws generalizing x with
  | nil => simp [columns] at hr
  | cons w ws ih =>
    simp only [columns,mem_insert] at hr
    rcases hr with hr | hr
    · subst r; simp [column]
    · exact List.mem_cons_of_mem w (ih (x+w) hr)

theorem columns_width_inj (ws : List ℕ) (x : ℕ) (hn : ws.Nodup) :
    ∀ r∈columns ws x, ∀ s∈columns ws x, r.w=s.w → r=s := by
  induction ws generalizing x with
  | nil => simp [columns]
  | cons w ws ih =>
    intro r hr s hs he
    have hw := (List.nodup_cons.mp hn).1
    have ht := (List.nodup_cons.mp hn).2
    simp only [columns,mem_insert] at hr hs
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · exact hr.trans hs.symm
    · subst r
      have hm := columns_width_mem ws (x+w) hs
      simp only [column] at he
      rw [← he] at hm
      exact False.elim (hw hm)
    · subst s
      have hm := columns_width_mem ws (x+w) hr
      simp only [column] at he
      rw [he] at hm
      exact False.elim (hw hm)
    · exact ih (x+w) ht r hr s hs he

theorem columns_disjoint (ws : List ℕ) (x : ℕ) (hp : ∀ w∈ws,0<w) :
    (columns ws x : Set Rect).Pairwise (fun r s => Disjoint r.cells s.cells) := by
  induction ws generalizing x with
  | nil => simp [columns]
  | cons w ws ih =>
    intro r hr s hs hne
    have hw : 0<w := hp w (by simp)
    have hws : ∀ t∈ws,0<t := fun t ht => hp t (by simp [ht])
    have hsep : ∀ t∈columns ws (x+w), Disjoint (column x w).cells t.cells := by
      intro t ht
      have hb := columns_bounds ws (x+w) hws t ht
      apply disjoint_left.mpr
      intro p hp hq
      simp only [Rect.mem_cells,column] at hp hq
      omega
    change r∈insert (column x w) (columns ws (x+w)) at hr
    change s∈insert (column x w) (columns ws (x+w)) at hs
    rcases mem_insert.mp hr with hr | hr <;> rcases mem_insert.mp hs with hs | hs
    · exact False.elim (hne (hr.trans hs.symm))
    · rw [hr]; exact hsep s hs
    · rw [hs]; exact (hsep r hr).symm
    · exact ih (x+w) hws hr hs hne

end RectangleDoubling

/-! ## Construction -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def largeTile (n : ℕ) : Rect := ⟨0,2,n,n-2⟩
def capTile (n : ℕ) : Rect := ⟨n-3,1,3,1⟩
def unitTile (n : ℕ) : Rect := ⟨n-3,0,1,1⟩
def dominoTile (n : ℕ) : Rect := ⟨n-2,0,2,1⟩
def extras (n : ℕ) : Finset Rect := {largeTile n,capTile n,unitTile n,dominoTile n}
def construction (n : ℕ) (ws : List ℕ) : Finset Rect := columns ws 0 ∪ extras n

theorem extras_card (n : ℕ) (hn : 3≤n) : (extras n).card=4 := by
  have hx : n-3≠n-2 := by omega
  simp [extras,largeTile,capTile,unitTile,dominoTile,Rect.mk.injEq,hx]

theorem extras_sum (n : ℕ) (hn : 3≤n) (f : Rect → ℕ) :
    (∑ r∈extras n,f r)=f (largeTile n)+f (capTile n)+f (unitTile n)+f (dominoTile n) := by
  have hx : n-3≠n-2 := by omega
  simp [extras,largeTile,capTile,unitTile,dominoTile,Rect.mk.injEq,hx]
  omega

theorem extras_bounds (n : ℕ) (hn : 6≤n) :
    ∀ r∈extras n,r.positive ∧ r.fits (square n) := by
  intro r hr
  simp only [extras,mem_insert,mem_singleton] at hr
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;>
    simp only [Rect.positive,Rect.fits,square,largeTile,capTile,unitTile,dominoTile] <;> omega

theorem extras_disjoint (n : ℕ) (hn : 6≤n) :
    (extras n : Set Rect).Pairwise (fun r s => Disjoint r.cells s.cells) := by
  intro r hr s hs hne
  change r∈extras n at hr
  change s∈extras n at hs
  simp only [extras,mem_insert,mem_singleton] at hr hs
  rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs
  all_goals rw [hr,hs] at hne ⊢
  all_goals try exact False.elim (hne rfl)
  all_goals
    apply disjoint_left.mpr
    intro p hp hq
    simp only [Rect.mem_cells,largeTile,capTile,unitTile,dominoTile] at hp hq
    omega

theorem columns_extras_cells (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) :
    ∀ r∈columns ws 0, ∀ s∈extras n, Disjoint r.cells s.cells := by
  intro r hr s hs
  have hb := columns_bounds ws 0 (fun w hw => lt_of_lt_of_le (by decide) (hp w hw)) r hr
  rw [hw] at hb
  simp only [extras,mem_insert,mem_singleton] at hs
  rcases hs with hs | hs | hs | hs
  all_goals rw [hs]
  all_goals
    apply disjoint_left.mpr
    intro p hpr hps
    simp only [Rect.mem_cells,largeTile,capTile,unitTile,dominoTile] at hpr hps
    omega

theorem columns_extras_disjoint (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) : Disjoint (columns ws 0) (extras n) := by
  apply disjoint_left.mpr
  intro r hr hs
  have hd := columns_extras_cells n ws hn hp hw r hr r hs
  have hb := columns_bounds ws 0 (fun w hw => lt_of_lt_of_le (by decide) (hp w hw)) r hr
  have hpos : (r.x,r.y)∈r.cells := by
    simp only [Rect.mem_cells]
    omega
  exact disjoint_left.mp hd hpos hpos

theorem construction_packing (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) : Packing (square n) (construction n ws) := by
  have hpos : ∀ w∈ws,0<w := fun w hw => lt_of_lt_of_le (by decide) (hp w hw)
  constructor
  · intro r hr
    rcases mem_union.mp hr with hr | hr
    · have hb := columns_bounds ws 0 hpos r hr
      rw [hw] at hb
      simp only [Rect.positive,Rect.fits,square]
      omega
    · exact extras_bounds n hn r hr
  · intro r hr s hs hne
    change r∈columns ws 0 ∪ extras n at hr
    change s∈columns ws 0 ∪ extras n at hs
    rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
    · exact columns_disjoint ws 0 hpos hr hs hne
    · exact columns_extras_cells n ws hn hp hw r hr s hs
    · exact (columns_extras_cells n ws hn hp hw s hs r hr).symm
    · exact extras_disjoint n hn hr hs hne

theorem construction_area (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) :
    (∑ r∈construction n ws,r.w*r.h)=n*n := by
  have hpos : ∀ w∈ws,0<w := fun w hw => lt_of_lt_of_le (by decide) (hp w hw)
  unfold construction
  rw [sum_union (columns_extras_disjoint n ws hn hp hw),extras_sum n (by omega)]
  have hc : (∑ r∈columns ws 0,r.w*r.h)=2*ws.sum := by
    calc
      _ = ∑ r∈columns ws 0,2*r.w := by
        apply sum_congr rfl
        intro r hr
        have hb := columns_bounds ws 0 hpos r hr
        rw [hb.2.2.2.2]
        omega
      _ = _ := by rw [← mul_sum,columns_sum ws 0 hpos]
  rw [hc,hw]
  simp only [largeTile,capTile,unitTile,dominoTile]
  have h2 : n-2+2=n := by omega
  have h3 : n-3+3=n := by omega
  nlinarith

theorem Packing.tiling_of_area {B : Rect} {S : Finset Rect} (hp : Packing B S)
    (ha : (∑ r∈S,r.w*r.h)=B.w*B.h) : Tiling B S := by
  refine ⟨hp,?_⟩
  apply eq_of_subset_of_card_le
  · intro p hp'
    obtain ⟨r,hr,hpr⟩ := mem_biUnion.mp hp'
    exact Rect.cells_subset (hp.1 r hr).2 hpr
  · have hc := card_biUnion hp.2
    simp only [Rect.card_cells] at hc ⊢
    omega

theorem construction_tiling (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) : Tiling (square n) (construction n ws) := by
  exact (construction_packing n ws hn hp hw).tiling_of_area (construction_area n ws hn hp hw)

theorem construction_card (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) :
    (construction n ws).card=ws.length+4 := by
  rw [construction,card_union_of_disjoint (columns_extras_disjoint n ws hn hp hw),
      columns_card ws 0 (fun w hw => lt_of_lt_of_le (by decide) (hp w hw)),extras_card n (by omega)]

theorem construction_wall (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hw : ws.sum=n-3) :
    wall (square n) (construction n ws)=(n:ℤ)+2*ws.length+4 := by
  have hpos : ∀ w∈ws,0<w := fun w hw => lt_of_lt_of_le (by decide) (hp w hw)
  have hc : (∑ r∈columns ws 0,(r.w+r.h))=ws.sum+2*ws.length := by
    rw [sum_add_distrib,columns_sum ws 0 hpos]
    have hh : (∑ r∈columns ws 0,r.h)=2*ws.length := by
      calc
        _ = ∑ _r∈columns ws 0,2 := by
          apply sum_congr rfl
          intro r hr
          exact (columns_bounds ws 0 hpos r hr).2.2.2.2
        _ = _ := by simp [columns_card ws 0 hpos,Nat.mul_comm]
    rw [hh]
  have he := extras_sum n (by omega) (fun r => r.w+r.h)
  have ht : (∑ r∈construction n ws,(r.w+r.h))=n+(n-2)+(n-3)+2*ws.length+9 := by
    unfold construction
    rw [sum_union (columns_extras_disjoint n ws hn hp hw),hc,he,hw]
    simp only [largeTile,capTile,unitTile,dominoTile]
    omega
  simp only [wall,square]
  rw [ht]
  push_cast
  have h2 : n-2+2=n := by omega
  have h3 : n-3+3=n := by omega
  omega

end RectangleDoubling

/-! ## Shapes -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

theorem extras_shapes (n : ℕ) (hn : 6≤n) : DifferentShapes (extras n) := by
  intro r hr s hs hne
  simp only [extras,mem_insert,mem_singleton] at hr hs
  rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs
  all_goals rw [hr,hs] at hne ⊢
  all_goals try exact False.elim (hne rfl)
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [largeTile,capTile,unitTile,dominoTile] at h1 h2 <;> omega

theorem columns_extras_shapes (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) :
    ∀ r∈columns ws 0, ∀ s∈extras n,
      ¬(r.w=s.w ∧ r.h=s.h) ∧ ¬(r.w=s.h ∧ r.h=s.w) := by
  intro r hr s hs
  have hb := columns_bounds ws 0 (fun w hw => lt_of_lt_of_le (by decide) (hp w hw)) r hr
  have hw := hp r.w (columns_width_mem ws 0 hr)
  simp only [extras,mem_insert,mem_singleton] at hs
  rcases hs with hs | hs | hs | hs
  all_goals rw [hs]
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [largeTile,capTile,unitTile,dominoTile] at h1 h2 <;> omega

theorem construction_shapes (n : ℕ) (ws : List ℕ) (hn : 6≤n)
    (hp : ∀ w∈ws,2≤w) (hu : ws.Nodup) : DifferentShapes (construction n ws) := by
  intro r hr s hs hne
  have hpos : ∀ w∈ws,0<w := fun w hw => lt_of_lt_of_le (by decide) (hp w hw)
  rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
  · have hbr := columns_bounds ws 0 hpos r hr
    have hbs := columns_bounds ws 0 hpos s hs
    constructor
    · rintro ⟨hw,hh⟩
      exact hne (columns_width_inj ws 0 hu r hr s hs hw)
    · rintro ⟨hw,hh⟩
      exact hne (columns_width_inj ws 0 hu r hr s hs (by omega))
  · exact columns_extras_shapes n ws hn hp r hr s hs
  · have hcross := columns_extras_shapes n ws hn hp s hs r hr
    constructor
    · rintro ⟨hw,hh⟩
      exact hcross.1 ⟨hw.symm,hh.symm⟩
    · rintro ⟨hw,hh⟩
      exact hcross.2 ⟨hh.symm,hw.symm⟩
  · exact extras_shapes n hn r hr s hs hne

end RectangleDoubling

/-! ## Widths -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def ascending : ℕ → List ℕ
  | 0 => []
  | k+1 => ascending k ++ [k+2]

@[simp] theorem ascending_length (k : ℕ) : (ascending k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ascending,ih]

theorem ascending_mem (k w : ℕ) : w∈ascending k ↔ 2≤w ∧ w<k+2 := by
  induction k with
  | zero => simp [ascending]; omega
  | succ k ih => simp only [ascending,List.mem_append,List.mem_singleton,ih]; omega

theorem ascending_nodup (k : ℕ) : (ascending k).Nodup := by
  induction k with
  | zero => simp [ascending]
  | succ k ih =>
    rw [ascending,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro w hw z hz
    have hm := (ascending_mem k w).mp hw
    simp only [List.mem_singleton] at hz
    omega

theorem ascending_sum (k : ℕ) : 2*(ascending k).sum=k*(k+3) := by
  induction k with
  | zero => simp [ascending]
  | succ k ih => simp only [ascending,List.sum_append,List.sum_cons,List.sum_nil]; nlinarith

def widths (n k : ℕ) : List ℕ := ascending k ++ [n-3-(ascending k).sum]

theorem widths_properties (n k : ℕ) (hn : (ascending k).sum+k+5≤n) :
    (widths n k).Nodup ∧ (∀ w∈widths n k,2≤w) ∧
    (widths n k).sum=n-3 ∧ (widths n k).length=k+1 := by
  have hd : k+2≤n-3-(ascending k).sum := by omega
  constructor
  · rw [widths,List.nodup_append]
    refine ⟨ascending_nodup k,by simp,?_⟩
    intro w hw z hz
    have hm := (ascending_mem k w).mp hw
    simp only [List.mem_singleton] at hz
    omega
  constructor
  · intro w hw
    simp only [widths,List.mem_append,List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact ((ascending_mem k w).mp hw).1
    · omega
  constructor
  · simp only [widths,List.sum_append,List.sum_cons,List.sum_nil]
    omega
  · simp [widths]

end RectangleDoubling

/-! ## Doubling -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

/-- An attained minimum over the actual rectangular tilings of the integer square. -/
def MinimumWall (n m : ℕ) (v : ℤ) : Prop :=
  (∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card=m ∧
    wall (square n) S=v) ∧
  ∀ S : Finset Rect, Tiling (square n) S → DifferentShapes S → S.card=m →
    v≤wall (square n) S

/-- A sufficient range that includes and extends the conjectured middle regime. -/
theorem doubling_parameter (n k : ℕ) (hn : 6≤n)
    (hs : 2*(k+5)≤n+4) (hw : (ascending k).sum+k+5≤n)
    (ht : 2*n<(k+5)*(k+4)) :
    MinimumWall n (k+5) ((n:ℤ)+2*(k+5)-4) := by
  have hp := widths_properties n k hw
  constructor
  · refine ⟨construction n (widths n k),
      construction_tiling n (widths n k) hn hp.2.1 hp.2.2.1,
      construction_shapes n (widths n k) hn hp.2.1 hp.1,?_,?_⟩
    · rw [construction_card n (widths n k) hn hp.2.1 hp.2.2.1,hp.2.2.2]
    · rw [construction_wall n (widths n k) hn hp.2.1 hp.2.2.1,hp.2.2.2]
      push_cast
      ring
  · intro S hT hD hcard
    have hL := hT.square_lower hD (by omega) (by omega) (by omega) (by
      rw [hcard]
      simpa using ht)
    simpa [hcard] using hL

/-- All formerly open cases of the rectangle doubling conjecture. The inequalities
are twice the triangular-number endpoints, avoiding natural-number division. -/
theorem doubling_middle (n m : ℕ) (hm : 5≤m)
    (hlo : (m-2)*(m-1)≤2*n) (hhi : 2*n<(m-1)*m) :
    MinimumWall n m ((n:ℤ)+2*m-4) := by
  let k := m-5
  have hmk : m=k+5 := by dsimp [k]; omega
  have ha := ascending_sum k
  have hlo' : (k+3)*(k+4)≤2*n := by simpa [hmk] using hlo
  have hhi' : 2*n<(k+5)*(k+4) := by simpa [hmk,Nat.mul_comm] using hhi
  have hn : 6≤n := by nlinarith
  have hs : 2*(k+5)≤n+4 := by nlinarith
  have hw : (ascending k).sum+k+5≤n := by nlinarith
  simpa [hmk] using doubling_parameter n k hn hs hw hhi'

/-- The improved range begins two units above the preceding triangular number. -/
theorem doubling_extended (n m : ℕ) (hm : 6≤m)
    (hlo : (m-3)*(m-2)+4≤2*n) (hhi : 2*n<(m-1)*m) :
    MinimumWall n m ((n:ℤ)+2*m-4) := by
  let k := m-5
  have hk : 1≤k := by dsimp [k]; omega
  have hmk : m=k+5 := by dsimp [k]; omega
  have ha := ascending_sum k
  have hlo' : (k+2)*(k+3)+4≤2*n := by simpa [hmk] using hlo
  have hhi' : 2*n<(k+5)*(k+4) := by simpa [hmk,Nat.mul_comm] using hhi
  have hn : 6≤n := by nlinarith
  have hs : 2*(k+5)≤n+4 := by nlinarith
  have hw : (ascending k).sum+k+5≤n := by nlinarith
  simpa [hmk] using doubling_parameter n k hn hs hw hhi'

end RectangleDoubling

/-! ## SmallCases -/

open Finset
open scoped BigOperators
namespace RectangleDoubling

def fourTiles (n : ℕ) : Finset Rect :=
  {⟨0,3,n,n-3⟩,⟨0,0,n-1,3⟩,⟨n-1,0,1,1⟩,⟨n-1,1,1,2⟩}

private theorem four_tiling (n : ℕ) (hn : n=4 ∨ n=5) : Tiling (square n) (fourTiles n) := by
  rcases hn with rfl | rfl
  all_goals
    unfold Tiling Packing Rect.positive Rect.fits Set.Pairwise
    decide

private theorem four_shapes (n : ℕ) (hn : n=4 ∨ n=5) : DifferentShapes (fourTiles n) := by
  rcases hn with rfl | rfl
  all_goals unfold DifferentShapes; decide

private theorem four_card (n : ℕ) (hn : n=4 ∨ n=5) : (fourTiles n).card=4 := by
  rcases hn with rfl | rfl <;> decide

private theorem four_wall (n : ℕ) (hn : n=4 ∨ n=5) :
    wall (square n) (fourTiles n)=(n:ℤ)+4 := by
  rcases hn with rfl | rfl <;> decide

theorem doubling_four (n : ℕ) (hn : n=4 ∨ n=5) : MinimumWall n 4 ((n:ℤ)+4) := by
  constructor
  · exact ⟨fourTiles n,four_tiling n hn,four_shapes n hn,four_card n hn,four_wall n hn⟩
  · intro S hT hD hcard
    have hL := hT.square_lower hD (by omega) (by omega) (by omega) (by rw [hcard]; omega)
    omega

private theorem product_three (a b c d : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a≤3) (hb' : b≤3) (hc' : c≤3) (hd' : d≤3)
    (he : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

/-- The excluded endpoint admits no four-tile tiling with distinct dimension pairs. -/
theorem no_four_in_three (S : Finset Rect) (h : Tiling (square 3) S)
    (hd : DifferentShapes S) (hc : S.card=4) : False := by
  have hinj : ∀ r∈S, ∀ s∈S, r.w*r.h=s.w*s.h → r=s := by
    intro r hr s hs he
    by_contra hn
    have hpr := (h.1.1 r hr).1
    have hps := (h.1.1 s hs).1
    have hfr := (h.1.1 r hr).2
    have hfs := (h.1.1 s hs).2
    simp only [Rect.fits,square] at hfr hfs
    have heq := product_three r.w r.h s.w s.h hpr.1 hpr.2 hps.1 hps.2
      (by omega) (by omega) (by omega) (by omega) he
    exact heq.elim (hd r hr s hs hn).1 (hd r hr s hs hn).2
  let A := S.image (fun r => r.w*r.h)
  have hcard : A.card=4 := by
    dsimp only [A]
    rw [card_image_iff.mpr hinj,hc]
  have hsum : (∑ x∈A,x)=9 := by
    dsimp only [A]
    rw [sum_image hinj]
    exact h.area
  have hl := distinct_positive_sum A (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact Nat.mul_pos (h.1.1 r hr).1.1 (h.1.1 r hr).1.2)
  rw [hcard,hsum] at hl
  omega

/-- Conjecture 20 over every feasible parameter in its stated middle range. -/
theorem rectangle_doubling (n m : ℕ) (hm : 4≤m)
    (hlo : (m-2)*(m-1)≤2*n) (hhi : 2*n<(m-1)*m)
    (he : ¬(n=3 ∧ m=4)) : MinimumWall n m ((n:ℤ)+2*m-4) := by
  by_cases h5 : 5≤m
  · exact doubling_middle n m h5 hlo hhi
  · have hm4 : m=4 := by omega
    subst m
    have hn : n=4 ∨ n=5 := by omega
    have h := doubling_four n hn
    convert h using 1
    ring

end RectangleDoubling

#print axioms RectangleDoubling.rectangle_doubling
#print axioms RectangleDoubling.doubling_extended
#print axioms RectangleDoubling.no_four_in_three
