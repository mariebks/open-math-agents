import RectangleDoubling
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Direct edge-count interpretation of the rectangle doubling law

We count a shared edge once, at the west or south cell of its adjacent
pair. The definition of internalEdges uses the existence of distinct
tile owners. It does not mention perimeter or any lower bound.
-/
namespace RectangleDoubling
open Finset

abbrev Step := (ℕ × ℕ) → (ℕ × ℕ)
def east : Step := fun p => (p.1+1,p.2)
def north : Step := fun p => (p.1,p.2+1)

def internalEdges (B : Rect) (S : Finset Rect) (d : Step) : Finset (ℕ × ℕ) :=
  B.cells.filter fun p => ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ p ∈ r.cells ∧ d p ∈ s.cells

def sharedLength (B : Rect) (S : Finset Rect) : ℤ :=
  ((internalEdges B S east).card : ℤ) + (internalEdges B S north).card

def exits (d : Step) (r : Rect) := r.cells.filter fun p => d p ∉ r.cells

theorem exits_east {r : Rect} (hr : r.positive) : (exits east r).card = r.h := by
  have he : exits east r = ({r.x + r.w - 1} : Finset ℕ) ×ˢ Ico r.y (r.y+r.h) := by
    ext p
    simp only [exits,mem_filter,Rect.mem_cells,east,mem_product,mem_singleton,mem_Ico]
    unfold Rect.positive at hr
    omega
  rw [he]
  simp

theorem exits_north {r : Rect} (hr : r.positive) : (exits north r).card = r.w := by
  have he : exits north r = Ico r.x (r.x+r.w) ×ˢ ({r.y + r.h - 1} : Finset ℕ) := by
    ext p
    simp only [exits,mem_filter,Rect.mem_cells,north,mem_product,mem_singleton,mem_Ico]
    unfold Rect.positive at hr
    omega
  rw [he]
  simp

theorem Tiling.edge_count {B : Rect} {S : Finset Rect} (ht : Tiling B S) (d : Step) :
    (internalEdges B S d).card + (exits d B).card = ∑ r ∈ S, (exits d r).card := by
  have hd : Disjoint (internalEdges B S d) (exits d B) := by
    apply disjoint_left.mpr
    intro p h1 h2
    obtain ⟨_,r,_,s,hs,_,_,hnext⟩ := mem_filter.mp h1
    exact (mem_filter.mp h2).2 (Rect.cells_subset (ht.1.1 s hs).2 hnext)
  have hu : internalEdges B S d ∪ exits d B = S.biUnion (exits d) := by
    ext p
    rw [mem_union,mem_biUnion]
    constructor
    · rintro (h|h)
      · obtain ⟨_,r,hr,s,hs,hne,hcell,hnext⟩ := mem_filter.mp h
        refine ⟨r,hr,mem_filter.mpr ⟨hcell,?_⟩⟩
        exact fun h' => disjoint_left.mp (ht.1.2 hr hs hne) h' hnext
      · obtain ⟨hcell,hout⟩ := mem_filter.mp h
        obtain ⟨r,hr,hp⟩ := ht.cover hcell
        exact ⟨r,hr,mem_filter.mpr ⟨hp,fun h' => hout (Rect.cells_subset (ht.1.1 r hr).2 h')⟩⟩
    · rintro ⟨r,hr,hp⟩
      obtain ⟨hcell,hout⟩ := mem_filter.mp hp
      have hpB := Rect.cells_subset (ht.1.1 r hr).2 hcell
      by_cases hx : d p ∈ B.cells
      · obtain ⟨s,hs,hnext⟩ := ht.cover hx
        have hne : r ≠ s := by rintro rfl; exact hout hnext
        exact Or.inl (mem_filter.mpr ⟨hpB,r,hr,s,hs,hne,hcell,hnext⟩)
      · exact Or.inr (mem_filter.mpr ⟨hpB,hx⟩)
  rw [← card_union_of_disjoint hd,hu]
  apply card_biUnion
  intro r hr s hs hne
  apply disjoint_left.mpr
  intro p hp hq
  exact disjoint_left.mp (ht.1.2 hr hs hne) (mem_filter.mp hp).1 (mem_filter.mp hq).1

/-- The perimeter formula counts all and only internal unit edges, once each. -/
theorem Tiling.wall_eq_sharedLength {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hB : B.positive) : wall B S = sharedLength B S := by
  have he := ht.edge_count east
  have hn := ht.edge_count north
  rw [exits_east hB, sum_congr (s₂ := S) rfl
    (fun r hr => exits_east (ht.1.1 r hr).1)] at he
  rw [exits_north hB, sum_congr (s₂ := S) rfl
    (fun r hr => exits_north (ht.1.1 r hr).1)] at hn
  unfold wall sharedLength
  rw [sum_add_distrib]
  omega

def MinimumSharedLength (n m : ℕ) (v : ℤ) : Prop :=
  (∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = m ∧
    sharedLength (square n) S = v) ∧
  ∀ S : Finset Rect, Tiling (square n) S → DifferentShapes S → S.card = m →
    v ≤ sharedLength (square n) S

theorem minimum_shared {n m : ℕ} {v : ℤ} (hn : 0 < n) (h : MinimumWall n m v) :
    MinimumSharedLength n m v := by
  have hpos : (square n).positive := ⟨hn,hn⟩
  constructor
  · obtain ⟨S,ht,hd,hc,he⟩ := h.1
    exact ⟨S,ht,hd,hc,(ht.wall_eq_sharedLength hpos).symm.trans he⟩
  · intro S ht hd hc
    rw [← ht.wall_eq_sharedLength hpos]
    exact h.2 S ht hd hc

/-- The conjecture with the objective defined by adjacent cells of distinct owners. -/
theorem doubling_by_edges (n m : ℕ) (hm : 4 ≤ m)
    (hlo : (m-2)*(m-1) ≤ 2*n) (hhi : 2*n < (m-1)*m)
    (he : ¬(n=3 ∧ m=4)) : MinimumSharedLength n m ((n:ℤ)+2*m-4) := by
  have hp : 0 < (m-2)*(m-1) := Nat.mul_pos (by omega) (by omega)
  exact minimum_shared (by omega) (rectangle_doubling n m hm hlo hhi he)

end RectangleDoubling
#print axioms RectangleDoubling.Tiling.wall_eq_sharedLength
#print axioms RectangleDoubling.doubling_by_edges

namespace RectangleDoubling

/-- A first nonintegral left endpoint must have a predecessor ending
there. Its integral start and length make that endpoint integral too. -/
theorem interval_grid {α : Type} (T : Finset α) (l : α → ℝ) (w : α → ℕ) (n : ℕ)
    (fit : ∀ i ∈ T, 0 ≤ l i ∧ 0 < w i ∧ l i + (w i : ℝ) ≤ n)
    (cover : ∀ x : ℝ, 0 ≤ x → x < n →
      ∃ i ∈ T, l i ≤ x ∧ x < l i + w i)
    (uniq : ∀ i ∈ T, ∀ j ∈ T, ∀ x : ℝ,
      l i ≤ x → x < l i + w i → l j ≤ x → x < l j + w j → i = j) :
    ∀ i ∈ T, ∃ k : ℕ, (k : ℝ) = l i := by
  classical
  intro i hi
  by_contra hbad
  let B := T.filter (fun j => ¬ ∃ k : ℕ, (k : ℝ) = l j)
  have hB : B.Nonempty := by
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,hbad⟩⟩
  obtain ⟨i₀,hi₀B,hmin⟩ := Finset.exists_min_image B l hB
  have hi₀ := (Finset.mem_filter.mp hi₀B).1
  have hi₀bad := (Finset.mem_filter.mp hi₀B).2
  have hi₀fit := fit i₀ hi₀
  have ha : 0 < l i₀ := by
    have ha0 := hi₀fit.1
    by_contra h
    have hz : l i₀ = 0 := le_antisymm (le_of_not_gt h) ha0
    exact hi₀bad ⟨0,by simp [hz]⟩
  have hnR : (0 : ℝ) < n := by
    have hwR : (0 : ℝ) < w i₀ := by exact_mod_cast hi₀fit.2.1
    linarith [hi₀fit.2.2]
  obtain ⟨j,hj,hj0,_⟩ := cover 0 le_rfl hnR
  have hjfit := fit j hj
  have hjz : l j = 0 := le_antisymm hj0 hjfit.1
  let P := T.filter (fun j => l j < l i₀)
  have hP : P.Nonempty := by
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,by simpa [hjz] using ha⟩⟩
  obtain ⟨q,hqP,hmax⟩ :=
    Finset.exists_max_image P (fun j => l j + (w j : ℝ)) hP
  have hq := (Finset.mem_filter.mp hqP).1
  have hqlt := (Finset.mem_filter.mp hqP).2
  have hqint : ∃ k : ℕ, (k : ℝ) = l q := by
    by_contra h
    have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hq,h⟩
    have := hmin q hqB
    linarith
  obtain ⟨k,hk⟩ := hqint
  have hbint : ((k + w q : ℕ) : ℝ) = l q + w q := by
    norm_num [Nat.cast_add, hk]
  have hba : l q + w q ≤ l i₀ := by
    by_contra h
    have hqa : l i₀ < l q + w q := lt_of_not_ge h
    have hi₀right : l i₀ < l i₀ + w i₀ := by
      have hwR : (0 : ℝ) < w i₀ := by exact_mod_cast hi₀fit.2.1
      linarith
    have heq := uniq q hq i₀ hi₀ (l i₀) (le_of_lt hqlt) hqa le_rfl hi₀right
    have := congrArg l heq
    linarith
  have hab : l i₀ ≤ l q + w q := by
    by_contra h
    have hlt : l q + w q < l i₀ := lt_of_not_ge h
    have hb0 : (0 : ℝ) ≤ l q + w q := by
      have hw0 : (0 : ℝ) ≤ w q := by positivity
      linarith
    have hai : l i₀ < n := by
      have hwR : (0 : ℝ) < w i₀ := by exact_mod_cast hi₀fit.2.1
      linarith [hi₀fit.2.2]
    have hbn : l q + w q < n := lt_trans hlt hai
    obtain ⟨t,ht,htl,htr⟩ := cover (l q + w q) hb0 hbn
    have htP : t ∈ P := Finset.mem_filter.mpr ⟨ht,lt_of_le_of_lt htl hlt⟩
    have hupper := hmax t htP
    linarith
  have heq : l i₀ = l q + w q := le_antisymm hab hba
  apply hi₀bad
  refine ⟨k + w q, ?_⟩
  calc
    ((k + w q : ℕ) : ℝ) = l q + w q := hbint
    _ = l i₀ := heq.symm

end RectangleDoubling
#print axioms RectangleDoubling.interval_grid

/-!
# Real-valued positions for rectangles of integral side lengths

The square and the rectangles use half-open sides. A point on an internal
seam belongs to the tile immediately above or to its right. This convention
lets us specify the tiling by coverage and uniqueness at every real point.
-/

namespace RectangleDoubling
open Finset
open scoped Classical
noncomputable section

structure Plate where
  x : ℝ
  y : ℝ
  w : ℕ
  h : ℕ

def Plate.atPoint (p : Plate) (x y : ℝ) : Prop :=
  p.x ≤ x ∧ x < p.x+p.w ∧ p.y ≤ y ∧ y < p.y+p.h

def Plate.good (n : ℕ) (p : Plate) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 < p.w ∧ 0 < p.h ∧ p.x+p.w ≤ n ∧ p.y+p.h ≤ n

structure RealTiling (n : ℕ) (P : Finset Plate) : Prop where
  fit : ∀ p ∈ P, p.good n
  cover : ∀ x y : ℝ, 0 ≤ x → x < n → 0 ≤ y → y < n →
    ∃ p ∈ P, p.atPoint x y
  uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ x y : ℝ, p.atPoint x y → q.atPoint x y → p = q

def Rect.place (r : Rect) : Plate := ⟨r.x,r.y,r.w,r.h⟩
def Plate.snap (p : Plate) : Rect := ⟨⌊p.x⌋₊,⌊p.y⌋₊,p.w,p.h⟩

@[simp] theorem Rect.snap_place (r : Rect) : r.place.snap = r := by
  simp [Rect.place,Plate.snap]

theorem Rect.place_injective : Function.Injective Rect.place :=
  fun _ _ h => by simpa only [Rect.snap_place] using congrArg Plate.snap h

theorem RealTiling.integral {n : ℕ} {P : Finset Plate} (ht : RealTiling n P)
    {p : Plate} (hp : p ∈ P) :
    (∃ a : ℕ, (a : ℝ) = p.x) ∧ (∃ b : ℕ, (b : ℝ) = p.y) := by
  obtain ⟨hx,hy,hw,hh,hx',hy'⟩ := ht.fit p hp
  have hpw : (0:ℝ) < p.w := by exact_mod_cast hw
  have hph : (0:ℝ) < p.h := by exact_mod_cast hh
  constructor
  · let T := P.filter (fun q => q.y ≤ p.y ∧ p.y < q.y+q.h)
    have hpT : p ∈ T := mem_filter.mpr ⟨hp,le_rfl,by linarith⟩
    refine interval_grid T Plate.x Plate.w n ?_ ?_ ?_ p hpT
    · intro q hq
      obtain ⟨h1,_,h2,_,h3,_⟩ := ht.fit q (mem_filter.mp hq).1
      exact ⟨h1,h2,h3⟩
    · intro u hu hu'
      obtain ⟨q,hq,h1,h2,h3,h4⟩ := ht.cover u p.y hu hu' hy (by linarith)
      exact ⟨q,mem_filter.mpr ⟨hq,h3,h4⟩,h1,h2⟩
    · intro q hq r hr u h1 h2 h3 h4
      obtain ⟨hq',hqy⟩ := mem_filter.mp hq
      obtain ⟨hr',hry⟩ := mem_filter.mp hr
      exact ht.uniq q hq' r hr' u p.y ⟨h1,h2,hqy⟩ ⟨h3,h4,hry⟩
  · let T := P.filter (fun q => q.x ≤ p.x ∧ p.x < q.x+q.w)
    have hpT : p ∈ T := mem_filter.mpr ⟨hp,le_rfl,by linarith⟩
    refine interval_grid T Plate.y Plate.h n ?_ ?_ ?_ p hpT
    · intro q hq
      obtain ⟨_,h1,_,h2,_,h3⟩ := ht.fit q (mem_filter.mp hq).1
      exact ⟨h1,h2,h3⟩
    · intro u hu hu'
      obtain ⟨q,hq,h1,h2,h3,h4⟩ := ht.cover p.x u hx (by linarith) hu hu'
      exact ⟨q,mem_filter.mpr ⟨hq,h1,h2⟩,h3,h4⟩
    · intro q hq r hr u h1 h2 h3 h4
      obtain ⟨hq',hq1,hq2⟩ := mem_filter.mp hq
      obtain ⟨hr',hr1,hr2⟩ := mem_filter.mp hr
      exact ht.uniq q hq' r hr' p.x u ⟨hq1,hq2,h1,h2⟩ ⟨hr1,hr2,h3,h4⟩

theorem RealTiling.place_snap {n : ℕ} {P : Finset Plate} (ht : RealTiling n P)
    {p : Plate} (hp : p ∈ P) : p.snap.place = p := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ht.integral hp
  cases p
  simp only at ha hb
  simp [Plate.snap,Rect.place,← ha,← hb]

theorem Rect.at_floor (r : Rect) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r.place.atPoint x y ↔ (⌊x⌋₊,⌊y⌋₊) ∈ r.cells := by
  simp only [Rect.place,Plate.atPoint,Rect.mem_cells,Nat.le_floor_iff hx,Nat.le_floor_iff hy,
    Nat.floor_lt hx,Nat.floor_lt hy,Nat.cast_add]

theorem Rect.at_nat (r : Rect) (a b : ℕ) :
    r.place.atPoint a b ↔ (a,b) ∈ r.cells := by
  rw [Rect.at_floor r (by positivity) (by positivity),Nat.floor_natCast,Nat.floor_natCast]

theorem Rect.place_good (r : Rect) (n : ℕ) :
    r.place.good n ↔ r.positive ∧ r.fits (square n) := by
  simp [Rect.place,Plate.good,Rect.positive,Rect.fits,square,← Nat.cast_add,and_assoc]

theorem placement_iff {n : ℕ} {S : Finset Rect} :
    RealTiling n (S.image Rect.place) ↔ Tiling (square n) S := by
  constructor
  · intro ht
    have fit : ∀ r ∈ S, r.positive ∧ r.fits (square n) :=
      fun r hr => (r.place_good n).mp (ht.fit _ (mem_image_of_mem _ hr))
    refine ⟨⟨fit,?_⟩,?_⟩
    · intro r hr s hs hne
      apply disjoint_left.mpr
      rintro ⟨a,b⟩ har has
      apply hne
      exact Rect.place_injective (ht.uniq _ (mem_image_of_mem _ hr) _ (mem_image_of_mem _ hs)
        a b ((r.at_nat a b).mpr har) ((s.at_nat a b).mpr has))
    · ext v
      rw [mem_biUnion]
      constructor
      · rintro ⟨r,hr,hv⟩
        exact Rect.cells_subset (fit r hr).2 hv
      · intro hv
        rcases v with ⟨a,b⟩
        simp only [Rect.mem_cells,square,zero_add] at hv
        obtain ⟨p,hp,hp'⟩ := ht.cover a b (by positivity) (by exact_mod_cast hv.2.1)
          (by positivity) (by exact_mod_cast hv.2.2.2)
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
        exact ⟨r,hr,(r.at_nat a b).mp hp'⟩
  · intro ht
    constructor
    · intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      exact (r.place_good n).mpr (ht.1.1 r hr)
    · intro x y hx hx' hy hy'
      have hv : (⌊x⌋₊,⌊y⌋₊) ∈ (square n).cells := by
        simp [square,Nat.floor_lt hx,Nat.floor_lt hy,hx',hy']
      obtain ⟨r,hr,h⟩ := ht.cover hv
      exact ⟨r.place,mem_image_of_mem _ hr,(r.at_floor hx hy).mpr h⟩
    · intro p hp q hq x y h1 h2
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
      have hx : 0 ≤ x := le_trans (Nat.cast_nonneg _) h1.1
      have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) h1.2.2.1
      by_contra hne
      have hne' : r ≠ s := fun he => hne (congrArg Rect.place he)
      exact disjoint_left.mp (ht.1.2 hr hs hne') ((r.at_floor hx hy).mp h1)
        ((s.at_floor hx hy).mp h2)

theorem real_iff_cell {n : ℕ} {P : Finset Plate} :
    RealTiling n P ↔ ∃ S : Finset Rect, Tiling (square n) S ∧ S.image Rect.place = P := by
  constructor
  · intro ht
    have he : (P.image Plate.snap).image Rect.place = P := by
      ext p
      rw [mem_image]
      constructor
      · rintro ⟨r,hr,rfl⟩
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
        rwa [ht.place_snap hq]
      · intro hp
        exact ⟨p.snap,mem_image_of_mem _ hp,ht.place_snap hp⟩
    exact ⟨P.image Plate.snap,placement_iff.mp (he.symm ▸ ht),he⟩
  · rintro ⟨S,ht,rfl⟩
    exact placement_iff.mpr ht

end
end RectangleDoubling
#print axioms RectangleDoubling.real_iff_cell

/-!
# Ordinary closed rectangles with disjoint interiors

The closed and half-open formulations agree. Each argument uses finiteness
only to choose a point sufficiently close to the given boundary point.
-/

namespace RectangleDoubling
open Finset
open scoped Classical
noncomputable section

def Plate.closed (p : Plate) (x y : ℝ) : Prop :=
  p.x ≤ x ∧ x ≤ p.x+p.w ∧ p.y ≤ y ∧ y ≤ p.y+p.h

def Plate.interior (p : Plate) (x y : ℝ) : Prop :=
  p.x < x ∧ x < p.x+p.w ∧ p.y < y ∧ y < p.y+p.h

structure ClosedTiling (n : ℕ) (P : Finset Plate) : Prop where
  fit : ∀ p ∈ P, p.good n
  cover : ∀ x y : ℝ, 0 ≤ x → x ≤ n → 0 ≤ y → y ≤ n → ∃ p ∈ P, p.closed x y
  uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ x y : ℝ, p.interior x y → q.interior x y → p = q

private theorem near_right (P : Finset Plate) (a : Plate → ℝ)
    {x t : ℝ} (h : x < t) :
    ∃ u : ℝ, x < u ∧ u < t ∧ ∀ p ∈ P, a p ≤ u → a p ≤ x := by
  induction P using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu,hu'⟩ := exists_between h
    exact ⟨u,hu,hu',by simp⟩
  | @insert p P _ ih =>
    obtain ⟨u,hu,hu',hw⟩ := ih
    by_cases hp : a p ≤ x
    · refine ⟨u,hu,hu',?_⟩
      intro q hq hv
      rcases mem_insert.mp hq with rfl|hq
      · exact hp
      · exact hw q hq hv
    · obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hu (lt_of_not_ge hp))
      obtain ⟨hvu,hvp⟩ := lt_min_iff.mp hv'
      refine ⟨v,hv,hvu.trans hu',?_⟩
      intro q hq hle
      rcases mem_insert.mp hq with rfl|hq
      · exact False.elim ((not_le_of_gt hvp) hle)
      · exact hw q hq (hle.trans hvu.le)

private theorem near_square (P : Finset Plate) (a : Plate → ℝ)
    {x t : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u < t ∧ u ≤ x ∧ ∀ p ∈ P, u < a p → x ≤ a p := by
  rcases lt_or_eq_of_le hxt with h|h
  · exact ⟨x,hx,h,le_rfl,fun _ _ h' => h'.le⟩
  · subst x
    obtain ⟨v,hv,hv',hw⟩ := near_right P (fun p => -a p) (show -t < 0 by linarith)
    refine ⟨-v,by linarith,by linarith,by linarith,?_⟩
    intro p hp hle
    have h' := hw p hp (show -a p ≤ v by linarith)
    linarith

theorem closed_iff_half_open {n : ℕ} (hn : 0 < n) {P : Finset Plate} :
    ClosedTiling n P ↔ RealTiling n P := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    refine ⟨h.fit,?_,?_⟩
    · intro x y hx hx' hy hy'
      obtain ⟨u,hu,hu',hw⟩ := near_right P Plate.x hx'
      obtain ⟨v,hv,hv',hz⟩ := near_right P Plate.y hy'
      obtain ⟨p,hp,h1,h2,h3,h4⟩ := h.cover u v (hx.trans hu.le) hu'.le (hy.trans hv.le) hv'.le
      exact ⟨p,hp,hw p hp h1,hu.trans_le h2,hz p hp h3,hv.trans_le h4⟩
    · intro p hp q hq x y h1 h2
      obtain ⟨u,hu,hu'⟩ := exists_between (lt_min h1.2.1 h2.2.1)
      obtain ⟨v,hv,hv'⟩ := exists_between (lt_min h1.2.2.2 h2.2.2.2)
      exact h.uniq p hp q hq u v
        ⟨h1.1.trans_lt hu,(lt_min_iff.mp hu').1,h1.2.2.1.trans_lt hv,(lt_min_iff.mp hv').1⟩
        ⟨h2.1.trans_lt hu,(lt_min_iff.mp hu').2,h2.2.2.1.trans_lt hv,(lt_min_iff.mp hv').2⟩
  · intro h
    refine ⟨h.fit,?_,?_⟩
    · intro x y hx hx' hy hy'
      obtain ⟨u,hu,hu',hux,hw⟩ := near_square P (fun p => p.x+p.w) hn' hx hx'
      obtain ⟨v,hv,hv',hvy,hz⟩ := near_square P (fun p => p.y+p.h) hn' hy hy'
      obtain ⟨p,hp,h1,h2,h3,h4⟩ := h.cover u v hu hu' hv hv'
      exact ⟨p,hp,h1.trans hux,hw p hp h2,h3.trans hvy,hz p hp h4⟩
    · intro p hp q hq x y h1 h2
      exact h.uniq p hp q hq x y ⟨h1.1.le,h1.2.1,h1.2.2.1.le,h1.2.2.2⟩
        ⟨h2.1.le,h2.2.1,h2.2.2.1.le,h2.2.2.2⟩

/-- No grid assumption on the real positions, no gap on the top or right boundary. -/
theorem closed_iff_cell {n : ℕ} (hn : 0 < n) {P : Finset Plate} :
    ClosedTiling n P ↔ ∃ S : Finset Rect, Tiling (square n) S ∧ S.image Rect.place = P :=
  (closed_iff_half_open hn).trans real_iff_cell

end
end RectangleDoubling
#print axioms RectangleDoubling.closed_iff_cell

/-!
# Attained minimum on the closed square with real-valued positions

Use the perimeter identity of Remark 15. It agrees with the count of adjacent
unit cells with different owners by the direct edge-count argument.
-/
namespace RectangleDoubling
open Finset
open scoped Classical
noncomputable section

def UniqueDimensions (P : Finset Plate) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    ¬ (p.w = q.w ∧ p.h = q.h) ∧ ¬ (p.w = q.h ∧ p.h = q.w)

def geometricWall (n : ℕ) (P : Finset Plate) : ℤ :=
  ((∑ p ∈ P, (p.w + p.h : ℕ)) : ℤ) - n - n

def GeometricMinimum (n m : ℕ) (v : ℤ) : Prop :=
  (∃ P : Finset Plate, ClosedTiling n P ∧ UniqueDimensions P ∧ P.card = m ∧
    geometricWall n P = v) ∧
  ∀ P : Finset Plate, ClosedTiling n P → UniqueDimensions P → P.card = m →
    v ≤ geometricWall n P

theorem dimensions_image {S : Finset Rect} :
    UniqueDimensions (S.image Rect.place) ↔ DifferentShapes S := by
  constructor
  · intro h r hr s hs hne
    exact h r.place (mem_image_of_mem _ hr) s.place (mem_image_of_mem _ hs)
      (fun he => hne (Rect.place_injective he))
  · intro h p hp q hq hne
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    exact h r hr s hs (fun he => hne (congrArg Rect.place he))

theorem geometricWall_image (n : ℕ) (S : Finset Rect) :
    geometricWall n (S.image Rect.place) = wall (square n) S := by
  unfold geometricWall
  rw [sum_image Rect.place_injective.injOn]
  simp [wall,square,Rect.place,Nat.cast_sum]

/-- Direct correspondence for every real tiling, without distinctness. -/
theorem ClosedTiling.to_edges {n : ℕ} (hn : 0 < n) {P : Finset Plate} (ht : ClosedTiling n P) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ S.image Rect.place = P ∧
      S.card = P.card ∧ (DifferentShapes S ↔ UniqueDimensions P) ∧
      geometricWall n P = sharedLength (square n) S := by
  obtain ⟨S,hS,rfl⟩ := (closed_iff_cell hn).mp ht
  exact ⟨S,hS,rfl,(card_image_of_injective S Rect.place_injective).symm,
    dimensions_image.symm,(geometricWall_image n S).trans (hS.wall_eq_sharedLength ⟨hn,hn⟩)⟩

theorem geometric_of_cell {n m : ℕ} {v : ℤ} (hn : 0 < n) (h : MinimumWall n m v) :
    GeometricMinimum n m v := by
  constructor
  · obtain ⟨S,ht,hd,hc,he⟩ := h.1
    refine ⟨S.image Rect.place,(closed_iff_cell hn).mpr ⟨S,ht,rfl⟩,
      dimensions_image.mpr hd,?_,(geometricWall_image n S).trans he⟩
    exact (card_image_of_injective S Rect.place_injective).trans hc
  · intro P ht hd hc
    obtain ⟨S,hS,_,hcard,hdim,hedge⟩ := ht.to_edges hn
    rw [hedge]
    exact (minimum_shared hn h).2 S hS (hdim.mpr hd) (hcard.trans hc)

/-- Conjecture 20 for closed, real-positioned rectangles, with the infeasible
endpoint excluded and no integer coordinate hypothesis. -/
theorem geometric_doubling (n m : ℕ) (hm : 4 ≤ m)
    (hlo : (m-2)*(m-1) ≤ 2*n) (hhi : 2*n < (m-1)*m)
    (he : ¬(n=3 ∧ m=4)) : GeometricMinimum n m ((n:ℤ)+2*m-4) := by
  have hpos : 0 < (m-2)*(m-1) := Nat.mul_pos (by omega) (by omega)
  exact geometric_of_cell (by omega) (rectangle_doubling n m hm hlo hhi he)

theorem geometric_extended (n m : ℕ) (hm : 6 ≤ m)
    (hlo : (m-3)*(m-2)+4 ≤ 2*n) (hhi : 2*n < (m-1)*m) :
    GeometricMinimum n m ((n:ℤ)+2*m-4) :=
  geometric_of_cell (by omega) (doubling_extended n m hm hlo hhi)

theorem geometric_no_four_in_three (P : Finset Plate) (ht : ClosedTiling 3 P)
    (hd : UniqueDimensions P) (hc : P.card = 4) : False := by
  obtain ⟨S,hS,_,hcard,hdim,_⟩ := ht.to_edges (by decide)
  exact no_four_in_three S hS (hdim.mpr hd) (hcard.trans hc)

end
end RectangleDoubling
#print axioms RectangleDoubling.ClosedTiling.to_edges
#print axioms RectangleDoubling.geometric_doubling
#print axioms RectangleDoubling.geometric_extended
#print axioms RectangleDoubling.geometric_no_four_in_three
