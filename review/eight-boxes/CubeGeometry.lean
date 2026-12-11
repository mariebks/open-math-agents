import FaultFreeCube
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Interface area of closed, fault-free cube partitions

Geometric form of the proposed solution to question (4), §9 of
Diego Lago Gómez, arXiv:2607.15894v1. See geometric_law for the
asymptotic theorem, exact_minimum for the sharp range of constructions
proved here and ClosedTiling.all_lower for the unrestricted lower bound.

The interface formula is verified by direct counting of adjoining faces.
Both the coordinates and the tested planes are allowed to be real.
-/

/- Source module FaceAudit -/
/-!
# Direct unit-face audit of the interface area

For each positive coordinate direction, count a shared unit face at the cell
on its negative side.  The exit faces of all tiles split into internal faces
and the corresponding exterior face of the cube.
-/
namespace FaultFree
open Finset

abbrev CellStep := Cell → Cell

def stepX : CellStep := fun c => (c.1+1,c.2.1,c.2.2)
def stepY : CellStep := fun c => (c.1,c.2.1+1,c.2.2)
def stepZ : CellStep := fun c => (c.1,c.2.1,c.2.2+1)

def internalFaces (n : ℕ) (S : Finset Box) (d : CellStep) : Finset Cell :=
  (cube n).cells.filter fun c =>
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ c ∈ p.cells ∧ d c ∈ q.cells

def sharedFaces (n : ℕ) (S : Finset Box) : ℕ :=
  (internalFaces n S stepX).card + (internalFaces n S stepY).card +
    (internalFaces n S stepZ).card

def faceExits (d : CellStep) (p : Box) : Finset Cell :=
  p.cells.filter fun c => d c ∉ p.cells

theorem Box.cells_subset_cube {n : ℕ} {p : Box} (hp : p.good n) :
    p.cells ⊆ (cube n).cells := by
  intro c hc
  rw [mem_cells] at hc ⊢
  simp only [cube]
  unfold Box.good Segment.good at hp
  omega

theorem Tiling.cover_cell {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    {c : Cell} (hc : c ∈ (cube n).cells) : ∃ p ∈ S, c ∈ p.cells := by
  rw [← ht.2.2] at hc
  exact mem_biUnion.mp hc

theorem faceExits_x {n : ℕ} {p : Box} (hp : p.good n) :
    (faceExits stepX p).card = p.y.len * p.z.len := by
  have he : faceExits stepX p =
      ({p.x.hi-1} : Finset ℕ) ×ˢ (p.y.cells ×ˢ p.z.cells) := by
    ext c
    simp only [faceExits,mem_filter,mem_cells,stepX,mem_product,mem_singleton,Segment.cells,mem_Ico]
    unfold Box.good Segment.good at hp
    omega
  rw [he,card_product,card_singleton,one_mul,card_product,
    Segment.card_cells,Segment.card_cells]

theorem faceExits_y {n : ℕ} {p : Box} (hp : p.good n) :
    (faceExits stepY p).card = p.x.len * p.z.len := by
  have he : faceExits stepY p =
      p.x.cells ×ˢ (({p.y.hi-1} : Finset ℕ) ×ˢ p.z.cells) := by
    ext c
    simp only [faceExits,mem_filter,mem_cells,stepY,mem_product,mem_singleton,Segment.cells,mem_Ico]
    unfold Box.good Segment.good at hp
    omega
  rw [he,card_product,card_product,card_singleton,one_mul,
    Segment.card_cells,Segment.card_cells]

theorem faceExits_z {n : ℕ} {p : Box} (hp : p.good n) :
    (faceExits stepZ p).card = p.x.len * p.y.len := by
  have he : faceExits stepZ p =
      p.x.cells ×ˢ (p.y.cells ×ˢ ({p.z.hi-1} : Finset ℕ)) := by
    ext c
    simp only [faceExits,mem_filter,mem_cells,stepZ,mem_product,mem_singleton,Segment.cells,mem_Ico]
    unfold Box.good Segment.good at hp
    omega
  rw [he,card_product,card_product,card_singleton,mul_one,
    Segment.card_cells,Segment.card_cells]

theorem Tiling.face_count {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (d : CellStep) :
    (internalFaces n S d).card + (faceExits d (cube n)).card =
      ∑ p ∈ S, (faceExits d p).card := by
  have hd : Disjoint (internalFaces n S d) (faceExits d (cube n)) := by
    apply disjoint_left.mpr
    intro c hc he
    obtain ⟨_,p,_,q,hq,hne,_,hcq⟩ := mem_filter.mp hc
    exact (mem_filter.mp he).2 (Box.cells_subset_cube (ht.1 q hq) hcq)
  have hu : internalFaces n S d ∪ faceExits d (cube n) =
      S.biUnion (faceExits d) := by
    ext c
    rw [mem_union,mem_biUnion]
    constructor
    · rintro (hc | hc)
      · obtain ⟨_,p,hp,q,hq,hne,hcp,hcq⟩ := mem_filter.mp hc
        refine ⟨p,hp,mem_filter.mpr ⟨hcp,?_⟩⟩
        exact fun h' => disjoint_left.mp (ht.2.1 hp hq hne) h' hcq
      · obtain ⟨hcc,hout⟩ := mem_filter.mp hc
        obtain ⟨p,hp,hcp⟩ := ht.cover_cell hcc
        refine ⟨p,hp,mem_filter.mpr ⟨hcp,?_⟩⟩
        exact fun h' => hout (Box.cells_subset_cube (ht.1 p hp) h')
    · rintro ⟨p,hp,hc⟩
      obtain ⟨hcp,hout⟩ := mem_filter.mp hc
      have hcc := Box.cells_subset_cube (ht.1 p hp) hcp
      by_cases hn : d c ∈ (cube n).cells
      · obtain ⟨q,hq,hcq⟩ := ht.cover_cell hn
        have hne : p ≠ q := by rintro rfl; exact hout hcq
        exact Or.inl (mem_filter.mpr ⟨hcc,p,hp,q,hq,hne,hcp,hcq⟩)
      · exact Or.inr (mem_filter.mpr ⟨hcc,hn⟩)
  rw [← card_union_of_disjoint hd,hu]
  apply card_biUnion
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro c hcp hcq
  exact disjoint_left.mp (ht.2.1 hp hq hne)
    (mem_filter.mp hcp).1 (mem_filter.mp hcq).1

/-- The surface formula counts exactly the unit faces between distinct boxes. -/
theorem Tiling.interface_eq_faces {n : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hn : 0 < n) :
    interfaceArea n S = sharedFaces n S := by
  have hc : (cube n).good n := by
    simp only [cube,Box.good,Segment.good]
    omega
  have hx := ht.face_count stepX
  have hy := ht.face_count stepY
  have hz := ht.face_count stepZ
  rw [faceExits_x hc, sum_congr (s₂ := S) rfl
    (fun p hp => faceExits_x (ht.1 p hp))] at hx
  rw [faceExits_y hc, sum_congr (s₂ := S) rfl
    (fun p hp => faceExits_y (ht.1 p hp))] at hy
  rw [faceExits_z hc, sum_congr (s₂ := S) rfl
    (fun p hp => faceExits_z (ht.1 p hp))] at hz
  simp only [cube,Segment.len,Nat.sub_zero] at hx hy hz
  have he : 3*n*n = n*n+n*n+n*n := by ring
  unfold interfaceArea sharedFaces
  simp only [Box.semi,Segment.len,sum_add_distrib,he]
  omega

end FaultFree
#print axioms FaultFree.Tiling.interface_eq_faces

/- Source module RealGrid -/
namespace FaultFree
open Finset
open scoped Classical
noncomputable section

/-- A first nonintegral left endpoint must have a predecessor ending there. -/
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
  have hB : B.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hbad⟩⟩
  obtain ⟨i₀,hi₀B,hmin⟩ := Finset.exists_min_image B l hB
  have hi₀ := (mem_filter.mp hi₀B).1
  have hi₀bad := (mem_filter.mp hi₀B).2
  have hi₀fit := fit i₀ hi₀
  have ha : 0 < l i₀ := by
    by_contra h
    have hz : l i₀ = 0 := le_antisymm (le_of_not_gt h) hi₀fit.1
    exact hi₀bad ⟨0,by simp [hz]⟩
  have hnR : (0 : ℝ) < n := by
    have hwR : (0 : ℝ) < w i₀ := by exact_mod_cast hi₀fit.2.1
    linarith [hi₀fit.2.2]
  obtain ⟨j,hj,hj0,_⟩ := cover 0 le_rfl hnR
  have hjfit := fit j hj
  have hjz : l j = 0 := le_antisymm hj0 hjfit.1
  let P := T.filter (fun j => l j < l i₀)
  have hP : P.Nonempty :=
    ⟨j,mem_filter.mpr ⟨hj,by simpa [hjz] using ha⟩⟩
  obtain ⟨q,hqP,hmax⟩ :=
    Finset.exists_max_image P (fun j => l j + (w j : ℝ)) hP
  have hq := (mem_filter.mp hqP).1
  have hqlt := (mem_filter.mp hqP).2
  have hqint : ∃ k : ℕ, (k : ℝ) = l q := by
    by_contra h
    have hqB : q ∈ B := mem_filter.mpr ⟨hq,h⟩
    have := hmin q hqB
    linarith
  obtain ⟨k,hk⟩ := hqint
  have hbint : ((k + w q : ℕ) : ℝ) = l q + w q := by
    norm_num [Nat.cast_add,hk]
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
    have htP : t ∈ P := mem_filter.mpr ⟨ht,lt_of_le_of_lt htl hlt⟩
    have hupper := hmax t htP
    linarith
  have heq : l i₀ = l q + w q := le_antisymm hab hba
  apply hi₀bad
  refine ⟨k+w q,?_⟩
  calc
    ((k+w q : ℕ) : ℝ) = l q+w q := hbint
    _ = l i₀ := heq.symm

structure Brick where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℕ
  h : ℕ
  d : ℕ

def Brick.atPoint (p : Brick) (x y z : ℝ) : Prop :=
  p.x ≤ x ∧ x < p.x+p.w ∧ p.y ≤ y ∧ y < p.y+p.h ∧
    p.z ≤ z ∧ z < p.z+p.d

def Brick.good (n : ℕ) (p : Brick) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ 0 < p.w ∧ 0 < p.h ∧ 0 < p.d ∧
    p.x+p.w ≤ n ∧ p.y+p.h ≤ n ∧ p.z+p.d ≤ n

structure RealTiling (n : ℕ) (P : Finset Brick) : Prop where
  fit : ∀ p ∈ P, p.good n
  cover : ∀ x y z : ℝ, 0 ≤ x → x < n → 0 ≤ y → y < n →
    0 ≤ z → z < n → ∃ p ∈ P, p.atPoint x y z
  uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ x y z : ℝ,
    p.atPoint x y z → q.atPoint x y z → p = q

def Box.place (p : Box) : Brick :=
  ⟨p.x.lo,p.y.lo,p.z.lo,p.x.len,p.y.len,p.z.len⟩

def Brick.snap (p : Brick) : Box :=
  ⟨⟨⌊p.x⌋₊,⌊p.x⌋₊+p.w⟩,⟨⌊p.y⌋₊,⌊p.y⌋₊+p.h⟩,
    ⟨⌊p.z⌋₊,⌊p.z⌋₊+p.d⟩⟩

theorem RealTiling.integral {n : ℕ} {P : Finset Brick} (ht : RealTiling n P)
    {p : Brick} (hp : p ∈ P) :
    (∃ a : ℕ, (a : ℝ) = p.x) ∧ (∃ b : ℕ, (b : ℝ) = p.y) ∧
      (∃ c : ℕ, (c : ℝ) = p.z) := by
  obtain ⟨hx,hy,hz,hw,hh,hd,hx',hy',hz'⟩ := ht.fit p hp
  have hpw : (0 : ℝ) < p.w := by exact_mod_cast hw
  have hph : (0 : ℝ) < p.h := by exact_mod_cast hh
  have hpd : (0 : ℝ) < p.d := by exact_mod_cast hd
  refine ⟨?_,?_,?_⟩
  · let T := P.filter (fun q => q.y ≤ p.y ∧ p.y < q.y+q.h ∧
      q.z ≤ p.z ∧ p.z < q.z+q.d)
    have hpT : p ∈ T := mem_filter.mpr
      ⟨hp,le_rfl,by linarith,le_rfl,by linarith⟩
    refine interval_grid T Brick.x Brick.w n ?_ ?_ ?_ p hpT
    · intro q hq
      obtain ⟨h1,_,_,h2,_,_,h3,_,_⟩ := ht.fit q (mem_filter.mp hq).1
      exact ⟨h1,h2,h3⟩
    · intro u hu hu'
      obtain ⟨q,hq,h1,h2,h3,h4,h5,h6⟩ :=
        ht.cover u p.y p.z hu hu' hy (by linarith) hz (by linarith)
      exact ⟨q,mem_filter.mpr ⟨hq,h3,h4,h5,h6⟩,h1,h2⟩
    · intro q hq r hr u h1 h2 h3 h4
      obtain ⟨hq',hqy1,hqy2,hqz1,hqz2⟩ := mem_filter.mp hq
      obtain ⟨hr',hry1,hry2,hrz1,hrz2⟩ := mem_filter.mp hr
      exact ht.uniq q hq' r hr' u p.y p.z
        ⟨h1,h2,hqy1,hqy2,hqz1,hqz2⟩
        ⟨h3,h4,hry1,hry2,hrz1,hrz2⟩
  · let T := P.filter (fun q => q.x ≤ p.x ∧ p.x < q.x+q.w ∧
      q.z ≤ p.z ∧ p.z < q.z+q.d)
    have hpT : p ∈ T := mem_filter.mpr
      ⟨hp,le_rfl,by linarith,le_rfl,by linarith⟩
    refine interval_grid T Brick.y Brick.h n ?_ ?_ ?_ p hpT
    · intro q hq
      obtain ⟨_,h1,_,_,h2,_,_,h3,_⟩ := ht.fit q (mem_filter.mp hq).1
      exact ⟨h1,h2,h3⟩
    · intro u hu hu'
      obtain ⟨q,hq,h1,h2,h3,h4,h5,h6⟩ :=
        ht.cover p.x u p.z hx (by linarith) hu hu' hz (by linarith)
      exact ⟨q,mem_filter.mpr ⟨hq,h1,h2,h5,h6⟩,h3,h4⟩
    · intro q hq r hr u h1 h2 h3 h4
      obtain ⟨hq',hqx1,hqx2,hqz1,hqz2⟩ := mem_filter.mp hq
      obtain ⟨hr',hrx1,hrx2,hrz1,hrz2⟩ := mem_filter.mp hr
      exact ht.uniq q hq' r hr' p.x u p.z
        ⟨hqx1,hqx2,h1,h2,hqz1,hqz2⟩
        ⟨hrx1,hrx2,h3,h4,hrz1,hrz2⟩
  · let T := P.filter (fun q => q.x ≤ p.x ∧ p.x < q.x+q.w ∧
      q.y ≤ p.y ∧ p.y < q.y+q.h)
    have hpT : p ∈ T := mem_filter.mpr
      ⟨hp,le_rfl,by linarith,le_rfl,by linarith⟩
    refine interval_grid T Brick.z Brick.d n ?_ ?_ ?_ p hpT
    · intro q hq
      obtain ⟨_,_,h1,_,_,h2,_,_,h3⟩ := ht.fit q (mem_filter.mp hq).1
      exact ⟨h1,h2,h3⟩
    · intro u hu hu'
      obtain ⟨q,hq,h1,h2,h3,h4,h5,h6⟩ :=
        ht.cover p.x p.y u hx (by linarith) hy (by linarith) hu hu'
      exact ⟨q,mem_filter.mpr ⟨hq,h1,h2,h3,h4⟩,h5,h6⟩
    · intro q hq r hr u h1 h2 h3 h4
      obtain ⟨hq',hqx1,hqx2,hqy1,hqy2⟩ := mem_filter.mp hq
      obtain ⟨hr',hrx1,hrx2,hry1,hry2⟩ := mem_filter.mp hr
      exact ht.uniq q hq' r hr' p.x p.y u
        ⟨hqx1,hqx2,hqy1,hqy2,h1,h2⟩
        ⟨hrx1,hrx2,hry1,hry2,h3,h4⟩

theorem RealTiling.place_snap {n : ℕ} {P : Finset Brick} (ht : RealTiling n P)
    {p : Brick} (hp : p ∈ P) : p.snap.place = p := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ht.integral hp
  cases p
  simp only at ha hb hc
  simp [Brick.snap,Box.place,Segment.len,← ha,← hb,← hc]

end
end FaultFree

#print axioms FaultFree.RealTiling.place_snap

/- Source module Place -/
/-!
# From arbitrary real placements to unit cells and back

For valid segments the upper endpoint can be recovered from the start
and length. This is why the map to bricks is injective on a tiling.
-/
namespace FaultFree
open Finset
open scoped Classical
noncomputable section

theorem Segment.lo_len {n : ℕ} {a : Segment} (ha : a.good n) :
    a.lo + a.len = a.hi := by
  unfold good at ha
  unfold len
  omega

theorem Segment.place_end {n : ℕ} {a : Segment} (ha : a.good n) :
    (a.lo : ℝ) + a.len = a.hi := by exact_mod_cast (lo_len ha)

theorem Box.place_good (p : Box) (n : ℕ) : p.place.good n ↔ p.good n := by
  simp [Box.place,Brick.good,← Nat.cast_add,Box.good,Segment.good,Segment.len]
  omega

theorem Box.snap_place {n : ℕ} {p : Box} (h : p.good n) : p.place.snap = p := by
  simp only [Brick.snap,Box.place,Nat.floor_natCast,Segment.lo_len h.1,
    Segment.lo_len h.2.1,Segment.lo_len h.2.2]

theorem Box.place_inj {n : ℕ} {p q : Box} (hp : p.good n) (hq : q.good n)
    (he : p.place = q.place) : p = q := by
  simpa only [Box.snap_place hp,Box.snap_place hq] using congrArg Brick.snap he

theorem Box.at_floor {n : ℕ} {p : Box} (hp : p.good n) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    p.place.atPoint x y z ↔ (⌊x⌋₊,⌊y⌋₊,⌊z⌋₊) ∈ p.cells := by
  simp only [Box.place,Brick.atPoint,mem_cells,Nat.le_floor_iff hx,Nat.le_floor_iff hy,
    Nat.le_floor_iff hz,Nat.floor_lt hx,Nat.floor_lt hy,Nat.floor_lt hz,
    Segment.place_end hp.1,Segment.place_end hp.2.1,Segment.place_end hp.2.2,and_assoc]

theorem Box.at_nat {n : ℕ} {p : Box} (hp : p.good n) (x y z : ℕ) :
    p.place.atPoint x y z ↔ (x,y,z) ∈ p.cells := by
  rw [Box.at_floor hp (by positivity) (by positivity) (by positivity),
    Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast]

theorem placement_iff {n : ℕ} {S : Finset Box} :
    RealTiling n (S.image Box.place) ↔ Tiling n S := by
  constructor
  · intro ht
    have hg : ∀ p ∈ S, p.good n :=
      fun p hp => (p.place_good n).mp (ht.fit _ (mem_image_of_mem _ hp))
    refine ⟨hg,?_,?_⟩
    · intro p hp q hq hne
      apply disjoint_left.mpr
      rintro ⟨x,y,z⟩ hv hw
      apply hne
      exact Box.place_inj (hg p hp) (hg q hq) (ht.uniq _ (mem_image_of_mem _ hp)
        _ (mem_image_of_mem _ hq) x y z ((Box.at_nat (hg p hp) x y z).mpr hv)
        ((Box.at_nat (hg q hq) x y z).mpr hw))
    · ext v
      rw [mem_biUnion]
      constructor
      · rintro ⟨p,hp,hv⟩
        have h := hg p hp
        simp only [mem_cells,cube,Box.good,Segment.good] at hv h ⊢
        omega
      · rcases v with ⟨x,y,z⟩
        intro hv
        simp only [mem_cells,cube] at hv
        obtain ⟨q,hq,hq'⟩ := ht.cover x y z (by positivity) (by exact_mod_cast hv.1.2)
          (by positivity) (by exact_mod_cast hv.2.1.2) (by positivity) (by exact_mod_cast hv.2.2.2)
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        exact ⟨p,hp,(Box.at_nat (hg p hp) x y z).mp hq'⟩
  · intro ht
    constructor
    · intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      exact (r.place_good n).mpr (ht.1 r hr)
    · intro x y z hx hx' hy hy' hz hz'
      obtain ⟨p,hp,hc⟩ := ht.owner ((Nat.floor_lt hx).mpr hx') ((Nat.floor_lt hy).mpr hy')
        ((Nat.floor_lt hz).mpr hz')
      exact ⟨p.place,mem_image_of_mem _ hp,(Box.at_floor (ht.1 p hp) hx hy hz).mpr hc⟩
    · intro a ha b hb x y z h₁ h₂
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      have hx : 0 ≤ x := le_trans (Nat.cast_nonneg p.x.lo) h₁.1
      have hy : 0 ≤ y := le_trans (Nat.cast_nonneg p.y.lo) h₁.2.2.1
      have hz : 0 ≤ z := le_trans (Nat.cast_nonneg p.z.lo) h₁.2.2.2.2.1
      by_contra hne
      have hne' : p ≠ q := fun he => hne (congrArg Box.place he)
      exact disjoint_left.mp (ht.2.1 hp hq hne')
        ((Box.at_floor (ht.1 p hp) hx hy hz).mp h₁)
        ((Box.at_floor (ht.1 q hq) hx hy hz).mp h₂)

theorem real_iff_cell {n : ℕ} {P : Finset Brick} :
    RealTiling n P ↔ ∃ S : Finset Box, Tiling n S ∧ S.image Box.place = P := by
  constructor
  · intro ht
    have he : (P.image Brick.snap).image Box.place = P := by
      ext p
      rw [mem_image]
      constructor
      · rintro ⟨q,hq,rfl⟩
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
        rwa [ht.place_snap hr]
      · intro hp
        exact ⟨p.snap,mem_image_of_mem _ hp,ht.place_snap hp⟩
    refine ⟨P.image Brick.snap,placement_iff.mp ?_,he⟩
    rwa [he]
  · rintro ⟨S,ht,rfl⟩
    exact placement_iff.mpr ht

theorem Tiling.place_injOn {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Set.InjOn Box.place S :=
  fun p hp q hq he => Box.place_inj (ht.1 p hp) (ht.1 q hq) he

end
end FaultFree
#print axioms FaultFree.real_iff_cell

/- Source module ClosedBrick -/
/-!
# Ordinary closed bricks with disjoint interiors

The closed and half-open formulations agree.  Finiteness is used only to
move a point slightly away from all relevant brick boundaries.
-/

namespace FaultFree
open Finset
open scoped Classical
noncomputable section

def Brick.closed (p : Brick) (x y z : ℝ) : Prop :=
  p.x ≤ x ∧ x ≤ p.x + p.w ∧
  p.y ≤ y ∧ y ≤ p.y + p.h ∧
  p.z ≤ z ∧ z ≤ p.z + p.d

def Brick.interior (p : Brick) (x y z : ℝ) : Prop :=
  p.x < x ∧ x < p.x + p.w ∧
  p.y < y ∧ y < p.y + p.h ∧
  p.z < z ∧ z < p.z + p.d

structure ClosedTiling (n : ℕ) (P : Finset Brick) : Prop where
  fit : ∀ p ∈ P, p.good n
  cover : ∀ x y z : ℝ,
    0 ≤ x → x ≤ n → 0 ≤ y → y ≤ n → 0 ≤ z → z ≤ n →
    ∃ p ∈ P, p.closed x y z
  uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ x y z : ℝ,
    p.interior x y z → q.interior x y z → p = q

private theorem near_right (P : Finset Brick) (a : Brick → ℝ)
    {x t : ℝ} (h : x < t) :
    ∃ u : ℝ, x < u ∧ u < t ∧ ∀ p ∈ P, a p ≤ u → a p ≤ x := by
  induction P using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hu'⟩ := exists_between h
    exact ⟨u, hu, hu', by simp⟩
  | @insert p P _ ih =>
    obtain ⟨u, hu, hu', hw⟩ := ih
    by_cases hp : a p ≤ x
    · refine ⟨u, hu, hu', ?_⟩
      intro q hq hv
      rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hw q hq hv
    · obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hu (lt_of_not_ge hp))
      obtain ⟨hvu, hvp⟩ := lt_min_iff.mp hv'
      refine ⟨v, hv, hvu.trans hu', ?_⟩
      intro q hq hle
      rcases mem_insert.mp hq with rfl | hq
      · exact False.elim ((not_le_of_gt hvp) hle)
      · exact hw q hq (hle.trans hvu.le)

private theorem near_boundary (P : Finset Brick) (a : Brick → ℝ)
    {x t : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u < t ∧ u ≤ x ∧
      ∀ p ∈ P, u < a p → x ≤ a p := by
  rcases lt_or_eq_of_le hxt with h | h
  · exact ⟨x, hx, h, le_rfl, fun _ _ h' => h'.le⟩
  · subst x
    obtain ⟨v, hv, hv', hw⟩ :=
      near_right P (fun p => -a p) (show -t < 0 by linarith)
    refine ⟨-v, by linarith, by linarith, by linarith, ?_⟩
    intro p hp hle
    have h' := hw p hp (show -a p ≤ v by linarith)
    linarith

theorem closed_iff_half_open {n : ℕ} (hn : 0 < n) {P : Finset Brick} :
    ClosedTiling n P ↔ RealTiling n P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    refine ⟨h.fit, ?_, ?_⟩
    · intro x y z hx hx' hy hy' hz hz'
      obtain ⟨u, hu, hu', hux⟩ := near_right P Brick.x hx'
      obtain ⟨v, hv, hv', huy⟩ := near_right P Brick.y hy'
      obtain ⟨w, hw, hw', huz⟩ := near_right P Brick.z hz'
      obtain ⟨p, hp, h1, h2, h3, h4, h5, h6⟩ := h.cover u v w
        (hx.trans hu.le) hu'.le (hy.trans hv.le) hv'.le (hz.trans hw.le) hw'.le
      exact ⟨p, hp, hux p hp h1, hu.trans_le h2,
        huy p hp h3, hv.trans_le h4, huz p hp h5, hw.trans_le h6⟩
    · intro p hp q hq x y z h1 h2
      obtain ⟨u, hu, hu'⟩ := exists_between (lt_min h1.2.1 h2.2.1)
      obtain ⟨v, hv, hv'⟩ := exists_between (lt_min h1.2.2.2.1 h2.2.2.2.1)
      obtain ⟨w, hw, hw'⟩ := exists_between (lt_min h1.2.2.2.2.2 h2.2.2.2.2.2)
      exact h.uniq p hp q hq u v w
        ⟨h1.1.trans_lt hu, (lt_min_iff.mp hu').1,
          h1.2.2.1.trans_lt hv, (lt_min_iff.mp hv').1,
          h1.2.2.2.2.1.trans_lt hw, (lt_min_iff.mp hw').1⟩
        ⟨h2.1.trans_lt hu, (lt_min_iff.mp hu').2,
          h2.2.2.1.trans_lt hv, (lt_min_iff.mp hv').2,
          h2.2.2.2.2.1.trans_lt hw, (lt_min_iff.mp hw').2⟩
  · intro h
    refine ⟨h.fit, ?_, ?_⟩
    · intro x y z hx hx' hy hy' hz hz'
      obtain ⟨u, hu, hu', hux, hxu⟩ :=
        near_boundary P (fun p => p.x + p.w) hn' hx hx'
      obtain ⟨v, hv, hv', huy, hyv⟩ :=
        near_boundary P (fun p => p.y + p.h) hn' hy hy'
      obtain ⟨w, hw, hw', huz, hzw⟩ :=
        near_boundary P (fun p => p.z + p.d) hn' hz hz'
      obtain ⟨p, hp, h1, h2, h3, h4, h5, h6⟩ :=
        h.cover u v w hu hu' hv hv' hw hw'
      exact ⟨p, hp, h1.trans hux, hxu p hp h2,
        h3.trans huy, hyv p hp h4, h5.trans huz, hzw p hp h6⟩
    · intro p hp q hq x y z h1 h2
      exact h.uniq p hp q hq x y z
        ⟨h1.1.le, h1.2.1, h1.2.2.1.le, h1.2.2.2.1,
          h1.2.2.2.2.1.le, h1.2.2.2.2.2⟩
        ⟨h2.1.le, h2.2.1, h2.2.2.1.le, h2.2.2.2.1,
          h2.2.2.2.2.1.le, h2.2.2.2.2.2⟩

end
end FaultFree

/- Source module FaultPlanes -/
/-!
# Every real interior coordinate plane

Strict inequalities mean that the plane meets a brick interior.
Every noninteger cut goes through the interior of a unit cell. Integer
cuts are precisely the ones tested in the finite model.
-/
namespace FaultFree
open Finset
open scoped Classical
noncomputable section

def RealFree (n : ℕ) (P : Finset Brick) : Prop :=
  ∀ t : ℝ, 0 < t → t < n →
    (∃ p ∈ P, p.x < t ∧ t < p.x+p.w) ∧
    (∃ p ∈ P, p.y < t ∧ t < p.y+p.h) ∧
    (∃ p ∈ P, p.z < t ∧ t < p.z+p.d)

theorem Tiling.free_iff_real {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Free n S ↔ RealFree n (S.image Box.place) := by
  constructor
  · intro hf t hpos hlt
    let i := ⌊t⌋₊
    have hin : i < n := (Nat.floor_lt hpos.le).mpr hlt
    have hlo : (i : ℝ) ≤ t := Nat.floor_le hpos.le
    rcases lt_or_eq_of_le hlo with hlo|he
    · obtain ⟨p,hp,hcell⟩ := ht.owner hin hin hin
      have hhi : t < (i : ℝ)+1 := Nat.lt_floor_add_one t
      have cross : ∀ a : Segment, a.good n → a.lo ≤ i ∧ i < a.hi →
          (a.lo : ℝ) < t ∧ t < (a.lo : ℝ)+a.len := by
        intro a hg ha
        rw [Segment.place_end hg]
        have h1 : (a.lo : ℝ) ≤ i := by exact_mod_cast ha.1
        have h2 : (i : ℝ)+1 ≤ a.hi := by exact_mod_cast (show i+1 ≤ a.hi by omega)
        exact ⟨h1.trans_lt hlo,hhi.trans_le h2⟩
      simp only [mem_cells] at hcell
      have hg := ht.1 p hp
      have hm : p.place ∈ S.image Box.place := mem_image_of_mem _ hp
      exact ⟨⟨p.place,hm,cross p.x hg.1 hcell.1⟩,
        ⟨p.place,hm,cross p.y hg.2.1 hcell.2.1⟩,⟨p.place,hm,cross p.z hg.2.2 hcell.2.2⟩⟩
    · have hi : 0 < i := by
        have : (0:ℝ) < i := he.symm ▸ hpos
        exact_mod_cast this
      obtain ⟨⟨p,hp,hx⟩,⟨q,hq,hy⟩,⟨r,hr,hz⟩⟩ := hf i hi hin
      have cross : ∀ a : Segment, a.good n → a.lo < i ∧ i < a.hi →
          (a.lo : ℝ) < t ∧ t < (a.lo : ℝ)+a.len := by
        intro a hg ha
        rw [Segment.place_end hg,← he]
        exact_mod_cast ha
      exact ⟨⟨p.place,mem_image_of_mem _ hp,cross p.x (ht.1 p hp).1 hx⟩,
        ⟨q.place,mem_image_of_mem _ hq,cross q.y (ht.1 q hq).2.1 hy⟩,
        ⟨r.place,mem_image_of_mem _ hr,cross r.z (ht.1 r hr).2.2 hz⟩⟩
  · intro hf i hi hin
    obtain ⟨⟨a,ha,hx⟩,⟨b,hb,hy⟩,⟨c,hc,hz⟩⟩ :=
      hf i (by exact_mod_cast hi) (by exact_mod_cast hin)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    simp only [Box.place,Segment.place_end (ht.1 p hp).1] at hx
    simp only [Box.place,Segment.place_end (ht.1 q hq).2.1] at hy
    simp only [Box.place,Segment.place_end (ht.1 r hr).2.2] at hz
    exact ⟨⟨p,hp,by exact_mod_cast hx⟩,⟨q,hq,by exact_mod_cast hy⟩,
      ⟨r,hr,by exact_mod_cast hz⟩⟩

end
end FaultFree
#print axioms FaultFree.Tiling.free_iff_real

/- Source module GeometricLaw -/
/-!
# The fault-free law for ordinary closed boxes

Origins of the boxes are real, their side lengths are positive integers,
and coverage is required at every point of the closed cube. The no-fault
condition tests every real interior coordinate plane.
-/
namespace FaultFree
open Finset
open scoped Classical
noncomputable section

def Brick.semi (p : Brick) := p.h*p.d + p.w*p.d + p.w*p.h

def geometricArea (n : ℕ) (P : Finset Brick) : ℕ := (∑ p ∈ P, p.semi) - 3*n*n

def GeometricMinimum (n k v : ℕ) : Prop :=
  (∃ P : Finset Brick, ClosedTiling n P ∧ RealFree n P ∧ P.card = k ∧
    geometricArea n P = v) ∧
  ∀ P : Finset Brick, ClosedTiling n P → RealFree n P → P.card = k →
    v ≤ geometricArea n P

theorem closed_iff_cell {n : ℕ} (hn : 0 < n) {P : Finset Brick} :
    ClosedTiling n P ↔ ∃ S : Finset Box, Tiling n S ∧ S.image Box.place = P :=
  (closed_iff_half_open hn).trans real_iff_cell

theorem Tiling.area_place {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    geometricArea n (S.image Box.place) = interfaceArea n S := by
  unfold geometricArea
  rw [sum_image ht.place_injOn]
  rfl

/-- The physical wall formula agrees with the direct lattice face count,
even when the tiling has fault planes. -/
theorem ClosedTiling.faces {n : ℕ} {P : Finset Brick} (ht : ClosedTiling n P) (hn : 0 < n) :
    ∃ S : Finset Box, Tiling n S ∧ S.image Box.place = P ∧
      S.card = P.card ∧ (Free n S ↔ RealFree n P) ∧ geometricArea n P = sharedFaces n S := by
  obtain ⟨S,hs,rfl⟩ := (closed_iff_cell hn).mp ht
  exact ⟨S,hs,rfl,(card_image_iff.mpr hs.place_injOn).symm,hs.free_iff_real,
    hs.area_place.trans (hs.interface_eq_faces hn)⟩

theorem ClosedTiling.lower {n : ℕ} {P : Finset Brick}
    (ht : ClosedTiling n P) (hn : 3 ≤ n) (hf : RealFree n P) (hk : 2 ≤ P.card) :
    2*n*n+n+P.card-6 ≤ geometricArea n P := by
  obtain ⟨S,hs,rfl⟩ := (closed_iff_cell (by omega : 0 < n)).mp ht
  rw [card_image_iff.mpr hs.place_injOn] at hk
  rw [card_image_iff.mpr hs.place_injOn,hs.area_place]
  exact hs.interface_lower hn (hs.free_iff_real.mpr hf) hk

/-- Exact attained minimum for every 5 ≤ k ≤ 2n+1. -/
theorem geometric_range (n k : ℕ) (hn : 3 ≤ n) (hk : 5 ≤ k) (hk' : k ≤ 2*n+1) :
    GeometricMinimum n k (2*n*n+n+k-6) := by
  constructor
  · obtain ⟨S,hs,hf,hc,ha⟩ := (fault_free_range n k hn hk hk').1
    exact ⟨S.image Box.place,(closed_iff_cell (by omega : 0 < n)).mpr ⟨S,hs,rfl⟩,
      hs.free_iff_real.mp hf,(card_image_iff.mpr hs.place_injOn).trans hc,
      hs.area_place.trans ha⟩
  · intro P ht hf hc
    subst k
    exact ht.lower hn hf (by omega)

/-- Open question (4) of §9 in arXiv:2607.15894v1, with no lattice-origin
hypothesis. The minimum is over fault-free partitions with repetitions allowed. -/
theorem geometric_law (k : ℕ) (hk : 5 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → GeometricMinimum n k (2*n*n+n+k-6) := by
  refine ⟨max 3 (k/2),by omega,?_⟩
  intro n hn
  exact geometric_range n k (by omega) hk (by omega)

end
end FaultFree
#print axioms FaultFree.ClosedTiling.faces
#print axioms FaultFree.ClosedTiling.lower
#print axioms FaultFree.geometric_range
#print axioms FaultFree.geometric_law

/- Source module NoFour -/
/-!
# Why there are at least five boxes

Four boxes would each have to own two corners. They would all span,
leaving neither a deficit nor a floating shadow. This contradicts the
lower bound when n ≥ 3. At n = 2 a face-parity argument suffices.
-/
namespace FaultFree
open Finset

theorem Box.span_of_two_corners {n : ℕ} {p : Box} (h : p.corners n = 2) : p.span n := by
  by_contra he
  simp only [span,not_or] at he
  obtain ⟨hx,hx'⟩ := p.x.ends_test n
  obtain ⟨hy,hy'⟩ := p.y.ends_test n
  obtain ⟨hz,hz'⟩ := p.z.ends_test n
  rw [← hx',← hy',← hz'] at he
  have ha : p.x.ends n ≤ 1 := by omega
  have hb : p.y.ends n ≤ 1 := by omega
  have hc : p.z.ends n ≤ 1 := by omega
  have hle := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  unfold corners at h
  omega

theorem Tiling.corners_of_four {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 2 ≤ n) (hf : Free n S) (hk : S.card = 4) :
    ∀ p ∈ S, p.corners n = 2 := by
  have hmax : ∀ p ∈ S, p.corners n ≤ 2 :=
    fun p hp => Box.corner_max (ht.no_double hf (by omega) hp)
  intro p hp
  by_contra he
  have hlt : (∑ q ∈ S, q.corners n) < ∑ _q ∈ S, (2 : ℕ) :=
    sum_lt_sum hmax ⟨p,hp,lt_of_le_of_ne (hmax p hp) he⟩
  rw [(ht.boundary hn).2] at hlt
  simp [hk] at hlt

theorem Tiling.not_four_big {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 3 ≤ n) (hf : Free n S) (hk : S.card = 4) : False := by
  have hc := ht.corners_of_four (by omega) hf hk
  have hu : n*n = U n S := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
    calc
      n*(n*n) = (cube n).cells.card := by simp [Box.volume_card,cube,Segment.len]
      _ = ∑ p ∈ S, p.cells.card := by rw [← ht.2.2,card_biUnion ht.2.1]
      _ = n * U n S := by
        unfold U
        rw [mul_sum]
        exact sum_congr rfl fun p hp => Box.span_volume (ht.no_double hf (by omega) hp)
          (Box.span_of_two_corners (hc p hp))
  have hF : F n S = 0 := by
    apply sum_eq_zero
    intro p hp
    have hp2 := hc p hp
    obtain ⟨h1,h2,h3⟩ := (Box.corners_pos (ht.1 p hp)).mp (by omega)
    simp [Box.surplus,Box.shadow,h1,h2,h3]
  have hC : C n S = 4 := by
    calc
      _ = ∑ _p ∈ S, (1 : ℕ) :=
        sum_congr rfl fun p hp => by rw [hc p hp]
      _ = 4 := by simp [hk]
  have h := (ht.lower_iff (by omega)).mp (ht.lower_four hn hf hk.ge)
  change U n S + n + 2 ≤ n*n + F n S + C n S at h
  omega

theorem Tiling.four_x_even {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 2 ≤ n) (hf : Free n S) (hk : S.card = 4) :
    4 + (X n S).card = 2 * (slice 0 S).card := by
  have hsub : X n S ⊆ slice 0 S := X_subset_slice (by omega)
  have hX : X n (slice 0 S) = X n S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hm,hx⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hx⟩
    · intro hp
      exact mem_filter.mpr ⟨hsub hp,(mem_filter.mp hp).2⟩
  have hpt : ∀ p ∈ slice 0 S, p.y.ends n*p.z.ends n +
      (if p.x.spans n then 1 else 0) = 2 := by
    intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    have hc := ht.corners_of_four hn hf hk p hp'
    rw [Box.corners,mul_assoc] at hc
    have hx0 : p.x.lo = 0 := by simp only [Segment.cells,mem_Ico] at hx; omega
    by_cases he : p.x.spans n
    · rw [(Segment.full he).2.1] at hc
      rw [if_pos he]; omega
    · have h1 : p.x.ends n = 1 := by
        have hne : p.x.hi ≠ n := fun h => he ⟨hx0,h⟩
        simp [Segment.ends,hx0,hne]
      rw [h1,one_mul] at hc
      rw [if_neg he,hc]
  have hs := sum_congr (s₁ := slice 0 S) rfl hpt
  rw [sum_add_distrib,ht.slice_corners (by omega : 0 < n)] at hs
  rw [← hX]
  simpa [X,mul_comm] using hs

theorem Tiling.two_x {S : Finset Box} (ht : Tiling 2 S) (hf : Free 2 S)
    (hk : S.card = 4) : 2 ≤ (X 2 S).card := by
  obtain ⟨p,hp,hlo,hhi⟩ := (hf 1 (by decide) (by decide)).1
  have hg := (ht.1 p hp).1
  unfold Segment.good at hg
  have hm : p ∈ X 2 S := mem_filter.mpr ⟨hp,by unfold Segment.spans; omega⟩
  have hpos := card_pos.mpr (show (X 2 S).Nonempty from ⟨p,hm⟩)
  have he := ht.four_x_even (by decide) hf hk
  omega

theorem Tiling.no_four {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 2 ≤ n) (hf : Free n S) (hk : S.card = 4) : False := by
  by_cases hb : 3 ≤ n
  · exact ht.not_four_big hb hf hk
  have he : n = 2 := by omega
  subst n
  have hx := ht.two_x hf hk
  have hy := ht.rot.two_x hf.rot (by simpa using hk)
  have hz := ht.rot.rot.two_x hf.rot.rot (by simpa using hk)
  simp only [X_rot,Y_rot] at hy hz
  have hle : ∀ p ∈ S, (if p.x.spans 2 then 1 else 0) +
      (if p.y.spans 2 then 1 else 0) + (if p.z.spans 2 then 1 else 0) ≤ (1 : ℕ) := by
    intro p hp
    have hh := ht.no_double hf (by omega) hp
    split_ifs <;> simp_all only [and_self,not_true_eq_false,not_false_eq_true,
      and_true,and_false] <;> omega
  have hh : (X 2 S).card + (Y 2 S).card + (Z 2 S).card ≤ S.card := by
    simpa [X,Y,Z,sum_add_distrib] using sum_le_sum hle
  omega

theorem Tiling.five_le {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 2 ≤ n) (hf : Free n S) (hk : 2 ≤ S.card) : 5 ≤ S.card := by
  have h4 := ht.card_four hn hf hk
  have hne : S.card ≠ 4 := fun he => ht.no_four hn hf he
  omega

end FaultFree
#print axioms FaultFree.Tiling.five_le

/- Source module Tiny -/
/-!
# The two-cell cube

At side length two every proper positive segment is a unit segment touching
one end.  Consequently there are no floating directions, and a box has one
corner unless it spans an axis, in which case it has two.
-/
namespace FaultFree
open Finset

private theorem Segment.tiny {a : Segment} (h : a.good 2) :
    ¬ a.inside 2 ∧
      a.len = (if a.spans 2 then 2 else 1) ∧
      a.ends 2 = (if a.spans 2 then 2 else 1) := by
  have hi : ¬ a.inside 2 := by
    simp only [Segment.good,Segment.inside] at h ⊢
    omega
  by_cases hs : a.spans 2
  · obtain ⟨hl,he,_⟩ := Segment.full hs
    simp [hi,hs,hl,he]
  · obtain ⟨hl,he⟩ := Segment.short h hs
    have hp := Segment.pos h
    have hep : 0 < a.ends 2 := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      exact hi ((Segment.noEnd h).mp hz)
    refine ⟨hi, ?_, ?_⟩ <;> rw [if_neg hs] <;> omega

private theorem Box.tiny {p : Box} (hg : p.good 2) (hs : p.single 2) :
    p.shadow 2 = 0 ∧
      p.corners 2 = (if p.span 2 then 2 else 1) ∧
      p.spanned 2 = (if p.span 2 then 1 else 0) := by
  have hx := Segment.tiny hg.1
  have hy := Segment.tiny hg.2.1
  have hz := Segment.tiny hg.2.2
  have hshadow : p.shadow 2 = 0 := by
    simp [Box.shadow,hx.1,hy.1,hz.1]
  refine ⟨hshadow,?_⟩
  by_cases hxs : p.x.spans 2 <;>
    by_cases hys : p.y.spans 2 <;>
    by_cases hzs : p.z.spans 2 <;>
    simp_all [Box.single,Box.span,Box.corners,Box.spanned]

/-- In a nontrivial fault-free tiling of the cube of side two, at most five
boxes occur, and its interface is the value predicted by the general law. -/
theorem Tiling.two_upper {S : Finset Box} (ht : Tiling 2 S) (hf : Free 2 S)
    (hk : 2 ≤ S.card) :
    S.card ≤ 5 ∧ interfaceArea 2 S = 2*2*2+2+S.card-6 := by
  have hs : ∀ p ∈ S, p.single 2 := fun p hp => ht.no_double hf hk hp
  have hv : ∀ p ∈ S,
      p.shadow 2 = 0 ∧
        p.corners 2 = (if p.span 2 then 2 else 1) ∧
        p.spanned 2 = (if p.span 2 then 1 else 0) :=
    fun p hp => Box.tiny (ht.1 p hp) (hs p hp)

  obtain ⟨⟨a,ha,hax⟩,⟨b,hb,hby⟩,⟨c,hc,hcz⟩⟩ := hf 1 (by omega) (by omega)
  have haxs : a.x.spans 2 := by
    unfold Segment.spans
    have hg := ht.1 a ha
    unfold Box.good Segment.good at hg
    omega
  have hbys : b.y.spans 2 := by
    unfold Segment.spans
    have hg := ht.1 b hb
    unfold Box.good Segment.good at hg
    omega
  have hczs : c.z.spans 2 := by
    unfold Segment.spans
    have hg := ht.1 c hc
    unfold Box.good Segment.good at hg
    omega
  have has : a ∈ spansOf 2 S := mem_filter.mpr ⟨ha,Or.inl haxs⟩
  have hbs : b ∈ spansOf 2 S := mem_filter.mpr ⟨hb,Or.inr (Or.inl hbys)⟩
  have hcs : c ∈ spansOf 2 S := mem_filter.mpr ⟨hc,Or.inr (Or.inr hczs)⟩
  have hab : a ≠ b := by
    intro he
    subst b
    exact (hs a ha).1 ⟨haxs,hbys⟩
  have hac : a ≠ c := by
    intro he
    subst c
    exact (hs a ha).2.1 ⟨haxs,hczs⟩
  have hbc : b ≠ c := by
    intro he
    subst c
    exact (hs b hb).2.2 ⟨hbys,hczs⟩
  have hthree : 3 ≤ (spansOf 2 S).card := by
    have hsub : ({a,b,c} : Finset Box) ⊆ spansOf 2 S := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨has,hbs,hcs⟩
    have hle := card_le_card hsub
    have he : ({a,b,c} : Finset Box).card = 3 := by
      simp [hab,hac,hbc]
    omega

  have hcorners : (∑ p ∈ S, p.corners 2) =
      S.card + (spansOf 2 S).card := by
    calc
      _ = ∑ p ∈ S, (1 + if p.span 2 then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(hv p hp).2.1]
        split_ifs <;> omega
      _ = _ := by simp [spansOf,sum_add_distrib]
  have hU : (∑ p ∈ S, p.spanned 2) = (spansOf 2 S).card := by
    calc
      _ = ∑ p ∈ S, (if p.span 2 then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        exact (hv p hp).2.2
      _ = _ := by simp [spansOf]
  have hF : (∑ p ∈ S, p.surplus 2) = 0 := by
    apply sum_eq_zero
    intro p hp
    simp [Box.surplus,(hv p hp).1]
  have hC : (∑ p ∈ S, (p.corners 2-1)) = (spansOf 2 S).card := by
    calc
      _ = ∑ p ∈ S, (if p.span 2 then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(hv p hp).2.1]
        split_ifs <;> omega
      _ = _ := by simp [spansOf]

  have hbnd := (ht.boundary (by omega : 2 ≤ 2)).2
  have hcard : S.card ≤ 5 := by
    rw [hcorners] at hbnd
    omega
  refine ⟨hcard,?_⟩
  have hacc := ht.accounting (by omega : 2 ≤ 2)
  rw [hU,hF,hC] at hacc
  unfold interfaceArea
  norm_num at hacc ⊢
  omega

end FaultFree

/- Source module Endpoints -/
/-!
# Parameter endpoints

There are no nontrivial fault-free partitions into fewer than five boxes.
A cube of side two has exactly one feasible nontrivial box count, five.
-/
namespace FaultFree
open Finset
open scoped Classical
noncomputable section

theorem ClosedTiling.counts {n : ℕ} {P : Finset Brick} (ht : ClosedTiling n P)
    (hn : 2 ≤ n) (hf : RealFree n P) (hk : 2 ≤ P.card) :
    5 ≤ P.card ∧ (n = 2 → P.card = 5) := by
  obtain ⟨S,hs,rfl⟩ := (closed_iff_cell (by omega : 0 < n)).mp ht
  have hfree := hs.free_iff_real.mpr hf
  rw [card_image_iff.mpr hs.place_injOn] at hk ⊢
  have h5 := hs.five_le hn hfree hk
  refine ⟨h5,?_⟩
  intro he
  subst n
  exact Nat.le_antisymm (hs.two_upper hfree hk).1 h5

theorem ClosedTiling.all_lower {n : ℕ} {P : Finset Brick} (ht : ClosedTiling n P)
    (hn : 2 ≤ n) (hf : RealFree n P) (hk : 2 ≤ P.card) :
    2*n*n+n+P.card-6 ≤ geometricArea n P := by
  by_cases h : 3 ≤ n
  · exact ht.lower h hf hk
  have he : n = 2 := by omega
  subst n
  obtain ⟨S,hs,rfl⟩ := (closed_iff_cell (by decide : 0 < 2)).mp ht
  rw [card_image_iff.mpr hs.place_injOn] at hk ⊢
  rw [hs.area_place,(hs.two_upper (hs.free_iff_real.mpr hf) hk).2]

theorem exact_minimum (n k : ℕ) (hn : 2 ≤ n) (hk : 5 ≤ k) (hk' : k ≤ 2*n+1) :
    GeometricMinimum n k (2*n*n+n+k-6) := by
  constructor
  · obtain ⟨S,hs,hf,hc,ha⟩ := (attains_range hn hk hk').realize
    exact ⟨S.image Box.place,(closed_iff_cell (by omega : 0 < n)).mpr ⟨S,hs,rfl⟩,
      hs.free_iff_real.mp hf,(card_image_iff.mpr hs.place_injOn).trans hc,
      hs.area_place.trans ha⟩
  · intro P ht hf hc
    subst k
    exact ht.all_lower hn hf (by omega)
end
end FaultFree
#print axioms FaultFree.ClosedTiling.counts
#print axioms FaultFree.ClosedTiling.all_lower
#print axioms FaultFree.exact_minimum
