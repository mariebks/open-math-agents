import RectangleDoubling
import CubeGeometry
import Mathlib.Data.Multiset.Basic

/-!
# Rectangle doubling implies the unequal-cuboid surface formula

A self-contained reduction for the doubling range of A393267,
as studied in Diego Lago Gómez, arXiv:2607.15894v1, §§6–7.
Prepared by GitHub user mariebks with Codex assistance.

The main results are surface_transfer, cuboid_doubling and cuboid_extended.
The minimum is taken over closed cuboids with real positions, disjoint
interiors and pairwise distinct unordered triples of positive integer sides.
No reduction lemma from the paper is assumed.
-/

/-!
# From unequal rectangles to unequal cuboids

We encode the unordered dimensions as a multiset with multiplicities.
The first axis is the normal to a selected fault plane.
-/
namespace CuboidDoubling
open Finset FaultFree

def shape (p : Box) : Multiset ℕ :=
  p.x.len ::ₘ p.y.len ::ₘ p.z.len ::ₘ 0

def Unequal (S : Finset Box) : Prop := Set.InjOn shape (S : Set Box)

def layer (S : Finset Box) (i : ℕ) := S.filter fun p => i ∈ p.x.cells

def proj (p : Box) : RectangleDoubling.Rect :=
  ⟨p.y.lo,p.z.lo,p.y.len,p.z.len⟩

def area (p : Box) : ℕ := p.y.len * p.z.len

def cost (p : Box) : ℕ := p.y.len + p.z.len

def Full (n : ℕ) (p : Box) : Prop := p.y.spans n ∧ p.z.spans n

def Whole (n : ℕ) (S : Finset Box) (i : ℕ) : Prop := ∃ p ∈ layer S i, Full n p

end CuboidDoubling

/-!
# Decomposition of surface area along a chosen axis

The sum of the normal face areas is counted once per box. The
transverse contribution is the sum of the semiperimeters in the layers.
-/
namespace CuboidDoubling
open Finset FaultFree

abbrev axial (S : Finset Box) := ∑ p ∈ S, area p
abbrev transverse (S : Finset Box) (i : ℕ) := ∑ p ∈ layer S i, cost p

theorem in_layer {p : Box} {S : Finset Box} {i : ℕ} :
    p ∈ layer S i ↔ p ∈ S ∧ p.x.lo ≤ i ∧ i < p.x.hi := by
  simp [layer,Segment.cells]

theorem decompose {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ p ∈ S, p.semi) = axial S + ∑ i ∈ range n, transverse S i := by
  have h : (∑ i ∈ range n, transverse S i) = ∑ p ∈ S, p.x.len * cost p := by
    unfold transverse layer
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have he : (range n).filter (fun i => i ∈ p.x.cells) = p.x.cells := by
      ext i
      simp only [mem_filter,mem_range,Segment.cells,mem_Ico]
      have hhi := (ht.1 p hp).1.2
      omega
    rw [← sum_filter,he,sum_const,Segment.card_cells,smul_eq_mul]
  rw [h]
  unfold axial
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold Box.semi area cost
  ring

theorem shape_rot (p : Box) : shape p.rot = shape p := by
  simp only [shape,Box.rot]
  rw [Multiset.cons_swap p.z.len p.x.len,Multiset.cons_swap p.y.len p.x.len]

theorem Unequal.rot {S : Finset Box} (hd : Unequal S) : Unequal (S.image Box.rot) := by
  intro p hp q hq h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  rw [shape_rot,shape_rot] at h
  exact congrArg Box.rot (hd ha hb h)

theorem only_full {n i : ℕ} {S : Finset Box} {p q : Box}
    (ht : Tiling n S) (hp : p ∈ layer S i) (hf : Full n p) (hq : q ∈ layer S i) :
    p = q := by
  obtain ⟨hp,hx⟩ := in_layer.mp hp
  obtain ⟨hq,hx'⟩ := in_layer.mp hq
  obtain ⟨_,hy,hz⟩ := ht.1 q hq
  by_contra hne
  refine disjoint_left.mp (ht.2.1 hp hq hne) (?_ : (i,q.y.lo,q.z.lo) ∈ p.cells) ?_
  · rw [mem_cells]
    rw [hf.1.1,hf.1.2,hf.2.1,hf.2.2]
    exact ⟨hx,⟨Nat.zero_le _,hy.1.trans_le hy.2⟩,Nat.zero_le _,hz.1.trans_le hz.2⟩
  · rw [mem_cells]
    exact ⟨hx',⟨le_rfl,hy.1⟩,le_rfl,hz.1⟩

theorem Full.area_eq {p : Box} {n : ℕ} (h : Full n p) : area p = n*n := by
  rw [area,(Segment.full h.1).1,(Segment.full h.2).1]

theorem two_subsets {S A B : Finset Box}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) :
    axial A + axial B ≤ axial S := by
  unfold axial
  rw [← sum_union hd]
  exact sum_le_sum_of_subset (union_subset ha hb)

theorem layer_sub (S : Finset Box) (i : ℕ) : layer S i ⊆ S := filter_subset _ _

end CuboidDoubling

/-!
# Cheap axial faces leave at most one box with full cross-section
-/
namespace CuboidDoubling
open Finset FaultFree

def XFault (n : ℕ) (S : Finset Box) : Prop :=
  ∃ i, 0 < i ∧ i < n ∧ ¬ ∃ p ∈ S, p.x.lo < i ∧ i < p.x.hi

theorem axial_fault {S : Finset Box} {n : ℕ}
    (ha : ∀ i, i < n → axial (layer S i) = n*n) (h : XFault n S) :
    2*(n*n) ≤ axial S := by
  obtain ⟨i,hi,hin,hf⟩ := h
  have hd : Disjoint (layer S (i-1)) (layer S i) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨hp,hlo,_⟩ := in_layer.mp hp
    exact hf ⟨p,hp,by omega,(in_layer.mp hq).2.2⟩
  have hsum := two_subsets (layer_sub _ _) (layer_sub _ _) hd
  rw [ha _ (by omega),ha _ hin] at hsum
  omega

theorem unique_full {n : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hk : 3 ≤ S.card)
    (ha : ∀ i, i < n → axial (layer S i) = n*n) (hc : axial S < 3*(n*n))
    {p q : Box} (hp : p ∈ S) (hp' : Full n p) (hq : q ∈ S) (hq' : Full n q) : p = q := by
  by_contra hne
  have hex : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
    by_contra! hr
    have hsub : S ⊆ {p,q} := by
      intro r h
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (hr r h)
    have hcard := card_le_card hsub
    simp [hne] at hcard
    omega
  obtain ⟨r,hr,hrp,hrq⟩ := hex
  have hg := (ht.1 r hr).1
  have hin : r.x.lo < n := hg.1.trans_le hg.2
  have hr' : r ∈ layer S r.x.lo := in_layer.mpr ⟨hr,le_rfl,hg.1⟩
  have hd : Disjoint ({p,q} : Finset Box) (layer S r.x.lo) := by
    refine disjoint_left.mpr ?_
    intro b hb hb'
    rcases mem_insert.mp hb with rfl|hb
    · exact hrp (only_full ht hb' hp' hr').symm
    · obtain rfl := mem_singleton.mp hb
      exact hrq (only_full ht hb' hq' hr').symm
  have hsub : ({p,q} : Finset Box) ⊆ S := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;> assumption
  have hsum := two_subsets hsub (layer_sub _ _) hd
  have hpair : axial {p,q} = n*n + n*n := by
    simp [axial,hne,hp'.area_eq,hq'.area_eq]
  rw [hpair,ha _ hin] at hsum
  omega

/-- Either two layers split, or all boxes except one tile a single unit layer. -/
theorem split_or_thin {n m : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hn : 2 ≤ n) (hk : 2 ≤ m) (hs : S.card = m+1)
    (ha : ∀ i, i < n → axial (layer S i) = n*n) (hc : axial S < 3*(n*n)) :
    (∃ i < n, ∃ j < n, i ≠ j ∧ ¬ Whole n S i ∧ ¬ Whole n S j) ∨
    (∃ i < n, (layer S i).card = m ∧ ∀ p ∈ layer S i, p.x.len = 1) := by
  by_cases htwo : ∃ i < n, ∃ j < n, i ≠ j ∧ ¬ Whole n S i ∧ ¬ Whole n S j
  · exact Or.inl htwo
  right
  have hw : Whole n S 0 ∨ Whole n S 1 := by
    by_contra! h
    exact htwo ⟨0,by omega,1,by omega,by decide,h.1,h.2⟩
  have hex : ∃ p ∈ S, Full n p := by
    rcases hw with ⟨p,hp,h⟩|⟨p,hp,h⟩ <;> exact ⟨p,layer_sub _ _ hp,h⟩
  obtain ⟨p,hp,hf⟩ := hex
  have hwhole : ∀ j, Whole n S j → p ∈ layer S j := by
    rintro j ⟨q,hq,hq'⟩
    have he := unique_full ht (by omega) ha hc hp hf (layer_sub _ _ hq) hq'
    rwa [he]
  have hcard := card_erase_add_one hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase p).card by omega)
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hg := (ht.1 q hq).1
  let i := q.x.lo
  have hi : i < n := hg.1.trans_le hg.2
  have hqi : q ∈ layer S i := in_layer.mpr ⟨hq,le_rfl,hg.1⟩
  have hpi : p ∉ layer S i := fun hp' => hne (only_full ht hp' hf hqi).symm
  have hloc : ∀ r ∈ S.erase p, ∀ j ∈ r.x.cells, j = i := by
    intro r hr j hj
    obtain ⟨hrp,hr⟩ := mem_erase.mp hr
    have hrj : r ∈ layer S j := mem_filter.mpr ⟨hr,hj⟩
    have hjn := (in_layer.mp hrj).2.2.trans_le (ht.1 r hr).1.2
    by_contra hji
    exact htwo ⟨j,hjn,i,hi,hji,
      fun h => hrp (only_full ht (hwhole j h) hf hrj).symm,fun h => hpi (hwhole i h)⟩
  have eq : layer S i = S.erase p := by
    ext r
    constructor
    · intro hr
      exact mem_erase.mpr ⟨fun he => hpi (he ▸ hr),layer_sub _ _ hr⟩
    · intro hr
      have hr' := (mem_erase.mp hr).2
      have he := hloc r hr r.x.lo (mem_Ico.mpr ⟨le_rfl,(ht.1 r hr').1.1⟩)
      rw [← he]
      exact in_layer.mpr ⟨hr',le_rfl,(ht.1 r hr').1.1⟩
  refine ⟨i,hi,by rw [eq]; omega,?_⟩
  rw [eq]
  intro r hr
  have he : r.x.cells = {i} := by
    ext j
    rw [mem_singleton]
    constructor
    · exact hloc r hr j
    · intro hj
      rw [hj]
      exact (mem_filter.mp (show r ∈ layer S i by rw [eq]; exact hr)).2
  rw [← Segment.card_cells,he,card_singleton]

end CuboidDoubling

/-!
# Rectangular tilings obtained from cuboid layers

Intersecting a cuboid tiling with a unit layer normal to `x` gives a tiling
of the `n × n` square by the `yz` projections of the boxes meeting that
layer.  On a fixed layer these projections are injective.
-/
namespace CuboidDoubling
open Finset FaultFree

theorem proj_injOn_layer {n i : ℕ} {S : Finset Box}
    (ht : Tiling n S) :
    Set.InjOn proj (layer S i : Set Box) := by
  intro p hp q hq he
  obtain ⟨hpS, hpi⟩ := mem_filter.mp hp
  obtain ⟨hqS, hqi⟩ := mem_filter.mp hq
  have hpy := congrArg RectangleDoubling.Rect.x he
  have hpz := congrArg RectangleDoubling.Rect.y he
  simp only [proj] at hpy hpz
  have hpg := ht.1 p hpS
  have hqg := ht.1 q hqS
  by_contra hpq
  have hvp : (i, p.y.lo, p.z.lo) ∈ p.cells := by
    simp only [FaultFree.mem_cells, Segment.cells, mem_Ico] at hpi ⊢
    unfold Box.good Segment.good at hpg
    omega
  have hvq : (i, p.y.lo, p.z.lo) ∈ q.cells := by
    simp only [FaultFree.mem_cells, Segment.cells, mem_Ico] at hqi ⊢
    unfold Box.good Segment.good at hqg
    omega
  exact disjoint_left.mp (ht.2.1 hpS hqS hpq) hvp hvq

theorem layer_tiling {n i : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hi : i < n) :
    RectangleDoubling.Tiling (RectangleDoubling.square n)
      ((layer S i).image proj) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    have hpg := ht.1 p (mem_filter.mp hp).1
    simp only [RectangleDoubling.Rect.positive, RectangleDoubling.Rect.fits,
      RectangleDoubling.square, proj,Segment.len]
    unfold Box.good Segment.good at hpg
    omega
  · intro r hr s hs hrs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    obtain ⟨hpS, hpi⟩ := mem_filter.mp hp
    obtain ⟨hqS, hqi⟩ := mem_filter.mp hq
    have hpq : p ≠ q := by
      intro he
      subst q
      exact hrs rfl
    apply disjoint_left.mpr
    intro yz hyp hyq
    have hpg := ht.1 p hpS
    have hqg := ht.1 q hqS
    have hvp : (i, yz.1, yz.2) ∈ p.cells := by
      simp only [RectangleDoubling.Rect.mem_cells, proj,Segment.len] at hyp
      simp only [FaultFree.mem_cells, Segment.cells, mem_Ico] at hpi ⊢
      unfold Box.good Segment.good at hpg
      omega
    have hvq : (i, yz.1, yz.2) ∈ q.cells := by
      simp only [RectangleDoubling.Rect.mem_cells, proj,Segment.len] at hyq
      simp only [FaultFree.mem_cells, Segment.cells, mem_Ico] at hqi ⊢
      unfold Box.good Segment.good at hqg
      omega
    exact disjoint_left.mp (ht.2.1 hpS hqS hpq) hvp hvq
  · ext yz
    constructor
    · intro hyz
      obtain ⟨r, hr, hyr⟩ := mem_biUnion.mp hyz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      have hpg := ht.1 p (mem_filter.mp hp).1
      simp only [RectangleDoubling.Rect.mem_cells, proj,Segment.len] at hyr
      simp only [RectangleDoubling.Rect.mem_cells, RectangleDoubling.square]
      unfold Box.good Segment.good at hpg
      omega
    · intro hyz
      simp only [RectangleDoubling.Rect.mem_cells, RectangleDoubling.square] at hyz
      obtain ⟨p, hp, hvp⟩ := ht.owner (x := i) (y := yz.1) (z := yz.2)
        hi (by omega) (by omega)
      simp only [FaultFree.mem_cells] at hvp
      refine mem_biUnion.mpr ⟨proj p, mem_image.mpr ⟨p, ?_, rfl⟩, ?_⟩
      · exact mem_filter.mpr ⟨hp, by
          simp only [Segment.cells, mem_Ico]
          exact hvp.1⟩
      · simp only [RectangleDoubling.Rect.mem_cells, proj]
        unfold Segment.len
        omega

theorem layer_area {n i : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hi : i < n) :
    (∑ p ∈ layer S i, area p) = n*n := by
  have h := (layer_tiling ht hi).area
  rw [sum_image (proj_injOn_layer (i := i) ht)] at h
  simpa only [area, proj, RectangleDoubling.square] using h

private theorem layer_shapes {i : ℕ} {S : Finset Box}
    (hd : Unequal S) (hx : ∀ p ∈ layer S i, p.x.len = 1) :
    RectangleDoubling.DifferentShapes ((layer S i).image proj) := by
  intro r hr s hs hrs
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
  have hpS := (mem_filter.mp hp).1
  have hqS := (mem_filter.mp hq).1
  have hpq : p ≠ q := by
    intro he
    subst q
    exact hrs rfl
  have hxp := hx p hp
  have hxq := hx q hq
  constructor
  · rintro ⟨hyw, hyz⟩
    apply hpq
    apply hd hpS hqS
    simp only [shape, hxp, hxq]
    simp only [proj] at hyw hyz
    rw [hyw, hyz]
  · rintro ⟨hyz, hzy⟩
    apply hpq
    apply hd hpS hqS
    simp only [shape, hxp, hxq]
    simp only [proj] at hyz hzy
    rw [hyz, hzy]
    exact congrArg (fun u : Multiset ℕ => 1 ::ₘ u)
      (Multiset.cons_swap q.z.len q.y.len 0)

theorem layer_target {n i m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hi : i < n) (hd : Unequal S)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hc : (layer S i).card = m)
    (hx : ∀ p ∈ layer S i, p.x.len = 1) :
    2*n+w ≤ ∑ p ∈ layer S i, cost p := by
  have hinj := proj_injOn_layer (i := i) ht
  have hcard : ((layer S i).image proj).card = m := by
    rw [card_image_iff.mpr hinj, hc]
  have hwall := hw.2 ((layer S i).image proj) (layer_tiling ht hi)
    (layer_shapes hd hx) hcard
  unfold RectangleDoubling.wall at hwall
  rw [sum_image hinj] at hwall
  simp only [RectangleDoubling.square, proj] at hwall
  simp only [cost]
  omega

end CuboidDoubling

/-!
# A split square layer contributes at least n internal wall units
-/
namespace CuboidDoubling
open Finset FaultFree

private theorem y_sum_image {n i : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ r ∈ (layer S i).image proj, r.w) = ∑ p ∈ layer S i, p.y.len := by
  rw [sum_image (proj_injOn_layer (i := i) ht)]
  rfl

private theorem z_sum_image {n i : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ r ∈ (layer S i).image proj, r.h) = ∑ p ∈ layer S i, p.z.len := by
  rw [sum_image (proj_injOn_layer (i := i) ht)]
  rfl

theorem layer_cost {n i : ℕ} {S : Finset Box} (ht : Tiling n S) (hi : i < n) :
    2*n ≤ ∑ p ∈ layer S i, cost p := by
  have hp := layer_tiling ht hi
  have hy := hp.width_one (by omega)
  have hz := hp.height_one (by omega)
  rw [y_sum_image ht] at hy
  rw [z_sum_image ht] at hz
  unfold cost
  rw [sum_add_distrib]
  omega

theorem layer_extra {n i : ℕ} {S : Finset Box} (ht : Tiling n S) (hi : i < n)
    (hnw : ¬ Whole n S i) : 3*n ≤ ∑ p ∈ layer S i, cost p := by
  have hp := layer_tiling ht hi
  have hn : 0 < n := by omega
  have honeY := hp.width_one hn
  have honeZ := hp.height_one hn
  rw [y_sum_image ht] at honeY
  rw [z_sum_image ht] at honeZ
  by_cases hy : ∀ p ∈ layer S i, ¬ p.y.spans n
  · have hshort : ∀ r ∈ (layer S i).image proj, r.w < n := by
      intro r hr
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hr
      have hg := ht.1 p (mem_filter.mp hp').1
      have hh := (Segment.short hg.2.1 (hy p hp')).1
      simp only [proj]
      omega
    have htwo := hp.height_two hn hshort
    rw [z_sum_image ht] at htwo
    unfold cost
    rw [sum_add_distrib]
    omega
  · push Not at hy
    obtain ⟨a,ha,hay⟩ := hy
    have hz : ∀ p ∈ layer S i, ¬ p.z.spans n := by
      intro p hp' hpz
      apply hnw
      have heq : a = p := by
        by_contra hne
        have ha' := mem_filter.mp ha
        have hp'' := mem_filter.mp hp'
        have hag := ht.1 a ha'.1
        have hpg := ht.1 p hp''.1
        have hva : (i,p.y.lo,a.z.lo) ∈ a.cells := by
          simp only [FaultFree.mem_cells]
          simp only [Segment.cells,mem_Ico] at ha'
          unfold Box.good Segment.good at hag hpg
          unfold Segment.spans at hay
          omega
        have hvp : (i,p.y.lo,a.z.lo) ∈ p.cells := by
          simp only [FaultFree.mem_cells]
          simp only [Segment.cells,mem_Ico] at hp''
          unfold Box.good Segment.good at hag hpg
          unfold Segment.spans at hpz
          omega
        exact disjoint_left.mp (ht.2.1 ha'.1 hp''.1 hne) hva hvp
      subst p
      exact ⟨a,ha,⟨hay,hpz⟩⟩
    have hshort : ∀ r ∈ (layer S i).image proj, r.h < n := by
      intro r hr
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hr
      have hg := ht.1 p (mem_filter.mp hp').1
      have hh := (Segment.short hg.2.2 (hz p hp')).1
      simp only [proj]
      omega
    have htwo := hp.width_two hn hshort
    rw [y_sum_image ht] at htwo
    unfold cost
    rw [sum_add_distrib]
    omega

end CuboidDoubling

/-! # Extruding an unequal square tiling into a cubical slab -/
namespace CuboidDoubling
open Finset FaultFree

def slab (r : RectangleDoubling.Rect) : Box :=
  ⟨⟨0,1⟩,⟨r.x,r.x+r.w⟩,⟨r.y,r.y+r.h⟩⟩

def block (n : ℕ) : Box := ⟨⟨1,n⟩,⟨0,n⟩,⟨0,n⟩⟩

@[simp] theorem proj_slab (r : RectangleDoubling.Rect) : proj (slab r) = r := by
  simp [proj,slab,Segment.len]

theorem slab_injective : Function.Injective slab := by
  intro r s h
  simpa only [proj_slab] using congrArg proj h

@[simp] theorem mem_slab (r : RectangleDoubling.Rect) (c : Cell) :
    c ∈ (slab r).cells ↔ c.1=0 ∧ (c.2.1,c.2.2) ∈ r.cells := by
  simp only [FaultFree.mem_cells,RectangleDoubling.Rect.mem_cells,slab]
  omega

@[simp] theorem shape_slab (r : RectangleDoubling.Rect) :
    shape (slab r) = 1 ::ₘ r.w ::ₘ r.h ::ₘ 0 := by
  simp [shape,slab,Segment.len]

theorem extrude {n m w : ℕ} (hn : 3 ≤ n)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) :
    ∃ S : Finset Box, Tiling n S ∧ Unequal S ∧ S.card = m+1 ∧
      (∑ p ∈ S, p.semi) = 4*n*n+w := by
  obtain ⟨R,hR,hD,hcard,hwall⟩ := hw.1
  let S := insert (block n) (R.image slab)
  have hblock : block n ∉ R.image slab := by
    rintro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    have := congrArg (fun p : Box => p.x.lo) he
    simp only [block,slab] at this
    omega
  have htile : Tiling n S := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      simp only [S,mem_insert,mem_image] at hp
      rcases hp with rfl|⟨r,hr,rfl⟩
      · simp only [block,Box.good,Segment.good]
        omega
      · have hg := hR.1.1 r hr
        simp only [RectangleDoubling.Rect.positive,RectangleDoubling.Rect.fits,
          RectangleDoubling.square] at hg
        simp only [slab,Box.good,Segment.good]
        omega
    · intro p hp q hq hpq
      simp only [Finset.mem_coe,S,mem_insert,mem_image] at hp hq
      rcases hp with rfl|⟨r,hr,rfl⟩ <;> rcases hq with rfl|⟨s,hs,rfl⟩
      · exact False.elim (hpq rfl)
      · apply disjoint_left.mpr
        intro c hc hs
        simp only [FaultFree.mem_cells,block] at hc
        have hsx := (mem_slab s c).mp hs
        omega
      · apply disjoint_left.mpr
        intro c hr hc
        simp only [FaultFree.mem_cells,block] at hc
        have hrx := (mem_slab r c).mp hr
        omega
      · apply disjoint_left.mpr
        intro c hc hd
        exact disjoint_left.mp (hR.1.2 hr hs (fun he => hpq (congrArg slab he)))
          ((mem_slab r c).mp hc).2 ((mem_slab s c).mp hd).2
    · ext c
      constructor
      · intro hc
        obtain ⟨p,hp,hcp⟩ := mem_biUnion.mp hc
        simp only [S,mem_insert,mem_image] at hp
        rcases hp with rfl|⟨r,hr,rfl⟩
        · simp only [FaultFree.mem_cells,block,cube] at hcp ⊢
          omega
        · have hfit := (hR.1.1 r hr).2
          have hyz := RectangleDoubling.Rect.cells_subset hfit ((mem_slab r c).mp hcp).2
          simp only [RectangleDoubling.Rect.mem_cells,RectangleDoubling.square] at hyz
          simp only [FaultFree.mem_cells,cube]
          have hx := (mem_slab r c).mp hcp |>.1
          omega
      · intro hc
        simp only [FaultFree.mem_cells,cube] at hc
        by_cases hx : c.1=0
        · have hyz : (c.2.1,c.2.2) ∈ (RectangleDoubling.square n).cells := by
            simp only [RectangleDoubling.Rect.mem_cells,RectangleDoubling.square]
            omega
          obtain ⟨r,hr,hyr⟩ := hR.cover hyz
          refine mem_biUnion.mpr ⟨slab r,?_,?_⟩
          · simp only [S,mem_insert,mem_image]
            exact Or.inr ⟨r,hr,rfl⟩
          · exact (mem_slab r c).mpr ⟨hx,hyr⟩
        · exact mem_biUnion.mpr ⟨block n,by simp [S],by
            simp only [FaultFree.mem_cells,block]
            omega⟩
  have hunequal : Unequal S := by
    intro p hp q hq he
    simp only [Finset.mem_coe,S,mem_insert,mem_image] at hp hq
    rcases hp with rfl|⟨r,hr,rfl⟩ <;> rcases hq with rfl|⟨s,hs,rfl⟩
    · rfl
    · exfalso
      have hone : 1 ∈ shape (slab s) := by simp
      have hnot : 1 ∉ shape (block n) := by
        simp [shape,block,Segment.len]
        omega
      exact hnot (by rw [he]; exact hone)
    · exfalso
      have hone : 1 ∈ shape (slab r) := by simp
      have hnot : 1 ∉ shape (block n) := by
        simp [shape,block,Segment.len]
        omega
      exact hnot (by rw [← he]; exact hone)
    · by_contra hpq
      have hrs : r ≠ s := fun he => hpq (congrArg slab he)
      have hd := hD r hr s hs hrs
      rw [shape_slab,shape_slab] at he
      have hpairs : r.w ::ₘ r.h ::ₘ 0 = s.w ::ₘ s.h ::ₘ 0 :=
        (Multiset.cons_inj_right 1).mp he
      have hm : r.w=s.w ∨ r.w=s.h := by
        have : r.w ∈ s.w ::ₘ s.h ::ₘ 0 := by rw [← hpairs]; simp
        simpa using this
      have hsum := congrArg Multiset.sum hpairs
      simp at hsum
      rcases hm with hm|hm
      · exact hd.1 ⟨hm,by omega⟩
      · exact hd.2 ⟨hm,by omega⟩
  have hcardS : S.card=m+1 := by
    simp only [S,card_insert_of_notMem hblock,card_image_of_injective R slab_injective,hcard]
  have harea : (∑ r ∈ R, r.w*r.h) = n*n := by
    simpa [RectangleDoubling.square] using hR.area
  have hcost : (∑ r ∈ R, (r.w+r.h)) = 2*n+w := by
    simp only [RectangleDoubling.wall,RectangleDoubling.square] at hwall
    omega
  have hsum : (∑ p ∈ S, p.semi) = 4*n*n+w := by
    dsimp only [S]
    rw [sum_insert hblock,sum_image (fun _ _ _ _ h => slab_injective h)]
    have hslab : ∀ r : RectangleDoubling.Rect,
        (slab r).semi = r.w*r.h+(r.w+r.h) := by
      intro r
      simp [Box.semi,slab,Segment.len]
      ring
    simp_rw [hslab]
    rw [sum_add_distrib,harea,hcost]
    simp [Box.semi,block,Segment.len]
    have hn1 : n-1+1=n := by omega
    nlinarith
  exact ⟨S,htile,hunequal,hcardS,hsum⟩

end CuboidDoubling

#print axioms CuboidDoubling.extrude

/-!
# A transfer theorem below the two-layer threshold

If the optimal square wall is at most twice the side length, a cube
minimizer is obtained by extruding it into a unit layer. We require
neither a particular number of pieces relative to n nor a catalogue of
cubical slicing patterns.
-/
namespace CuboidDoubling
open Finset FaultFree

def gain (n : ℕ) (S : Finset Box) (i : ℕ) : ℕ := transverse S i - 2*n

theorem sum_formula {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ p ∈ S, p.semi) = axial S + (2*(n*n) + ∑ i ∈ range n, gain n S i) := by
  have h : (∑ i ∈ range n, transverse S i) =
      ∑ i ∈ range n, (2*n + gain n S i) := by
    apply sum_congr rfl
    intro i hi
    exact (Nat.add_sub_of_le (layer_cost ht (mem_range.mp hi))).symm
  rw [decompose ht,h,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  ring

theorem fault_lower {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hsmall : w ≤ 2*n) (hf : XFault n S) :
    4*n*n+w ≤ ∑ p ∈ S, p.semi := by
  have ha : ∀ i, i < n → axial (layer S i) = n*n := fun _ hi => layer_area ht hi
  have hl := axial_fault ha hf
  rw [sum_formula ht, Nat.mul_assoc 4]
  by_cases hc : axial S < 3*(n*n)
  · suffices w ≤ ∑ i ∈ range n, gain n S i by omega
    rcases split_or_thin ht (by omega) hm hs ha hc with ⟨i,hi,j,hj,hne,hwi,hwj⟩ |
      ⟨i,hi,hcard,hx⟩
    · have he : ∀ l, l < n → ¬ Whole n S l → n ≤ gain n S l := by
        intro l hln h
        have h3 : 3*n ≤ transverse S l := layer_extra ht hln h
        unfold gain
        omega
      have hsub : ({i,j} : Finset ℕ) ⊆ range n := by
        intro l hl'
        simp only [mem_insert,mem_singleton] at hl'
        rcases hl' with rfl|rfl <;> exact mem_range.mpr (by omega)
      have hsum : (∑ l ∈ ({i,j} : Finset ℕ), gain n S l) ≤
          ∑ l ∈ range n, gain n S l := sum_le_sum_of_subset hsub
      simp [hne] at hsum
      have h1 := he i hi hwi
      have h2 := he j hj hwj
      omega
    · have hx' : 2*n+w ≤ transverse S i := layer_target ht hi hd hw hcard hx
      have hi' : w ≤ gain n S i := by unfold gain; omega
      exact hi'.trans (single_le_sum (f := gain n S) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
  · have hsq : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    omega

theorem transfer_lower {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hsmall : w ≤ 2*n) :
    4*n*n+w ≤ ∑ p ∈ S, p.semi := by
  by_cases h : Free n S
  · have hff := ht.interface_lower hn h (by omega)
    unfold interfaceArea at hff
    have hsq : 3*n ≤ n*n := Nat.mul_le_mul_right n hn
    rw [Nat.mul_assoc 2,Nat.mul_assoc 3] at hff
    rw [Nat.mul_assoc 4]
    omega
  unfold Free at h
  obtain ⟨i,h⟩ := not_forall.mp h
  by_cases h0 : 0 < i
  · by_cases hi : i < n
    · by_cases hx : ∃ p ∈ S, p.x.lo < i ∧ i < p.x.hi
      · by_cases hy : ∃ p ∈ S, p.y.lo < i ∧ i < p.y.hi
        · have hf : XFault n ((S.image Box.rot).image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
            exact h fun _ _ => ⟨hx,hy,r,hr,hp'⟩
          simpa only [sum_semi_rot] using fault_lower ht.rot.rot hd.rot.rot
            (by rw [card_rot,card_rot,hs]) hn hm hw hsmall hf
        · have hf : XFault n (S.image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact hy ⟨q,hq,hp'⟩
          simpa only [sum_semi_rot] using fault_lower ht.rot hd.rot
            (by rw [card_rot,hs]) hn hm hw hsmall hf
      · exact fault_lower ht hd hs hn hm hw hsmall ⟨i,h0,hi,hx⟩
    · exact (h (fun _ hi' => (hi hi').elim)).elim
  · exact (h (fun h0' => (h0 h0').elim)).elim

def CellMinimum (n k v : ℕ) : Prop :=
  (∃ S : Finset Box, Tiling n S ∧ Unequal S ∧ S.card = k ∧
    (∑ p ∈ S, p.semi) = v) ∧
  ∀ S : Finset Box, Tiling n S → Unequal S → S.card = k →
    v ≤ ∑ p ∈ S, p.semi

theorem transfer {n m w : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hsmall : w ≤ 2*n) :
    CellMinimum n (m+1) (4*n*n+w) :=
  ⟨extrude hn hw, fun _ ht hd hs => transfer_lower ht hd hs hn hm hw hsmall⟩

end CuboidDoubling
#print axioms CuboidDoubling.transfer

/-!
# Sum of surface areas for closed cuboids

A shape is the multiset of the three side lengths, so permutations
preserve the shape and dimensions with multiplicity are retained.
All boxes are axis-aligned and have positive integer side lengths.
Their origins are real. No restriction is imposed on fault planes.
-/
namespace CuboidDoubling
open Finset FaultFree
open scoped Classical
noncomputable section

def dimensions (p : Brick) : Multiset ℕ := p.w ::ₘ p.h ::ₘ p.d ::ₘ 0

def Distinct (P : Finset Brick) : Prop := Set.InjOn dimensions (P : Set Brick)

def surface (P : Finset Brick) : ℕ := 2 * ∑ p ∈ P, p.semi

def SurfaceMinimum (n k value : ℕ) : Prop :=
  (∃ P : Finset Brick, ClosedTiling n P ∧ Distinct P ∧ P.card = k ∧ surface P = value) ∧
  ∀ P : Finset Brick, ClosedTiling n P → Distinct P → P.card = k → value ≤ surface P

theorem place_shape {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Distinct (S.image Box.place) ↔ Unequal S := by
  constructor
  · intro hd p hp q hq he
    apply ht.place_injOn hp hq
    exact hd (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) he
  · intro hd p hp q hq he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    exact congrArg Box.place (hd ha hb he)

theorem place_surface {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    surface (S.image Box.place) = 2 * ∑ p ∈ S, p.semi := by
  rw [surface,sum_image ht.place_injOn]
  rfl

theorem surface_of_cell {n k v : ℕ} (hn : 0 < n) (h : CellMinimum n k v) :
    SurfaceMinimum n k (2*v) := by
  constructor
  · obtain ⟨S,ht,hd,hc,he⟩ := h.1
    exact ⟨S.image Box.place,(closed_iff_cell hn).mpr ⟨S,ht,rfl⟩,
      (place_shape ht).mpr hd,(card_image_iff.mpr ht.place_injOn).trans hc,
      by rw [place_surface ht,he]⟩
  · intro P ht hd hc
    obtain ⟨S,hs,rfl⟩ := (closed_iff_cell hn).mp ht
    rw [card_image_iff.mpr hs.place_injOn] at hc
    rw [place_surface hs]
    exact Nat.mul_le_mul_left 2 (h.2 S hs ((place_shape hs).mp hd) hc)

theorem surface_transfer {n m w : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hsmall : w ≤ 2*n) :
    SurfaceMinimum n (m+1) (8*n*n+2*w) := by
  rw [show 8*n*n+2*w = 2*(4*n*n+w) by ring]
  exact surface_of_cell (by omega) (transfer hn hm hw hsmall)

theorem surface_of_doubling {n m : ℕ} (hm : 4 ≤ m) (hs : 2*m ≤ n+4)
    (hw : RectangleDoubling.MinimumWall n m ((n : ℤ)+2*m-4)) :
    SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-8) := by
  have hn : 3 ≤ n := by omega
  have he : ((n+2*m-4 : ℕ) : ℤ) = (n : ℤ)+2*m-4 := by omega
  rw [← he] at hw
  have h := surface_transfer hn (by omega : 2 ≤ m) hw (by omega)
  rw [show 8*n*n+2*n+4*m-8 = 8*n*n+2*(n+2*m-4) by omega]
  exact h

/-- All feasible middle-regime parameters in the rectangle doubling law.
The excluded pair has no four-rectangle tiling of distinct shapes. -/
theorem cuboid_doubling (n m : ℕ) (hm : 4 ≤ m)
    (hlo : (m-2)*(m-1) ≤ 2*n) (hhi : 2*n < (m-1)*m) (he : ¬(n=3 ∧ m=4)) :
    SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-8) := by
  apply surface_of_doubling hm _ (RectangleDoubling.rectangle_doubling n m hm hlo hhi he)
  by_cases h5 : 5 ≤ m
  · let j := m-5
    have hj : m=j+5 := by unfold j; omega
    have ha : (j+3)*(j+4) ≤ 2*n := by simpa [hj] using hlo
    nlinarith
  · have h4 : m=4 := by omega
    subst m
    omega

/-- The extended range begins two units above the preceding triangular number. -/
theorem cuboid_extended (n m : ℕ) (hm : 6 ≤ m)
    (hlo : (m-3)*(m-2)+4 ≤ 2*n) (hhi : 2*n < (m-1)*m) :
    SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-8) := by
  have hw := RectangleDoubling.doubling_extended n m hm hlo hhi
  refine surface_of_doubling (by omega) ?_ hw
  let j := m-5
  have hj : m=j+5 := by unfold j; omega
  have hk : 1 ≤ j := by unfold j; omega
  have ha : (j+2)*(j+3)+4 ≤ 2*n := by simpa [hj] using hlo
  nlinarith

end
end CuboidDoubling

#print axioms CuboidDoubling.surface_transfer
#print axioms CuboidDoubling.cuboid_doubling
#print axioms CuboidDoubling.cuboid_extended
