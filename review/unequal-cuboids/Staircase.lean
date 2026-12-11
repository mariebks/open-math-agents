import RectangleDoubling
import CuboidDoubling

/-!
# The next step below the rectangle doubling range

A proposed solution for an infinite family in question (2) of §9,
Diego Lago Gómez, arXiv:2607.15894v1. For each m ≥ 7 we determine
the minimum over the entire interval from T_{m-4}+4 through T_{m-3}+1. The statements cover both the square
and the corresponding closed-cuboid problem. See next_step below.

Prepared by GitHub user mariebks with Codex assistance.
-/

/-!
# Removing any full-height column

Slide every tile to the right of the column left by its width. The
resulting packing has precisely the complementary area and all shapes
of the surviving tiles are unchanged. This works at interior columns too.
-/
namespace RectangleDoubling.Stair
open Finset

def compress (c r : Rect) : Rect :=
  ⟨if r.x < c.x then r.x else r.x-c.w, r.y, r.w, r.h⟩

def shorter (B c : Rect) : Rect := ⟨B.x,B.y,B.w-c.w,B.h⟩

def rest (S : Finset Rect) (c : Rect) := (S.erase c).image (compress c)

theorem compress_inj {S : Finset Rect} (hd : DifferentShapes S) (c : Rect) :
    Set.InjOn (compress c) (S.erase c : Set Rect) := by
  intro r hr s hs he
  by_contra hn
  have hw := congrArg Rect.w he
  have hh := congrArg Rect.h he
  exact (hd r (mem_erase.mp hr).2 s (mem_erase.mp hs).2 hn).1 ⟨hw,hh⟩

theorem rest_shapes {S : Finset Rect} (hd : DifferentShapes S) (c : Rect) :
    DifferentShapes (rest S c) := by
  intro r hr s hs hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
  exact hd a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
    (fun h => hn (congrArg (compress c) h))

theorem rest_card {S : Finset Rect} {c : Rect} (hd : DifferentShapes S) (hc : c ∈ S) :
    (rest S c).card + 1 = S.card := by
  rw [rest, card_image_iff.mpr (compress_inj hd c),card_erase_add_one hc]

theorem sides {B : Rect} {S : Finset Rect} (hp : Packing B S)
    {c r : Rect} (hc : c ∈ S) (hf : c.h = B.h) (hr : r ∈ S.erase c) :
    r.x+r.w ≤ c.x ∨ c.x+c.w ≤ r.x := by
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  obtain ⟨hpr,hfr⟩ := hp.1 r hr
  obtain ⟨hpc,hfc⟩ := hp.1 c hc
  have hs := Rect.separation hpr hpc (hp.2 hr hc hne)
  unfold Rect.positive at hpr hpc
  unfold Rect.fits at hfr hfc
  omega

theorem rest_pack {B : Rect} {S : Finset Rect} (hp : Packing B S)
    {c : Rect} (hc : c ∈ S) (hf : c.h = B.h) :
    Packing (shorter B c) (rest S c) := by
  constructor
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨hpa,hfa⟩ := hp.1 a (mem_erase.mp ha).2
    obtain ⟨hpc,hfc⟩ := hp.1 c hc
    have hs := sides hp hc hf ha
    refine ⟨hpa,?_⟩
    unfold Rect.positive at hpa hpc
    simp only [Rect.fits,shorter,compress] at hfa hfc ⊢
    split <;> omega
  · intro r hr s hs hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    have has := sides hp hc hf ha
    have hbs := sides hp hc hf hb
    have hpa := (hp.1 a (mem_erase.mp ha).2).1
    have hpb := (hp.1 b (mem_erase.mp hb).2).1
    have hpc := (hp.1 c hc).1
    have hsep := Rect.separation hpa hpb (hp.2 (mem_erase.mp ha).2 (mem_erase.mp hb).2
      (fun h => hn (congrArg (compress c) h)))
    refine disjoint_left.mpr ?_
    intro v h1 h2
    unfold Rect.positive at hpa hpb hpc
    simp only [Rect.mem_cells,compress] at h1 h2
    split_ifs at h1 h2 <;> omega

theorem rest_area {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) {c : Rect} (hc : c ∈ S) (hf : c.h = B.h) :
    (∑ r ∈ rest S c, r.w*r.h) = (shorter B c).w*(shorter B c).h := by
  have hs := sum_erase_add S (fun r => r.w*r.h) hc
  rw [ht.area,hf] at hs
  have hfc := (ht.1.1 c hc).2
  unfold Rect.fits at hfc
  rw [rest,sum_image (compress_inj hd c)]
  simp only [compress,shorter]
  rw [Nat.sub_mul]
  omega

theorem rest_wall {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) {c : Rect} (hc : c ∈ S) (hf : c.h = B.h) :
    wall B S = B.h + wall (shorter B c) (rest S c) := by
  have hs := sum_erase_add S (fun r => r.w+r.h) hc
  rw [hf] at hs
  have hfc := (ht.1.1 c hc).2
  unfold Rect.fits at hfc
  unfold wall
  rw [rest,sum_image (compress_inj hd c)]
  simp only [compress,shorter]
  omega

end RectangleDoubling.Stair

/-!
# A strict wall bound in strips of height at least three
-/
namespace RectangleDoubling.Stair
open Finset

private theorem short_side {B : Rect} {S : Finset Rect} (hp : Packing B S)
    (hd : DifferentShapes S)
    (hb : B.w ≤ 1) (hk : 5 ≤ S.card) :
    2*((S.card : ℤ)+1)-1 ≤ B.h + wall B S := by
  have hw : ∀ r ∈ S, r.w = 1 := by
    intro r hr
    have hf := (hp.1 r hr).2
    have hpos := (hp.1 r hr).1.1
    unfold Rect.fits at hf
    omega
  have hi : Set.InjOn Rect.h (S : Set Rect) := by
    intro r hr s hs he
    by_contra hn
    exact (hd r hr s hs hn).1 ⟨(hw r hr).trans (hw s hs).symm,he⟩
  have hc := card_image_iff.mpr hi
  have hsum := distinct_positive_sum (S.image Rect.h) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (hp.1 r hr).1.2)
  rw [hc,sum_image hi] at hsum
  have h1 : (∑ r ∈ S, r.w) = S.card := by
    calc
      _ = ∑ _r ∈ S, (1 : ℕ) := sum_congr rfl hw
      _ = _ := by simp
  have h2 : 3*S.card ≤ ∑ r ∈ S, r.h := by
    have := Nat.mul_le_mul_left S.card (show 6 ≤ S.card+1 by omega)
    omega
  unfold wall
  rw [sum_add_distrib,h1]
  omega

theorem thick {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hh : 3 ≤ B.h) (hq : 6 ≤ S.card) (hn : 2*S.card ≤ B.w+2) :
    2*(S.card:ℤ)-1 ≤ wall B S := by
  by_cases hc : ∃ c ∈ S, c.h = B.h
  · obtain ⟨c,hc,hf⟩ := hc
    have hp := rest_pack ht.1 hc hf
    have hu := rest_shapes hd c
    have ha := rest_area ht hd hc hf
    have hk := rest_card hd hc
    have he : (shorter B c).h = B.h := rfl
    rw [rest_wall ht hd hc hf]
    by_cases hl : 2 ≤ (shorter B c).w
    · have hlb := erosion_lower hp hl (by omega) ha hu.unit_count
      omega
    · have hlb := short_side hp hu (by omega) (by omega)
      omega
  · have hsmall : ∀ r ∈ S, r.h < B.h := by
      intro r hr
      have hf := (ht.1.1 r hr).2
      have hne : r.h ≠ B.h := fun h => hc ⟨r,hr,h⟩
      unfold Rect.fits at hf
      omega
    have hw := ht.1.width_lower 2 (fun _ hx => ht.column_two (by omega) hsmall hx)
    have ht' := ht.transpose
    have hh' := ht'.1.width_lower 1 (fun _ hx =>
      ht'.column_one (by change 0 < B.w; omega) hx)
    rw [sum_image (fun _ _ _ _ he => Rect.transpose_injective he)] at hh'
    simp only [Rect.transpose,one_mul] at hh'
    by_contra hbad
    unfold wall at hbad
    rw [sum_add_distrib] at hbad
    have he : (∑ r ∈ S, r.h) = B.h := by omega
    have hall : ∀ r ∈ S, r.w = B.w := by
      intro r hr
      by_contra hne
      have hfit := (ht.1.1 r hr).2
      unfold Rect.fits at hfit
      have hlt : (∑ a ∈ S, a.w*a.h) < ∑ a ∈ S, B.w*a.h := by
        apply sum_lt_sum
        · intro a ha
          have hf := (ht.1.1 a ha).2
          unfold Rect.fits at hf
          exact Nat.mul_le_mul_right _ (by omega)
        · exact ⟨r,hr,Nat.mul_lt_mul_of_pos_right (by omega) (ht.1.1 r hr).1.2⟩
      rw [ht.area,← mul_sum,he] at hlt
      exact (lt_irrefl _ hlt)
    have hw' : (∑ r ∈ S, r.w) = S.card * B.w := by
      rw [sum_congr rfl hall,sum_const,smul_eq_mul]
    have hb := Nat.mul_le_mul_right B.w hq
    omega

end RectangleDoubling.Stair
#print axioms RectangleDoubling.Stair.thick

/-!
# The two-row stair bound

In a rectangle of height two every tile has height one or two.  The wall
hypothesis limits the number of height-one tiles, while unequal shapes force
distinct positive widths within each height class.
-/
namespace RectangleDoubling.Stair
open Finset

theorem two_rows {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hh : B.h = 2) (hq : 6 ≤ S.card)
    (hw : wall B S ≤ 2*(S.card : ℤ)-2) :
    (S.card-2)*(S.card-1)+4 ≤ 2*B.w := by
  let F := S.filter fun r => r.h = 2
  let T := S.filter fun r => r.h = 1
  have hheight : ∀ r ∈ S, r.h = 1 ∨ r.h = 2 := by
    intro r hr
    have hp := ht.1.1 r hr
    simp only [Rect.positive, Rect.fits] at hp
    omega
  have hFS : F ⊆ S := by
    intro r hr
    exact (mem_filter.mp hr).1
  have hTS : T ⊆ S := by
    intro r hr
    exact (mem_filter.mp hr).1
  have hFheight : ∀ r ∈ F, r.h = 2 := by
    intro r hr
    exact (mem_filter.mp hr).2
  have hTheight : ∀ r ∈ T, r.h = 1 := by
    intro r hr
    exact (mem_filter.mp hr).2
  have hdis : Disjoint F T := by
    apply disjoint_left.mpr
    intro r hr hs
    have h2 := hFheight r hr
    have h1 := hTheight r hs
    omega
  have hcover : F ∪ T = S := by
    ext r
    simp only [mem_union, F, T, mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      exact (hheight r hr).elim (fun h => Or.inr ⟨hr,h⟩)
        (fun h => Or.inl ⟨hr,h⟩)
  have hcard : F.card + T.card = S.card := by
    rw [← card_union_of_disjoint hdis, hcover]

  have hFinj : Set.InjOn Rect.w (F : Set Rect) := by
    intro r hr s hs he
    by_contra hne
    exact (hd r (hFS hr) s (hFS hs) hne).1
      ⟨he,(hFheight r hr).trans (hFheight s hs).symm⟩
  have hTinj : Set.InjOn Rect.w (T : Set Rect) := by
    intro r hr s hs he
    by_contra hne
    exact (hd r (hTS hr) s (hTS hs) hne).1
      ⟨he,(hTheight r hr).trans (hTheight s hs).symm⟩
  have hFpos : ∀ x ∈ F.image Rect.w, 0 < x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (ht.1.1 r (hFS hr)).1.1
  have hTpos : ∀ x ∈ T.image Rect.w, 0 < x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (ht.1.1 r (hTS hr)).1.1
  have hFbound : F.card*(F.card+1) ≤ 2*∑ r ∈ F, r.w := by
    have h := distinct_positive_sum (F.image Rect.w) hFpos
    rw [card_image_iff.mpr hFinj, sum_image hFinj] at h
    exact h
  have hTbound : T.card*(T.card+1) ≤ 2*∑ r ∈ T, r.w := by
    have h := distinct_positive_sum (T.image Rect.w) hTpos
    rw [card_image_iff.mpr hTinj, sum_image hTinj] at h
    exact h

  have hsplit (g : Rect → ℕ) :
      (∑ r ∈ S, g r) = (∑ r ∈ F, g r) + ∑ r ∈ T, g r := by
    rw [← sum_union hdis, hcover]
  have hFarea : (∑ r ∈ F, r.w*r.h) = 2*∑ r ∈ F, r.w := by
    calc
      _ = ∑ r ∈ F, 2*r.w := by
        apply sum_congr rfl
        intro r hr
        rw [hFheight r hr]
        omega
      _ = _ := by rw [mul_sum]
  have hTarea : (∑ r ∈ T, r.w*r.h) = ∑ r ∈ T, r.w := by
    apply sum_congr rfl
    intro r hr
    rw [hTheight r hr, mul_one]
  have harea : 2*(∑ r ∈ F, r.w) + (∑ r ∈ T, r.w) = 2*B.w := by
    have ha := ht.area
    rw [hsplit (fun r => r.w*r.h), hFarea, hTarea, hh] at ha
    omega

  have hFcost : (∑ r ∈ F, (r.w+r.h)) =
      (∑ r ∈ F, r.w) + 2*F.card := by
    rw [sum_add_distrib]
    have he : (∑ r ∈ F, r.h) = ∑ _r ∈ F, (2 : ℕ) := by
      apply sum_congr rfl
      intro r hr
      exact hFheight r hr
    rw [he]
    simp [mul_comm]
  have hTcost : (∑ r ∈ T, (r.w+r.h)) =
      (∑ r ∈ T, r.w) + T.card := by
    rw [sum_add_distrib]
    have he : (∑ r ∈ T, r.h) = ∑ _r ∈ T, (1 : ℕ) := by
      apply sum_congr rfl
      intro r hr
      exact hTheight r hr
    rw [he]
    simp
  have hcost : (∑ r ∈ S, (r.w+r.h)) =
      (∑ r ∈ F, r.w) + (∑ r ∈ T, r.w) +
        2*F.card + T.card := by
    rw [hsplit (fun r => r.w+r.h), hFcost, hTcost]
    omega
  have hsingle : (∑ r ∈ T, r.w) ≤ 2*T.card := by
    unfold wall at hw
    rw [hcost, hh, ← hcard] at hw
    omega
  have htcard : T.card ≤ 3 := by
    by_contra h
    have h5 : 5*T.card ≤ T.card*(T.card+1) := by
      calc
        5*T.card ≤ (T.card+1)*T.card :=
          Nat.mul_le_mul_right T.card (by omega)
        _ = T.card*(T.card+1) := by ring
    omega

  have hFextra (h1 : 1 ∉ F.image Rect.w) :
      (F.card+1)*(F.card+2) ≤ 2*(1+∑ r ∈ F, r.w) := by
    have h := distinct_positive_sum (insert 1 (F.image Rect.w)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact hFpos x hx)
    rw [card_insert_of_notMem h1, sum_insert h1,
      card_image_iff.mpr hFinj, sum_image hFinj] at h
    exact h
  have hTinsert (h2 : 2 ∉ T.image Rect.w) :
      (T.card+1)*(T.card+2) ≤ 2*(2+∑ r ∈ T, r.w) := by
    have h := distinct_positive_sum (insert 2 (T.image Rect.w)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact hTpos x hx)
    rw [card_insert_of_notMem h2, sum_insert h2,
      card_image_iff.mpr hTinj, sum_image hTinj] at h
    exact h
  have hcross (h2 : 2 ∈ T.image Rect.w) : 1 ∉ F.image Rect.w := by
    intro h1
    obtain ⟨r,hr,hrw⟩ := mem_image.mp h2
    obtain ⟨q,hq,hqw⟩ := mem_image.mp h1
    have hne : q ≠ r := by
      intro he
      subst r
      have := hFheight q hq
      have := hTheight q hr
      omega
    exact (hd q (hFS hq) r (hTS hr) hne).2
      ⟨hqw.trans (hTheight r hr).symm,
        (hFheight q hq).trans hrw.symm⟩

  have hk2 : S.card-2+2 = S.card := Nat.sub_add_cancel (by omega)
  have hk1 : S.card-1+1 = S.card := Nat.sub_add_cancel (by omega)
  interval_cases he : T.card
  · nlinarith [hFbound]
  · nlinarith [hFbound]
  · have h4 : 4 ≤ ∑ r ∈ T, r.w := by
      omega
    nlinarith [hFbound]
  · have hsum : (∑ r ∈ T, r.w) = 6 := by
      nlinarith [hTbound]
    have h2 : 2 ∈ T.image Rect.w := by
      by_contra hm
      have hb := hTinsert hm
      nlinarith
    have hb := hFextra (hcross h2)
    nlinarith

end RectangleDoubling.Stair

/-!
# Strictness when no tile spans the square

Equality in both two-crossing projection bounds would force every tile to
touch a horizontal and a vertical side.  The resulting injection of tiles
into the four corner cells contradicts the presence of at least five tiles.
-/
namespace RectangleDoubling.Stair
open Finset

theorem no_span_strict {n : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hn : 2 ≤ n) (hm : 5 ≤ S.card)
    (hw : ∀ r ∈ S, r.w < n) (hh : ∀ r ∈ S, r.h < n) :
    2*(n : ℤ)+1 ≤ wall (square n) S := by
  by_contra hstrict
  have hws := ht.width_two (by omega) hh
  have hhs := ht.height_two (by omega) hw
  have hws' : (2*n : ℤ) ≤ ((∑ r ∈ S, r.w : ℕ) : ℤ) := by
    exact_mod_cast hws
  have hhs' : (2*n : ℤ) ≤ ((∑ r ∈ S, r.h : ℕ) : ℤ) := by
    exact_mod_cast hhs
  have hwall : wall (square n) S ≤ 2*(n : ℤ) := by omega
  simp only [wall,square,sum_add_distrib] at hwall
  have hweq : (∑ r ∈ S, r.w) = 2*n := by omega
  have hheq : (∑ r ∈ S, r.h) = 2*n := by omega

  have edge_of_width_eq : ∀ {U : Finset Rect},
      Tiling (square n) U →
      (∀ r ∈ U, r.h < n) →
      (∑ r ∈ U, r.w) = 2*n →
      ∀ r ∈ U, r.y = 0 ∨ r.y+r.h = n := by
    intro U hU hshort hsum r hr
    by_contra hedge
    have hfit := (hU.1.1 r hr).2
    have hpos := (hU.1.1 r hr).1
    simp only [Rect.fits, square] at hfit
    unfold Rect.positive at hpos
    push Not at hedge
    have hry : 0 < r.y := by omega
    have hry' : r.y+r.h < n := by omega
    have hx : r.x ∈ Ico 0 n := by
      simp only [mem_Ico]
      omega
    obtain ⟨a,ha,hpa⟩ := hU.cover (p := (r.x,0)) (by
      simp only [Rect.mem_cells, square]
      omega)
    obtain ⟨b,hb,hpb⟩ := hU.cover (p := (r.x,n-1)) (by
      simp only [Rect.mem_cells, square]
      omega)
    have hma := (Rect.mem_cells a _).mp hpa
    have hmb := (Rect.mem_cells b _).mp hpb
    have hra : r ≠ a := by
      intro he
      subst a
      omega
    have hrb : r ≠ b := by
      intro he
      subst b
      omega
    have hab : a ≠ b := by
      intro he
      subst b
      have haf := (hU.1.1 a ha).2
      simp only [Rect.fits, square] at haf
      have := hshort a ha
      omega
    have hxr : r.crossesX r.x := by
      simp only [Rect.crossesX]
      omega
    have hsub : {r,a,b} ⊆ U.filter (fun t => t.crossesX r.x) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hr,hxr⟩
      · exact mem_filter.mpr ⟨ha,hma.1,hma.2.1⟩
      · exact mem_filter.mpr ⟨hb,hmb.1,hmb.2.1⟩
    have hthree : 3 ≤ (U.filter (fun t => t.crossesX r.x)).card := by
      have hc := card_le_card hsub
      simpa [hra,hrb,hab] using hc
    have htwo : ∀ x ∈ Ico 0 n,
        2 ≤ (U.filter (fun t => t.crossesX x)).card := by
      intro x hx
      exact hU.column_two (by change 0 < n; omega) hshort (by simpa [square] using hx)
    have hrest : 2*(n-1) ≤
        ∑ x ∈ (Ico 0 n).erase r.x,
          (U.filter (fun t => t.crossesX x)).card := by
      calc
        2*(n-1) = ∑ _x ∈ (Ico 0 n).erase r.x, (2 : ℕ) := by
          rw [sum_const,smul_eq_mul,card_erase_of_mem hx,Nat.card_Ico]
          simp [Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx'
          exact htwo x (mem_of_mem_erase hx')
    have herase := sum_erase_add (Ico 0 n)
      (fun x => (U.filter (fun t => t.crossesX x)).card) hx
    have hall : 2*n+1 ≤
        ∑ x ∈ Ico 0 n, (U.filter (fun t => t.crossesX x)).card := by
      omega
    have hs := hU.1.width_sum
    simp only [square,zero_add] at hs
    omega

  have hyedge : ∀ r ∈ S, r.y = 0 ∨ r.y+r.h = n :=
    edge_of_width_eq ht hh hweq
  have htT : Tiling (square n) (S.image Rect.transpose) := by
    simpa [square,Rect.transpose] using ht.transpose
  have hhT : ∀ r ∈ S.image Rect.transpose, r.h < n := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact hw q hq
  have hsumT : (∑ r ∈ S.image Rect.transpose, r.w) = 2*n := by
    simpa using hheq
  have hxedge : ∀ r ∈ S, r.x = 0 ∨ r.x+r.w = n := by
    intro r hr
    have h := edge_of_width_eq htT hhT hsumT r.transpose
      (mem_image_of_mem Rect.transpose hr)
    simpa [Rect.transpose] using h

  let corner : Rect → ℕ × ℕ := fun r =>
    (if r.x = 0 then 0 else n-1, if r.y = 0 then 0 else n-1)
  have hcorner : ∀ r ∈ S, corner r ∈ r.cells := by
    intro r hr
    have hfit := (ht.1.1 r hr).2
    have hpos := (ht.1.1 r hr).1
    have hx := hxedge r hr
    have hy := hyedge r hr
    unfold Rect.positive at hpos
    simp only [corner, Rect.mem_cells]
    split_ifs <;> simp only [Rect.fits, square] at hfit <;> omega
  have hcinj : Set.InjOn corner (S : Set Rect) := by
    intro r hr s hs he
    by_contra hne
    have hrs := ht.1.2 hr hs hne
    have hrc := hcorner r hr
    have hsc := hcorner s hs
    rw [← he] at hsc
    exact disjoint_left.mp hrs hrc hsc
  let C : Finset (ℕ × ℕ) := ({0,n-1} : Finset ℕ) ×ˢ {0,n-1}
  have hsub : S.image corner ⊆ C := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    simp only [C, corner, mem_product, mem_insert, mem_singleton]
    constructor <;> split_ifs <;> simp
  have hC : C.card = 4 := by
    have hn1 : n-1 ≠ 0 := by omega
    simp [C, Ne.symm hn1]
  have hcard := card_le_card hsub
  rw [card_image_iff.mpr hcinj, hC] at hcard
  omega

end RectangleDoubling.Stair

namespace RectangleDoubling.Stair
open Finset

theorem interior_strict {n : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hm : 4 ≤ S.card)
    {r : Rect} (hr : r ∈ S) (hw : r.w = n)
    (hy : 0 < r.y) (he : r.y+r.h<n) :
    2*(n:ℤ)+1 ≤ wall (square n) S := by
  have hn : 0<n := by omega
  have hwidth : 3*n ≤ ∑ q∈S,q.w :=
    ht.1.width_lower 3 (fun x hx =>
      ht.column_three hr hw hy he (by simpa [square] using hx))
  have hheight : n ≤ ∑ q∈S,q.h := ht.height_one hn
  by_contra hfail
  have hwall : wall (square n) S ≤ 2*(n:ℤ) := by omega
  simp only [wall,square,sum_add_distrib] at hwall
  have hwEq : (∑ q∈S,q.w) = 3*n := by omega
  have hhEq : (∑ q∈S,q.h) = n := by omega
  have hfull : ∀ q∈S,q.w=n := by
    intro q hq
    have hfit := (ht.1.1 q hq).2
    have hpos := (ht.1.1 q hq).1.2
    simp only [Rect.fits,square] at hfit
    by_contra hne
    have hltw : q.w<n := by omega
    have hmax : ∀ t∈S,t.w*t.h≤n*t.h := by
      intro t htS
      have hf := (ht.1.1 t htS).2
      simp only [Rect.fits,square] at hf
      exact Nat.mul_le_mul_right t.h (by omega)
    have hstrict : q.w*q.h<n*q.h := Nat.mul_lt_mul_of_pos_right hltw hpos
    have hsum : (∑ t∈S,t.w*t.h) < ∑ t∈S,n*t.h :=
      sum_lt_sum hmax ⟨q,hq,hstrict⟩
    have harea := ht.area
    simp only [square] at harea
    rw [harea,← mul_sum,hhEq] at hsum
    omega
  have hsumfull : (∑ q∈S,q.w) = ∑ _q∈S,n :=
    sum_congr rfl hfull
  rw [hsumfull] at hwEq
  simp only [sum_const,smul_eq_mul] at hwEq
  have hfour : 4*n≤S.card*n := Nat.mul_le_mul_right n hm
  rw [hwEq] at hfour
  omega

end RectangleDoubling.Stair

#print axioms RectangleDoubling.Stair.interior_strict

/-!
# The first bound in the deep staircase range

A boundary-spanning rectangle leaves a rectangular remainder.  Remainders
of height at least three use `thick`; height two is excluded by `two_rows`,
and height one by the distinct-width strip estimate.  Without a boundary
spanner the usual two-crossing count is already stronger.
-/
namespace RectangleDoubling.Stair
open Finset

private theorem edge_deep {n : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S)
    (hm : 7 ≤ S.card) (hn : 2*S.card ≤ n+4)
    (hhi : 2*n < (S.card-3)*(S.card-2)+4)
    {r : Rect} (hr : r ∈ S) (hw : r.w=n)
    (he : r.y=0 ∨ r.y+r.h=n) :
    (n:ℤ)+2*S.card-3 ≤ wall (square n) S := by
  let B := remainder n r
  let U := S.erase r
  have hp : Packing B U := ht.remainder_packing hr hw he
  have ha : (∑ s ∈ U, s.w*s.h) = B.w*B.h := ht.remainder_area hr hw
  have htu : Tiling B U := hp.tiling_of_area ha
  have hc : U.card+1=S.card := by
    dsimp [U]
    exact card_erase_add_one hr
  have hq : 6 ≤ U.card := by omega
  have hpos : 0 < B.h := by
    have hu : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨s,hs⟩ := hu
    have hf := (hp.1 s hs).2
    have hh := (hp.1 s hs).1.2
    unfold Rect.fits at hf
    omega
  have hdu : DifferentShapes U := hd.subset (erase_subset r S)
  have hbw : B.w=n := rfl
  have hrem : 2*(U.card:ℤ)-1 ≤ wall B U := by
    by_cases hb : 3 ≤ B.h
    · exact thick htu hdu hb hq (by omega)
    · have hb' : B.h=1 ∨ B.h=2 := by omega
      rcases hb' with hb1 | hb2
      · have hew := strip_distinct_widths hp hdu hb1 ha
        rw [hbw] at hew
        have hu2 : U.card-2+2=U.card := Nat.sub_add_cancel (by omega)
        have hu1 : U.card-1+1=U.card := Nat.sub_add_cancel (by omega)
        have hs2 : S.card-3=U.card-2 := by omega
        have hs1 : S.card-2=U.card-1 := by omega
        rw [hs2,hs1] at hhi
        exfalso
        nlinarith
      · by_contra hl
        have hwall : wall B U ≤ 2*(U.card:ℤ)-2 := by omega
        have hrow := two_rows htu hdu hb2 hq hwall
        rw [hbw] at hrow
        have hs2 : S.card-3=U.card-2 := by omega
        have hs1 : S.card-2=U.card-1 := by omega
        rw [hs2,hs1] at hhi
        omega
  rw [ht.remainder_wall hr hw]
  change _ ≤ (n:ℤ)+wall B U
  have hc' : (U.card:ℤ)+1=S.card := by exact_mod_cast hc
  omega

private theorem full_width_deep {n : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S)
    (hm : 7 ≤ S.card) (hn : 2*S.card ≤ n+4)
    (hhi : 2*n < (S.card-3)*(S.card-2)+4)
    {r : Rect} (hr : r∈S) (hw : r.w=n) :
    (n:ℤ)+2*S.card-3 ≤ wall (square n) S := by
  by_cases he : r.y=0 ∨ r.y+r.h=n
  · exact edge_deep ht hd hm hn hhi hr hw he
  · have hf := (ht.1.1 r hr).2
    simp only [Rect.fits,square] at hf
    have hy : 0<r.y := by omega
    have hy' : r.y+r.h<n := by omega
    have hl := interior_strict ht (by omega) hr hw hy hy'
    omega

theorem deep_lower {n : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S)
    (hm : 7 ≤ S.card) (hn : 2*S.card ≤ n+4)
    (hhi : 2*n < (S.card-3)*(S.card-2)+4) :
    (n:ℤ)+2*S.card-3 ≤ wall (square n) S := by
  by_cases hx : ∃ r∈S,r.w=n
  · obtain ⟨r,hr,hw⟩ := hx
    exact full_width_deep ht hd hm hn hhi hr hw
  by_cases hy : ∃ r∈S,r.h=n
  · obtain ⟨r,hr,hh⟩ := hy
    have hT : Tiling (square n) (S.image Rect.transpose) := by
      simpa [square,Rect.transpose] using ht.transpose
    have hL := full_width_deep hT hd.transpose (by simpa using hm)
      (by simpa using hn) (by simpa using hhi)
      (mem_image_of_mem Rect.transpose hr) hh
    have hw : wall (square n) (S.image Rect.transpose)=wall (square n) S := by
      simpa [square,Rect.transpose] using wall_transpose (square n) S
    simpa [hw] using hL
  have hwidth : ∀ r∈S,r.w<n := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hh : r.w≠n := fun he => hx ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hheight : ∀ r∈S,r.h<n := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hh : r.h≠n := fun he => hy ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hstrict := no_span_strict ht (by omega) (by omega) hwidth hheight
  omega

end RectangleDoubling.Stair

namespace RectangleDoubling.Stair
open Finset

def large (n : ℕ) : Rect := ⟨0,2,n,n-2⟩
def cap (n : ℕ) : Rect := ⟨n-4,1,4,1⟩
def one (n : ℕ) : Rect := ⟨n-4,0,1,1⟩
def three (n : ℕ) : Rect := ⟨n-3,0,3,1⟩
def extras (n : ℕ) : Finset Rect := {large n,cap n,one n,three n}
def construction (n : ℕ) (ws : List ℕ) : Finset Rect := columns ws 0 ∪ extras n

theorem extras_card (n : ℕ) (hn : 7≤n) : (extras n).card=4 := by
  have h1 : n-4≠n-3 := by omega
  simp [extras,large,cap,one,three,Rect.mk.injEq,h1]

theorem extras_sum (n : ℕ) (hn : 7≤n) (f : Rect → ℕ) :
    (∑ r∈extras n,f r)=f (large n)+f (cap n)+f (one n)+f (three n) := by
  have h1 : n-4≠n-3 := by omega
  simp [extras,large,cap,one,three,Rect.mk.injEq,h1]
  omega

theorem extras_bounds (n : ℕ) (hn : 7≤n) :
    ∀ r∈extras n,r.positive ∧ r.fits (square n) := by
  intro r hr
  simp only [extras,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp only [Rect.positive,Rect.fits,square,large,cap,one,three] <;> omega

theorem extras_disjoint (n : ℕ) (hn : 7≤n) :
    (extras n : Set Rect).Pairwise (fun r s => Disjoint r.cells s.cells) := by
  intro r hr s hs hne
  simp only [Finset.mem_coe,extras,mem_insert,mem_singleton] at hr hs
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl
  all_goals try exact False.elim (hne rfl)
  all_goals
    apply disjoint_left.mpr
    intro p hp hq
    simp only [Rect.mem_cells,large,cap,one,three] at hp hq
    omega

theorem columns_extras_cells (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    ∀ r∈columns ws 0, ∀ s∈extras n, Disjoint r.cells s.cells := by
  intro r hr s hs
  have hb := columns_bounds ws 0 (fun w h => hp w h) r hr
  rw [hw] at hb
  simp only [extras,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  all_goals
    apply disjoint_left.mpr
    intro p hpr hps
    simp only [Rect.mem_cells,large,cap,one,three] at hpr hps
    omega

theorem columns_extras_disjoint (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    Disjoint (columns ws 0) (extras n) := by
  apply disjoint_left.mpr
  intro r hr hs
  have hd := columns_extras_cells n ws hn hp hw r hr r hs
  have hb := columns_bounds ws 0 (fun w h => hp w h) r hr
  have hpos : (r.x,r.y)∈r.cells := by simp only [Rect.mem_cells]; omega
  exact disjoint_left.mp hd hpos hpos

theorem construction_packing (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    Packing (square n) (construction n ws) := by
  have hpos : ∀ w∈ws,0<w := fun w h => hp w h
  constructor
  · intro r hr
    rcases mem_union.mp hr with hr|hr
    · have hb := columns_bounds ws 0 hpos r hr
      rw [hw] at hb
      simp only [Rect.positive,Rect.fits,square]
      omega
    · exact extras_bounds n hn r hr
  · intro r hr s hs hne
    rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp hs with hs|hs
    · exact columns_disjoint ws 0 hpos hr hs hne
    · exact columns_extras_cells n ws hn hp hw r hr s hs
    · exact (columns_extras_cells n ws hn hp hw s hs r hr).symm
    · exact extras_disjoint n hn hr hs hne

theorem construction_area (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    (∑ r∈construction n ws,r.w*r.h)=n*n := by
  have hpos : ∀ w∈ws,0<w := fun w h => hp w h
  unfold construction
  rw [sum_union (columns_extras_disjoint n ws hn hp hw),extras_sum n hn]
  have hc : (∑ r∈columns ws 0,r.w*r.h)=2*ws.sum := by
    calc
      _ = ∑ r∈columns ws 0,2*r.w := by
        apply sum_congr rfl
        intro r hr
        rw [(columns_bounds ws 0 hpos r hr).2.2.2.2]
        omega
      _ = _ := by rw [← mul_sum,columns_sum ws 0 hpos]
  rw [hc,hw]
  simp only [large,cap,one,three]
  have h2 : n-2+2=n := by omega
  have h4 : n-4+4=n := by omega
  nlinarith

theorem construction_tiling (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    Tiling (square n) (construction n ws) :=
  (construction_packing n ws hn hp hw).tiling_of_area
    (by simpa [square] using construction_area n ws hn hp hw)

theorem construction_card (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    (construction n ws).card=ws.length+4 := by
  rw [construction,card_union_of_disjoint (columns_extras_disjoint n ws hn hp hw),
    columns_card ws 0 (fun w h => hp w h),extras_card n hn]

theorem construction_wall (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hw : ws.sum=n-4) :
    wall (square n) (construction n ws)=(n:ℤ)+2*ws.length+5 := by
  have hpos : ∀ w∈ws,0<w := fun w h => hp w h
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
  have he := extras_sum n hn (fun r => r.w+r.h)
  have ht : (∑ r∈construction n ws,(r.w+r.h))=
      n+(n-2)+(n-4)+2*ws.length+11 := by
    unfold construction
    rw [sum_union (columns_extras_disjoint n ws hn hp hw),hc,he,hw]
    simp only [large,cap,one,three]
    omega
  simp only [wall,square]
  rw [ht]
  push_cast
  have h2 : n-2+2=n := by omega
  have h4 : n-4+4=n := by omega
  omega

theorem extras_shapes (n : ℕ) (hn : 7≤n) : DifferentShapes (extras n) := by
  intro r hr s hs hne
  simp only [extras,mem_insert,mem_singleton] at hr hs
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl
  all_goals try exact False.elim (hne rfl)
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [large,cap,one,three] at h1 h2 <;> omega

theorem columns_extras_shapes (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) :
    ∀ r∈columns ws 0, ∀ s∈extras n,
      ¬(r.w=s.w ∧ r.h=s.h) ∧ ¬(r.w=s.h ∧ r.h=s.w) := by
  intro r hr s hs
  have hb := columns_bounds ws 0 (fun w h => hp w h) r hr
  have hwp := hp r.w (columns_width_mem ws 0 hr)
  simp only [extras,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [large,cap,one,three] at h1 h2 <;> omega

theorem construction_shapes (n : ℕ) (ws : List ℕ) (hn : 7≤n)
    (hp : ∀ w∈ws,1≤w) (hu : ws.Nodup) :
    DifferentShapes (construction n ws) := by
  intro r hr s hs hne
  have hpos : ∀ w∈ws,0<w := fun w h => hp w h
  rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp hs with hs|hs
  · have hbr := columns_bounds ws 0 hpos r hr
    have hbs := columns_bounds ws 0 hpos s hs
    constructor
    · rintro ⟨he,_⟩
      exact hne (columns_width_inj ws 0 hu r hr s hs he)
    · rintro ⟨he,hh⟩
      exact hne (columns_width_inj ws 0 hu r hr s hs (by omega))
  · exact columns_extras_shapes n ws hn hp r hr s hs
  · have hc := columns_extras_shapes n ws hn hp s hs r hr
    exact ⟨fun h => hc.1 ⟨h.1.symm,h.2.symm⟩,
      fun h => hc.2 ⟨h.2.symm,h.1.symm⟩⟩
  · exact extras_shapes n hn r hr s hs hne

def ascending : ℕ → List ℕ
  | 0 => []
  | k+1 => ascending k ++ [k+1]

@[simp] theorem ascending_length (k : ℕ) : (ascending k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ascending,ih]

theorem ascending_mem (k w : ℕ) : w∈ascending k ↔ 1≤w ∧ w<k+1 := by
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

theorem ascending_sum (k : ℕ) : 2*(ascending k).sum=k*(k+1) := by
  induction k with
  | zero => simp [ascending]
  | succ k ih => simp only [ascending,List.sum_append,List.sum_cons,List.sum_nil]; nlinarith

def widths (n k : ℕ) : List ℕ := ascending k ++ [n-4-(ascending k).sum]

theorem widths_properties (n k : ℕ) (hn : (ascending k).sum+k+5≤n) :
    (widths n k).Nodup ∧ (∀ w∈widths n k,1≤w) ∧
    (widths n k).sum=n-4 ∧ (widths n k).length=k+1 := by
  have hd : k+1≤n-4-(ascending k).sum := by omega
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
    rcases hw with hw|rfl
    · exact ((ascending_mem k w).mp hw).1
    · omega
  constructor
  · simp only [widths,List.sum_append,List.sum_cons,List.sum_nil]
    omega
  · simp [widths]

theorem next_upper {n m : ℕ} (hm : 7 ≤ m)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card=m ∧
      wall (square n) S=(n:ℤ)+2*m-3 := by
  let k := m-5
  have hmk : m=k+5 := by dsimp [k]; omega
  have hk : 2≤k := by dsimp [k]; omega
  have ha := ascending_sum k
  have hw : (ascending k).sum+k+5≤n := by
    have hlo' : (k+1)*(k+2)+8≤2*n := by simpa [hmk] using hlo
    nlinarith
  have hn : 7≤n := by omega
  have hp := widths_properties n k hw
  refine ⟨construction n (widths n k),construction_tiling n (widths n k) hn hp.2.1 hp.2.2.1,
    construction_shapes n (widths n k) hn hp.2.1 hp.1,?_,?_⟩
  · rw [construction_card n (widths n k) hn hp.2.1 hp.2.2.1,hp.2.2.2,hmk]
  · rw [construction_wall n (widths n k) hn hp.2.1 hp.2.2.1,hp.2.2.2,hmk]
    push_cast
    ring

end RectangleDoubling.Stair

#print axioms RectangleDoubling.Stair.next_upper

/-!
# Strict layer cost

A layer containing at least three boxes cannot attain the non-whole lower
bound exactly.  Equality would force every box to span the direction in
which the opposite two-crossing estimate was used.
-/
namespace CuboidDoubling
open Finset FaultFree

private theorem strict_y_sum {n i : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ r ∈ (layer S i).image proj, r.w) = ∑ p ∈ layer S i, p.y.len := by
  rw [sum_image (proj_injOn_layer (i := i) ht)]
  rfl

private theorem strict_z_sum {n i : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (∑ r ∈ (layer S i).image proj, r.h) = ∑ p ∈ layer S i, p.z.len := by
  rw [sum_image (proj_injOn_layer (i := i) ht)]
  rfl

private theorem all_z_full_of_area {n i : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hi : i < n)
    (hy : (∑ p ∈ layer S i, p.y.len) = n) :
    ∀ p ∈ layer S i, p.z.len = n := by
  intro p hp
  by_contra hne
  have hmax : ∀ q ∈ layer S i, q.y.len*q.z.len ≤ q.y.len*n := by
    intro q hq
    have hg := ht.1 q (layer_sub S i hq)
    have hz : q.z.len ≤ n := by
      unfold Box.good Segment.good at hg
      unfold Segment.len
      omega
    exact Nat.mul_le_mul_left q.y.len hz
  have hg := ht.1 p (layer_sub S i hp)
  have hpos := Segment.pos hg.2.1
  have hzlt : p.z.len < n := by
    unfold Box.good Segment.good at hg
    unfold Segment.len at hne ⊢
    omega
  have hstrict : p.y.len*p.z.len < p.y.len*n :=
    Nat.mul_lt_mul_of_pos_left hzlt hpos
  have hlt := sum_lt_sum hmax ⟨p,hp,hstrict⟩
  have ha := layer_area ht hi
  unfold area at ha
  rw [ha,← sum_mul,hy] at hlt
  exact (Nat.lt_irrefl (n*n)) hlt

private theorem all_y_full_of_area {n i : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hi : i < n)
    (hz : (∑ p ∈ layer S i, p.z.len) = n) :
    ∀ p ∈ layer S i, p.y.len = n := by
  intro p hp
  by_contra hne
  have hmax : ∀ q ∈ layer S i, q.y.len*q.z.len ≤ n*q.z.len := by
    intro q hq
    have hg := ht.1 q (layer_sub S i hq)
    have hy : q.y.len ≤ n := by
      unfold Box.good Segment.good at hg
      unfold Segment.len
      omega
    exact Nat.mul_le_mul_right q.z.len hy
  have hg := ht.1 p (layer_sub S i hp)
  have hpos := Segment.pos hg.2.2
  have hylt : p.y.len < n := by
    unfold Box.good Segment.good at hg
    unfold Segment.len at hne ⊢
    omega
  have hstrict : p.y.len*p.z.len < n*p.z.len :=
    Nat.mul_lt_mul_of_pos_right hylt hpos
  have hlt := sum_lt_sum hmax ⟨p,hp,hstrict⟩
  have ha := layer_area ht hi
  unfold area at ha
  rw [ha,← mul_sum,hz] at hlt
  exact (Nat.lt_irrefl (n*n)) hlt

theorem layer_strict {n i : ℕ} {S : Finset Box} (ht : Tiling n S) (hi : i < n)
    (hcard : 3 ≤ (layer S i).card) : 3*n+1 ≤ transverse S i := by
  have hn : 0 < n := by omega
  have hnw : ¬ Whole n S i := by
    rintro ⟨p,hp,hfull⟩
    have hsub : layer S i ⊆ {p} := by
      intro q hq
      simp only [mem_singleton]
      exact (only_full ht hp hfull hq).symm
    have hc := card_le_card hsub
    simp only [card_singleton] at hc
    omega
  have hlower : 3*n ≤ transverse S i := layer_extra ht hi hnw
  by_contra hstrict
  have heq : transverse S i = 3*n := by omega
  have hcost : (∑ p ∈ layer S i, p.y.len) +
      (∑ p ∈ layer S i, p.z.len) = 3*n := by
    simpa only [transverse,cost,sum_add_distrib] using heq
  have hp := layer_tiling ht hi
  have honeY := hp.width_one hn
  have honeZ := hp.height_one hn
  rw [strict_y_sum ht] at honeY
  rw [strict_z_sum ht] at honeZ
  by_cases hy : ∀ p ∈ layer S i, ¬ p.y.spans n
  · have hshort : ∀ r ∈ (layer S i).image proj, r.w < n := by
      intro r hr
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hr
      have hg := ht.1 p (layer_sub S i hp')
      have hh := (Segment.short hg.2.1 (hy p hp')).1
      simp only [proj]
      omega
    have htwo := hp.height_two hn hshort
    rw [strict_z_sum ht] at htwo
    have hyEq : (∑ p ∈ layer S i, p.y.len) = n := by omega
    have hzEq : (∑ p ∈ layer S i, p.z.len) = 2*n := by omega
    have hall := all_z_full_of_area ht hi hyEq
    have hsum : (∑ p ∈ layer S i, p.z.len) = (layer S i).card*n := by
      calc
        _ = ∑ _p ∈ layer S i, n := sum_congr rfl hall
        _ = _ := by simp [Nat.mul_comm]
    rw [hsum] at hzEq
    nlinarith
  · push Not at hy
    obtain ⟨a,ha,hay⟩ := hy
    have hz : ∀ p ∈ layer S i, ¬ p.z.spans n := by
      intro p hp' hpz
      apply hnw
      have heq' : a = p := by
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
      have hg := ht.1 p (layer_sub S i hp')
      have hh := (Segment.short hg.2.2 (hz p hp')).1
      simp only [proj]
      omega
    have htwo := hp.width_two hn hshort
    rw [strict_y_sum ht] at htwo
    have hzEq : (∑ p ∈ layer S i, p.z.len) = n := by omega
    have hyEq : (∑ p ∈ layer S i, p.y.len) = 2*n := by omega
    have hall := all_y_full_of_area ht hi hzEq
    have hsum : (∑ p ∈ layer S i, p.y.len) = (layer S i).card*n := by
      calc
        _ = ∑ _p ∈ layer S i, n := sum_congr rfl hall
        _ = _ := by simp [Nat.mul_comm]
    rw [hsum] at hyEq
    nlinarith

end CuboidDoubling

/-!
# One more wall unit in the cuboid transfer

Two split layers of minimum wall can together contain at most four
boxes. Under the axial area threshold there is at most one other box.
This rules out equality once there are at least six boxes.
-/
namespace CuboidDoubling
open Finset FaultFree

private theorem few_boxes {n i j : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hk : 3 ≤ S.card) (ha : ∀ l, l < n → axial (layer S l) = n*n)
    (hc : axial S < 3*(n*n)) (hthird : ∀ a < n, a ≠ i → a ≠ j → Whole n S a)
    (hci : (layer S i).card ≤ 2) (hcj : (layer S j).card ≤ 2) :
    S.card ≤ 5 := by
  classical
  let F := S.filter (Full n)
  have hcf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact unique_full ht hk ha hc hp hp' hq hq'
  have hsub : S ⊆ F ∪ (layer S i ∪ layer S j) := by
    intro p hp
    have hg := (ht.1 p hp).1
    have hl : p ∈ layer S p.x.lo := in_layer.mpr ⟨hp,le_rfl,hg.1⟩
    by_cases hi : p.x.lo = i
    · rw [hi] at hl
      exact mem_union_right _ (mem_union_left _ hl)
    by_cases hj : p.x.lo = j
    · rw [hj] at hl
      exact mem_union_right _ (mem_union_right _ hl)
    obtain ⟨q,hq,hf⟩ := hthird p.x.lo (hg.1.trans_le hg.2) hi hj
    have he := only_full ht hq hf hl
    exact mem_union_left _ (mem_filter.mpr ⟨hp,he ▸ hf⟩)
  have hsum := card_le_card hsub
  have hu := card_union_le F (layer S i ∪ layer S j)
  have hv := card_union_le (layer S i) (layer S j)
  omega

theorem fault_plus {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 5 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hsmall : w ≤ 2*n+1) (hf : XFault n S) :
    4*n*n+w ≤ ∑ p ∈ S, p.semi := by
  have ha : ∀ i, i < n → axial (layer S i) = n*n := fun _ hi => layer_area ht hi
  have hl := axial_fault ha hf
  rw [sum_formula ht, Nat.mul_assoc 4]
  by_cases hc : axial S < 3*(n*n)
  · suffices w ≤ ∑ i ∈ range n, gain n S i by omega
    rcases split_or_thin ht (by omega) (by omega) hs ha hc with ⟨i,hi,j,hj,hne,hwi,hwj⟩ |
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
      by_contra hbad
      have hthird : ∀ a < n, a ≠ i → a ≠ j → Whole n S a := by
        intro a ha hai haj
        by_contra hw'
        have hsub' : ({a,i,j} : Finset ℕ) ⊆ range n := by
          intro l hl'
          simp only [mem_insert,mem_singleton] at hl'
          rcases hl' with rfl|rfl|rfl <;> exact mem_range.mpr (by omega)
        have hx : (∑ l ∈ ({a,i,j} : Finset ℕ), gain n S l) ≤
            ∑ l ∈ range n, gain n S l := sum_le_sum_of_subset hsub'
        simp [hai,haj,hne] at hx
        have h3 := he a ha hw'
        omega
      have hcap : ∀ l < n, gain n S l ≤ n → (layer S l).card ≤ 2 := by
        intro l hln hg
        by_contra! hmany
        have h3 := layer_strict ht hln hmany
        unfold gain at hg
        omega
      have hci := hcap i hi (by omega)
      have hcj := hcap j hj (by omega)
      have hle := few_boxes ht (by omega) ha hc hthird hci hcj
      omega
    · have hx' : 2*n+w ≤ transverse S i := layer_target ht hi hd hw hcard hx
      have hi' : w ≤ gain n S i := by unfold gain; omega
      exact hi'.trans (single_le_sum (f := gain n S) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
  · have hsq : 3*n ≤ n*n := Nat.mul_le_mul_right n hn
    omega

theorem lower_plus {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 5 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hsmall : w ≤ 2*n+1) :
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
          simpa only [sum_semi_rot] using fault_plus ht.rot.rot hd.rot.rot
            (by rw [card_rot,card_rot,hs]) hn hm hw hsmall hf
        · have hf : XFault n (S.image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact hy ⟨q,hq,hp'⟩
          simpa only [sum_semi_rot] using fault_plus ht.rot hd.rot
            (by rw [card_rot,hs]) hn hm hw hsmall hf
      · exact fault_plus ht hd hs hn hm hw hsmall ⟨i,h0,hi,hx⟩
    · exact (h (fun _ hi' => (hi hi').elim)).elim
  · exact (h (fun h0' => (h0 h0').elim)).elim

theorem surface_plus {n m w : ℕ} (hn : 3 ≤ n) (hm : 5 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hsmall : w ≤ 2*n+1) :
    SurfaceMinimum n (m+1) (8*n*n+2*w) := by
  rw [show 8*n*n+2*w = 2*(4*n*n+w) by ring]
  exact surface_of_cell (by omega)
    ⟨extrude hn hw, fun _ ht hd hs => lower_plus ht hd hs hn hm hw hsmall⟩

end CuboidDoubling
#print axioms CuboidDoubling.surface_plus

/-!
# The next step below the rectangle doubling range

The full interval is covered for every m ≥ 7.
-/
namespace RectangleDoubling.Stair
open Finset

theorem next_minimum (n m : ℕ) (hm : 7 ≤ m) (hn : 2*m ≤ n+4)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) (hhi : 2*n < (m-3)*(m-2)+4) :
    MinimumWall n m ((n:ℤ)+2*m-3) := by
  refine ⟨next_upper hm hlo,?_⟩
  intro S ht hd hc
  subst m
  exact deep_lower ht hd hm hn hhi

theorem next_cuboids (n m : ℕ) (hm : 7 ≤ m) (hn : 2*m ≤ n+4)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) (hhi : 2*n < (m-3)*(m-2)+4) :
    CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-6) := by
  have hw := next_minimum n m hm hn hlo hhi
  have he : ((n+2*m-3:ℕ):ℤ) = (n:ℤ)+2*m-3 := by omega
  rw [← he] at hw
  have h := CuboidDoubling.surface_plus (by omega : 3 ≤ n) (by omega : 5 ≤ m)
    hw (by omega)
  rw [show 8*n*n+2*n+4*m-6 = 8*n*n+2*(n+2*m-3) by omega]
  exact h

/-- Exact attained minima on the full next interval for every m ≥ 7. -/
theorem next_step (n m : ℕ) (hm : 7 ≤ m)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) (hhi : 2*n < (m-3)*(m-2)+4) :
    MinimumWall n m ((n:ℤ)+2*m-3) ∧
      CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-6) := by
  let j := m-7
  have hj : m=j+7 := by unfold j; omega
  have hlow : (j+3)*(j+4)+8 ≤ 2*n := by simpa [hj] using hlo
  have hn : 2*m ≤ n+4 := by nlinarith
  exact ⟨next_minimum n m (by omega) hn hlo hhi,next_cuboids n m (by omega) hn hlo hhi⟩

end RectangleDoubling.Stair
#print axioms RectangleDoubling.Stair.next_minimum
#print axioms RectangleDoubling.Stair.next_cuboids
#print axioms RectangleDoubling.Stair.next_step
