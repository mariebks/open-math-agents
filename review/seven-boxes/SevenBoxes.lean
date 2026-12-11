import RectangleDoubling
import CuboidDoubling
import GeometryAudit

/-!
# The seven-box surface question

A proposed solution of the three conjectural seven-box values in §9
of Diego Lago Gómez, arXiv:2607.15894v1. See seven_boxes for the main
statement on arbitrary closed tilings with integer side lengths.
Theorem seven_all covers all n ≥ 5.
Prepared by GitHub user mariebks with Codex assistance.
-/

/-!
# A layer bound with no distinctness assumption

A rectangle of sides x ≤ a, y ≤ b and area xy contributes x+y−1
to the semiperimeter less one. Its contribution per unit area is
at least (a+b−1)/(ab). We sum without using division.
-/
namespace RectangleDoubling.Seven
open Finset

theorem per_area {x y a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxa : x ≤ a) (hyb : y ≤ b) :
    a*b + (x*y)*(a+b) ≤ a*b*(x+y) + x*y := by
  have hxy : a + x*y ≤ a*y + x := by
    have h := Nat.mul_le_mul_right (y-1) hxa
    have he : y-1+1 = y := by omega
    nlinarith
  have hyx : b + y*a ≤ b*a + y := by
    have h := Nat.mul_le_mul_right (a-1) hyb
    have he : a-1+1 = a := by omega
    nlinarith
  have u := Nat.mul_le_mul_left b hxy
  have v := Nat.mul_le_mul_left x hyx
  nlinarith only [u,v]

theorem cost_of_area {a b : ℕ} {S : Finset Rect}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ r ∈ S, r.positive ∧ r.w ≤ a ∧ r.h ≤ b)
    (hs : (∑ r ∈ S, r.w*r.h) = a*b) :
    S.card + (a+b) ≤ (∑ r ∈ S, (r.w+r.h)) + 1 := by
  have hle : (∑ r ∈ S, (a*b + (r.w*r.h)*(a+b))) ≤
      ∑ r ∈ S, (a*b*(r.w+r.h) + r.w*r.h) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨hp,hx,hy⟩ := h r hr
    exact per_area hp.1 hp.2 hx hy
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← mul_sum,hs] at hle
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha hb)
  rw [mul_add _ S.card, mul_add _ _ 1,mul_one,mul_comm (a*b) S.card]
  rw [sum_add_distrib]
  exact hle

theorem span_cost {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hk : 2 ≤ S.card) {r : Rect} (hr : r ∈ S) (hrw : r.w = n) :
    3*n + S.card ≤ (∑ s ∈ S, (s.w+s.h)) + 2 := by
  have hs : ∀ s ∈ S.erase r, s.positive ∧ s.w ≤ n ∧ s.h ≤ n-r.h := by
    intro s h
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    have hf := ht.1.vertical_split hr hm hne.symm hrw
    have hf1 := (ht.1.1 r hr).2
    obtain ⟨hp,hf2⟩ := ht.1.1 s hm
    simp only [Rect.fits,square] at hf1 hf2
    exact ⟨hp,by omega,by omega⟩
  have hcard := card_erase_add_one hr
  obtain ⟨t,htm⟩ := card_pos.mp (show 0 < (S.erase r).card by omega)
  obtain ⟨⟨htw,hth⟩,htx,hty⟩ := hs t htm
  have harea : (∑ s ∈ S.erase r, s.w*s.h) = n*(n-r.h) := ht.remainder_area hr hrw
  have hcost := cost_of_area (by omega : 0<n) (by omega : 0<n-r.h) hs harea
  have hsum := sum_erase_add S (fun s => s.w+s.h) hr
  rw [hrw] at hsum
  omega

theorem square_cost {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hn : 0 < n) (hk : 2 ≤ S.card) :
    3*n + S.card ≤ (∑ s ∈ S, (s.w+s.h)) + 2 ∨ 4*n ≤ ∑ s ∈ S, (s.w+s.h) := by
  by_cases hx : ∃ r ∈ S, r.w=n
  · obtain ⟨r,hr,he⟩ := hx
    exact Or.inl (span_cost ht hk hr he)
  by_cases hy : ∃ r ∈ S, r.h=n
  · obtain ⟨r,hr,he⟩ := hy
    have ht' : Tiling (square n) (S.image Rect.transpose) := ht.transpose
    have hc := span_cost ht' (by simpa using hk) (mem_image_of_mem Rect.transpose hr) he
    rw [card_transpose, sum_image Rect.transpose_injective.injOn] at hc
    left
    simpa only [Rect.transpose, Nat.add_comm] using hc
  right
  have hw := ht.width_two hn (by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hne : r.h ≠ n := fun he => hy ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega)
  have hh := ht.height_two hn (by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hne : r.w ≠ n := fun he => hx ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega)
  rw [sum_add_distrib]
  omega

end RectangleDoubling.Seven
#print axioms RectangleDoubling.Seven.square_cost

/-!
# Paying for all boxes outside a single split layer

The additional axial area from boxes missing the layer pays at least
one unit per piece. Together with the layer wall bound, this suffices
even in the smallest exceptional cases of the cuboid problem.
-/

namespace CuboidDoubling
open Finset FaultFree

theorem split_gain {S : Finset Box} {n i : ℕ} (ht : Tiling n S)
    (hi : i < n) (hwi : ¬ Whole n S i) :
    n + (layer S i).card ≤ gain n S i + 2 ∨ 2*n ≤ gain n S i := by
  have hg : 3*n ≤ transverse S i := layer_extra ht hi hwi
  by_cases hk : 2 ≤ (layer S i).card
  · have hcard := card_image_iff.mpr (proj_injOn_layer (i:=i) ht)
    have hp := layer_tiling ht hi
    have h := RectangleDoubling.Seven.square_cost hp (by omega) (by omega)
    rw [hcard,sum_image (proj_injOn_layer (i:=i) ht)] at h
    change 3*n + (layer S i).card ≤ transverse S i + 2 ∨ 4*n ≤ transverse S i at h
    unfold gain
    omega
  · left
    unfold gain
    omega

theorem spare_area {S : Finset Box} {n i : ℕ} (ht : Tiling n S)
    (hi : i < n) (hwi : ¬ Whole n S i) {p : Box} (hp : p ∈ S) (hfull : Full n p) :
    2*(n*n) + S.card ≤ axial S + (layer S i).card + 1 := by
  let L := insert p (layer S i)
  have hnot : p ∉ layer S i := fun h => hwi ⟨p,h,hfull⟩
  have hsub : L ⊆ S := insert_subset hp (layer_sub S i)
  have hsum : axial L = n*n+n*n := by
    dsimp only [L,axial]
    rw [sum_insert hnot,hfull.area_eq,layer_area ht hi]
  have hcard : L.card = (layer S i).card + 1 := card_insert_of_notMem hnot
  have hdiff : (S \ L).card ≤ axial (S \ L) := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro r hr
    obtain ⟨_,hy,hz⟩ := ht.1 r (mem_sdiff.mp hr).1
    exact Nat.mul_pos (Segment.pos hy) (Segment.pos hz)
  have hsize := card_sdiff_add_card_eq_card hsub
  have htot : axial (S \ L) + axial L = axial S := sum_sdiff hsub
  omega

end CuboidDoubling

/-!
# A cuboid transfer with one more unit of slack

The paper's sufficient bound 2n + m − 3 on the square wall can be
replaced by min(3n,2n+m−2). No bound on m relative to n is assumed.
-/
namespace CuboidDoubling
open Finset FaultFree

theorem fault_sharp {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ 3*n) (hsmall : w+2 ≤ 2*n+m) (hf : XFault n S) :
    4*n*n+w ≤ ∑ p ∈ S, p.semi := by
  have ha : ∀ i, i < n → axial (layer S i) = n*n := fun _ hi => layer_area ht hi
  have hl := axial_fault ha hf
  rw [sum_formula ht, Nat.mul_assoc 4]
  by_cases hc : axial S < 3*(n*n)
  · rcases split_or_thin ht (by omega) (by omega) hs ha hc with ⟨i,hi,j,hj,hne,hwi,hwj⟩ |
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
      by_cases hp : ∃ p ∈ S, Full n p
      · obtain ⟨p,hp,hf⟩ := hp
        have hreserve := spare_area ht hi hwi hp hf
        have hcost := split_gain ht hi hwi
        omega
      · have hall : n*n ≤ ∑ l ∈ range n, gain n S l := by
          calc
            n*n = ∑ _l ∈ range n, n := by rw [sum_const,smul_eq_mul,card_range]
            _ ≤ _ := by
              apply sum_le_sum
              intro l hln
              apply he l (mem_range.mp hln)
              rintro ⟨p,hp',hfp⟩
              exact hp ⟨p,layer_sub _ _ hp',hfp⟩
        have hsq : 3*n ≤ n*n := Nat.mul_le_mul_right n hn
        omega
    · have hx' : 2*n+w ≤ transverse S i := layer_target ht hi hd hw hcard hx
      have hi' : w ≤ gain n S i := by unfold gain; omega
      have ht' := hi'.trans (single_le_sum (f := gain n S) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      omega
  · have hsq : 3*n ≤ n*n := Nat.mul_le_mul_right n hn
    omega

theorem lower_sharp {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ 3*n) (hsmall : w+2 ≤ 2*n+m) :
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
          simpa only [sum_semi_rot] using fault_sharp ht.rot.rot hd.rot.rot
            (by rw [card_rot,card_rot,hs]) hn hm hw hb hsmall hf
        · have hf : XFault n (S.image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact hy ⟨q,hq,hp'⟩
          simpa only [sum_semi_rot] using fault_sharp ht.rot hd.rot
            (by rw [card_rot,hs]) hn hm hw hb hsmall hf
      · exact fault_sharp ht hd hs hn hm hw hb hsmall ⟨i,h0,hi,hx⟩
    · exact (h (fun _ hi' => (hi hi').elim)).elim
  · exact (h (fun h0' => (h0 h0').elim)).elim

theorem surface_sharp {n m w : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hb : w ≤ 3*n) (hsmall : w+2 ≤ 2*n+m) :
    SurfaceMinimum n (m+1) (8*n*n+2*w) := by
  rw [show 8*n*n+2*w = 2*(4*n*n+w) by ring]
  exact surface_of_cell (by omega)
    ⟨extrude hn hw, fun _ ht hd hs => lower_sharp ht hd hs hn hm hw hb hsmall⟩

end CuboidDoubling
#print axioms CuboidDoubling.surface_sharp

/-!
# Six distinct shapes in side lengths five, six and seven
-/
namespace RectangleDoubling.Seven
open Finset

def layout (n : ℕ) : Finset Rect :=
  match n with
  | 5 => {⟨0,2,3,3⟩,⟨3,2,2,3⟩,⟨0,0,2,2⟩,⟨2,1,3,1⟩,⟨2,0,2,1⟩,⟨4,0,1,1⟩}
  | 6 => {⟨0,2,5,4⟩,⟨5,3,1,3⟩,⟨5,2,1,1⟩,⟨0,0,3,2⟩,⟨3,0,2,2⟩,⟨5,0,1,2⟩}
  | _ => {⟨0,2,7,5⟩,⟨0,0,1,2⟩,⟨1,0,2,2⟩,⟨3,1,4,1⟩,⟨3,0,1,1⟩,⟨4,0,3,1⟩}

private theorem fits_layout {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 7) :
    Packing (square n) (layout n) := by
  interval_cases n
  all_goals
    unfold Packing Rect.positive Rect.fits Set.Pairwise
    decide

private theorem layout_area {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 7) :
    (∑ r ∈ layout n, r.w*r.h) = (square n).w * (square n).h := by
  interval_cases n <;> decide

private theorem layout_shapes {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 7) :
    DifferentShapes (layout n) := by
  interval_cases n <;> unfold DifferentShapes <;> decide

theorem six_upper {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 7) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = 6 ∧
      wall (square n) S = (n:ℤ)+9 := by
  refine ⟨layout n,(fits_layout hn hn').tiling_of_area (layout_area hn hn'),
    layout_shapes hn hn',?_,?_⟩
  all_goals interval_cases n <;> decide

end RectangleDoubling.Seven
#print axioms RectangleDoubling.Seven.six_upper

namespace RectangleDoubling.Seven
open Finset

private def sp (r : Rect) : ℕ := r.w + r.h

/-- For a fixed semiperimeter, the shorter side determines the shape. -/
private theorem count_bound {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (k : ℕ) :
    (S.filter fun r => sp r = k).card ≤ k/2 := by
  let F := S.filter fun r => sp r = k
  let small := fun r : Rect => min r.w r.h
  have hi : Set.InjOn small (F : Set Rect) := by
    intro r hr q hq he
    obtain ⟨hr,hsr⟩ := mem_filter.mp hr
    obtain ⟨hq,hsq⟩ := mem_filter.mp hq
    by_contra hne
    obtain ⟨h1,h2⟩ := hd r hr q hq hne
    unfold sp at hsr hsq
    unfold small at he
    omega
  have him : F.image small ⊆ Icc 1 (k/2) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hw,hh⟩ := hp r hr
    unfold sp at he
    rw [mem_Icc]
    unfold small
    omega
  have hc := card_le_card him
  rw [card_image_iff.mpr hi,Nat.card_Icc] at hc
  simpa only [F,Nat.add_sub_cancel] using hc

private def charge (u v w : ℕ) (r : Rect) : ℕ :=
  (if sp r = 2 then u else 0) + (if sp r = 3 then v else 0) +
  (if sp r = 4 then w else 0)

private theorem total_charge {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (u v w : ℕ) :
    (∑ r ∈ S, charge u v w r) ≤ u+v+2*w := by
  have h2 := Nat.mul_le_mul_right u (count_bound hp hd 2)
  have h3 := Nat.mul_le_mul_right v (count_bound hp hd 3)
  have h4 := Nat.mul_le_mul_right w (count_bound hp hd 4)
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter]
  simp only [sum_const,smul_eq_mul]
  norm_num at h2 h3 h4
  omega

private theorem five_sum {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (hc : S.card = 5) : 18 ≤ ∑ r ∈ S, sp r := by
  have ht : (∑ _r ∈ S, 5) ≤ ∑ r ∈ S, (sp r + charge 3 2 1 r) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨hw,hh⟩ := hp r hr
    unfold charge sp
    split_ifs <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,hc] at ht
  have := total_charge hp hd 3 2 1
  omega

private theorem chord {r : Rect} {M : ℕ} (hp : r.positive)
    (hM : 5 ≤ M) (hr : sp r ≤ M) :
    4*(r.w*r.h) + 5*M ≤ (M+5)*sp r + charge (3*M-6) (2*M-6) (M-4) r := by
  have harea : 4*(r.w*r.h) ≤ sp r * sp r := by
    unfold sp
    zify
    nlinarith [sq_nonneg ((r.w:ℤ)-r.h)]
  have hs : 2 ≤ sp r := by
    obtain ⟨hw,hh⟩ := hp
    unfold sp
    omega
  apply le_trans (Nat.add_le_add_right harea _)
  unfold charge
  by_cases h5 : 5 ≤ sp r
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    have h := Nat.mul_le_mul_right (sp r-5) hr
    have he : sp r-5+5 = sp r := by omega
    nlinarith
  · have h : sp r = 2 ∨ sp r = 3 ∨ sp r = 4 := by omega
    rcases h with h|h|h <;> rw [h] <;> norm_num <;> omega

theorem six_lower {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) (hc : S.card = 6) (hn : 5 ≤ n) (hn' : n ≤ 7) :
    (n:ℤ)+9 ≤ wall (square n) S := by
  by_contra hwall
  have hsum : (∑ r ∈ S, sp r) ≤ 3*n+8 := by
    simp only [wall,square] at hwall
    unfold sp
    omega
  let M := 3*n-10
  have hM : 5 ≤ M := by unfold M; omega
  have hp : ∀ r ∈ S, r.positive := fun r hr => (ht.1.1 r hr).1
  have hmax : ∀ r ∈ S, sp r ≤ M := by
    intro r hr
    have herase := sum_erase_add S sp hr
    have hrest := five_sum (S:=S.erase r) (fun p h => hp p (mem_of_mem_erase h))
      (hd.subset (erase_subset r S)) (by rw [card_erase_of_mem hr,hc])
    unfold M
    omega
  have hle := sum_le_sum (s:=S) (fun r hr => chord (hp r hr) hM (hmax r hr))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,hc,ht.area] at hle
  have hcharge := total_charge hp hd (3*M-6) (2*M-6) (M-4)
  have hmul := Nat.mul_le_mul_left (M+5) hsum
  simp only [square] at hle
  have hfin := hle.trans (Nat.add_le_add hmul hcharge)
  unfold M at hfin
  interval_cases n <;> norm_num at hfin

end RectangleDoubling.Seven
#print axioms RectangleDoubling.Seven.six_lower

/-!
# Three small conjectural values for seven unequal boxes

The six-rectangle result uses the total area and distinct shapes alone for
the lower bound. The transfer permits all closed cuboid partitions.
-/
namespace RectangleDoubling.Seven
open Finset

theorem six_cells (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 7) :
    MinimumWall n 6 ((n:ℤ)+9) :=
  ⟨six_upper hn hn', fun _ ht hd hc => six_lower ht hd hc hn hn'⟩

theorem six_rectangles (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 7) :
    GeometricMinimum n 6 ((n:ℤ)+9) :=
  geometric_of_cell (by omega) (six_cells n hn hn')

/-- The three values called conjectural in §9 of arXiv:2607.15894v1. -/
theorem seven_boxes (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 7) :
    CuboidDoubling.SurfaceMinimum n 7 (8*n*n+2*n+18) := by
  have hw : MinimumWall n 6 ((n+9:ℕ):ℤ) := by
    rw [show ((n+9:ℕ):ℤ) = (n:ℤ)+9 by omega]
    exact six_cells n hn hn'
  have hl := CuboidDoubling.surface_sharp (by omega : 3 ≤ n) (by decide : 2 ≤ 6)
    hw (by omega) (by omega)
  rw [show 8*n*n+2*n+18 = 8*n*n+2*(n+9) by ring]
  exact hl

example : CuboidDoubling.SurfaceMinimum 5 7 228 := seven_boxes 5 (by decide) (by decide)
example : CuboidDoubling.SurfaceMinimum 6 7 318 := seven_boxes 6 (by decide) (by decide)
example : CuboidDoubling.SurfaceMinimum 7 7 424 := seven_boxes 7 (by decide) (by decide)

end RectangleDoubling.Seven

#print axioms RectangleDoubling.Seven.six_rectangles
#print axioms RectangleDoubling.Seven.seven_boxes

namespace RectangleDoubling.Seven
open Finset

def large (n : ℕ) : Rect := ⟨0,1,n,n-1⟩
def rod1 : Rect := ⟨0,0,1,1⟩
def rod2 : Rect := ⟨1,0,2,1⟩
def rod3 : Rect := ⟨3,0,3,1⟩
def rod4 : Rect := ⟨6,0,4,1⟩
def rod5 (n : ℕ) : Rect := ⟨10,0,n-10,1⟩

def construction (n : ℕ) : Finset Rect :=
  {large n,rod1,rod2,rod3,rod4,rod5 n}

theorem construction_sum (n : ℕ) (_hn : 15≤n) (f : Rect → ℕ) :
    (∑ r∈construction n,f r) =
      f (large n)+f rod1+f rod2+f rod3+f rod4+f (rod5 n) := by
  simp [construction,large,rod1,rod2,rod3,rod4,rod5,Rect.mk.injEq]
  omega

theorem construction_card (n : ℕ) (_hn : 15≤n) : (construction n).card=6 := by
  simp [construction,large,rod1,rod2,rod3,rod4,rod5,Rect.mk.injEq]

theorem construction_packing (n : ℕ) (hn : 15≤n) :
    Packing (square n) (construction n) := by
  constructor
  · intro r hr
    simp only [construction,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Rect.positive,Rect.fits,square,large,rod1,rod2,rod3,rod4,rod5] <;>
      omega
  · intro r hr s hs hne
    simp only [Finset.mem_coe,construction,mem_insert,mem_singleton] at hr hs
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      apply disjoint_left.mpr
      intro p hp hq
      simp only [Rect.mem_cells,large,rod1,rod2,rod3,rod4,rod5] at hp hq
      omega

theorem construction_area (n : ℕ) (hn : 15≤n) :
    (∑ r∈construction n,r.w*r.h)=n*n := by
  rw [construction_sum n hn]
  simp only [large,rod1,rod2,rod3,rod4,rod5]
  have h1 : n-1+1=n := by omega
  have h10 : n-10+10=n := by omega
  nlinarith

theorem construction_tiling (n : ℕ) (hn : 15≤n) :
    Tiling (square n) (construction n) := by
  apply (construction_packing n hn).tiling_of_area
  simpa [square] using construction_area n hn

theorem construction_shapes (n : ℕ) (hn : 15≤n) :
    DifferentShapes (construction n) := by
  intro r hr s hs hne
  simp only [construction,mem_insert,mem_singleton] at hr hs
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact False.elim (hne rfl)
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [large,rod1,rod2,rod3,rod4,rod5] at h1 h2 <;> omega

theorem construction_wall (n : ℕ) (hn : 15≤n) :
    wall (square n) (construction n)=(n:ℤ)+4 := by
  have hs := construction_sum n hn (fun r => r.w+r.h)
  simp only [large,rod1,rod2,rod3,rod4,rod5] at hs
  simp only [wall,square]
  rw [hs]
  push_cast
  have h1 : n-1+1=n := by omega
  have h10 : n-10+10=n := by omega
  omega

theorem high_upper {n : ℕ} (hn : 15 ≤ n) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = 6 ∧
      wall (square n) S = (n:ℤ)+4 :=
  ⟨construction n,construction_tiling n hn,construction_shapes n hn,
    construction_card n hn,construction_wall n hn⟩

end RectangleDoubling.Seven

#print axioms RectangleDoubling.Seven.high_upper

/-!
# Seven boxes for every side length from five onward
-/
namespace RectangleDoubling.Seven
open Finset

def squareValue (n : ℕ) : ℕ := n + if n ≤ 7 then 9 else if n ≤ 14 then 8 else 4

theorem square_all (n : ℕ) (hn : 5 ≤ n) :
    MinimumWall n 6 (squareValue n : ℤ) := by
  unfold squareValue
  split_ifs with h7 h14
  · rw [show ((n+9:ℕ):ℤ) = (n:ℤ)+9 by omega]
    exact six_cells n hn h7
  · rw [show ((n+8:ℕ):ℤ) = (n:ℤ)+2*↑(6:ℕ)-4 by omega]
    exact doubling_extended n 6 (by decide) (by omega) (by omega)
  · rw [show ((n+4:ℕ):ℤ) = (n:ℤ)+4 by omega]
    refine ⟨high_upper (by omega),?_⟩
    intro S ht _ hd
    have h := square_cost ht (by omega) (by omega)
    simp only [wall,square]
    omega

/-- The three regimes for both closed tiling problems. -/
theorem seven_all (n : ℕ) (hn : 5 ≤ n) :
    GeometricMinimum n 6 (squareValue n : ℤ) ∧
    CuboidDoubling.SurfaceMinimum n 7
      (8*n*n + 2*n + (if n ≤ 7 then 18 else if n ≤ 14 then 16 else 8)) := by
  have h := square_all n hn
  have he : squareValue n ≤ n+9 := by unfold squareValue; split_ifs <;> omega
  have h3 := CuboidDoubling.surface_sharp (by omega : 3 ≤ n) (by decide : 2 ≤ 6)
    h (by omega) (by omega)
  have hval : 8*n*n + 2*n + (if n ≤ 7 then 18 else if n ≤ 14 then 16 else 8) =
      8*n*n + 2*squareValue n := by unfold squareValue; split_ifs <;> omega
  rw [hval]
  exact ⟨geometric_of_cell (by omega) h,h3⟩

end RectangleDoubling.Seven
#print axioms RectangleDoubling.Seven.seven_all
