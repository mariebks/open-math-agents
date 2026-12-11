import SevenBoxes
import Staircase

/-!
# Linear inequalities for distinct rectangle shapes
A shape is counted once, so an upper bound on the total positive error
of a proposed inequality is obtained by summing over the 45 unordered
shapes of side lengths at most nine. All finite evaluations are in Lean.
-/
namespace RectangleDoubling.Eight
open Finset

private def dims (r : Rect) := (min r.w r.h, max r.w r.h)
private def domain : Finset (ℕ × ℕ) := Icc 1 9 ×ˢ Icc 1 9

private def bonus (b m a c d e : ℕ) (p : ℕ × ℕ) :=
  if p.1 ≤ p.2 ∧ p.1 ≤ b ∧ p.1 + p.2 ≤ m then
    (a * (p.1*p.2) + c) - (d * (p.1*p.2) + e * (p.1+p.2))
  else 0

theorem estimate {S : Finset Rect} {b m a c d e k : ℕ}
    (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S)
    (hb : ∀ r ∈ S, min r.w r.h ≤ b)
    (hm : ∀ r ∈ S, r.w+r.h ≤ m)
    (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9)
    (hk : (∑ p ∈ domain, bonus b m a c d e p) ≤ k) :
    a * (∑ r ∈ S, r.w*r.h) + S.card*c ≤
      d * (∑ r ∈ S, r.w*r.h) + e * (∑ r ∈ S, (r.w+r.h)) + k := by
  have hi : Set.InjOn dims (S : Set Rect) := by
    intro r hr t ht he
    by_contra hn
    obtain ⟨h₁,h₂⟩ := hd r hr t ht hn
    simp only [dims,Prod.mk.injEq] at he
    omega
  have hsub : S.image dims ⊆ domain := by
    intro p h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hw,hh⟩ := hp r hr
    have := h9 r hr
    simp only [domain,mem_product,mem_Icc,dims]
    omega
  have hs := (sum_le_sum_of_subset (f := bonus b m a c d e) hsub).trans hk
  rw [sum_image hi] at hs
  have he : (∑ r ∈ S, (a * (r.w*r.h) + c)) ≤
      ∑ r ∈ S, (d * (r.w*r.h) + e * (r.w+r.h) + bonus b m a c d e (dims r)) := by
    apply sum_le_sum
    intro r hr
    have h := hb r hr
    have h' := hm r hr
    have prod : min r.w r.h * max r.w r.h = r.w*r.h := by
      rcases le_total r.w r.h with l|l
      · rw [min_eq_left l,max_eq_right l]
      · rw [min_eq_right l,max_eq_left l,mul_comm]
    have add : min r.w r.h + max r.w r.h = r.w+r.h := by omega
    simp only [bonus,dims,add,prod,if_pos (show min r.w r.h ≤ max r.w r.h ∧
      min r.w r.h ≤ b ∧ r.w+r.h ≤ m by omega)]
    omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at he ⊢
  exact he.trans (Nat.add_le_add (le_refl _) hs)

private theorem min_sum {S : Finset Rect}
    (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S)
    (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9) :
    6*S.card ≤ (∑ r ∈ S, (r.w+r.h)) + 13 := by
  have h := estimate (b:=9) (m:=18) (a:=0) (c:=6) (d:=0) (e:=1) (k:=13)
    hp hd (fun r hr => le_trans (min_le_left _ _) (h9 r hr).1)
    (fun r hr => by have := h9 r hr; omega) h9 (by decide +kernel)
  simp only [zero_mul, zero_add, one_mul] at h
  omega

private theorem small {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9)
    (hm : ∀ r ∈ S, r.w+r.h ≤ 13) :
    4 * (∑ r ∈ S, r.w*r.h) + S.card*78 ≤ 19 * (∑ r ∈ S, (r.w+r.h)) + 112 := by
  have h := estimate (b:=9) (m:=13) (a:=4) (c:=78) (d:=0) (e:=19) (k:=112)
    hp hd (fun r hr => le_trans (min_le_left _ _) (h9 r hr).1) hm h9 (by decide +kernel)
  simpa only [zero_mul,zero_add] using h

private theorem medium {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9)
    (hm : ∀ r ∈ S, r.w+r.h ≤ 14) :
    (∑ r ∈ S, r.w*r.h) + S.card*21 ≤ 5 * (∑ r ∈ S, (r.w+r.h)) + 31 := by
  have h := estimate (b:=9) (m:=14) (a:=1) (c:=21) (d:=0) (e:=5) (k:=31)
    hp hd (fun r hr => le_trans (min_le_left _ _) (h9 r hr).1) hm h9 (by decide +kernel)
  simpa only [zero_mul,zero_add,one_mul] using h

private theorem narrow {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9)
    (hb : ∀ r ∈ S, min r.w r.h ≤ 2) :
    (∑ r ∈ S, r.w*r.h) + S.card*10 ≤ 3 * (∑ r ∈ S, (r.w+r.h)) + 12 := by
  have h := estimate (b:=2) (m:=18) (a:=1) (c:=10) (d:=0) (e:=3) (k:=12)
    hp hd hb (fun r hr => by have := h9 r hr; omega) h9 (by decide +kernel)
  simpa only [zero_mul,zero_add,one_mul] using h

private theorem area_min {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (h9 : ∀ r ∈ S, r.w ≤ 9 ∧ r.h ≤ 9) :
    S.card*6 ≤ (∑ r ∈ S, r.w*r.h) + 17 := by
  have h := estimate (b:=9) (m:=18) (a:=0) (c:=6) (d:=1) (e:=0) (k:=17)
    hp hd (fun r hr => le_trans (min_le_left _ _) (h9 r hr).1)
    (fun r hr => by have := h9 r hr; omega) h9 (by decide +kernel)
  simpa only [zero_mul,zero_add,add_zero,one_mul] using h

end RectangleDoubling.Eight
#print axioms RectangleDoubling.Eight.estimate

namespace RectangleDoubling.Eight
open Finset

private theorem bounds {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hn : n ≤ 9) (r : Rect) (hr : r ∈ S) : r.w ≤ 9 ∧ r.h ≤ 9 := by
  have hf := (ht.1.1 r hr).2
  simp only [Rect.fits,square] at hf
  omega

theorem feasible {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) (hc : S.card = 7) : 5 ≤ n := by
  by_contra h
  have ha := area_min (fun r hr => (ht.1.1 r hr).1) hd (bounds ht (by omega))
  rw [hc,ht.area] at ha
  simp only [square] at ha
  have : n*n ≤ 4*4 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The final obstruction at side nine comes from the space left by a 7 by 8 tile. -/
private theorem nine {S : Finset Rect} (ht : Tiling (square 9) S)
    (hd : DifferentShapes S) (hc : S.card = 7)
    (hs : (∑ r ∈ S, (r.w + r.h)) ≤ 39) : False := by
  have hp : ∀ r ∈ S, r.positive := fun r hr => (ht.1.1 r hr).1
  have h9 := bounds ht (le_refl _)
  by_cases hm : ∀ r ∈ S, r.w + r.h ≤ 14
  · have h := medium hp hd h9 hm
    rw [hc,ht.area] at h
    simp only [square] at h
    omega
  push Not at hm
  obtain ⟨r,hr,hm⟩ := hm
  have hrest := erase_subset r S
  have hcard : (S.erase r).card = 6 := by rw [card_erase_of_mem hr,hc]
  have sumA := sum_erase_add S (fun p => p.w*p.h) hr
  rw [ht.area] at sumA
  simp only [square] at sumA
  have sumS := sum_erase_add S (fun p => p.w+p.h) hr
  have hp' : ∀ p ∈ S.erase r, p.positive := fun p h => hp p (hrest h)
  have hb' := fun p (h : p ∈ S.erase r) => h9 p (hrest h)
  have hd' := hd.subset hrest
  have ha := area_min hp' hd' hb'
  rw [hcard] at ha
  have hmax : ∀ p ∈ S.erase r, p.w+p.h ≤ 14 := by
    intro p h
    have hsum := min_sum (fun q hq => hp' q (mem_of_mem_erase hq))
      (hd'.subset (erase_subset p _)) (fun q hq => hb' q (mem_of_mem_erase hq))
    rw [card_erase_of_mem h,hcard] at hsum
    have := sum_erase_add (S.erase r) (fun t => t.w+t.h) h
    omega
  have med := medium hp' hd' hb' hmax
  rw [hcard] at med
  obtain ⟨hw,hh⟩ := h9 r hr
  have hlarge : r.w+r.h = 15 := by
    have hprod : 9*r.w+9*r.h ≤ r.w*r.h + 81 := by
      zify
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (r.w:ℤ) ≤ 9 by omega))
        (sub_nonneg.mpr (show (r.h:ℤ) ≤ 9 by omega))]
    omega
  have hpair : (r.w=7 ∧ r.h=8) ∨ (r.w=8 ∧ r.h=7) := by
    by_cases he : r.w=6
    · have hh' : r.h=9 := by omega
      rw [he,hh'] at sumA
      omega
    by_cases he' : r.h=6
    · have hw' : r.w=9 := by omega
      rw [he',hw'] at sumA
      omega
    omega
  have hn : ∀ p ∈ S.erase r, min p.w p.h ≤ 2 := by
    intro p h
    obtain ⟨hne,ht'⟩ := mem_erase.mp h
    have sep := Rect.separation (hp p ht') (hp r hr) (ht.1.2 ht' hr hne)
    have hf := (ht.1.1 p ht').2
    have hg := (ht.1.1 r hr).2
    simp only [Rect.fits,square] at hf hg
    omega
  have hn' := narrow hp' hd' hb' hn
  rw [hcard] at hn'
  rcases hpair with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at sumA <;> omega

theorem tight {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) (hc : S.card = 7) (hn : 5 ≤ n) (hn' : n ≤ 9) :
    (n:ℤ)+(if n=5 then 14 else 13) ≤ wall (square n) S := by
  by_contra h
  simp only [wall,square] at h
  have hp : ∀ r ∈ S, r.positive := fun r hr => (ht.1.1 r hr).1
  have h9 := bounds ht hn'
  have hsum := min_sum hp hd h9
  rw [hc] at hsum
  by_cases hn9 : n=9
  · subst n
    exact nine ht hd hc (by omega)
  have hmax : ∀ r ∈ S, r.w+r.h ≤ 13 := by
    intro r hr
    have hrest := min_sum (fun p h => hp p (mem_of_mem_erase h))
      (hd.subset (erase_subset r S)) (fun p h => h9 p (mem_of_mem_erase h))
    rw [card_erase_of_mem hr,hc] at hrest
    have := sum_erase_add S (fun t => t.w+t.h) hr
    omega
  have hle := small hp hd h9 hmax
  rw [ht.area,hc] at hle
  simp only [square] at hle
  interval_cases n <;> omega

end RectangleDoubling.Eight
#print axioms RectangleDoubling.Eight.feasible
#print axioms RectangleDoubling.Eight.tight

/-!
# Seven distinct shapes in side lengths five through nine
-/
namespace RectangleDoubling.Eight
open Finset

def layout (n : ℕ) : Finset Rect :=
  match n with
  | 5 => {⟨0,0,1,5⟩,⟨1,0,2,3⟩,⟨3,0,1,4⟩,⟨4,0,1,3⟩,
      ⟨1,3,2,2⟩,⟨4,3,1,2⟩,⟨3,4,1,1⟩}
  | 6 => {⟨0,0,4,4⟩,⟨4,0,2,3⟩,⟨4,3,2,2⟩,⟨0,4,4,1⟩,
      ⟨0,5,3,1⟩,⟨3,5,2,1⟩,⟨5,5,1,1⟩}
  | 7 => {⟨0,0,5,5⟩,⟨5,0,2,4⟩,⟨5,4,2,3⟩,⟨0,5,2,2⟩,
      ⟨2,5,3,1⟩,⟨2,6,2,1⟩,⟨4,6,1,1⟩}
  | 8 => {⟨0,0,6,7⟩,⟨6,0,2,4⟩,⟨6,4,2,2⟩,⟨6,6,2,1⟩,
      ⟨0,7,4,1⟩,⟨4,7,3,1⟩,⟨7,7,1,1⟩}
  | _ => {⟨0,0,6,9⟩,⟨6,0,3,3⟩,⟨6,3,2,4⟩,⟨8,3,1,3⟩,
      ⟨8,6,1,2⟩,⟨6,7,2,2⟩,⟨8,8,1,1⟩}

private theorem fits_layout {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 9) :
    Packing (square n) (layout n) := by
  interval_cases n
  all_goals
    unfold Packing Rect.positive Rect.fits Set.Pairwise
    decide

private theorem layout_area {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 9) :
    (∑ r ∈ layout n, r.w*r.h) = (square n).w * (square n).h := by
  interval_cases n <;> decide

private theorem layout_shapes {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 9) :
    DifferentShapes (layout n) := by
  interval_cases n <;> unfold DifferentShapes <;> decide

theorem seven_upper {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 9) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = 7 ∧
      wall (square n) S = (n:ℤ)+(if n=5 then 14 else 13) := by
  refine ⟨layout n,(fits_layout hn hn').tiling_of_area (layout_area hn hn'),
    layout_shapes hn hn',?_,?_⟩
  all_goals interval_cases n <;> decide

end RectangleDoubling.Eight
#print axioms RectangleDoubling.Eight.seven_upper

namespace RectangleDoubling.Eight
open Finset

def topTile (n : ℕ) : Rect := ⟨0,1,n,n-1⟩
def stick1 : Rect := ⟨0,0,1,1⟩
def stick2 : Rect := ⟨1,0,2,1⟩
def stick3 : Rect := ⟨3,0,3,1⟩
def stick4 : Rect := ⟨6,0,4,1⟩
def stick5 : Rect := ⟨10,0,5,1⟩
def stick6 (n : ℕ) : Rect := ⟨15,0,n-15,1⟩

def largeConstruction (n : ℕ) : Finset Rect :=
  {topTile n,stick1,stick2,stick3,stick4,stick5,stick6 n}

theorem largeConstruction_sum (n : ℕ) (_hn : 21≤n) (f : Rect → ℕ) :
    (∑ r∈largeConstruction n,f r) =
      f (topTile n)+f stick1+f stick2+f stick3+f stick4+f stick5+f (stick6 n) := by
  simp [largeConstruction,topTile,stick1,stick2,stick3,stick4,stick5,stick6,
    Rect.mk.injEq]
  omega

theorem largeConstruction_card (n : ℕ) (_hn : 21≤n) :
    (largeConstruction n).card=7 := by
  simp [largeConstruction,topTile,stick1,stick2,stick3,stick4,stick5,stick6,
    Rect.mk.injEq]

theorem largeConstruction_packing (n : ℕ) (hn : 21≤n) :
    Packing (square n) (largeConstruction n) := by
  constructor
  · intro r hr
    simp only [largeConstruction,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Rect.positive,Rect.fits,square,topTile,stick1,stick2,stick3,
        stick4,stick5,stick6] <;> omega
  · intro r hr s hs hne
    simp only [Finset.mem_coe,largeConstruction,mem_insert,mem_singleton] at hr hs
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      apply disjoint_left.mpr
      intro p hp hq
      simp only [Rect.mem_cells,topTile,stick1,stick2,stick3,stick4,stick5,stick6]
        at hp hq
      omega

theorem largeConstruction_area (n : ℕ) (hn : 21≤n) :
    (∑ r∈largeConstruction n,r.w*r.h)=n*n := by
  rw [largeConstruction_sum n hn]
  simp only [topTile,stick1,stick2,stick3,stick4,stick5,stick6]
  have h1 : n-1+1=n := by omega
  have h15 : n-15+15=n := by omega
  nlinarith

theorem largeConstruction_tiling (n : ℕ) (hn : 21≤n) :
    Tiling (square n) (largeConstruction n) := by
  apply (largeConstruction_packing n hn).tiling_of_area
  simpa [square] using largeConstruction_area n hn

theorem largeConstruction_shapes (n : ℕ) (hn : 21≤n) :
    DifferentShapes (largeConstruction n) := by
  intro r hr s hs hne
  simp only [largeConstruction,mem_insert,mem_singleton] at hr hs
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact False.elim (hne rfl)
  all_goals
    constructor <;> rintro ⟨h1,h2⟩ <;>
      simp only [topTile,stick1,stick2,stick3,stick4,stick5,stick6] at h1 h2 <;>
      omega

theorem largeConstruction_wall (n : ℕ) (hn : 21≤n) :
    wall (square n) (largeConstruction n)=(n:ℤ)+5 := by
  have hs := largeConstruction_sum n hn (fun r => r.w+r.h)
  simp only [topTile,stick1,stick2,stick3,stick4,stick5,stick6] at hs
  simp only [wall,square]
  rw [hs]
  push_cast
  have h1 : n-1+1=n := by omega
  have h15 : n-15+15=n := by omega
  omega

theorem large_upper {n : ℕ} (hn : 21 ≤ n) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = 7 ∧
      wall (square n) S = (n:ℤ)+5 :=
  ⟨largeConstruction n,largeConstruction_tiling n hn,largeConstruction_shapes n hn,
    largeConstruction_card n hn,largeConstruction_wall n hn⟩

end RectangleDoubling.Eight

#print axioms RectangleDoubling.Eight.large_upper

/-!
# Counting missing boxes when just two layers split

In that case every box outside the chosen layer and the unique full
box has thickness one. Among those boxes there is at most one of projected
area one and at most one of projected area two.
-/
namespace CuboidDoubling
open Finset FaultFree

private theorem thin_area {n : ℕ} {R S : Finset Box} (ht : Tiling n S)
    (hd : Unequal S) (hsub : R ⊆ S) (hx : ∀ r ∈ R, r.x.len = 1) :
    3*R.card ≤ axial R + 3 := by
  have unique : ∀ a : ℕ, a ≤ 2 → (R.filter (fun r => area r = a)).card ≤ 1 := by
    intro a ha
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hpa⟩ := mem_filter.mp hp
    obtain ⟨hq,hqa⟩ := mem_filter.mp hq
    have normal : ∀ r ∈ R, area r = a → shape r = 1 ::ₘ 1 ::ₘ a ::ₘ 0 := by
      intro r hr he
      obtain ⟨_,hy,hz⟩ := ht.1 r (hsub hr)
      have h1 := Segment.pos hy
      have h2 := Segment.pos hz
      unfold area at he
      have h : r.y.len = 1 ∨ r.z.len = 1 := by
        by_contra! hn
        have h4 : 2*2 ≤ r.y.len*r.z.len := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [shape,hx r hr]
      rcases h with h|h
      · rw [h,one_mul] at he
        rw [h,he]
      · rw [h,mul_one] at he
        rw [h,he]
        exact congrArg (fun u : Multiset ℕ => 1 ::ₘ u) (Multiset.cons_swap a 1 0)
    exact hd (hsub hp) (hsub hq) ((normal p hp hpa).trans (normal q hq hqa).symm)
  have hsum : (∑ _r ∈ R, 3) ≤ ∑ r ∈ R, (area r +
      (if area r = 1 then 2 else 0) + (if area r = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨_,hy,hz⟩ := ht.1 r (hsub hr)
    have h : 0 < area r := Nat.mul_pos (Segment.pos hy) (Segment.pos hz)
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  change R.card*3 ≤ (∑ x ∈ R, area x) + (R.filter (fun r => area r = 1)).card*2
    + (R.filter (fun r => area r = 2)).card*1 at hsum
  have h1 := unique 1 (by decide)
  have h2 := unique 2 (by decide)
  unfold axial
  omega

theorem missing {S : Finset Box} {n i j : ℕ} (ht : Tiling n S)
    (hd : Unequal S) (hk : 3 ≤ S.card) (hc : axial S < 3*(n*n))
    (hi : i < n) (hwi : ¬ Whole n S i) {p : Box} (hp : p ∈ S) (hf : Full n p)
    (htwo : ∀ l, l < n → ¬ Whole n S l → l=i ∨ l=j) :
    2*(n*n) + 3*S.card ≤ axial S + 3*(layer S i).card + 6 := by
  let L := insert p (layer S i)
  have hnot : p ∉ layer S i := fun h => hwi ⟨p,h,hf⟩
  have hsub : L ⊆ S := insert_subset hp (layer_sub S i)
  have hsum : axial L = n*n+n*n := by
    dsimp only [L,axial]
    rw [sum_insert hnot,hf.area_eq,layer_area ht hi]
  have hcard : L.card = (layer S i).card + 1 := card_insert_of_notMem hnot
  have hloc : ∀ r ∈ S \ L, r.x.len = 1 := by
    intro r hr
    obtain ⟨hr,hout⟩ := mem_sdiff.mp hr
    have hinc : r.x.cells ⊆ {j} := by
      intro l hl
      have hr' : r ∈ layer S l := mem_filter.mpr ⟨hr,hl⟩
      have hln := (in_layer.mp hr').2.2.trans_le (ht.1 r hr).1.2
      have hw : ¬ Whole n S l := by
        rintro ⟨q,hq,hqf⟩
        have hpq := unique_full ht hk (fun t h => layer_area ht h) hc hp hf
          (layer_sub _ _ hq) hqf
        have hqr := only_full ht hq hqf hr'
        exact hout (mem_insert.mpr (Or.inl (hpq.trans hqr).symm))
      rcases htwo l hln hw with h|h
      · subst l
        exact (hout (mem_insert.mpr (Or.inr hr'))).elim
      · exact mem_singleton.mpr h
    have h := card_le_card hinc
    rw [Segment.card_cells,card_singleton] at h
    have := Segment.pos (ht.1 r hr).1
    omega
  have hdiff := thin_area ht hd (show S \ L ⊆ S from fun _ h => (mem_sdiff.mp h).1) hloc
  have hsize := card_sdiff_add_card_eq_card hsub
  have htot : axial (S \ L) + axial L = axial S := sum_sdiff hsub
  omega

end CuboidDoubling
#print axioms CuboidDoubling.missing

/-!
# Transfer to all distinct cuboids in a longer range

For an attained m-rectangle minimum w, it suffices that
w ≤ min(n², 4n, 2n+2m−5). No assumption on the ratio m/n is needed.
-/
namespace CuboidDoubling
open Finset FaultFree

theorem fault_two_layers {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+5 ≤ 2*n+2*m) (hf : XFault n S) :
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
        have hother := split_gain ht hj hwj
        have hreserve' := spare_area ht hj hwj hp hf
        by_cases htwo : ∀ l, l < n → ¬ Whole n S l → l=i ∨ l=j
        · have hr := missing ht hd (by omega) hc hi hwi hp hf htwo
          have hr' := missing ht hd (by omega) hc hj hwj hp hf
            (fun l hl' hw' => (htwo l hl' hw').symm)
          by_cases hq : (layer S i).card ≤ (layer S j).card
          · by_cases hq' : m ≤ (layer S i).card + 1 <;> omega
          · by_cases hq' : m ≤ (layer S j).card + 1 <;> omega
        · push Not at htwo
          obtain ⟨l,hl',hwl,hli,hlj⟩ := htwo
          have hsub' := insert_subset (mem_range.mpr hl') hsub
          have hsum' : (∑ k ∈ insert l ({i,j} : Finset ℕ), gain n S k) ≤
              ∑ k ∈ range n, gain n S k := sum_le_sum_of_subset hsub'
          simp [hne,hli,hlj] at hsum'
          have h3 := he l hl' hwl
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
        omega
    · have hx' : 2*n+w ≤ transverse S i := layer_target ht hi hd hw hcard hx
      have hi' : w ≤ gain n S i := by unfold gain; omega
      have ht' := hi'.trans (single_le_sum (f := gain n S) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      omega
  · omega

theorem lower_two_layers {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+5 ≤ 2*n+2*m) :
    4*n*n+w ≤ ∑ p ∈ S, p.semi := by
  by_cases h : Free n S
  · have hff := ht.interface_lower hn h (by omega)
    unfold interfaceArea at hff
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
          simpa only [sum_semi_rot] using fault_two_layers ht.rot.rot hd.rot.rot
            (by rw [card_rot,card_rot,hs]) hn hm hw hb h4 hsmall hf
        · have hf : XFault n (S.image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact hy ⟨q,hq,hp'⟩
          simpa only [sum_semi_rot] using fault_two_layers ht.rot hd.rot
            (by rw [card_rot,hs]) hn hm hw hb h4 hsmall hf
      · exact fault_two_layers ht hd hs hn hm hw hb h4 hsmall ⟨i,h0,hi,hx⟩
    · exact (h (fun _ hi' => (hi hi').elim)).elim
  · exact (h (fun h0' => (h0 h0').elim)).elim

theorem surface_two_layers {n m w : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+5 ≤ 2*n+2*m) :
    SurfaceMinimum n (m+1) (8*n*n+2*w) := by
  rw [show 8*n*n+2*w = 2*(4*n*n+w) by ring]
  exact surface_of_cell (by omega)
    ⟨extrude hn hw, fun _ ht hd hs => lower_two_layers ht hd hs hn hm hw hb h4 hsmall⟩

end CuboidDoubling
#print axioms CuboidDoubling.surface_two_layers

/-!
# Seven rectangles and eight boxes
All five intervals include both an attained minimum and a universal lower bound.
Prepared by GitHub user mariebks with Codex assistance.
-/
namespace RectangleDoubling.Eight

def value (n : ℕ) : ℕ :=
  n + if n=5 then 14 else if n≤9 then 13 else if n≤11 then 11 else if n≤20 then 10 else 5

theorem cell (n : ℕ) (hn : 5 ≤ n) : MinimumWall n 7 (value n : ℤ) := by
  by_cases h9 : n ≤ 9
  · have e : (value n : ℤ) = (n:ℤ)+(if n=5 then 14 else 13) := by
      unfold value
      split_ifs <;> omega
    rw [e]
    exact ⟨seven_upper hn h9,fun _ ht hd hc => tight ht hd hc hn h9⟩
  by_cases h11 : n ≤ 11
  · have e : (value n : ℤ) = (n:ℤ)+2*↑(7:ℕ)-3 := by unfold value; split_ifs <;> omega
    rw [e]
    exact Stair.next_minimum n 7 (by decide) (by omega) (by omega) (by omega)
  by_cases h20 : n ≤ 20
  · have e : (value n : ℤ) = (n:ℤ)+2*↑(7:ℕ)-4 := by unfold value; split_ifs <;> omega
    rw [e]
    exact doubling_extended n 7 (by decide) (by omega) (by omega)
  have e : (value n : ℤ) = (n:ℤ)+5 := by unfold value; split_ifs <;> omega
  rw [e]
  refine ⟨large_upper (by omega),?_⟩
  intro S ht _ hc
  have h := Seven.square_cost ht (by omega) (by omega)
  simp only [wall,square]
  omega

theorem eight_all (n : ℕ) (hn : 5 ≤ n) :
    GeometricMinimum n 7 (value n : ℤ) ∧
    CuboidDoubling.SurfaceMinimum n 8 (8*n*n + 2*value n) := by
  have hw := cell n hn
  have h1 : value n ≤ n+14 := by unfold value; split_ifs <;> omega
  have h2 : 5*n ≤ n*n := Nat.mul_le_mul_right n hn
  exact ⟨geometric_of_cell (by omega) hw,
    CuboidDoubling.surface_two_layers (by omega : 3 ≤ n) (by decide : 2 ≤ 7)
      hw (by omega) (by omega) (by omega)⟩

theorem possible (n : ℕ) (hn : 0 < n) :
    (∃ P : Finset Plate, ClosedTiling n P ∧ UniqueDimensions P ∧ P.card = 7) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨P,ht,hd,hc⟩
    obtain ⟨S,hS,_,he,hf,_⟩ := ht.to_edges hn
    exact feasible hS (hf.mpr hd) (he.trans hc)
  · intro h5
    obtain ⟨P,ht,hd,hc,_⟩ := (eight_all n h5).1.1
    exact ⟨P,ht,hd,hc⟩

example : CuboidDoubling.SurfaceMinimum 5 8 238 := (eight_all 5 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 6 8 326 := (eight_all 6 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 7 8 432 := (eight_all 7 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 8 8 554 := (eight_all 8 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 9 8 692 := (eight_all 9 (by decide)).2

end RectangleDoubling.Eight
#print axioms RectangleDoubling.Eight.cell
#print axioms RectangleDoubling.Eight.eight_all
#print axioms RectangleDoubling.Eight.possible
