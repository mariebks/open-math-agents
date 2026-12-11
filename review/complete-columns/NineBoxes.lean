import EightBoxes

/-!
# Area gaps for distinct tiles of side lengths at most six

Give the 1 by 5 shape four extra units of area. The modified area has the
same residue modulo four as the true area. The bounds below force it into
[37, 38] for eight tiles of total semiperimeter at most 35 and into
[28, 29] for seven tiles of total semiperimeter at most 29.
-/
namespace RectangleDoubling.Nine
open Finset

private def sixDims (r : Rect) := (min r.w r.h, max r.w r.h)

private def sixShapes : Finset (ℕ × ℕ) :=
  (Icc 1 6 ×ˢ Icc 1 6).filter (fun p => p.1 ≤ p.2)

private def score (p : ℕ × ℕ) : ℕ :=
  p.1*p.2 + 4 * (if p = (1,5) then 1 else 0)

private def excess (a c d e : ℕ) (p : ℕ × ℕ) :=
  (a * score p + c) - (d * score p + e * (p.1+p.2))

private theorem six_estimate {M : Finset (ℕ × ℕ)} {a c d e k : ℕ}
    (hm : M ⊆ sixShapes) (hk : (∑ p ∈ sixShapes, excess a c d e p) ≤ k) :
    a * (∑ p ∈ M, score p) + M.card*c ≤
      d * (∑ p ∈ M, score p) + e * (∑ p ∈ M, (p.1+p.2)) + k := by
  have he : (∑ p ∈ M, (a * score p + c)) ≤
      ∑ p ∈ M, (d * score p + e * (p.1+p.2) + excess a c d e p) := by
    apply sum_le_sum
    intro p _
    unfold excess
    omega
  have hb := (sum_le_sum_of_subset (f := excess a c d e) hm).trans hk
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at he ⊢
  exact he.trans (Nat.add_le_add (le_refl _) hb)

private theorem score_bounds {S : Finset Rect} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (hb : ∀ r ∈ S, r.w ≤ 6 ∧ r.h ≤ 6) :
    ∃ t : ℕ, S.card*33 ≤ (∑ r ∈ S, r.w*r.h) + 4*t + 4*(∑ r ∈ S, (r.w+r.h)) + 87 ∧
      (∑ r ∈ S, r.w*r.h) + 4*t + S.card*27 ≤ 6*(∑ r ∈ S, (r.w+r.h)) + 44 := by
  let M := S.image sixDims
  have hi : Set.InjOn sixDims (S : Set Rect) := by
    intro r hr t ht' he
    by_contra hn
    obtain ⟨h₁,h₂⟩ := hd r hr t ht' hn
    simp only [sixDims,Prod.mk.injEq] at he
    omega
  have hm : M ⊆ sixShapes := by
    intro p h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hw,hh⟩ := hp r hr
    have hf := hb r hr
    simp only [sixShapes,mem_filter,mem_product,mem_Icc,sixDims]
    omega
  have hcard : M.card = S.card := card_image_iff.mpr hi
  have hsum : (∑ p ∈ M, (p.1+p.2)) = ∑ r ∈ S, (r.w+r.h) := by
    dsimp only [M]
    rw [sum_image hi]
    apply sum_congr rfl
    intro r _
    simp only [sixDims]
    omega
  have ha : (∑ p ∈ M, p.1*p.2) = ∑ r ∈ S, r.w*r.h := by
    dsimp only [M]
    rw [sum_image hi]
    apply sum_congr rfl
    intro r _
    simp only [sixDims]
    rcases le_total r.w r.h with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have hscore : (∑ p ∈ M, score p) =
      (∑ r ∈ S, r.w*r.h) + 4 * (∑ p ∈ M, if p = (1,5) then 1 else 0) := by
    unfold score
    rw [sum_add_distrib,ha,← mul_sum]
  have lo := six_estimate (a:=0) (c:=33) (d:=1) (e:=4) (k:=87) hm (by decide +kernel)
  have up := six_estimate (a:=1) (c:=27) (d:=0) (e:=6) (k:=44) hm (by decide +kernel)
  rw [hcard,hscore,hsum] at lo up
  refine ⟨∑ p ∈ M, if p = (1,5) then 1 else 0, ?_, ?_⟩
  · simpa only [zero_mul,one_mul,zero_add] using lo
  · simpa only [zero_mul,one_mul,zero_add] using up

theorem six {S : Finset Rect} (ht : Tiling (square 6) S) (hd : DifferentShapes S)
    (hc : S.card = 8) (hs : (∑ r ∈ S, (r.w+r.h)) ≤ 35) : False := by
  have hb : ∀ r ∈ S, r.w ≤ 6 ∧ r.h ≤ 6 := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    simp only [Rect.fits,square] at hf
    omega
  obtain ⟨t,lo,up⟩ := score_bounds (fun r hr => (ht.1.1 r hr).1) hd hb
  have ha : (∑ r ∈ S, r.w*r.h) = 36 := ht.area
  omega

theorem gap {S : Finset Rect} (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S)
    (hc : S.card = 7) (hs : (∑ r ∈ S, (r.w+r.h)) ≤ 29)
    (hb : ∀ r ∈ S, r.w+r.h ≤ 6) : (∑ r ∈ S, r.w*r.h) ≠ 26 := by
  have hb' : ∀ r ∈ S, r.w ≤ 6 ∧ r.h ≤ 6 := by
    intro r hr
    have := hb r hr
    omega
  obtain ⟨t,lo,up⟩ := score_bounds hp hd hb'
  omega

end RectangleDoubling.Nine

#print axioms RectangleDoubling.Nine.six
#print axioms RectangleDoubling.Nine.gap

/-! # Supporting inequalities for the eight-rectangle case

Only shapes with semiperimeter at most six can incur a positive error in
our bounds. Finite checks therefore never depend on the side of the square.
-/
namespace RectangleDoubling.Nine
open Finset

private def sortedPair (r : Rect) := (min r.w r.h, max r.w r.h)

private def shortPairs : Finset (ℕ × ℕ) :=
  (Icc 1 5 ×ˢ Icc 1 5).filter (fun p => p.1 ≤ p.2 ∧ p.1+p.2 ≤ 6)

private def penalty (a c d e : ℕ) (p : ℕ × ℕ) : ℕ :=
  (a*(p.1*p.2)+c) - (d*(p.1*p.2)+e*(p.1+p.2))

private theorem shape_estimate {S : Finset Rect} {a c d e k : ℕ}
    (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S)
    (hbig : ∀ r ∈ S, 7 ≤ r.w+r.h →
      a*(r.w*r.h)+c ≤ d*(r.w*r.h)+e*(r.w+r.h))
    (hk : (∑ p ∈ shortPairs, penalty a c d e p) ≤ k) :
    a*(∑ r ∈ S, r.w*r.h) + S.card*c ≤
      d*(∑ r ∈ S, r.w*r.h) + e*(∑ r ∈ S, (r.w+r.h)) + k := by
  let T := S.filter fun r => r.w+r.h ≤ 6
  have hi : Set.InjOn sortedPair (T : Set Rect) := by
    intro r hr t ht he
    by_contra hn
    obtain ⟨h₁,h₂⟩ := hd r (mem_filter.mp hr).1 t (mem_filter.mp ht).1 hn
    simp only [sortedPair,Prod.mk.injEq] at he
    omega
  have hsub : T.image sortedPair ⊆ shortPairs := by
    intro p h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hs⟩ := mem_filter.mp hr
    obtain ⟨hw,hh⟩ := hp r hr
    simp only [shortPairs,mem_filter,mem_product,mem_Icc,sortedPair]
    omega
  have hpen := (sum_le_sum_of_subset (f:=penalty a c d e) hsub).trans hk
  rw [sum_image hi] at hpen
  have h : (∑ r ∈ S, (a*(r.w*r.h)+c)) ≤
      ∑ r ∈ S, (d*(r.w*r.h)+e*(r.w+r.h) +
        if r.w+r.h ≤ 6 then penalty a c d e (sortedPair r) else 0) := by
    apply sum_le_sum
    intro r hr
    split_ifs with hs
    · have hprod : min r.w r.h * max r.w r.h = r.w*r.h := by
        rcases le_total r.w r.h with l|l
        · rw [min_eq_left l,max_eq_right l]
        · rw [min_eq_right l,max_eq_left l,mul_comm]
      have hadd : min r.w r.h + max r.w r.h = r.w+r.h := by omega
      simp only [penalty,sortedPair,hprod,hadd]
      omega
    · simpa only [add_zero] using hbig r hr (by omega)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at h
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h ⊢
  exact h.trans (Nat.add_le_add (le_refl _) hpen)

variable {S : Finset Rect}

theorem min_cost (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S) :
    6*S.card ≤ (∑ r ∈ S, (r.w+r.h)) + 13 := by
  have h := shape_estimate (a:=0) (c:=6) (d:=0) (e:=1) (k:=13) hp hd
    (fun r _ hs => by omega) (by decide +kernel)
  omega

theorem min_area (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S) :
    6*S.card ≤ (∑ r ∈ S, r.w*r.h) + 17 := by
  have h := shape_estimate (a:=0) (c:=6) (d:=1) (e:=0) (k:=17) hp hd (by
    intro r hr hs
    obtain ⟨hw,hh⟩ := hp r hr
    have ha : 6 ≤ r.w*r.h := by
      have hw' : 1 ≤ r.w := hw
      have hh' : 1 ≤ r.h := hh
      zify at hw' hh' hs ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hh')]
    omega) (by decide +kernel)
  omega

theorem tile_cost {r : Rect} (hp : ∀ p ∈ S, p.positive)
    (hd : DifferentShapes S) (hr : r ∈ S) :
    r.w+r.h+6*(S.card-1) ≤ (∑ p ∈ S, (p.w+p.h))+13 := by
  have hb := min_cost (S:=S.erase r) (fun p h => hp p (mem_of_mem_erase h))
    (hd.subset (erase_subset r _))
  rw [card_erase_of_mem hr] at hb
  have := sum_erase_add S (fun p => p.w+p.h) hr
  omega

private theorem chord {m k : ℕ} (hp : ∀ r ∈ S, r.positive)
    (hd : DifferentShapes S) (hm : ∀ r ∈ S, r.w+r.h ≤ m)
    (hk : (∑ p ∈ shortPairs, penalty 4 (6*m) 0 (m+6) p) ≤ k) :
    4*(∑ r ∈ S, r.w*r.h) + S.card*(6*m) ≤
      (m+6)*(∑ r ∈ S, (r.w+r.h)) + k := by
  have h := shape_estimate hp hd (k:=k) (a:=4) (c:=6*m) (d:=0) (e:=m+6) (by
    intro r hr hs
    have hu := hm r hr
    have hs' : 6 ≤ r.w+r.h := by omega
    zify at hs' hu ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs'),
      sq_nonneg ((r.w:ℤ)-r.h)]) hk
  simpa only [zero_mul,zero_add] using h

theorem small_seven (hp : ∀ r ∈ S, r.positive) (hd : DifferentShapes S)
    (hc : S.card = 7) (hc' : (∑ r ∈ S, (r.w+r.h)) ≤ 30) :
    (∑ r ∈ S, r.w*r.h) ≤ 33 := by
  have h := shape_estimate (a:=1) (c:=16) (d:=0) (e:=4) (k:=25) hp hd (by
    intro r hr hs
    have hmax := tile_cost hp hd hr
    have he : r.w+r.h = 7 := by omega
    have ha : r.w*r.h ≤ 12 := by
      zify at he ⊢
      nlinarith [sq_nonneg ((r.w:ℤ)-r.h)]
    omega) (by decide +kernel)
  omega

theorem feasible {n : ℕ} (ht : Tiling (square n) S) (hd : DifferentShapes S)
    (hc : S.card = 8) : 6 ≤ n := by
  have h := min_area (fun r hr => (ht.1.1 r hr).1) hd
  rw [ht.area] at h
  simp only [square] at h
  by_contra bad
  have : n*n ≤ 5*5 := Nat.mul_le_mul (by omega) (by omega)
  omega


/-- A wall below the claimed optimum forces an exceptionally large tile.
The last two thresholds leave two residual cases handled geometrically. -/
theorem giant {n : ℕ} (ht : Tiling (square n) S) (hd : DifferentShapes S)
    (hc : S.card = 8) (hlo : 7 ≤ n) (hhi : n ≤ 13)
    (hcost : (∑ r ∈ S, (r.w+r.h)) ≤ 3*n+
      (if n≤9 then 16 else if n≤12 then 15 else 14)) :
    (n=12 ∧ ∃ r ∈ S, 21 ≤ r.w+r.h) ∨ (n=13 ∧ ∃ r ∈ S, 24 ≤ r.w+r.h) := by
  have hp : ∀ r ∈ S, r.positive := fun r hr => (ht.1.1 r hr).1
  have ha : (∑ r ∈ S, r.w*r.h) = n*n := ht.area
  have hlim := fun r (hr : r ∈ S) => tile_cost hp hd hr
  by_contra bad
  have h12 : n=12 → ∀ r ∈ S, r.w+r.h ≤ 20 := by
    intro hh r hr
    by_contra h
    exact bad (.inl ⟨hh,r,hr,by omega⟩)
  have h13 : n=13 → ∀ r ∈ S, r.w+r.h ≤ 23 := by
    intro hh r hr
    by_contra h
    exact bad (.inr ⟨hh,r,hr,by omega⟩)
  interval_cases n <;> norm_num at hcost
  · have h := chord (m:=8) (k:=52) hp hd (fun r hr => by have := hlim r hr; omega) (by decide +kernel)
    omega
  · have h := chord (m:=11) (k:=88) hp hd (fun r hr => by have := hlim r hr; omega) (by decide +kernel)
    omega
  · have h := chord (m:=14) (k:=124) hp hd (fun r hr => by have := hlim r hr; omega) (by decide +kernel)
    omega
  · have h := chord (m:=16) (k:=150) hp hd (fun r hr => by have := hlim r hr; omega) (by decide +kernel)
    omega
  · have h := chord (m:=19) (k:=189) hp hd (fun r hr => by have := hlim r hr; omega) (by decide +kernel)
    omega
  · have h := chord (m:=20) (k:=202) hp hd (h12 rfl) (by decide +kernel)
    omega
  · have h := chord (m:=23) (k:=241) hp hd (h13 rfl) (by decide +kernel)
    omega

end RectangleDoubling.Nine
#print axioms RectangleDoubling.Nine.giant
#print axioms RectangleDoubling.Nine.min_cost
#print axioms RectangleDoubling.Nine.min_area
#print axioms RectangleDoubling.Nine.tile_cost
#print axioms RectangleDoubling.Nine.small_seven
#print axioms RectangleDoubling.Nine.feasible

/-!
# Eight distinct rectangles in squares of sides six through thirteen

The side-12 layout extends the side-11 layout by widening the full-height
tile and extending the first row of the three-unit strip on the right.
-/
namespace RectangleDoubling.Nine
open Finset

def layout9 (n : ℕ) : Finset Rect :=
  match n with
  | 6 => {⟨0,0,3,3⟩,⟨3,0,2,4⟩,⟨5,0,1,5⟩,⟨0,3,2,2⟩,
      ⟨2,3,1,1⟩,⟨2,4,3,1⟩,⟨0,5,4,1⟩,⟨4,5,2,1⟩}
  | 7 => {⟨0,0,4,5⟩,⟨4,0,3,3⟩,⟨4,3,2,3⟩,⟨6,3,1,4⟩,
      ⟨0,5,2,2⟩,⟨2,5,1,2⟩,⟨3,5,1,1⟩,⟨3,6,3,1⟩}
  | 8 => {⟨0,0,6,6⟩,⟨6,0,2,4⟩,⟨6,4,2,3⟩,⟨0,6,4,1⟩,
      ⟨4,6,2,2⟩,⟨0,7,3,1⟩,⟨3,7,1,1⟩,⟨6,7,2,1⟩}
  | 9 => {⟨0,0,7,8⟩,⟨7,0,2,3⟩,⟨7,3,1,4⟩,⟨8,3,1,3⟩,
      ⟨8,6,1,1⟩,⟨7,7,2,2⟩,⟨0,8,5,1⟩,⟨5,8,2,1⟩}
  | 10 => {⟨0,0,8,9⟩,⟨8,0,2,4⟩,⟨8,4,2,3⟩,⟨8,7,2,2⟩,
      ⟨0,9,4,1⟩,⟨4,9,3,1⟩,⟨7,9,2,1⟩,⟨9,9,1,1⟩}
  | 11 => {⟨0,0,8,11⟩,⟨8,0,3,3⟩,⟨8,3,2,4⟩,⟨10,3,1,3⟩,
      ⟨10,6,1,2⟩,⟨8,7,2,2⟩,⟨10,8,1,1⟩,⟨8,9,3,2⟩}
  | 12 => {⟨0,0,9,12⟩,⟨9,0,3,4⟩,⟨9,4,2,4⟩,⟨11,4,1,3⟩,
      ⟨11,7,1,2⟩,⟨9,8,2,2⟩,⟨11,9,1,1⟩,⟨9,10,3,2⟩}
  | _ => {⟨0,2,13,11⟩,⟨0,0,2,2⟩,⟨2,0,3,2⟩,⟨5,0,2,1⟩,
      ⟨7,0,6,1⟩,⟨5,1,1,1⟩,⟨6,1,3,1⟩,⟨9,1,4,1⟩}

theorem layout9_packing {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 13) :
    Packing (square n) (layout9 n) := by
  constructor
  · unfold Rect.positive Rect.fits
    interval_cases n <;> decide
  · have sep : ∀ r ∈ layout9 n, ∀ s ∈ layout9 n, r ≠ s →
        r.x+r.w ≤ s.x ∨ s.x+s.w ≤ r.x ∨ r.y+r.h ≤ s.y ∨ s.y+s.h ≤ r.y := by
      interval_cases n <;> decide
    intro r hr s hs hne
    have h := sep r hr s hs hne
    apply disjoint_left.mpr
    intro p hp hq
    simp only [Rect.mem_cells] at hp hq
    omega

theorem layout9_area {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 13) :
    (∑ r ∈ layout9 n, r.w*r.h) = (square n).w * (square n).h := by
  interval_cases n <;> decide

theorem layout9_shapes {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 13) :
    DifferentShapes (layout9 n) := by
  interval_cases n <;> unfold DifferentShapes <;> decide

theorem eight_upper {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 13) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card = 8 ∧
      wall (square n) S = (n:ℤ)+(if n=6 then 18 else if n≤9 then 17 else if n≤12 then 16 else 15) := by
  refine ⟨layout9 n,(layout9_packing hn hn').tiling_of_area (layout9_area hn hn'),
    layout9_shapes hn hn',?_,?_⟩
  all_goals interval_cases n <;> decide

end RectangleDoubling.Nine
#print axioms RectangleDoubling.Nine.layout9_packing
#print axioms RectangleDoubling.Nine.layout9_area
#print axioms RectangleDoubling.Nine.layout9_shapes
#print axioms RectangleDoubling.Nine.eight_upper

namespace RectangleDoubling.Nine
open Finset

private theorem twelve {S : Finset Rect} (ht : Tiling (square 12) S)
    (hd : DifferentShapes S) (hc : S.card = 8)
    (hs : (∑ p ∈ S, (p.w+p.h)) ≤ 51) {r : Rect} (hr : r ∈ S) (hm : 21 ≤ r.w+r.h) :
    False := by
  have hp : ∀ p ∈ S.erase r, p.positive := fun p h => (ht.1.1 p (mem_of_mem_erase h)).1
  have hd' := hd.subset (erase_subset r S)
  have hc' : (S.erase r).card=7 := by rw [card_erase_of_mem hr,hc]
  have sumA := sum_erase_add S (fun p => p.w*p.h) hr
  rw [ht.area] at sumA
  simp only [square] at sumA
  have sumP := sum_erase_add S (fun p => p.w+p.h) hr
  have hf := (ht.1.1 r hr).2
  simp only [Rect.fits,square] at hf
  have hl := min_area hp hd'
  have hu := small_seven hp hd' hc' (by omega)
  have hp' : 12*(r.w+r.h) ≤ r.w*r.h+144 := by
    have hw : r.w ≤ 12 := by omega
    have hh : r.h ≤ 12 := by omega
    zify at hw hh ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hh)]
  have he : r.w+r.h = 21 := by omega
  have ha : 4*(r.w*r.h) ≤ 441 := by
    zify at he ⊢
    nlinarith [sq_nonneg ((r.w:ℤ)-r.h)]
  omega

private theorem thirteen {S : Finset Rect} (ht : Tiling (square 13) S)
    (hd : DifferentShapes S) (hc : S.card = 8)
    (hs : (∑ p ∈ S, (p.w+p.h)) ≤ 53) {r : Rect} (hr : r ∈ S) (hm : 24 ≤ r.w+r.h) :
    False := by
  have hp : ∀ p ∈ S.erase r, p.positive := fun p h => (ht.1.1 p (mem_of_mem_erase h)).1
  have hd' := hd.subset (erase_subset r S)
  have hc' : (S.erase r).card=7 := by rw [card_erase_of_mem hr,hc]
  have sumA := sum_erase_add S (fun p => p.w*p.h) hr
  rw [ht.area] at sumA
  simp only [square] at sumA
  have sumP := sum_erase_add S (fun p => p.w+p.h) hr
  have hf := (ht.1.1 r hr).2
  simp only [Rect.fits,square] at hf
  have hl := min_area hp hd'
  have hcost := min_cost hp hd'
  have hgap := gap hp hd' hc' (by omega) (fun p h => by
    have := tile_cost hp hd' h
    omega)
  have hpair : r.w=12 ∧ r.h=12 := by
    have hor : (r.w=11 ∧ r.h=13) ∨ (r.w=13 ∧ r.h=11) ∨ (r.w=12 ∧ r.h=12) := by omega
    rcases hor with ⟨hw,hh⟩|⟨hw,hh⟩|h
    · rw [hw,hh] at sumA
      omega
    · rw [hw,hh] at sumA
      omega
    · exact h
  have ha : (∑ p ∈ S.erase r, (p.w*p.h + 1)) =
      ∑ p ∈ S.erase r, (p.w+p.h) := by
    apply sum_congr rfl
    intro p h
    obtain ⟨hne,hpS⟩ := mem_erase.mp h
    have sep := Rect.separation (hp p h) (ht.1.1 r hr).1 (ht.1.2 hpS hr hne)
    have hfit := (ht.1.1 p hpS).2
    simp only [Rect.fits,square] at hfit
    obtain ⟨hw,hh⟩ := hp p h
    have hor : p.w=1 ∨ p.h=1 := by omega
    rcases hor with h'|h' <;> simp [h',add_comm]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ha
  have low : 25 ≤ ∑ p ∈ S.erase r, p.w*p.h := by omega
  have high : (∑ p ∈ S.erase r, (p.w+p.h)) ≤ 29 := by omega
  have clash : 32 ≤ (29:ℕ) := calc
    32 = 25 + 7 := rfl
    _ ≤ (∑ p ∈ S.erase r, p.w*p.h) + (S.erase r).card := Nat.add_le_add low hc'.ge
    _ = ∑ p ∈ S.erase r, (p.w+p.h) := ha
    _ ≤ 29 := high
  exact (by decide : ¬ (32:ℕ) ≤ 29) clash

theorem tight {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) (hc : S.card = 8) (hn : 6 ≤ n) (hn' : n ≤ 13) :
    (n:ℤ)+(if n=6 then 18 else if n≤9 then 17 else if n≤12 then 16 else 15)
      ≤ wall (square n) S := by
  by_contra h
  simp only [wall,square] at h
  by_cases he : n=6
  · subst n
    rw [if_pos rfl] at h
    exact six ht hd hc (by omega)
  have hcost : (∑ r ∈ S, (r.w+r.h)) ≤ 3*n+
      (if n≤9 then 16 else if n≤12 then 15 else 14) := by
    split_ifs at h ⊢ <;> omega
  rcases giant ht hd hc (by omega) hn' hcost with ⟨rfl,r,hr,hm⟩|⟨rfl,r,hr,hm⟩
  · norm_num at hcost
    exact twelve ht hd hc hcost hr hm
  · norm_num at hcost
    exact thirteen ht hd hc hcost hr hm

end RectangleDoubling.Nine
#print axioms RectangleDoubling.Nine.tight

/-!
# Eight rectangles for side lengths at least fourteen

At side 28 the seven widths 1, 2, 3, 4, 5, 6, n − 21 become distinct.
The first six pieces are the bottom strip of the side-21 construction.
-/
namespace RectangleDoubling.Nine
open Finset
open Eight (topTile stick1 stick2 stick3 stick4 stick5 stick6)

def firstSix : Finset Rect := {stick1,stick2,stick3,stick4,stick5,stick6 21}
def stick7 (n : ℕ) : Rect := ⟨21,0,n-21,1⟩
def largeLayout (n : ℕ) : Finset Rect := insert (topTile n) (insert (stick7 n) firstSix)

theorem firstSix_bounds {r : Rect} (hr : r ∈ firstSix) :
    r ∈ Eight.largeConstruction 21 ∧ r.x+r.w ≤ 21 ∧ r.y = 0 ∧ r.h = 1 ∧ r.w ≤ 6 := by
  refine ⟨show r ∈ insert (topTile 21) firstSix from mem_insert_of_mem hr,?_⟩
  simp only [firstSix,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem large_cases {n : ℕ} {r : Rect} (hr : r ∈ largeLayout n) :
    r = topTile n ∨ r = stick7 n ∨
    r ∈ Eight.largeConstruction 21 ∧ r.x+r.w ≤ 21 ∧ r.y = 0 ∧ r.h = 1 ∧ r.w ≤ 6 := by
  simp only [largeLayout,mem_insert] at hr
  exact hr.imp_right (fun h => h.imp_right firstSix_bounds)

theorem large_packing {n : ℕ} (h : 28 ≤ n) : Packing (square n) (largeLayout n) := by
  have hp := Eight.largeConstruction_packing 21 (by decide)
  constructor
  · intro r hr
    rcases large_cases hr with rfl|rfl|⟨hr',_⟩
    · simp only [Rect.positive,Rect.fits,square,topTile]
      omega
    · simp only [Rect.positive,Rect.fits,square,stick7]
      omega
    · obtain ⟨hpos,hfit⟩ := hp.1 r hr'
      refine ⟨hpos,?_⟩
      simp only [Rect.fits,square] at hfit ⊢
      omega
  · intro r hr s hs hne
    simp only [Finset.mem_coe] at hr hs
    rcases large_cases hr with rfl|rfl|⟨hr',br⟩ <;>
      rcases large_cases hs with rfl|rfl|⟨hs',bs⟩
    all_goals try exact False.elim (hne rfl)
    all_goals try exact hp.2 hr' hs' hne
    all_goals
      apply disjoint_left.mpr
      intro p h₁ h₂
      simp only [Rect.mem_cells,topTile,stick7] at h₁ h₂
      omega

theorem large_shapes {n : ℕ} (h : 28 ≤ n) : DifferentShapes (largeLayout n) := by
  have hd := Eight.largeConstruction_shapes 21 (by decide)
  intro r hr s hs hne
  rcases large_cases hr with rfl|rfl|⟨hr',br⟩ <;>
    rcases large_cases hs with rfl|rfl|⟨hs',bs⟩
  all_goals try exact False.elim (hne rfl)
  all_goals try exact hd r hr' s hs' hne
  all_goals
    simp only [topTile,stick7]
    omega

theorem large_min {n : ℕ} (h : 28 ≤ n) : MinimumWall n 8 ((n:ℤ)+6) := by
  have hsum (f : Rect → ℕ) : (∑ r ∈ largeLayout n, f r) =
      f (topTile n)+f (stick7 n)+f stick1+f stick2+f stick3+f stick4+f stick5+f (stick6 21) := by
    simp [largeLayout,firstSix,topTile,stick7,stick1,stick2,stick3,stick4,stick5,stick6,
      Rect.mk.injEq]
    omega
  have h1 : n-1+1 = n := by omega
  have h21 : n-21+21 = n := by omega
  refine ⟨⟨largeLayout n,(large_packing h).tiling_of_area ?_,large_shapes h,?_,?_⟩,?_⟩
  · rw [hsum]
    have hmul : n*(n-1)+n = n*n := by
      simpa only [mul_add,mul_one] using congrArg (n * ·) h1
    simp only [square,topTile,stick7,stick1,stick2,stick3,stick4,stick5,stick6,mul_one]
    omega
  · simp [largeLayout,firstSix,topTile,stick7,stick1,stick2,stick3,stick4,stick5,stick6,
      Rect.mk.injEq]
  · simp only [wall,square]
    rw [hsum]
    simp only [topTile,stick7,stick1,stick2,stick3,stick4,stick5,stick6]
    omega
  · intro S ht _ hc
    have hl := Seven.square_cost ht (by omega) (by omega)
    simp only [wall,square]
    omega

theorem middle {n : ℕ} (h : 14 ≤ n) (h' : n < 28) :
    MinimumWall n 8 ((n:ℤ)+(if n < 17 then 13 else 12)) := by
  by_cases hm : n < 17
  · have e : (n:ℤ)+(if n < 17 then 13 else 12) = (n:ℤ)+2*↑(8:ℕ)-3 := by
      rw [if_pos hm]
      omega
    rw [e]
    exact Stair.next_minimum n 8 (by decide) (by omega) (by omega) (by omega)
  · have e : (n:ℤ)+(if n < 17 then 13 else 12) = (n:ℤ)+2*↑(8:ℕ)-4 := by
      rw [if_neg hm]
      omega
    rw [e]
    exact doubling_extended n 8 (by decide) (by omega) (by omega)

end RectangleDoubling.Nine

#print axioms RectangleDoubling.Nine.firstSix_bounds
#print axioms RectangleDoubling.Nine.large_cases
#print axioms RectangleDoubling.Nine.large_packing
#print axioms RectangleDoubling.Nine.large_shapes
#print axioms RectangleDoubling.Nine.large_min
#print axioms RectangleDoubling.Nine.middle

/-!
# Counting missing boxes in both split layers at once

Every box missing from one split layer other than the full box is confined
to the other split layer. The two collections are disjoint, have the same
projected area, and between them contain at most one unit cube.
-/
namespace CuboidDoubling
open Finset FaultFree

private theorem thin_unit_bound {n : ℕ} {R S : Finset Box} (ht : Tiling n S)
    (hd : Unequal S) (hsub : R ⊆ S) (hx : ∀ r ∈ R, r.x.len = 1) :
    2*R.card ≤ axial R + 1 := by
  have normal : ∀ r ∈ R, area r = 1 → shape r = 1 ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
    intro r hr ha
    obtain ⟨_,hy,hz⟩ := ht.1 r (hsub hr)
    have hy' := Segment.pos hy
    have hz' := Segment.pos hz
    have hyl := Nat.le_mul_of_pos_right r.y.len hz'
    have hzl := Nat.le_mul_of_pos_left r.z.len hy'
    unfold area at ha
    rw [shape,hx r hr,show r.y.len = 1 by omega,show r.z.len = 1 by omega]
  have unique : (R.filter (fun r => area r = 1)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hpa⟩ := mem_filter.mp hp
    obtain ⟨hq,hqa⟩ := mem_filter.mp hq
    exact hd (hsub hp) (hsub hq) ((normal p hp hpa).trans (normal q hq hqa).symm)
  have hsum : (∑ _r ∈ R, 2) ≤ ∑ r ∈ R, (area r + if area r = 1 then 1 else 0) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨_,hy,hz⟩ := ht.1 r (hsub hr)
    have h : 0 < area r := Nat.mul_pos (Segment.pos hy) (Segment.pos hz)
    split_ifs <;> omega
  rw [sum_add_distrib,← sum_filter] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  change R.card*2 ≤ (∑ x ∈ R, area x) + (R.filter (fun r => area r = 1)).card*1 at hsum
  unfold axial
  omega

private theorem missing_info {S : Finset Box} {n i j : ℕ} (ht : Tiling n S)
    (hk : 3 ≤ S.card) (hc : axial S < 3*(n*n))
    (hi : i < n) (hwi : ¬ Whole n S i) {p : Box} (hp : p ∈ S) (hf : Full n p)
    (htwo : ∀ l, l < n → ¬ Whole n S l → l=i ∨ l=j) :
    let R := S \ insert p (layer S i)
    R.card + ((layer S i).card + 1) = S.card ∧
    axial R + (n*n+n*n) = axial S ∧
    ∀ r ∈ R, r ∈ layer S j ∧ r.x.len = 1 := by
  let L := insert p (layer S i)
  have hnot : p ∉ layer S i := fun h => hwi ⟨p,h,hf⟩
  have hsub : L ⊆ S := insert_subset hp (layer_sub S i)
  have hsum : axial L = n*n+n*n := by
    dsimp only [L,axial]
    rw [sum_insert hnot,hf.area_eq,layer_area ht hi]
  have hcard : L.card = (layer S i).card + 1 := card_insert_of_notMem hnot
  have hsize := card_sdiff_add_card_eq_card hsub
  have htot : axial (S \ L) + axial L = axial S := sum_sdiff hsub
  rw [hcard] at hsize
  rw [hsum] at htot
  refine ⟨hsize,htot,?_⟩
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
  have hlo : r.x.lo ∈ r.x.cells := mem_Ico.mpr ⟨le_rfl,(ht.1 r hr).1.1⟩
  have heq : r.x.lo = j := mem_singleton.mp (hinc hlo)
  have h := card_le_card hinc
  rw [Segment.card_cells,card_singleton] at h
  have := Segment.pos (ht.1 r hr).1
  have hj : j ∈ r.x.cells := by rw [← heq]; exact hlo
  exact ⟨mem_filter.mpr ⟨hr,hj⟩,by omega⟩

private theorem missing_pair {S : Finset Box} {n i j : ℕ} (ht : Tiling n S)
    (hd : Unequal S) (hk : 3 ≤ S.card) (hc : axial S < 3*(n*n))
    (hi : i < n) (hj : j < n) (hwi : ¬ Whole n S i) (hwj : ¬ Whole n S j)
    {p : Box} (hp : p ∈ S) (hf : Full n p)
    (htwo : ∀ l, l < n → ¬ Whole n S l → l=i ∨ l=j) :
    2*(n*n) + 2*S.card ≤ axial S + (layer S i).card + (layer S j).card + 2 := by
  let A := S \ insert p (layer S i)
  let B := S \ insert p (layer S j)
  obtain ⟨hca,haa,hla⟩ := missing_info ht hk hc hi hwi hp hf htwo
  obtain ⟨hcb,hab,hlb⟩ := missing_info ht hk hc hj hwj hp hf
    (fun l hl hw => (htwo l hl hw).symm)
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro r ha hb
    exact (mem_sdiff.mp hb).2 (mem_insert.mpr (Or.inr (hla r ha).1))
  have hsub : A ∪ B ⊆ S :=
    union_subset (fun _ ha => (mem_sdiff.mp ha).1) (fun _ hb => (mem_sdiff.mp hb).1)
  have hthin : ∀ r ∈ A ∪ B, r.x.len = 1 := by
    intro r hr
    rcases mem_union.mp hr with ha|hb
    · exact (hla r ha).2
    · exact (hlb r hb).2
  have hsum := thin_unit_bound ht hd hsub hthin
  have hadd : axial (A ∪ B) = axial A + axial B := sum_union hdis
  rw [card_union_of_disjoint hdis,hadd] at hsum
  dsimp only [A,B] at hsum
  omega

/-!
# Transfer to distinct cuboids

An attained wall minimum w now suffices up to min(n², 4n, 2n+2m−4).
-/
private theorem fault_two_layers_sharp {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+4 ≤ 2*n+2*m) (hf : XFault n S) :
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
        · have hpair := missing_pair ht hd (by omega) hc hi hj hwi hwj hp hf htwo
          omega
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

private theorem lower_two_layers_sharp {n m w : ℕ} {S : Finset Box}
    (ht : Tiling n S) (hd : Unequal S) (hs : S.card = m+1)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hw : RectangleDoubling.MinimumWall n m (w : ℤ))
    (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+4 ≤ 2*n+2*m) :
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
          simpa only [sum_semi_rot] using fault_two_layers_sharp ht.rot.rot hd.rot.rot
            (by rw [card_rot,card_rot,hs]) hn hm hw hb h4 hsmall hf
        · have hf : XFault n (S.image Box.rot) := by
            refine ⟨i,h0,hi,?_⟩
            rintro ⟨p,hp,hp'⟩
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
            exact hy ⟨q,hq,hp'⟩
          simpa only [sum_semi_rot] using fault_two_layers_sharp ht.rot hd.rot
            (by rw [card_rot,hs]) hn hm hw hb h4 hsmall hf
      · exact fault_two_layers_sharp ht hd hs hn hm hw hb h4 hsmall ⟨i,h0,hi,hx⟩
    · exact (h (fun _ hi' => (hi hi').elim)).elim
  · exact (h (fun h0' => (h0 h0').elim)).elim

theorem surface_two_layers_sharp {n m w : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hw : RectangleDoubling.MinimumWall n m (w : ℤ)) (hb : w ≤ n*n) (h4 : w ≤ 4*n) (hsmall : w+4 ≤ 2*n+2*m) :
    SurfaceMinimum n (m+1) (8*n*n+2*w) := by
  rw [show 8*n*n+2*w = 2*(4*n*n+w) by ring]
  exact surface_of_cell (by omega)
    ⟨extrude hn hw, fun _ ht hd hs => lower_two_layers_sharp ht hd hs hn hm hw hb h4 hsmall⟩

end CuboidDoubling
#print axioms CuboidDoubling.surface_two_layers_sharp

/-!
# Eight rectangles and nine unequal cuboids

In the range where the square tiling exists its optimum determines the
cube optimum, including the extremal transfer case n = 6.
-/
namespace RectangleDoubling.Nine

def value (n : ℕ) : ℕ :=
  n + if n=6 then 18 else if n≤9 then 17 else if n≤12 then 16 else if n=13 then 15
      else if n<17 then 13 else if n<28 then 12 else 6

theorem cell (n : ℕ) (hn : 6 ≤ n) : MinimumWall n 8 (value n : ℤ) := by
  by_cases h13 : n ≤ 13
  · have e : (value n : ℤ) = (n:ℤ)+(if n=6 then 18 else if n≤9 then 17
        else if n≤12 then 16 else 15) := by unfold value; split_ifs <;> omega
    rw [e]
    exact ⟨eight_upper hn h13,fun _ ht hd hc => tight ht hd hc hn h13⟩
  by_cases h28 : n < 28
  · have e : (value n : ℤ) = (n:ℤ)+(if n < 17 then 13 else 12) := by
      unfold value
      split_ifs <;> omega
    rw [e]
    exact middle (by omega) h28
  have e : (value n : ℤ) = (n:ℤ)+6 := by unfold value; split_ifs <;> omega
  rw [e]
  exact large_min (by omega)

theorem nine_all (n : ℕ) (hn : 6 ≤ n) :
    GeometricMinimum n 8 (value n : ℤ) ∧
    CuboidDoubling.SurfaceMinimum n 9 (8*n*n + 2*value n) := by
  have hw := cell n hn
  have h1 : value n ≤ n+18 := by unfold value; split_ifs <;> omega
  have h2 : 6*n ≤ n*n := Nat.mul_le_mul_right n hn
  exact ⟨geometric_of_cell (by omega) hw,
    CuboidDoubling.surface_two_layers_sharp (by omega : 3 ≤ n) (by decide : 2 ≤ 8)
      hw (by omega) (by omega) (by omega)⟩

theorem possible (n : ℕ) (hn : 0 < n) :
    (∃ P : Finset Plate, ClosedTiling n P ∧ UniqueDimensions P ∧ P.card = 8) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨P,ht,hd,hc⟩
    obtain ⟨S,hS,_,he,hf,_⟩ := ht.to_edges hn
    exact feasible hS (hf.mpr hd) (he.trans hc)
  · intro h6
    obtain ⟨P,ht,hd,hc,_⟩ := (nine_all n h6).1.1
    exact ⟨P,ht,hd,hc⟩

example : CuboidDoubling.SurfaceMinimum 6 9 336 := (nine_all 6 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 7 9 440 := (nine_all 7 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 8 9 562 := (nine_all 8 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 9 9 700 := (nine_all 9 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 10 9 852 := (nine_all 10 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 11 9 1022 := (nine_all 11 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 12 9 1208 := (nine_all 12 (by decide)).2
example : CuboidDoubling.SurfaceMinimum 13 9 1408 := (nine_all 13 (by decide)).2

end RectangleDoubling.Nine
#print axioms RectangleDoubling.Nine.cell
#print axioms RectangleDoubling.Nine.nine_all
#print axioms RectangleDoubling.Nine.possible
