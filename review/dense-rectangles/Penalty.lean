import RowPrice
import Gap
import GeometryAudit
import Mathlib.Data.Nat.Sqrt

/-!
# A strict area penalty

Missing shapes far inside the cheapest triangle cannot all be replaced at
the same price. The second triangle charges the entire area shortfall.
-/

namespace RectangleDoubling.Dense
open Finset

def shapeRow (s h : ℕ) : Finset (ℕ × ℕ) :=
  (range (2*(s-(h+1))+1)).image (fun j => (h+1,h+1+j))

def cheap (s : ℕ) : Finset (ℕ × ℕ) :=
  (range s).biUnion (shapeRow s)

theorem mem_cheap {p : ℕ × ℕ} {s : ℕ} :
    p ∈ cheap s ↔ 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1+p.2 ≤ 2*s := by
  constructor
  · intro hp
    obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    rw [mem_range] at hh hj
    dsimp only
    omega
  · rintro ⟨hp,hq,hs⟩
    refine mem_biUnion.mpr ⟨p.1-1,mem_range.mpr (by omega),?_⟩
    refine mem_image.mpr ⟨p.2-p.1,mem_range.mpr (by omega),?_⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem cheap_sum (s : ℕ) (f : ℕ × ℕ → ℤ) :
    ∑ p ∈ cheap s, f p =
      ∑ h ∈ range s, ∑ j ∈ range (2*(s-(h+1))+1), f (h+1,h+1+j) := by
  have dis : (range s : Set ℕ).PairwiseDisjoint (shapeRow s) := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    obtain ⟨k,_,he⟩ := mem_image.mp hq
    have := congrArg Prod.fst he
    dsimp at this
    omega
  unfold cheap
  rw [sum_biUnion dis]
  apply sum_congr rfl
  intro h _
  unfold shapeRow
  rw [sum_image]
  intro i _ j _ he
  have := congrArg Prod.snd he
  dsimp at this
  omega

def price (s t : ℕ) (p : ℕ × ℕ) : ℤ :=
  (s:ℤ)^2 * (2*(s:ℤ)-p.1-p.2) - 2*(t:ℤ)*p.1*p.2

private theorem inside {s d t : ℕ} (he : s=d+t) {p : ℕ × ℕ} (hp : p ∈ cheap d) :
    0 ≤ price s t p := by
  have h := (mem_cheap.mp hp).2.2
  have h' : (p.1:ℤ)+p.2 ≤ 2*(d:ℤ) := by exact_mod_cast h
  have he' : (s:ℤ) = (d:ℤ)+t := by exact_mod_cast he
  have q : ((p.1:ℤ)+p.2)^2 ≤ (2*(s:ℤ))^2 := by
    have hq : (p.1:ℤ)+p.2 ≤ 2*(s:ℤ) := by omega
    exact pow_le_pow_left₀ (by positivity) hq 2
  have a : (p.1:ℤ)*p.2 ≤ (s:ℤ)^2 := by nlinarith only [q,sq_nonneg ((p.1:ℤ)-p.2)]
  have b : 2*(t:ℤ) ≤ 2*(s:ℤ)-p.1-p.2 := by omega
  unfold price
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (s:ℤ)),
    mul_le_mul_of_nonneg_left a (by positivity : (0:ℤ) ≤ 2*t)]

private theorem compare_price {s d t : ℕ} (he : s=d+t) (X : Finset (ℕ × ℕ))
    (ordered : ∀ p ∈ X, 0 < p.1 ∧ p.1 ≤ p.2) :
    ∑ p ∈ X, price s t p ≤
    (s:ℤ)^2 * (∑ p ∈ cheap s, (2*(s:ℤ)-p.1-p.2)) -
      2*(t:ℤ) * (∑ p ∈ cheap d, (p.1:ℤ)*p.2) := by
  let F := fun p : ℕ × ℕ =>
    (s:ℤ)^2 * (2*(s:ℤ)-p.1-p.2) - (if p ∈ cheap d then 2*(t:ℤ)*((p.1:ℤ)*p.2) else 0)
  have su : cheap d ⊆ cheap s := by
    intro p hp
    rw [mem_cheap] at hp ⊢
    omega
  calc
    _ ≤ ∑ p ∈ X, if p ∈ cheap s then F p else 0 := by
      apply sum_le_sum
      intro p hp
      have ho := ordered p hp
      have hn : 0 ≤ 2*(t:ℤ)*p.1*p.2 := by positivity
      by_cases hs : p ∈ cheap s
      · rw [if_pos hs]
        unfold F price
        split <;> linarith only [hn]
      · rw [if_neg hs]
        rw [mem_cheap] at hs
        have h : 2*(s:ℤ)-p.1-p.2 ≤ 0 := by omega
        exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans hn)
    _ ≤ ∑ p ∈ cheap s, F p := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      intro p hp _
      unfold F
      split
      · rename_i hd
        simpa only [price,mul_assoc] using inside he hd
      · have h := (mem_cheap.mp hp).2.2
        rw [sub_zero]
        exact mul_nonneg (sq_nonneg _) (by omega)
    _ = _ := by
      have f : (cheap s).filter (fun p => p ∈ cheap d) = cheap d := by
        ext p
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun h => su h)
      unfold F
      rw [sum_sub_distrib, ← sum_filter, f, ← mul_sum, ← mul_sum]

private def dims (r : Rect) := (min r.w r.h, max r.w r.h)

theorem weighted {n : ℕ} {S : Finset Rect} (ht : Tiling (square n) S)
    (hd : DifferentShapes S) {s d t : ℕ} (he : s=d+t) :
    6*(s:ℤ)^2*(wall (square n) S + 2*n) + (s:ℤ)^2*s*((s:ℤ)-1)*(4*(s:ℤ)+1) + 12*(t:ℤ)*(n:ℤ)^2 ≥
      12*(s:ℤ)^3*S.card+2*(t:ℤ)*(d:ℤ)^2*((d:ℤ)+1)*(2*(d:ℤ)+1) := by
  have inj : Set.InjOn dims S := by
    intro a ha b hb e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    dsimp [dims] at h1 h2
    by_contra hn
    have h := hd a ha b hb hn
    omega
  have h := compare_price he (S.image dims) (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hw,hh⟩ := (ht.1.1 r hr).1
    dsimp only [dims]
    omega)
  rw [sum_image inj,cheap_sum,cheap_sum] at h
  have eq (r : Rect) : price s t (dims r) =
      (s:ℤ)^2*(2*(s:ℤ)-((r.w+r.h:ℕ):ℤ))-2*(t:ℤ)*((r.w*r.h:ℕ):ℤ) := by
    simp only [price,dims,Nat.cast_add,Nat.cast_mul]
    rcases le_total r.w r.h with hw | hw
    · rw [min_eq_left hw,max_eq_right hw]; ring
    · rw [min_eq_right hw,max_eq_left hw]; ring
  simp only [eq] at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum, ← Nat.cast_sum] at h
  have ha := ht.area
  rw [ha] at h
  simp only [square,Nat.cast_mul] at h
  unfold wall
  simp only [square]
  have cost := triangle_cost s
  have area := triangle_pair d
  linarith only [h,congrArg (fun x : ℤ => (s:ℤ)^2*x) cost,
    congrArg (fun x : ℤ => (t:ℤ)*x) area]

/-- Below the area threshold every tiling pays a strict leading-order penalty. -/
theorem penalty {n k : ℕ} (hn : 0 < n) {P : Finset Plate} (ht : ClosedTiling n P)
    (hd : UniqueDimensions P) (hk : 2 ≤ k) (hs : 2*k ≤ P.card.sqrt)
    (ha : k*(3*n^2) + 8*P.card.sqrt^4 ≤ k*P.card.sqrt^4) :
    3*(k:ℤ)^2*(geometricWall n P + 2*n) ≥ (4*(k:ℤ)^2+2)*P.card*P.card.sqrt := by
  obtain ⟨S,hS,_,hc,hdim,hedge⟩ := ht.to_edges hn
  rw [hedge,← hS.wall_eq_sharedLength ⟨hn,hn⟩]
  let s := P.card.sqrt
  let t := s/k
  have hu : k*t ≤ s := Nat.mul_div_le s k
  have hl : s ≤ 2*k*t := by
    have h1 : k*t+s%k = s := Nat.div_add_mod s k
    have h2 := Nat.mod_lt s (by omega : 0 < k)
    rw [mul_assoc]
    change 2*k ≤ s at hs
    omega
  have hts : t ≤ s := Nat.div_le_self _ _
  have he : s = (s-t)+t := by omega
  have h := weighted hS (hdim.mpr hd) he
  rw [hc] at h
  have ss : s^2 ≤ P.card := by simpa only [pow_two] using Nat.sqrt_le P.card
  have mm : P.card ≤ 2*s^2 := by
    have up : P.card < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    change 2*k ≤ s at hs
    nlinarith
  exact area_gap (by change 2*k ≤ s at hs; omega) he hl hu mm ha (area_gain ss h)

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.cheap_sum
#print axioms RectangleDoubling.Dense.weighted
#print axioms RectangleDoubling.Dense.penalty
