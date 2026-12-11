import TinyReduction
import TinyUpper
import NineBoxes

/-!
# Three complete columns of the minimum surface function

For each of seven, eight and nine pieces the first feasible side is four.
The three entries at side four and the nine-box entry at side five use
the sorted-dimension certificates. Larger sides use the square results.
-/
namespace CuboidDoubling.Tiny
open Finset FaultFree

theorem small_exact {n k s : ℕ}
    (h : (n=4 ∧ k=7 ∧ s=85) ∨ (n=4 ∧ k=8 ∧ s=90) ∨
      (n=4 ∧ k=9 ∧ s=97) ∨ (n=5 ∧ k=9 ∧ s=135)) :
    SurfaceMinimum n k (2*s) := by
  apply surface_of_cell (by omega)
  refine ⟨attain h,?_⟩
  intro S ht hd hc
  obtain ⟨T,hv,hs,hk,ha,he⟩ := reduce ht hd
  obtain ⟨tree,hok⟩ := certificate h
  rw [← he]
  exact sound tree hok (fun p hp => mem_pool (hv p hp)) hs (hk.trans hc) ha

theorem too_small {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3)
    {P : Finset Brick} (ht : ClosedTiling n P) (hd : Distinct P) (hk : 7 ≤ P.card) : False := by
  classical
  obtain ⟨S,hs,rfl⟩ := (closed_iff_cell hn).mp ht
  rw [card_image_iff.mpr hs.place_injOn] at hk
  obtain ⟨T,hv,_,hc,ha,_⟩ := reduce hs ((place_shape hs).mp hd)
  have h3 : ∀ p ∈ T, valid 3 p := by
    intro p hp
    have h := hv p hp
    unfold valid at h ⊢
    omega
  have he := impossible h3 (by omega)
  have hn3 : n*n*n ≤ 3*3*3 := Nat.mul_le_mul (Nat.mul_le_mul hn' hn') hn'
  omega

end CuboidDoubling.Tiny

namespace CuboidDoubling
open FaultFree

/-- Used only for k = 7, 8, 9 and n ≥ 4. -/
def columnValue (n k : ℕ) : ℕ :=
  if n=4 then (if k=7 then 170 else if k=8 then 180 else 194)
  else if k=7 then 8*n*n+2*n+(if n≤7 then 18 else if n≤14 then 16 else 8)
  else if k=8 then 8*n*n+2*RectangleDoubling.Eight.value n
  else if n=5 then 270 else 8*n*n+2*RectangleDoubling.Nine.value n

theorem complete_columns {n k : ℕ} (hn : 4 ≤ n) (hk : 7 ≤ k) (hk' : k ≤ 9) :
    SurfaceMinimum n k (columnValue n k) := by
  by_cases h4 : n=4
  · subst n
    interval_cases k
    · exact Tiny.small_exact (s:=85) (Or.inl ⟨rfl,rfl,rfl⟩)
    · exact Tiny.small_exact (s:=90) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    · exact Tiny.small_exact (s:=97) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  interval_cases k
  · simpa [columnValue,h4] using
      (RectangleDoubling.Seven.seven_all n (by omega)).2
  · simpa [columnValue,h4] using (RectangleDoubling.Eight.eight_all n (by omega)).2
  · by_cases h5 : n=5
    · subst n
      exact Tiny.small_exact (s:=135) (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
    simpa [columnValue,h4,h5] using (RectangleDoubling.Nine.nine_all n (by omega)).2

theorem columns_feasible {n k : ℕ} (hn : 0 < n) (hk : 7 ≤ k) (hk' : k ≤ 9) :
    (∃ P : Finset Brick, ClosedTiling n P ∧ Distinct P ∧ P.card=k) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨P,ht,hd,hc⟩
    by_contra h
    exact Tiny.too_small hn (by omega) ht hd (by omega)
  · intro h4
    obtain ⟨P,ht,hd,hc,_⟩ := (complete_columns h4 hk hk').1
    exact ⟨P,ht,hd,hc⟩

example : SurfaceMinimum 4 7 170 := complete_columns (by decide) (by decide) (by decide)
example : SurfaceMinimum 4 8 180 := complete_columns (by decide) (by decide) (by decide)
example : SurfaceMinimum 4 9 194 := complete_columns (by decide) (by decide) (by decide)
example : SurfaceMinimum 5 9 270 := complete_columns (by decide) (by decide) (by decide)
example : SurfaceMinimum 6 9 336 := complete_columns (by decide) (by decide) (by decide)

end CuboidDoubling

#print axioms CuboidDoubling.Tiny.small_exact
#print axioms CuboidDoubling.Tiny.too_small
#print axioms CuboidDoubling.complete_columns
#print axioms CuboidDoubling.columns_feasible
