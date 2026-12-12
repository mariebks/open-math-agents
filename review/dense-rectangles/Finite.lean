import DenseLower
import Grid
import Finish
import Parameters
import GeometryAudit
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt

/-!
# Matching estimates in the dense regime

The grid has at most one unused end rectangle and at most seven
further rectangles in the margins. The bound holds for all tilings,
including those with no straight cut across the square.
-/

namespace RectangleDoubling.Dense
open Finset

theorem construct {n m d : ℕ} (hd : 10 ≤ d) (hm : m ≤ (d-1)^2)
    (hl : (d-2)^2 ≤ m) (hn : 10*d+30 ≤ n)
    (ha : d^2*(d+1)^2 ≤ 3*(n-8*d)^2) :
    ∃ U : Finset Rect, Tiling (square n) U ∧ DifferentShapes U ∧ U.card = m ∧
      3*(∑ r ∈ U, (r.w+r.h)) ≤ (4*d+1)*m+30*n := by
  obtain ⟨K,C,t,hc,hck,ht,ht6,he,hK,hw,hh⟩ := parameters n m d hd hm hl hn ha
  obtain ⟨S,ts,ds,cs,ps,ss⟩ := core (by omega : 2 ≤ d) hc hK
  have big : d+1 < (K/C+1)*(d+1) := by
    have ge : 1 ≤ K/C := (Nat.le_div_iff_mul_le hc).mpr (by simpa using hck)
    have pos := Nat.mul_pos ge (by omega : 0 < d+1)
    rw [add_mul,one_mul]
    omega
  obtain ⟨U,tu,du,cu,pu⟩ := finish (by omega : 2 ≤ d) (Nat.mul_pos hc (by omega))
    hw big ht ht6 hh ts ds cs ps ss
  refine ⟨U,tu,du,by omega,?_⟩
  have cost : 3*(K*(8*d+2)) ≤ (4*d+1)*m := by
    calc
      _ = (4*d+1)*(6*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  omega

theorem finite {n m : ℕ} (hm : 64 ≤ m) (hn : 10*(m.sqrt+2)+30 ≤ n)
    (ha : (m.sqrt+2)^2*(m.sqrt+3)^2 ≤ 3*(n-8*(m.sqrt+2))^2) :
    ∃ v : ℤ, GeometricMinimum n m v ∧
      4*(m:ℤ)*m.sqrt - 6*(n:ℤ) ≤ 3*v ∧
      3*v ≤ (4*(m.sqrt:ℤ)+9)*m + 24*(n:ℤ) := by
  classical
  have h8 : 8 ≤ m.sqrt := Nat.le_sqrt.mpr (by simpa using hm)
  have ls : m.sqrt^2 ≤ m := by simpa only [pow_two] using Nat.sqrt_le m
  have us : m ≤ (m.sqrt+1)^2 := by
    simpa only [pow_two] using (Nat.lt_succ_sqrt m).le
  obtain ⟨U,tu,du,cu,cost⟩ := construct (by omega : 10 ≤ m.sqrt+2)
    (by simpa using us : m ≤ (m.sqrt+2-1)^2)
    (by simpa using ls : (m.sqrt+2-2)^2 ≤ m) hn ha
  let P (z : ℕ) := ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧
      S.card = m ∧ (∑ r ∈ S, (r.w+r.h)) = z
  have ex : ∃ z, P z := ⟨_,U,tu,du,cu,rfl⟩
  let z := Nat.find ex
  have hz : z ≤ ∑ r ∈ U, (r.w+r.h) := Nat.find_min' ex ⟨U,tu,du,cu,rfl⟩
  obtain ⟨S,ts,ds,cs,ps⟩ := (show P z from Nat.find_spec ex)
  have mn : MinimumWall n m (wall (square n) S) := by
    refine ⟨⟨S,ts,ds,cs,rfl⟩,?_⟩
    intro T tt dt ct
    have h : z ≤ ∑ r ∈ T, (r.w+r.h) := Nat.find_min' ex ⟨T,tt,dt,ct,rfl⟩
    unfold wall
    rw [ps]
    omega
  refine ⟨_,geometric_of_cell (by omega) mn,?_,?_⟩
  · have h := lower ts ds m.sqrt
    rw [cs] at h
    have hs : (m.sqrt:ℤ)^2 ≤ (m:ℤ) := by exact_mod_cast ls
    have hp : (0:ℤ) ≤ m.sqrt := Int.natCast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hs hp]
  · have h : 3*z ≤ (4*(m.sqrt+2)+1)*m+30*n := by omega
    have h' : 3*(z:ℤ) ≤ (4*((m.sqrt:ℤ)+2)+1)*m+30*n := by exact_mod_cast h
    unfold wall
    rw [ps]
    simp only [square]
    linarith

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.construct
#print axioms RectangleDoubling.Dense.finite
