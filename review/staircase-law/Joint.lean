import GeometryAudit
import CuboidDoubling
import StaircaseLaw

/-!
# Closed geometric tilings for the entire staircase family

The transfer applies because the hypotheses imply the square optimum is
at most twice the side length. Both minima include an attaining example.
-/
namespace RectangleDoubling.Ladder

theorem joint {n m s : ℕ} (hs : 3 ≤ s) (hm : s+2 ≤ m)
    (hn : price m s ≤ n) (htk : price m s + 8 ≤ 3*m)
    (hlo : cut m s ≤ 4*n+4) (hhi : 4*n+4 < cut m (s-1)) :
    GeometricMinimum n m ((n:ℤ)+price m s) ∧
    CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*(n+price m s)) := by
  have hp := price_eq hm
  have hw := staircase hs hm hn htk hlo hhi
  refine ⟨geometric_of_cell (by omega) hw,?_⟩
  rw [← Nat.cast_add] at hw
  exact CuboidDoubling.surface_transfer (by omega) (by omega) hw (by omega)

theorem uniform {n m s : ℕ} (hs : 4 ≤ s) (hm : s*s+8 ≤ m)
    (hlo : start m s ≤ n) (hhi : n < start m (s-1)) :
    GeometricMinimum n m ((n:ℤ)+price m s) ∧
    CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*(n+price m s)) := by
  obtain ⟨hh,ht,hw,_⟩ := extensive hs hm
  rw [start_iff] at hlo
  have h : 4*n+4 < cut m (s-1) := by
    by_contra! h
    exact (not_le.mpr hhi) ((start_iff _ _ _).mpr h)
  exact joint (by omega) hh (by omega) ht hlo h

theorem geometric_drops (d : ℕ) (hd : 1 ≤ d) :
    ∃ n m : ℕ, ∃ w : ℤ, 0 < n ∧
      GeometricMinimum n m (w+d) ∧ GeometricMinimum (n+1) m w := by
  obtain ⟨n,m,w,hn,h₁,h₂⟩ := drops d hd
  exact ⟨n,m,w,hn,geometric_of_cell hn h₁,geometric_of_cell (by omega) h₂⟩

example : GeometricMinimum 17 9 34 ∧ CuboidDoubling.SurfaceMinimum 17 10 2380 :=
  joint (n:=17) (m:=9) (s:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : GeometricMinimum 18 9 35 ∧ CuboidDoubling.SurfaceMinimum 18 10 2662 :=
  joint (n:=18) (m:=9) (s:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : GeometricMinimum 19 9 34 ∧ CuboidDoubling.SurfaceMinimum 19 10 2956 :=
  joint (n:=19) (m:=9) (s:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end RectangleDoubling.Ladder
#print axioms RectangleDoubling.Ladder.joint
#print axioms RectangleDoubling.Ladder.uniform
#print axioms RectangleDoubling.Ladder.geometric_drops
