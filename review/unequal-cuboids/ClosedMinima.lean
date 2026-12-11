import GeometryAudit
import Staircase

/-!
# Two consecutive ranges for closed rectangles and cuboids

Each minimum includes an actual tiling and a bound for every eligible
tiling. Coordinates are real, side lengths are positive integers, and
the shapes in each tiling must be distinct up to permutations of axes.
For m ≥ 7 the upper interval ends just before the distinct-stick threshold.
-/

namespace RectangleDoubling.Stair

/-- Both minima on the newly determined interval, including its endpoints. -/
theorem closed_next (n m : ℕ) (hm : 7 ≤ m)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) (hhi : 2*n < (m-3)*(m-2)+4) :
    GeometricMinimum n m ((n:ℤ)+2*m-3) ∧
      CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*n+4*m-6) := by
  have h := next_step n m hm hlo hhi
  exact ⟨geometric_of_cell (by omega) h.1,h.2⟩

/-- The wall drops by one relative to the linear formula at T_(m-3)+2.
The corresponding change in total surface area is two units. -/
theorem closed_ranges (n m : ℕ) (hm : 7 ≤ m)
    (hlo : (m-4)*(m-3)+8 ≤ 2*n) (hhi : 2*n < (m-1)*m) :
    GeometricMinimum n m
      (if 2*n < (m-3)*(m-2)+4 then (n:ℤ)+2*m-3 else (n:ℤ)+2*m-4) ∧
    CuboidDoubling.SurfaceMinimum n (m+1)
      (if 2*n < (m-3)*(m-2)+4 then 8*n*n+2*n+4*m-6 else 8*n*n+2*n+4*m-8) := by
  by_cases h : 2*n < (m-3)*(m-2)+4
  · rw [if_pos h,if_pos h]
    exact closed_next n m hm hlo h
  · rw [if_neg h,if_neg h]
    exact ⟨geometric_extended n m (by omega) (le_of_not_gt h) hhi,
      CuboidDoubling.cuboid_extended n m (by omega) (le_of_not_gt h) hhi⟩

example : GeometricMinimum 10 7 21 ∧ CuboidDoubling.SurfaceMinimum 10 8 842 :=
  closed_next 10 7 (by decide) (by decide) (by decide)

end RectangleDoubling.Stair

#print axioms RectangleDoubling.Stair.closed_next
#print axioms RectangleDoubling.Stair.closed_ranges
