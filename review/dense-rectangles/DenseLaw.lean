import Finite
import Limit

namespace RectangleDoubling.Dense
open Filter

/-- For every eventually admissible side sequence there is an attained
minimum for all sufficiently large tile counts. Its normalized limit is 4/3. -/
theorem asymptotic (n : ℕ → ℕ)
    (room : ∀ᶠ m : ℕ in atTop, 10*(m.sqrt+2)+30 ≤ n m ∧
      (m.sqrt+2)^2*(m.sqrt+3)^2 ≤ 3*(n m-8*(m.sqrt+2))^2)
    (small : Tendsto (fun m : ℕ => (n m : ℝ)/((m:ℝ)*(m.sqrt:ℝ))) atTop (nhds 0)) :
    ∃ v : ℕ → ℤ, (∀ᶠ m in atTop, GeometricMinimum (n m) m (v m)) ∧
      Tendsto (fun m : ℕ => (v m:ℝ)/((m:ℝ)*(m.sqrt:ℝ))) atTop (nhds (4/3:ℝ)) := by
  classical
  let A (m : ℕ) := 64 ≤ m ∧ 10*(m.sqrt+2)+30 ≤ n m ∧
    (m.sqrt+2)^2*(m.sqrt+3)^2 ≤ 3*(n m-8*(m.sqrt+2))^2
  have e (m : ℕ) : ∃ w : ℤ, A m → GeometricMinimum (n m) m w ∧
      4*(m:ℤ)*m.sqrt - 6*(n m:ℤ) ≤ 3*w ∧ 3*w ≤ (4*(m.sqrt:ℤ)+9)*m + 24*(n m:ℤ) := by
    by_cases h : A m
    · obtain ⟨w,hw⟩ := finite h.1 h.2.1 h.2.2
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose v hv using e
  have ha : ∀ᶠ m in atTop, A m := (eventually_ge_atTop 64).and room
  exact ⟨v,ha.mono fun m hm => (hv m hm).1,law n v small (ha.mono fun m hm => (hv m hm).2)⟩

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.asymptotic
