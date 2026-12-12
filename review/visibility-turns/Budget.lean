import Count

namespace VisibilityTurns

/-- An inserted ray is reached by adding the two adjacent primitive rays
and choosing one of the resulting sectors for the next insertion. The
variables x and y are the sums of coefficients on the two ends. -/
def inserted (t : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | n+1, x, y => t = x+y ∨ inserted t n x (x+y) ∨ inserted t n (x+y) y

theorem deep {n t : ℕ} (hi : inserted t n 1 1) (ht : 5 < t) : 4 ≤ n := by
  by_contra! h
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp [inserted] at hi <;> omega

variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  {s : Equiv.Perm I} {a h : I → ℤ} {e p : I → Point}

/-- A minimal retained fan gives an obstruction to removing any peak.
An original ray in the merged sector would exceed coefficient sum five.
Gap i consists of the removed rays strictly between i and s i. -/
theorem Frame.twenty_one (f : Frame s a h e p)
    (winding : ∑ i, a i = 3 * (Fintype.card I : ℤ) - 12)
    (gap : I → ℕ)
    (minimal : ∀ i, a i = 1 → ∃ t, inserted t (gap (s.symm i) + gap i + 1) 1 1 ∧ 5 < t) :
    21 ≤ Fintype.card I + ∑ i, gap i := by
  let peaks := Finset.univ.filter fun i => a i = 1
  have hsize := f.size winding
  have hpeaks : 3 ≤ peaks.card := f.ears
  let left (i : I) := if a i = 1 then gap (s.symm i) else 0
  let right (i : I) := if a i = 1 then gap i else 0
  have cover (i : I) : (if a i = 1 then 3 else 0) ≤ left i + right i := by
    unfold left right
    by_cases hi : a i = 1
    · obtain ⟨t, ht, hu⟩ := minimal i hi
      have := deep ht hu
      simp only [if_pos hi]
      omega
    · simp [hi]
  have single (i : I) : left (s i) + right i ≤ gap i := by
    simp only [left, right, Equiv.symm_apply_apply]
    by_cases hi : a i = 1
    · have hn : a (s i) ≠ 1 := by
        intro he
        have h₁ := (f.peak_strict i hi).2
        have h₂ := (f.peak_strict (s i) he).1
        rw [Equiv.symm_apply_apply] at h₂
        omega
      simp [hi,hn]
    · simp only [if_neg hi,add_zero]
      split <;> omega
  have lb : ∑ i, (if a i = 1 then 3 else 0) ≤ ∑ i, (left i + right i) :=
    Finset.sum_le_sum (fun i _ => cover i)
  have ub : ∑ i, (left (s i) + right i) ≤ ∑ i, gap i :=
    Finset.sum_le_sum (fun i _ => single i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp s left] at ub
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at lb
  have eq : ∑ _i ∈ peaks, (3 : ℕ) = peaks.card * 3 := by simp
  rw [eq] at lb
  omega

end VisibilityTurns

#print axioms VisibilityTurns.inserted
#print axioms VisibilityTurns.deep
#print axioms VisibilityTurns.Frame.twenty_one
