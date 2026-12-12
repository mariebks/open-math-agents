import Peak
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace VisibilityTurns

variable {I : Type*} [Fintype I] (s : Equiv.Perm I) (a h : I → ℤ)

/-- Charge each neighboring pair to its lower supporting edge. -/
def charge (x y : ℤ) : ℤ := if y ≤ x then 1 else 0

theorem pay {x y : ℤ} (hx : 0 < x) :
    0 ≤ charge x y ∧ charge x y * y ≤ x := by
  unfold charge
  split <;> simp <;> omega

theorem count
    (hcurv : ∑ i, a i = 3 * (Fintype.card I : ℤ) - 12)
    (hc : ∀ i, charge (h (s.symm i)) (h i) + charge (h (s i)) (h i) + 1 ≤ a i) :
    12 ≤ Fintype.card I := by
  let l (i : I) := charge (h (s.symm i)) (h i)
  let r (i : I) := charge (h (s i)) (h i)
  have one (i : I) : 1 ≤ l (s i) + r i := by
    simp only [l,r,charge,Equiv.symm_apply_apply]
    split <;> split <;> omega
  have lb : ∑ _i : I, (1 : ℤ) ≤ ∑ i, (l (s i) + r i) :=
    Finset.sum_le_sum (fun i _ => one i)
  have ub : ∑ i, (l i + r i + 1) ≤ ∑ i, a i :=
    Finset.sum_le_sum (fun i _ => hc i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp s l] at lb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcurv] at ub
  have card : ∑ _i : I, (1 : ℤ) = (Fintype.card I : ℤ) := by simp
  rw [card] at lb ub
  omega

/-- A cyclic sequence of retained directions, with the original chain
providing both bridges at each retained edge. -/
structure Frame (e p : I → Point) : Prop where
  cycle : ∀ i j, ∃ n : ℕ, s^[n] i = j
  unimod : ∀ i, det (e i) (e (s i)) = 1
  relation : ∀ i, e (s.symm i) + e (s i) = scale (a i) (e i)
  pos : ∀ i, 0 < h i
  start : ∀ i, det (p i) (e i) = h i
  left : ∀ i, bridge (e (s.symm i)) (e i) (p i) (h (s.symm i)) (h i)
    (charge (h (s.symm i)) (h i)) (p i+e i)
  right : ∀ i, bridge (e (s i)) (e i) (p i) (h (s i)) (h i)
    (charge (h (s i)) (h i)) (p i)

variable {s a h} {e p : I → Point}

theorem Frame.local_bound (f : Frame s a h e p) (i : I) :
    charge (h (s.symm i)) (h i) + charge (h (s i)) (h i) + 1 ≤ a i := by
  have hu := f.unimod (s.symm i)
  rw [Equiv.apply_symm_apply] at hu
  exact corner hu (f.start i) (f.relation i) (f.pos i) (f.pos _) (f.pos _)
    (pay (f.pos _)).1 (pay (f.pos _)).1 (pay (f.pos _)).2 (pay (f.pos _)).2
    (f.left i) (f.right i)

theorem Frame.size (f : Frame s a h e p)
    (winding : ∑ i, a i = 3 * (Fintype.card I : ℤ) - 12) :
    12 ≤ Fintype.card I :=
  count s a h winding f.local_bound

theorem Frame.peak_strict (f : Frame s a h e p) (i : I) (hi : a i = 1) :
    h (s.symm i) < h i ∧ h (s i) < h i := by
  have := f.local_bound i
  unfold charge at this
  split at this <;> split at this <;> omega

theorem Frame.ears [Nonempty I] [DecidableEq I] (f : Frame s a h e p) :
    3 ≤ (Finset.univ.filter fun i => a i = 1).card := by
  apply three_peaks s a e f.cycle _ f.relation f.unimod
  intro i
  have := f.local_bound i
  unfold charge at this
  split at this <;> split at this <;> omega

end VisibilityTurns

#print axioms VisibilityTurns.charge
#print axioms VisibilityTurns.pay
#print axioms VisibilityTurns.count
#print axioms VisibilityTurns.Frame
#print axioms VisibilityTurns.Frame.local_bound
#print axioms VisibilityTurns.Frame.size
#print axioms VisibilityTurns.Frame.peak_strict
#print axioms VisibilityTurns.Frame.ears
