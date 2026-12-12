import Five
import Mathlib.Tactic.Linarith

namespace VisibilityTurns

def scale (k : ℤ) (e : Point) : Point := (k*e.1,k*e.2)

/-- Start on the old supporting edge u and travel to p or one step past p.
The step bound concerns projections on u - k e. -/
def bridge (u e p : Point) (x h k : ℤ) (finish : Point) : Prop :=
  ∃ (w : ℕ → Point) (n : ℕ) (c : ℤ), Chain w (u - scale k e) n c ∧
    det (w 0) u = x ∧ (k = 0 ∨ det (w 0) e < h) ∧
    det p e = h ∧ w n = finish

theorem det_sub_scale (p u e : Point) (k : ℤ) :
    det p (u - scale k e) = det p u - k * det p e := by
  simp only [det, scale, Prod.fst_sub, Prod.snd_sub]
  ring

theorem pass {u e p f : Point} {x h k : ℤ} (b : bridge u e p x h k f)
    (hx : 0 < x) (hk : 0 ≤ k) (hl : k*h ≤ x) :
    0 ≤ det f (u - scale k e) := by
  obtain ⟨w,n,c,hc,hu,he,_,rfl⟩ := b
  apply transfer_five hc
  rw [det_sub_scale, hu]
  by_cases h0 : k = 0
  · simpa [h0] using hx
  · have := mul_lt_mul_of_pos_left (he.resolve_left h0) (show 0 < k by omega)
    omega

theorem corner {u e v p : Point} {x h z k j a : ℤ}
    (hu : det u e = 1) (he : det p e = h) (ha : u + v = scale a e)
    (hh : 0 < h) (hx : 0 < x) (hz : 0 < z)
    (hk : 0 ≤ k) (hj : 0 ≤ j) (hl : k*h ≤ x) (hr : j*h ≤ z)
    (left : bridge u e p x h k (p+e)) (right : bridge v e p z h j p) :
    k + j + 1 ≤ a := by
  have h₁ := pass left hx hk hl
  have h₂ := pass right hz hj hr
  have e₁ : det (p+e) (u-scale k e) = det p u - k*h - 1 := by
    rw [det_sub_scale, ← he, ← hu]
    simp only [det, Prod.fst_add, Prod.snd_add]
    ring
  have e₂ : det p u + det p v = a*h := by
    have step : det p u + det p v = det p (u+v) := by
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring
    rw [step, ha, ← he]
    simp only [det, scale]
    ring
  rw [e₁] at h₁
  rw [det_sub_scale, he] at h₂
  by_contra! heq
  have := mul_le_mul_of_nonneg_right (show a ≤ k+j by omega) hh.le
  linarith only [this, h₁, h₂, e₂]

end VisibilityTurns

#print axioms VisibilityTurns.scale
#print axioms VisibilityTurns.bridge
#print axioms VisibilityTurns.det_sub_scale
#print axioms VisibilityTurns.pass
#print axioms VisibilityTurns.corner
