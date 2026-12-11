import ProfileUpper
import CenterLower
import GeometryAudit
import CuboidDoubling
import Mathlib.Data.Nat.Find

/-!
# A finite sandwich for both geometric minima

The profile lower tests and one block layout enclose the true optimum.
The lower test at a single sufficiently large K covers all H ≥ K.
-/
namespace RectangleDoubling.Profile
open Finset

theorem bounds {n m s v H b f : ℕ} (hs : 2 ≤ s) (hsm : s ≤ m)
    (hhi : 2*n < (m-s+1)*(m-s+2))
    (test : ∀ h : ℕ, 2 ≤ h → Test m s v h)
    (hh : 2 ≤ H) (hf : 1 ≤ f)
    (hm : m = 1 + f + (H-1)*(4*b)) (hwide : 2*H < n)
    (hn : f*(f+1) + 2*span H b ≤ 2*n)
    (hcost : cost m H b ≤ n) (hv : v ≤ n) :
    ∃ e : ℕ, v ≤ e ∧ e ≤ cost m H b ∧
      GeometricMinimum n m ((n:ℤ)+e) ∧
      CuboidDoubling.SurfaceMinimum n (m+1) (8*n*n+2*(n+e)) := by
  classical
  let P : ℕ → Prop := fun w => ∃ T : Finset Rect, Tiling (square n) T ∧
      DifferentShapes T ∧ T.card=m ∧ wall (square n) T = (n:ℤ)+w
  have hP : P (cost m H b) := upper hh hf hm hwide hn
  have hex : ∃ w, P w := ⟨_,hP⟩
  let e := Nat.find hex
  have he : P e := Nat.find_spec hex
  have hle : e ≤ cost m H b := Nat.find_min' hex hP
  obtain ⟨T,ht,hd,hc,hw⟩ := he
  have hlo := lower ht hd hc hs hsm hv (by omega) hhi test
  have hwmin : MinimumWall n m ((n:ℤ)+e) := by
    refine ⟨⟨T,ht,hd,hc,hw⟩,?_⟩
    intro U hU hD hC
    have hlow := lower hU hD hC hs hsm hv (by omega) hhi test
    let u := (wall (square n) U - (n:ℤ)).toNat
    have hu : wall (square n) U = (n:ℤ)+u := by unfold u; omega
    have huu : P u := ⟨U,hU,hD,hC,hu⟩
    have : e ≤ u := Nat.find_min' hex huu
    omega
  refine ⟨e,by omega,hle,geometric_of_cell (by omega) hwmin,?_⟩
  rw [← Nat.cast_add] at hwmin
  exact CuboidDoubling.surface_transfer (by omega) (by omega) hwmin (by omega)


/-- Explicit bounds at the center of every height range. In particular
the error divided by 4*z*z tends to zero for every fixed d. -/
theorem centers {n d z : ℕ} (hd : 1 ≤ d) (hz : 10*(d+1) ≤ z)
    (hlo : let r := 4*z*z-(4*d*z+1); r*(r+1) ≤ 2*n)
    (hhi : let r := 4*z*z-(4*d*z+1); 2*n < (r+1)*(r+2)) :
    (2*d+1)*(4*z*z)+9*d*z+5*d+1 ≤ n ∧
    ∃ e : ℕ, (2*d+1)*(4*z*z) ≤ e + 2*(4*d+2)*(2*d*z+1) ∧
      e ≤ (2*d+1)*(4*z*z)+9*d*z+5*d ∧
      GeometricMinimum n (4*z*z) ((n:ℤ)+e) ∧
      CuboidDoubling.SurfaceMinimum n (4*z*z+1) (8*n*n+2*(n+e)) := by
  let m := 4*z*z
  let s := 4*d*z+1
  let f := m-(1+d*(4*(z+1)))
  have hzz : 20 ≤ z := by omega
  have hroom : 2*z*z + (1+d*(4*(z+1))) ≤ m := by
    unfold m
    nlinarith [Nat.mul_le_mul_right z hz]
  have hf : 2*z*z ≤ f := by unfold f; omega
  have hm : m = 1 + f + (d+1-1)*(4*(z+1)) := by
    unfold f
    rw [Nat.add_sub_cancel]
    omega
  have hr : m-s = f+4*d := by
    have he : 1+d*(4*(z+1)) = s+4*d := by unfold s; ring
    unfold f
    omega
  have hsm : s ≤ m := by
    change 4*d*z+1 ≤ m
    nlinarith [show m=4*z*z by rfl,Nat.mul_le_mul_right z hz]
  have hs : 2 ≤ s := by unfold s; nlinarith
  change (m-s)*(m-s+1) ≤ 2*n at hlo
  change 2*n < (m-s+1)*(m-s+2) at hhi
  rw [hr] at hlo
  have hn : 16*(z*z*z) ≤ n := by
    have h₁ : 2*z*z ≤ f+4*d := by omega
    have h₂ : 2*z*z ≤ f+4*d+1 := by omega
    have h₃ := Nat.mul_le_mul h₁ h₂
    have h₄ := Nat.mul_le_mul_right (z*z*z) hzz
    linarith only [h₃,h₄,hlo,Nat.zero_le (z*z*z)]
  have hbig : z ≤ z*z*z := by
    have h : 1 ≤ z*z := by nlinarith
    simpa using Nat.mul_le_mul_right z h
  have hfit : f*(f+1)+2*span (d+1) (z+1) ≤ 2*n := by
    have hmid : (z+1)*(2*(d+1)+4*(z+1)+1) ≤ 8*(z*z) := by
      have ha : 2*(z+1) ≤ 3*z := by omega
      have hb : 2*(d+1)+4*(z+1)+1 ≤ 5*z := by omega
      nlinarith only [Nat.mul_le_mul ha hb,Nat.zero_le (z*z)]
    unfold span
    rw [Nat.add_sub_cancel]
    linarith only [hlo,Nat.mul_le_mul_left d hmid,Nat.mul_le_mul_left d hf,
      Nat.zero_le d,Nat.zero_le (d*d)]
  have hcost : cost m (d+1) (z+1) ≤ (2*d+1)*m+9*d*z+5*d := by
    unfold cost
    rw [Nat.add_sub_cancel]
    unfold m
    linarith only [Nat.mul_le_mul_left (d+1) (Nat.sub_le (4*z*z) 2)]
  have hcap' : (2*d+1)*m+9*d*z+5*d+1 ≤ n := by
    have h₁ := Nat.mul_le_mul_right (z*z) (show 2*d+1 ≤ 2*z by omega)
    have h₂ := Nat.mul_le_mul_right z (show 9*d ≤ z by omega)
    have h₃ := Nat.mul_le_mul_right (z*z) hzz
    unfold m
    linarith only [h₁,h₂,h₃,hn,hbig,Nat.zero_le (z*z),hz,hd,Nat.zero_le z]
  refine ⟨hcap',?_⟩
  have hcap : (2*d+1)*m+9*d*z+5*d ≤ n := by omega
  let v := (2*d+1)*m - 2*(4*d+2)*(2*d*z+1)
  have hv : v ≤ n := by unfold v; omega
  have ht : ∀ H : ℕ, 2 ≤ H → Test m s v H := by
    by_cases h : 2*(4*d+2)*(2*d*z+1) ≤ (2*d+1)*m
    · exact central_test hd hz (Nat.sub_add_cancel h).le
    · intro H _
      refine ⟨0,0,Nat.zero_le _,by decide,?_⟩
      have hv' : v = 0 := by unfold v; omega
      simp [hv']
  have hf' : 1 ≤ f := by nlinarith
  obtain ⟨e,hl,hu,hsq,hbox⟩ := bounds hs hsm hhi ht (by omega : 2 ≤ d+1)
    hf' hm (by omega) hfit (hcost.trans hcap) hv
  refine ⟨e,?_,hu.trans hcost,hsq,hbox⟩
  change (2*d+1)*m ≤ _
  unfold v at hl
  omega

end RectangleDoubling.Profile
#print axioms RectangleDoubling.Profile.bounds
#print axioms RectangleDoubling.Profile.centers
