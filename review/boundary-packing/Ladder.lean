import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BoundaryPacking
open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem two_unit (w : Valuation ℝ Γ) (h5 : w 5 < 1) : w 2 = 1 := by
  apply (sq_eq_sq₀ zero_le zero_le).mp
  have hf : w 5 < w 1 := by rwa [w.map_one]
  rw [← w.map_pow,show (2:ℝ)^2 = 5 - 1 by norm_num,
      w.map_sub_eq_of_lt_right hf,w.map_one,one_pow]

theorem thirty_five (w : Valuation ℝ Γ) (h5 : w 5 < 1) : w 35 = w 5 := by
  have h : w 5 < w 2 := by rwa [two_unit w h5]
  rw [show (35:ℝ) = 5 * (5+2) by norm_num, w.map_mul,
      w.map_add_eq_of_lt_right h,two_unit w h5,mul_one]

noncomputable def residue (x y : ℝ) : ℝ := y^2 + 2*x + x^2 - 35

/-- The terminal index corresponds to the first unknown floor point.
Index zero corresponds to the known right tip. -/
def NearChain (w : Valuation ℝ Γ) (u : ℕ → ℝ) (n : ℕ) : Prop :=
  u 0 = 0 ∧ ∀ M : Γ, 1 ≤ M → (∀ j ≤ n, w (u j) ≤ M) →
   ∀ i < n, w (residue (u i) (u (i+1))) ≤ w 5 ^ 2 * M^2

private theorem step_lt (w : Valuation ℝ Γ) (h5 : w 5 < 1) {M : Γ} (hm : 1 < M)
    {x y : ℝ} (hx : w x < M) (h : w (residue x y) ≤ w 5 ^ 2 * M^2) :
    w y < M := by
  have h₁ : 1 < M^2 := one_lt_pow₀ hm (by decide)
  have h₂ : M ≤ M^2 := by
    rw [sq]
    exact le_mul_of_one_le_right zero_le hm.le
  have small : w 5 ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ h5 zero_le (n:=2) (by decide)
  have small' : w (residue x y) < M^2 :=
    h.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans h₁) small)
  apply lt_of_pow_lt_pow_left₀ 2 zero_le
  rw [← w.map_pow, show y^2 = residue x y + 35 - 2*x - x^2 by unfold residue; ring]
  apply w.map_sub_lt
  · apply w.map_sub_lt
    · exact w.map_add_lt small' (by rw [thirty_five w h5]; exact h5.trans h₁)
    · rw [w.map_mul,two_unit w h5,one_mul]
      exact hx.trans_le h₂
  · rw [w.map_pow]
    exact pow_lt_pow_left₀ hx zero_le (by decide)

theorem chain_bounded (w : Valuation ℝ Γ) (h5 : w 5 < 1) {u : ℕ → ℝ} {n : ℕ}
    (h : NearChain w u n) : ∀ j ≤ n, w (u j) ≤ 1 := by
  let s := range (n+1)
  obtain ⟨k,hk,hmax⟩ := exists_max_image s (fun j => w (u j)) (by
    exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have hub (j : ℕ) (hj : j ≤ n) : w (u j) ≤ w (u k) :=
    hmax _ (mem_range.mpr (Nat.lt_succ_of_le hj))
  suffices hh : w (u k) ≤ 1 from fun j hj => (hub j hj).trans hh
  apply le_of_not_gt
  intro large
  have go (i : ℕ) (hi : i ≤ n) : w (u i) < w (u k) := by
    induction i with
    | zero =>
      rw [h.1,w.map_zero]
      exact zero_lt_one.trans large
    | succ i ih => exact step_lt w h5 large (ih (by omega)) (h.2 _ large.le hub i hi)
  exact (lt_irrefl _) (go k (Nat.le_of_lt_succ (mem_range.mp hk)))

private theorem half_step (w : Valuation ℝ Γ) (h5 : w 5 < 1) {x y : ℝ}
    (hr : w (residue x y) ≤ w 5 ^ 2)
    (hx : x = 0 ∨ (w 5 < w x ∧ w x < 1)) :
    w y ^ 2 = max (w 5) (w x) ∧ w 5 < w y ∧ w y < 1 := by
  have pos5 : 0 < w 5 := zero_lt_iff.mpr (w.ne_zero_iff.mpr (by norm_num))
  have h₀ : w (y^2 + 2*x + x^2) = w 5 := by
    have hs : w (residue x y) < w 35 := by
      rw [thirty_five w h5]
      exact hr.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right pos5 h5)
    rw [← thirty_five w h5]
    exact w.map_eq_of_sub_lt hs
  have eq : w y ^ 2 = max (w 5) (w x) := by
    rw [← w.map_pow]
    rcases hx with rfl | ⟨a,b⟩
    · simpa [w.map_zero, max_eq_left pos5.le] using h₀
    have h₁ : w (2*x+x^2) = w x := by
      have h₂ : w (2*x) = w x := by rw [w.map_mul,two_unit w h5,one_mul]
      rw [w.map_add_eq_of_lt_left, h₂]
      rw [h₂,w.map_pow,sq]
      exact mul_lt_of_lt_one_right (pos5.trans a) b
    have hg : w (y^2+2*x+x^2) < w (2*x+x^2) := by rwa [h₀,h₁]
    have ht := w.map_sub_eq_of_lt_right hg
    rw [show y^2+2*x+x^2-(2*x+x^2)=y^2 by ring,h₁] at ht
    rwa [max_eq_right a.le]
  have ht : max (w 5) (w x) < 1 := by
    refine max_lt h5 ?_
    rcases hx with rfl|h'
    · rw [w.map_zero]
      exact zero_lt_one
    exact h'.2
  have uy : w y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [eq,one_pow]; exact ht)
  have pos : 0 < w y := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [eq,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact pos5.trans_le (le_max_left _ _)
  have uy' : w y ^ 2 < w y := by rw [sq]; exact mul_lt_of_lt_one_right pos uy
  exact ⟨eq, (le_max_left _ _).trans_lt (eq ▸ uy' : max (w 5) (w x) < w y), uy⟩

theorem chain_power (w : Valuation ℝ Γ) (h5 : w 5 < 1) {u : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) (h : NearChain w u n) : w (u n) ^ (2 ^ n : ℕ) = w 5 := by
  have hr (i : ℕ) (hi : i < n) : w (residue (u i) (u (i+1))) ≤ w 5 ^ 2 := by
    simpa using h.2 1 le_rfl (chain_bounded w h5 h) i hi
  have go (i : ℕ) (hi : i + 1 ≤ n) :
      w (u (i+1)) ^ (2 ^ (i+1) : ℕ) = w 5 ∧ w 5 < w (u (i+1)) ∧ w (u (i+1)) < 1 := by
    induction i with
    | zero =>
      obtain ⟨eq,hh⟩ := half_step w h5 (hr 0 hi) (Or.inl h.1)
      rw [h.1,w.map_zero,max_eq_left zero_le] at eq
      exact ⟨by simpa using eq,hh⟩
    | succ i ih =>
      obtain ⟨eq,hh⟩ := ih (by omega)
      obtain ⟨eq',hh'⟩ := half_step w h5 (hr (i+1) hi) (Or.inr hh)
      rw [max_eq_right hh.1.le] at eq'
      refine ⟨?_,hh'⟩
      rw [pow_succ 2 (i+1), Nat.mul_comm, pow_mul,eq']
      exact eq
  exact (Nat.sub_add_cancel hn ▸ (go (n-1) (by omega)).1 :
    w (u n) ^ (2 ^ n : ℕ) = w 5)

end BoundaryPacking
#print axioms BoundaryPacking.chain_bounded
#print axioms BoundaryPacking.chain_power
