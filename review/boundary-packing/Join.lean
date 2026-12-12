import Ladder
import ChainCoefficients
import ValuationFive

namespace BoundaryPacking

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def ChainData (w : Valuation ℝ Γ) (m : ℕ) (a b H : ℕ → ℝ) : Prop :=
  H 1 = -42/5 ∧ w (a 1 - 7) ≤ w 5 ^ 5 ∧ w (b 1 - 30) ≤ w 5 ^ 4 ∧
    ∀ i, 2 ≤ i → i ≤ m →
      w (H i - H (i-1) - 1) ≤ w 5 ^ 2 ∧
      w (a i * (H i + H (i-1)) + 2 * b i - 1) ≤ w 5 ^ 2 ∧
      w (a i - 1) ≤ w 5 ^ 2

def FloorEquations (m : ℕ) (a b z : ℕ → ℝ) (s : ℝ) : Prop :=
  z 0 = 0 ∧ ∀ i, 1 ≤ i → i ≤ m →
    (z i - z (i-1)) ^ 2 + (a i * (z i + z (i-1)) + 2 * b i) ^ 2 = 4 * s

/-- Eliminate the common squared separation by subtracting the equation
at the left tip. Run the chain in reverse, from the known right tip. -/
theorem reverse_chain (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {m : ℕ} {a b H z : ℕ → ℝ} {s : ℝ} (hm : 2 ≤ m)
    (hc : ChainData w m a b H) (he : FloorEquations m a b z s)
    (hend : z m = H m) :
    NearChain w (fun k => z (m-k) - H (m-k)) (m-1) := by
  obtain ⟨hH,ha,hb,hd⟩ := hc
  let u := fun k => z (m-k) - H (m-k)
  refine ⟨by simp [hend], ?_⟩
  intro M hM hu k hk
  change ∀ j ≤ m-1, w (u j) ≤ M at hu
  change w (residue (u k) (u (k+1))) ≤ _
  have hfirst : w (4*s - 72) ≤ w 5 ^ 2 * M ^ 2 := by
    have eq := he.2 1 le_rfl (by omega)
    rw [show (1:ℕ)-1 = 0 by decide,he.1,sub_zero,add_zero] at eq
    rw [← eq]
    refine first_chain_bound w h5 hM (hu (m-1) le_rfl) ?_ ha hb
    dsimp only [u]
    rw [show m-(m-1) = 1 by omega,hH]
    ring
  let i := m-k
  have hi : 2 ≤ i := by dsimp only [i]; omega
  have hi' : i ≤ m := Nat.sub_le _ _
  obtain ⟨hD,hE,hA⟩ := hd i hi hi'
  have hn := next_chain_bound w h5 hM (hu k (by omega)) (hu (k+1) (by omega)) hD hE hA
  have heq : (H i - H (i-1) + u k - u (k+1)) ^ 2 +
      (a i * (H i + H (i-1)) + 2 * b i + a i * (u k + u (k+1))) ^ 2 = 4*s := by
    rw [← he.2 i (by omega) hi']
    have uk : u k = z i - H i := rfl
    have uk' : u (k+1) = z (i-1) - H (i-1) := by
      dsimp only [i,u]
      rw [Nat.sub_sub]
    rw [uk,uk']
    ring
  rw [heq] at hn
  have hsub := w.map_sub_le hfirst hn
  rw [show 4*s - 72 - (4*s - (2 + 4*u k + 2*u k^2 + 2*u (k+1)^2)) =
      2 * residue (u k) (u (k+1)) by unfold residue; ring,
    w.map_mul, two_unit w h5, one_mul] at hsub
  exact hsub

theorem degree_of_floor (w : Valuation ℝ Γ) (h5 : w 5 < 1)
    {m : ℕ} {a b H z : ℕ → ℝ} {s : ℝ} (hm : 2 ≤ m)
    (hc : ChainData w m a b H) (he : FloorEquations m a b z s)
    (hend : z m = H m) (p : Polynomial ℚ) (hp : p ≠ 0)
    (hdeg : p.natDegree < 2 ^ (m-1)) : Polynomial.aeval (z 1) p ≠ 0 := by
  have h := chain_power w h5 (show 0 < m - 1 by omega)
    (reverse_chain w h5 hm hc he hend)
  rw [show m-(m-1) = 1 by omega,hc.1] at h
  refine power_shift w h5 (c := (-42/5 : ℚ)) (Nat.pow_pos (by decide)) ?_ p hp hdeg
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using h

end BoundaryPacking

#print axioms BoundaryPacking.reverse_chain
#print axioms BoundaryPacking.degree_of_floor
