import PowerIndependence
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Valuation.LocalSubring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

/-- Extend the condition that 5 is a nonunit in the integers to a valuation ring of ℝ. -/
theorem valuation_five : ∃ A : ValuationSubring ℝ, A.valuation 5 < 1 := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  let e : ℤ ≃+* f.range := RingEquiv.ofLeftInverse (f := f) (Function.leftInverse_invFun hf)
  have h5 : ¬IsUnit (5 : f.range) := by
    intro h
    have h' : IsUnit (5 : ℤ) := by simpa only [map_ofNat] using h.map e.symm
    exact (show (5 : ℤ).natAbs ≠ 1 by decide) (Int.isUnit_iff_natAbs_eq.mp h')
  obtain ⟨A, _, hA⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := f.range) _ (Ideal.span_singleton_ne_top h5)
  refine ⟨A, A.mem_nonunits_iff.mp (hA ?_)⟩
  exact ⟨5, Ideal.subset_span rfl, map_ofNat f.range.subtype 5⟩

open Polynomial in
/-- The degree obstruction survives a rational translation of the coordinate. -/
theorem power_shift {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation ℝ Γ) (h5 : w 5 < 1) {N : ℕ} (hN : 0 < N)
    {z : ℝ} {c : ℚ} (hu : w (z - (c : ℝ)) ^ N = w 5)
    (p : Polynomial ℚ) (hp : p ≠ 0) (hdeg : p.natDegree < N) :
    Polynomial.aeval z p ≠ 0 := by
  have hd : (p.comp (X + C c)).natDegree < N := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hdeg
  have h := power_independent w h5 hN hu (p.comp (X + C c))
    (comp_X_add_C_ne_zero_iff.mpr hp) hd
  rw [aeval_comp, map_add, aeval_X, aeval_C] at h
  change aeval (z - (c : ℝ) + (c : ℝ)) p ≠ 0 at h
  rwa [sub_add_cancel] at h

end BoundaryPacking

#print axioms BoundaryPacking.valuation_five
#print axioms BoundaryPacking.power_shift
