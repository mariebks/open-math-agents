import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

namespace OMA.S_mo_512085

structure RootDescription where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ

abbrev PlacementCode := List (RootDescription × RootDescription)

def encodeNat (n : ℕ) : List Bool :=
  let bits := (Nat.digits 2 n).map fun b => b == 1
  List.replicate bits.length true ++ [false] ++ bits

def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ encodeNat x.den

def encodeRoot (r : RootDescription) : List Bool :=
  encodeNat r.coefficients.length ++ (r.coefficients.map encodeInt).flatten ++
    encodeRat r.lower ++ encodeRat r.upper

def encodePlacement (s : PlacementCode) : List Bool :=
  encodeNat s.length ++ (s.map fun p => encodeRoot p.1 ++ encodeRoot p.2).flatten

def Represents (r : RootDescription) (x : ℝ) : Prop :=
  let p : Polynomial ℝ := ∑ j ∈ Finset.range r.coefficients.length,
    Polynomial.monomial j ((r.coefficients[j]?).getD 0 : ℝ)
  x ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ) ∧ p.eval x = 0 ∧
    ∀ y ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ), p.eval y = 0 → y = x

open Polynomial

private theorem coefficients_of_degree {r : RootDescription} {z : ℝ} {N : ℕ}
    (hr : Represents r z) (hN : 1 < N)
    (h : ∀ p : Polynomial ℚ, p ≠ 0 → p.natDegree < N → aeval z p ≠ 0) :
    N ≤ r.coefficients.length := by
  let q : Polynomial ℚ := ∑ j ∈ Finset.range r.coefficients.length,
    monomial j ((r.coefficients[j]?).getD 0 : ℚ)
  let p : Polynomial ℝ := ∑ j ∈ Finset.range r.coefficients.length,
    monomial j ((r.coefficients[j]?).getD 0 : ℝ)
  change z ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ) ∧ p.eval z = 0 ∧
    ∀ y ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ), p.eval y = 0 → y = z at hr
  have heval (y : ℝ) : aeval y q = p.eval y := by
    simp only [q, p, map_sum, aeval_monomial, map_intCast, eval_finsetSum, eval_monomial]
  have hq : q ≠ 0 := by
    intro hzero
    -- If all points are roots, uniqueness identifies z with the rational lower
    -- endpoint. This also covers descriptions with a singleton interval.
    have hz : (r.lower : ℝ) = z := by
      apply hr.2.2 _ ⟨le_rfl, hr.1.1.trans hr.1.2⟩
      rw [← heval, hzero, map_zero]
    apply h (X - C r.lower) (X_sub_C_ne_zero _) ((natDegree_X_sub_C_le _).trans_lt hN)
    rw [map_sub, aeval_X, aeval_C, ← hz]
    exact sub_self _
  have hdeg : q.natDegree ≤ r.coefficients.length := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hj).le
  exact le_of_not_gt fun hlt => h q hq (hdeg.trans_lt hlt) ((heval z).trans hr.2.1)

private theorem coefficient_bits (xs : List ℤ) :
    xs.length ≤ (xs.map encodeInt).flatten.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      Nat.add_comm xs.length]
    have hx : 1 ≤ (encodeInt x).length := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.add_le_add hx ih

/-- A single high-degree coordinate forces a long encoding of the entire placement. -/
theorem placement_length_of_degree {c : PlacementCode} {d : RootDescription × RootDescription}
    {z : ℝ} {N : ℕ} (hd : d ∈ c) (hr : Represents d.1 z) (hN : 1 < N)
    (h : ∀ p : Polynomial ℚ, p ≠ 0 → p.natDegree < N → Polynomial.aeval z p ≠ 0) :
    N ≤ (encodePlacement c).length := by
  have hroot : N ≤ (encodeRoot d.1).length := by
    have hb := (coefficients_of_degree hr hN h).trans (coefficient_bits _)
    simp only [encodeRoot, List.length_append]
    exact ((hb.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)
  have hm : encodeRoot d.1 ++ encodeRoot d.2 ∈
      c.map (fun p => encodeRoot p.1 ++ encodeRoot p.2) :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  have hs := (List.sublist_flatten_of_mem hm).length_le
  rw [List.length_append] at hs
  rw [encodePlacement, List.length_append]
  exact ((hroot.trans (Nat.le_add_right _ _)).trans hs).trans (Nat.le_add_left _ _)

end OMA.S_mo_512085

#print axioms OMA.S_mo_512085.placement_length_of_degree
