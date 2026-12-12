import Corner
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate

namespace VisibilityTurns

variable {I : Type*} [Fintype I] (s : Equiv.Perm I) (a : I → ℤ)

/-- A positive maximum must meet a coefficient one before the orbit reaches zero. -/
theorem positive_peak (f : I → ℤ)
    (cycle : ∀ i j : I, ∃ n : ℕ, s^[n] i = j)
    (ha : ∀ i, 1 ≤ a i)
    (recurrence : ∀ i, f (s.symm i) + f (s i) = a i * f i)
    (j k : I) (hz : f j = 0) (hp : 0 < f k) :
    ∃ i, a i = 1 ∧ 0 < f i := by
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨k, Finset.mem_univ k⟩
  have bound (i : I) : f i ≤ f m := hmax i (Finset.mem_univ i)
  have hm := hp.trans_le (bound k)
  by_contra h
  have step (i : I) (hi : f i = f m) : f (s i) = f m := by
    have hne : a i ≠ 1 := fun he => h ⟨i, he, hi.symm ▸ hm⟩
    have htwo : 2 ≤ a i := by
      have := ha i
      omega
    have hmul := mul_le_mul_of_nonneg_right htwo hm.le
    have hr := recurrence i
    rw [hi] at hr
    have := bound (s.symm i)
    exact le_antisymm (bound (s i)) (by omega)
  obtain ⟨n, hn⟩ := cycle m j
  have orbit (r : ℕ) : f (s^[r] m) = f m := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  have := orbit n
  rw [hn, hz] at this
  omega

/-- Every chosen ray has a peak strictly on each side of its line. -/
theorem peaks_both_sides (e : I → Point)
    (cycle : ∀ i j : I, ∃ n : ℕ, s^[n] i = j)
    (ha : ∀ i, 1 ≤ a i)
    (hr : ∀ i, e (s.symm i) + e (s i) = scale (a i) (e i))
    (hd : ∀ i, det (e i) (e (s i)) = 1) (j : I) :
    (∃ i, a i = 1 ∧ 0 < det (e j) (e i)) ∧
    (∃ i, a i = 1 ∧ det (e j) (e i) < 0) := by
  let f (i : I) := det (e j) (e i)
  have hz : f j = 0 := by
    unfold f det
    ring
  have hp : f (s j) = 1 := hd j
  have recf (i : I) : f (s.symm i) + f (s i) = a i * f i := by
    have add : f (s.symm i) + f (s i) = det (e j) (e (s.symm i) + e (s i)) := by
      simp only [f, det, Prod.fst_add, Prod.snd_add]
      ring
    rw [add, hr]
    simp only [f, det, scale]
    ring
  have hn : f (s.symm j) < 0 := by
    have := recf j
    rw [hz, hp, mul_zero] at this
    omega
  refine ⟨positive_peak s a f cycle ha recf j (s j) hz (by omega), ?_⟩
  have recneg (i : I) :
      -f (s.symm i) + -f (s i) = a i * -f i := by
    rw [mul_neg, ← recf]
    ring
  obtain ⟨i, hi, hneg⟩ := positive_peak s a (fun i => -f i) cycle ha recneg
    j (s.symm j) (by simp [hz]) (neg_pos.mpr hn)
  exact ⟨i, hi, neg_pos.mp hneg⟩

/-- A nonempty smooth cycle with positive coefficients has at least three peaks. -/
theorem three_peaks [Nonempty I] [DecidableEq I] (e : I → Point)
    (cycle : ∀ i j : I, ∃ n : ℕ, s^[n] i = j)
    (ha : ∀ i, 1 ≤ a i)
    (hr : ∀ i, e (s.symm i) + e (s i) = scale (a i) (e i))
    (hd : ∀ i, det (e i) (e (s i)) = 1) :
    3 ≤ (Finset.univ.filter fun i => a i = 1).card := by
  obtain ⟨r⟩ := ‹Nonempty I›
  obtain ⟨j, hj, _⟩ := (peaks_both_sides s a e cycle ha hr hd r).1
  obtain ⟨⟨i, hi, hp⟩, ⟨k, hk, hn⟩⟩ := peaks_both_sides s a e cycle ha hr hd j
  have hz : det (e j) (e j) = 0 := by
    unfold det
    ring
  have hji : j ≠ i := by
    rintro rfl
    omega
  have hjk : j ≠ k := by
    rintro rfl
    omega
  have hik : i ≠ k := by
    rintro rfl
    omega
  have sub : ({j, i, k} : Finset I) ⊆ Finset.univ.filter fun t => a t = 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
    rcases ht with rfl | rfl | rfl
    · exact hj
    · exact hi
    · exact hk
  have size : ({j, i, k} : Finset I).card = 3 := by
    simp [hji, hjk, hik]
  rw [← size]
  exact Finset.card_le_card sub

end VisibilityTurns

#print axioms VisibilityTurns.positive_peak
#print axioms VisibilityTurns.peaks_both_sides
#print axioms VisibilityTurns.three_peaks
