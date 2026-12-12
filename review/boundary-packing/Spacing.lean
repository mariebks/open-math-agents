import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Spacing of a long, thin packing. A lower bound on the squared separation
comes from the alternating equally spaced comparison packing. The total
horizontal slack then bounds each individual vertical jump from below.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

noncomputable def spacingEpsilon (m : ℕ) : ℝ := 1 / (100 * (m : ℝ))
noncomputable def spacingT (m : ℕ) : ℝ := 1 / (100 * (m : ℝ) ^ 2)
noncomputable def spacingLo (m : ℕ) : ℝ := spacingEpsilon m * (1 - spacingT m)
noncomputable def spacingHi (m : ℕ) : ℝ := spacingEpsilon m * (1 + spacingT m)

/-- The smallness estimates needed below. -/
theorem spacing_parameters {m : ℕ} (hm : 2 ≤ m) :
    0 < spacingEpsilon m ∧ spacingEpsilon m ≤ 1 / 200 ∧
    0 < spacingT m ∧ spacingT m ≤ 1 / 100 ∧
    (↑(2*m : ℕ) : ℝ) * spacingT m ≤ 1 / 100 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm2 := mul_le_mul_of_nonneg_right hm' hm0.le
  have hm3 : 0 < 100 * (m : ℝ) ^ 2 := by linarith only [hm2, hm0]
  unfold spacingEpsilon spacingT
  refine ⟨div_pos (by norm_num) (by linarith only [hm0]), ?_,
    div_pos (by norm_num) hm3, ?_, ?_⟩
  · apply (div_le_iff₀ (by linarith only [hm0] : 0 < 100 * (m : ℝ))).2
    linarith only [hm']
  · apply (div_le_iff₀ hm3).2
    linarith only [hm2, hm']
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hm3).2
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm2]

private theorem spacing_span {N : ℕ} {x : ℕ → ℝ} {g : ℝ}
    (hl : ∀ i, i < N → g ≤ x (i+1) - x i)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    ((j : ℝ) - (i : ℝ)) * g ≤ x j - x i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega), hl j (by omega)]

private theorem spacing_sq {u v H : ℝ}
    (hu : 0 ≤ u ∧ u ≤ H) (hv : 0 ≤ v ∧ v ≤ H) :
    (u - v) ^ 2 ≤ H ^ 2 := by
  have h1 : 0 ≤ H - (u - v) := by linarith only [hu.2, hv.1]
  have h2 : 0 ≤ H + (u - v) := by linarith only [hu.1, hv.2]
  linarith only [mul_nonneg h1 h2]

private theorem spacing_gap {d g v e t : ℝ}
    (hd : 99/100 ≤ d) (hg : 0 ≤ g) (ht : 0 < t)
    (hv : v^2 ≤ (e*(1+t))^2)
    (hs : d^2 + (e*(1-t))^2 ≤ g^2 + v^2) :
    d - 5*t*e^2 ≤ g := by
  by_contra h
  have hp : 0 < d - g - 5*t*e^2 := by linarith only [not_le.mp h]
  have hq : 0 ≤ d + g - 4/5 := by linarith only [hg, hd]
  have hgd : 0 ≤ d - g := by
    linarith only [hp, mul_nonneg ht.le (sq_nonneg e)]
  linarith only [hp, mul_nonneg hgd hq, hv, hs]

private theorem spacing_jump {d g v e t E : ℝ}
    (he : 0 < e) (ht : t ≤ 1/100) (hd : 99/100 ≤ d) (hd' : d ≤ 101/100)
    (hE : 0 ≤ E) (hE' : E ≤ e^2/20) (hE'' : E ≤ 1/100)
    (hg : 0 ≤ g) (hg' : g ≤ d + E)
    (hs : d^2 + (e*(1-t))^2 ≤ g^2 + v^2) :
    3/4 * e < v ∨ 3/4 * e < -v := by
  have h1 : 0 ≤ d + E + g := by linarith only [hd, hE, hg]
  have h2 : 0 ≤ 3 - 2*d - E := by linarith only [hd', hE'']
  have h3 : 99/100*e ≤ e*(1-t) := by
    linarith only [mul_le_mul_of_nonneg_left ht he.le]
  have h4 : 0 ≤ e*(1-t) + 99/100*e := by linarith only [h3, he]
  by_contra hn
  have ha : 0 ≤ 3/4 * e - v := sub_nonneg.mpr (le_of_not_gt (fun h => hn (.inl h)))
  have hb : 0 ≤ 3/4 * e - -v := sub_nonneg.mpr (le_of_not_gt (fun h => hn (.inr h)))
  linarith only [hs, hE', mul_nonneg (sub_nonneg.mpr hg') h1, mul_nonneg hE h2,
    mul_nonneg (sub_nonneg.mpr h3) h4, mul_nonneg ha hb, mul_pos he he]

private theorem spacing_alternates {N : ℕ} {y : ℕ → ℝ} {e : ℝ}
    (he : 0 < e) (hy : ∀ i, i ≤ N → 0 ≤ y i ∧ y i ≤ 101/100 * e)
    (h0 : y 0 < 2/5 * e)
    (hj : ∀ i, i < N → 3/4 * e < y (i+1) - y i ∨ 3/4 * e < -(y (i+1) - y i)) :
    ∀ j, j ≤ N → (j % 2 = 0 → y j < 2/5 * e) ∧
      (j % 2 = 1 → 3/5 * e < y j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ => h0, by omega⟩
  | succ j ih =>
    intro hj'
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hleft := hy j (by omega)
    have hright := hy (j+1) hj'
    constructor
    · intro h
      have hprev := hhi (by omega)
      rcases hj j hj' with ha | ha
      · linarith only [ha, he, hprev, hright.2]
      · linarith only [ha, he, hleft.2]
    · intro h
      have hprev := hlo (by omega)
      rcases hj j hj' with ha | ha
      · linarith only [ha, he, hleft.1]
      · linarith only [ha, he, hprev, hright.1]

/-- Subtracting a common lower bound from each gap leaves only a total
of Nδ to distribute, including both margins at the ends. -/
private theorem spacing_offsets {N : ℕ} {x : ℕ → ℝ} {d L δ E : ℝ}
    (hL : |L - (N : ℝ)| ≤ 1/100)
    (hx : ∀ i, i ≤ N → 0 ≤ x i ∧ x i ≤ L)
    (hd : (N : ℝ) * d = L) (hδ : 0 ≤ δ) (hE : E = (N : ℝ) * δ)
    (hE' : E ≤ 1/100) (hg : ∀ i, i < N → d - δ ≤ x (i+1) - x i) :
    x 0 ≤ E ∧ (∀ j, j ≤ N → |x j - (j : ℝ)| ≤ 1/10) ∧
    (∀ i, i < N → x (i+1) - x i ≤ d + E) := by
  have hb : ∀ j, j ≤ N → 0 ≤ x j - (j : ℝ) * (d - δ) ∧
      x j - (j : ℝ) * (d - δ) ≤ E := by
    intro j hj
    have hleft := spacing_span hg 0 j (Nat.zero_le _) hj
    rw [Nat.cast_zero] at hleft
    have hright := spacing_span hg j N hj le_rfl
    exact ⟨by linarith only [hleft, (hx 0 (Nat.zero_le N)).1],
      by linarith only [hright, (hx N le_rfl).2, hd, hE]⟩
  refine ⟨by simpa using (hb 0 (Nat.zero_le N)).2, ?_, ?_⟩
  · intro j hj
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have hjδ := mul_le_mul_of_nonneg_right hjN hδ
    obtain ⟨h1,h2⟩ := abs_le.mp hL
    obtain ⟨h3,h4⟩ := hb j hj
    apply abs_le.mpr
    rcases le_total d 1 with hd' | hd'
    · have hm := mul_le_mul_of_nonneg_right hjN (sub_nonneg.mpr hd')
      have hp := mul_nonneg hj0 (sub_nonneg.mpr hd')
      constructor
      · linarith only [hm, h3, hjδ, hd, hE, hE', h1]
      · linarith only [hp, h4, mul_nonneg hj0 hδ, hE']
    · have hm := mul_le_mul_of_nonneg_right hjN (sub_nonneg.mpr hd')
      have hp := mul_nonneg hj0 (sub_nonneg.mpr hd')
      constructor
      · linarith only [hp, h3, hjδ, hE, hE']
      · linarith only [hm, h4, mul_nonneg hj0 hδ, hd, hE', h2]
  · intro i hi
    have h := (hb (i+1) hi).2
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith only [h, (hb i hi.le).1, hδ]

/-- Ordered points that match the alternating grid's separation are close
to their nominal columns and alternate between low and high points. -/
theorem spacing {m : ℕ} {L : ℝ} {x y : ℕ → ℝ}
    (hm : 2 ≤ m) (hL : |L - ↑(2*m : ℕ)| ≤ 1/100)
    (hx : ∀ i, i ≤ 2*m → 0 ≤ x i ∧ x i ≤ L)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (hcap : y 0 ≤ x 0)
    (hdist : ∀ i, i < 2*m → (L / ↑(2*m : ℕ))^2 + spacingLo m ^ 2 ≤
      (x (i+1) - x i)^2 + (y (i+1) - y i)^2) :
    (∀ j, j ≤ 2*m → |x j - (j : ℝ)| ≤ 1/10) ∧
    (∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i) ∧
    (∀ j, j ≤ 2*m → (j % 2 = 0 → y j < 2/5 * spacingEpsilon m) ∧
      (j % 2 = 1 → 3/5 * spacingEpsilon m < y j)) := by
  obtain ⟨he, he', ht, ht', hnt⟩ := spacing_parameters hm
  let d := L / ↑(2*m : ℕ)
  let δ := 5 * spacingT m * spacingEpsilon m ^ 2
  let E := (↑(2*m : ℕ) : ℝ) * δ
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by
    exact_mod_cast (show 1 ≤ 2*m by omega)
  have hn0 : (0 : ℝ) < ↑(2*m : ℕ) := by linarith only [hn]
  have hdeq : (↑(2*m : ℕ) : ℝ) * d = L := mul_div_cancel₀ _ hn0.ne'
  have hd : 99/100 ≤ d := by
    apply (le_div_iff₀ hn0).2
    linarith only [hn, (abs_le.mp hL).1]
  have hd' : d ≤ 101/100 := by
    apply (div_le_iff₀ hn0).2
    linarith only [hn, (abs_le.mp hL).2]
  have hδ : 0 ≤ δ := mul_nonneg (by linarith only [ht]) (sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg hn0.le hδ
  have hE' : E ≤ spacingEpsilon m ^ 2 / 20 := by
    unfold E δ
    linarith only [mul_le_mul_of_nonneg_right hnt (sq_nonneg (spacingEpsilon m))]
  have hEs : E ≤ spacingEpsilon m / 4000 := by
    linarith only [hE', mul_le_mul_of_nonneg_right he' he.le]
  have hE'' : E ≤ 1/100 := by linarith only [hEs, he']
  have hg : ∀ i, i < 2*m → d - δ ≤ x (i+1) - x i := by
    intro i hi
    exact spacing_gap (e := spacingEpsilon m) hd (sub_nonneg.mpr (hord i hi))
      ht (spacing_sq (hy (i+1) hi) (hy i hi.le)) (hdist i hi)
  obtain ⟨h0, hoff, hu⟩ := spacing_offsets hL hx hdeq hδ (E := E) rfl hE'' hg
  refine ⟨hoff, ?_, ?_⟩
  · intro i hi
    have hδ' : δ ≤ E := by
      unfold E
      linarith only [mul_le_mul_of_nonneg_right hn hδ]
    linarith only [hg i hi, hd, hδ', hE'']
  · apply spacing_alternates he
    · intro i hi
      refine ⟨(hy i hi).1, (hy i hi).2.trans ?_⟩
      unfold spacingHi
      linarith only [mul_le_mul_of_nonneg_left ht' he.le]
    · linarith only [hcap, h0, hEs, he]
    · intro i hi
      exact spacing_jump he ht' hd hd' hE hE' hE'' (sub_nonneg.mpr (hord i hi))
        (hu i hi) (hdist i hi)

/-- A spacing upper bound using only ordering and the enclosing strip. -/
theorem spacing_upper {m : ℕ} {L s : ℝ} {x y : ℕ → ℝ}
    (hm : 2 ≤ m)
    (hx : ∀ i, i ≤ 2*m → 0 ≤ x i ∧ x i ≤ L)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hord : ∀ i, i < 2*m → x i ≤ x (i+1))
    (hs : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2) :
    s ≤ (L / ↑(2*m : ℕ))^2 + spacingHi m ^ 2 := by
  let d := L / ↑(2*m : ℕ)
  have hn : 0 < 2*m := by omega
  have hn' : (0 : ℝ) < ↑(2*m : ℕ) := by exact_mod_cast hn
  have hdeq : (↑(2*m : ℕ) : ℝ) * d = L := mul_div_cancel₀ _ hn'.ne'
  change s ≤ d^2 + spacingHi m ^ 2
  by_contra h
  have hg : ∀ i, i < 2*m → d < x (i+1) - x i := by
    intro i hi
    by_contra h'
    have hg' := le_of_not_gt h'
    have ha : 0 ≤ d + (x (i+1) - x i) := by linarith only [hg', hord i hi]
    have hb := mul_nonneg (sub_nonneg.mpr hg') ha
    linarith only [not_le.mp h, hs i hi, hb, spacing_sq (hy (i+1) hi) (hy i hi.le)]
  have hl : ∀ i, i < 2*m → d ≤ x (i+1) - x i := fun i hi => (hg i hi).le
  have htail := spacing_span hl 1 (2*m) hn le_rfl
  rw [Nat.cast_one] at htail
  linarith only [htail, hg 0 hn, (hx 0 hn.le).1, (hx (2*m) le_rfl).2, hdeq]

end BoundaryPacking

#print axioms BoundaryPacking.spacing_parameters
#print axioms BoundaryPacking.spacing
#print axioms BoundaryPacking.spacing_upper
