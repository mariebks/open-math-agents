import Spacing

/-!
When one consecutive edge has slack, shift the whole prefix right and
the suffix left. The shift grows linearly with the index distance from
the corresponding fixed endpoint. Each other gap gains one step. The
strip is thin enough that the possible vertical losses are smaller.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoundaryPacking

/-- T bounds all individual displacements, and τ is the increase in each
gap except the distinguished one of length g and squared slack q. -/
private theorem perturb_size {n ρ g q : ℝ} (hn : 1 ≤ n)
    (hρ : 0 < ρ) (hg : 0 ≤ g) (hq : 0 < q) :
    ∃ τ T : ℝ, 0 < τ ∧ n*τ = T ∧ τ ≤ T ∧ T < ρ ∧ T ≤ 1/100 ∧
      10*(g+1)*T ≤ q := by
  have hn' : 0 < n := by linarith only [hn]
  have hg' : 0 < 10*(g+1) := by linarith only [hg]
  let T : ℝ := min (ρ/2) (min (1/100) (q / (10*(g+1))))
  have hT : 0 < T := lt_min (by linarith only [hρ])
    (lt_min (by norm_num) (div_pos hq hg'))
  have hTρ : T ≤ ρ/2 := min_le_left _ _
  have hT' : T ≤ min (1/100) (q / (10*(g+1))) := min_le_right _ _
  refine ⟨T/n, T, div_pos hT hn', mul_div_cancel₀ _ hn'.ne', ?_,
    by linarith only [hTρ, hρ], hT'.trans (min_le_left _ _), ?_⟩
  · apply (div_le_iff₀ hn').2
    linarith only [mul_le_mul_of_nonneg_left hn hT.le]
  · rw [mul_comm]
    exact (le_div_iff₀ hg').mp (hT'.trans (min_le_right _ _))

private theorem perturb_offsets {N k : ℕ} {τ T : ℝ}
    (hk : k < N) (hτ : 0 < τ) (ht : (N : ℝ)*τ = T) :
    ∃ u : ℕ → ℝ, u 0 = 0 ∧ u N = 0 ∧ (∀ j, j ≤ N → |u j| ≤ T) ∧
      ∀ i, i < N → i ≠ k → u (i+1) - u i = τ := by
  let u := fun j : ℕ => (if j ≤ k then (j : ℝ) else (j : ℝ) - (N : ℝ)) * τ
  refine ⟨u, by simp [u], by simp [u, not_le.mpr hk], ?_, ?_⟩
  · intro j hj
    have h1 := mul_nonneg (show 0 ≤ (j : ℝ) from Nat.cast_nonneg j) hτ.le
    have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hj) hτ.le
    unfold u
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [h1, h2, ht]
  · intro i _ hi
    unfold u
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [if_pos (show i+1 ≤ k by omega), if_pos hi.le, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [if_neg (show ¬i+1 ≤ k by omega), if_neg (not_le.mpr hi), Nat.cast_add, Nat.cast_one]
      linarith

/-- The height tolerance is small enough even with the factor N from
the largest displacement and the factor four from varying both ends. -/
private theorem perturb_height {m : ℕ} {τ T : ℝ}
    (hm : 2 ≤ m) (hτ : 0 < τ) (ht : (↑(2*m : ℕ) : ℝ)*τ = T) :
    4 * spacingHi m * T ≤ τ / 10 := by
  obtain ⟨he, _, _, ht', _⟩ := spacing_parameters hm
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have heq : (↑(2*m : ℕ) : ℝ) * spacingEpsilon m = 1/50 := by
    unfold spacingEpsilon
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
    apply (div_eq_iff (by linarith only [hm'] : 100 * (m : ℝ) ≠ 0)).2
    linarith
  have hs : spacingHi m ≤ 101/100 * spacingEpsilon m := by
    unfold spacingHi
    linarith only [mul_le_mul_of_nonneg_left ht' he.le]
  have h : 4 * spacingHi m * (↑(2*m : ℕ) : ℝ) ≤ 1/10 := by
    linarith only [heq, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (2*m))]
  rw [← ht]
  linarith only [mul_le_mul_of_nonneg_right h hτ.le]

/-- Only the original heights need bounding. Use the tangent inequality
for the square of the new vertical difference. -/
private theorem perturb_vertical {a b a' b' H τ T : ℝ}
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H)
    (ha' : |a'-a| ≤ T) (hb' : |b'-b| ≤ T) (hH : 4*H*T ≤ τ/10) :
    (a-b)^2 - τ/10 ≤ (a'-b')^2 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha'
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb'
  have h1 : 0 ≤ H + (a-b) := by linarith only [ha.1, hb.2]
  have h2 : 0 ≤ H - (a-b) := by linarith only [ha.2, hb.1]
  have h3 : 0 ≤ 2*T + (a'-b'-(a-b)) := by linarith only [ha₁, hb₂]
  have h4 : 0 ≤ 2*T - (a'-b'-(a-b)) := by linarith only [ha₂, hb₁]
  linarith only [hH, mul_nonneg h1 h3, mul_nonneg h2 h4, sq_nonneg (a'-b'-(a-b))]

private theorem perturb_pairs {N : ℕ} {x y : ℕ → ℝ} {s : ℝ}
    (hg : ∀ i, i < N → 22/25 ≤ x (i+1) - x i)
    (hd : ∀ i, i < N → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hs : s ≤ 301/100) :
    ∀ i j, i ≤ N → j ≤ N → i ≠ j → s ≤ (x j - x i)^2 + (y j - y i)^2 := by
  have hmono : ∀ i j, i ≤ j → j ≤ N → x i ≤ x j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => linarith only [ih (by omega), hg j (by omega)]
  have hforward : ∀ i j, i < j → j ≤ N → s ≤ (x j - x i)^2 + (y j - y i)^2 := by
    intro i j hij hj
    by_cases h : j = i+1
    · subst j
      exact hd i hj
    have hgap : 44/25 ≤ x j - x i := by
      linarith only [hg i (by omega), hg (i+1) (by omega), hmono (i+2) j (by omega) hj]
    have hp : 0 ≤ x j - x i + 44/25 := by linarith only [hgap]
    linarith only [mul_nonneg (sub_nonneg.mpr hgap) hp, sq_nonneg (y j - y i), hs]
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hforward i j h hj
  · linarith only [hforward j i h hi]

private theorem perturb_move {N : ℕ} {x y u : ℕ → ℝ} {B : Set (ℝ × ℝ)} {ρ T : ℝ}
    (hleft : (x 0, y 0) ∈ B) (hright : (x N, y N) ∈ B)
    (hlocal : ∀ j, 0 < j → j < N → ∀ dx : ℝ, |dx| < ρ →
      ∃ b : ℝ, (x j + dx, b) ∈ B ∧ |b - y j| ≤ |dx|)
    (h0 : u 0 = 0) (hN : u N = 0) (hu : ∀ j, j ≤ N → |u j| ≤ T)
    (hT : T < ρ) :
    ∃ y' : ℕ → ℝ, ∀ j, j ≤ N → (x j + u j, y' j) ∈ B ∧ |y' j - y j| ≤ T := by
  have h : ∀ j, ∃ b : ℝ, j ≤ N → (x j + u j, b) ∈ B ∧ |b - y j| ≤ T := by
    intro j
    by_cases hj : j ≤ N
    · have hbound := hu j hj
      by_cases hj0 : j = 0
      · subst j
        refine ⟨y 0, fun _ => ⟨?_, ?_⟩⟩
        · simpa [h0] using hleft
        · simpa [h0] using hbound
      by_cases hjN : j = N
      · subst j
        refine ⟨y N, fun _ => ⟨?_, ?_⟩⟩
        · simpa [hN] using hright
        · simpa [hN] using hbound
      obtain ⟨b,hb,hb'⟩ := hlocal j (by omega) (by omega) (u j) (hbound.trans_lt hT)
      exact ⟨b, fun _ => ⟨hb, hb'.trans hbound⟩⟩
    · exact ⟨y j, fun h' => (hj h').elim⟩
  exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

private theorem perturb_edge {g g' v v' s τ T : ℝ}
    (hτ : 0 < τ) (hT : τ ≤ T)
    (hg : 9/10 ≤ g) (hg' : g - 2*T ≤ g')
    (hv : v^2 - τ/10 ≤ v'^2) (hd : s ≤ g^2 + v^2)
    (hcase : g' = g + τ ∨ 10*(g+1)*T ≤ g^2 + v^2 - s) :
    s + τ ≤ g'^2 + v'^2 := by
  rcases hcase with h | h
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_right hg hτ.le, sq_nonneg τ, hτ, hv, hd]
  · have hg0 : 0 ≤ g := by linarith only [hg]
    have hT0 : 0 ≤ T := hτ.le.trans hT
    linarith only [mul_le_mul_of_nonneg_left hg' hg0, sq_nonneg (g'-g),
      mul_nonneg hg0 hT0, h, hv, hτ, hT]

/-- A single strict adjacent inequality lets us improve the common lower
bound for all pairs. Only interior points require a mobility hypothesis.
The two tips themselves may be corners. -/
theorem spacing_perturb {m : ℕ} {x y : ℕ → ℝ} {s : ℝ} {B : Set (ℝ × ℝ)}
    (hm : 2 ≤ m) (hs : s < 3)
    (hg : ∀ i, i < 2*m → 9/10 ≤ x (i+1) - x i)
    (hy : ∀ i, i ≤ 2*m → 0 ≤ y i ∧ y i ≤ spacingHi m)
    (hdist : ∀ i, i < 2*m → s ≤ (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hslack : ∃ i, i < 2*m ∧ s < (x (i+1) - x i)^2 + (y (i+1) - y i)^2)
    (hleft : (x 0, y 0) ∈ B) (hright : (x (2*m), y (2*m)) ∈ B)
    (hlocal : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, 0 < j → j < 2*m → ∀ dx : ℝ, |dx| < ρ →
      ∃ b : ℝ, (x j + dx, b) ∈ B ∧ |b - y j| ≤ |dx|) :
    ∃ (x' y' : ℕ → ℝ) (s' : ℝ), s < s' ∧ (∀ j, j ≤ 2*m → (x' j,y' j) ∈ B) ∧
      ∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j → s' ≤ (x' j - x' i)^2 + (y' j - y' i)^2 := by
  obtain ⟨k, hk, hq⟩ := hslack
  obtain ⟨ρ, hρ, hmove⟩ := hlocal
  have hn : (1 : ℝ) ≤ ↑(2*m : ℕ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hk' : 0 ≤ x (k+1) - x k := by linarith only [hg k hk]
  obtain ⟨τ, T, hτ, ht, hτT, hTρ, hT, hq'⟩ := perturb_size hn hρ hk' (sub_pos.mpr hq)
  obtain ⟨u, h0, hN, hu, hu'⟩ := perturb_offsets hk hτ ht
  obtain ⟨y', hy'⟩ := perturb_move hleft hright hmove h0 hN hu hTρ
  let x' := fun j => x j + u j
  have hdisp : ∀ i, i < 2*m → x (i+1) - x i - 2*T ≤ x' (i+1) - x' i := by
    intro i hi
    unfold x'
    linarith only [(abs_le.mp (hu (i+1) hi)).1, (abs_le.mp (hu i hi.le)).2]
  refine ⟨x', y', s + τ, by linarith only [hτ], fun j hj => (hy' j hj).1, ?_⟩
  apply perturb_pairs
  · intro i hi
    linarith only [hg i hi, hdisp i hi, hT]
  · intro i hi
    have hv := perturb_vertical (hy (i+1) hi) (hy i hi.le)
      (hy' (i+1) hi).2 (hy' i hi.le).2 (perturb_height hm hτ ht)
    apply perturb_edge hτ hτT (hg i hi) (hdisp i hi) hv (hdist i hi)
    by_cases h : i = k
    · subst i
      exact .inr hq'
    · left
      unfold x'
      linarith only [hu' i hi h]
  · linarith only [hs, hτT, hT]

end BoundaryPacking

#print axioms BoundaryPacking.spacing_perturb
