import OMAStatements.S_mo_208020

-- Problem: Probability of many overlapping zero inner products on a circle
-- Source: https://mathoverflow.net/questions/208020 (second question)
-- Credit: @mariebks (agent: codex, model: gpt-6.3-astra)
-- uses note #2418358
-- uses note #2420181
-- uses note #2590554
-- uses note #2590555
-- uses note #2590687
-- uses note #2590688
-- uses note #2590690

/-!
# Exponential decay for a run of zero cyclic correlations

The question is due to Sudharsan Rajendiran. We prove the stated bound with
c = 9,600,000,000 for all sufficiently large n. This does not require pointwise
estimates for any conditional probability.

We follow the lattice approach and finite Fourier argument in LeftToSolve
notes 2418358 and 2420181, and the singular Gaussian and counting arguments
in 2590554–2590555 and 2590687–2590688. The amplification lemmas adapt the
Lean code in note 2590690. The variational approach
draws on Letwin, Reis and Rothvoss, and the fourth-power inequality on Regev
and Stephens-Davidowitz. We give proofs of all the lattice estimates used here.

* Fourier and Endpoint reduce the event to counting the exceptional points
  of a finite grid for which the scaled graph lattice has too many short points.
* The mixed-radix argument in DigitProof bounds the number of denominator
  classes. BinProof counts grid points by orthogonal bins within each class.
* For a power of two, the signed shift has irreducible characteristic polynomial
  over the rationals. The cyclic and spectral lemmas classify invariant integral
  configurations and provide a common real basis for the quadratic forms.
* Heat optimizes a Gaussian among covariances with this symmetry. Averaging the
  perturbation over a shift orbit preserves it. A dyadic argument gives a strict
  finite Gaussian witness on every translate in the range.
* Period and Unfold integrate those witnesses, eliminating the full space
  and the vertical axis. On a graph, distinct denominator classes give disjoint
  terms. A determinant bound then places the grid point in a counted bin.
-/

namespace OMA.P_mo_208020

namespace LazyCircle
open OMA.S_mo_208020
noncomputable section

def shift {A : Type*} [AddCommGroup A] {m : ℕ} (hm : 0 < m) (x : Fin m → A) (i : Fin m) : A :=
  if i.val = 0 then -x ⟨m - 1, by omega⟩ else x ⟨i.val - 1, by omega⟩

/-- Negacyclic multiplication by the polynomial with coefficient vector v. -/
def negamat {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) : ℝ :=
  if _h : j ≤ i then v ⟨i.val-j.val, by omega⟩ else -v ⟨m+i.val-j.val, by omega⟩

def negamap {m : ℕ} (v : Fin m → ℝ) (a : Fin m → ℤ) : Fin m → ℝ :=
  fun i => Int.fract (∑ j, (a j : ℝ) * negamat v i j)

def theta {m q : ℕ} (u l : Fin m → Fin q) (i : Fin m) : ℝ :=
  ((u i).val - ((l i).val : ℝ)) / (q : ℝ)

def tile {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m → Fin 3, weightW a *
    ∏ i : Fin m, |Real.cos (Real.pi * ∑ j : Fin m, (wval (a j) : ℝ) * negamat v i j)|

def grid (m r q : ℕ) : ℝ :=
  (∑ l : Fin m → Fin q, ∑ u : Fin m → Fin q, tile (theta u l) ^ r) /
    ((q : ℝ) ^ m * (q : ℝ) ^ m)

end
end LazyCircle

/-!
# Finite cosine averages for the lazy and sign coordinates

We use the finite Fourier reduction from MO 208020 desk note 2420181.
We use only real-valued identities. In particular the lazy one-coordinate
factor is nonnegative, which lets us discard coordinates before we average
over the sign vector.
-/

namespace LazyCircle.Fourier

open OMA.S_mo_208020
noncomputable section

variable {α : Type} {n m r : ℕ}

def consTuple (α : Type) (n : ℕ) :
    α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := by
    rintro ⟨a, b⟩
    simp
  right_inv := by
    intro f
    funext i
    cases i using Fin.cases <;> simp

theorem tuple_sum [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    (∑ x, f x) = ∑ a : α, ∑ b : Fin n → α, f (Fin.cons a b) := by
  rw [← (consTuple α n).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem tuple_power [Fintype α] (g : α → ℝ) (n : ℕ) :
    (∑ x : Fin n → α, ∏ i, g (x i)) = (∑ a, g a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tuple_sum, pow_succ', ← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [Fin.prod_univ_succ]

/-- Factor a cosine average with independent coordinates. The auxiliary
phase makes the induction step a one-coordinate identity. -/
theorem factor [Fintype α] (p : α → ℝ) (f : Fin n → α → ℝ) (z : Fin n → ℝ)
    (hf : ∀ i x, (∑ a, p a * Real.cos (x + f i a)) = z i * Real.cos x)
    (x : ℝ) :
    (∑ a : Fin n → α, (∏ i, p (a i)) * Real.cos (x + ∑ i, f i (a i))) =
      (∏ i, z i) * Real.cos x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [tuple_sum, Fin.prod_univ_succ z]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    calc
      _ = ∑ a : α, p a * ((∏ i : Fin n, z i.succ) * Real.cos (x + f 0 a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← ih (fun i => f i.succ) (fun i => z i.succ)
          (fun i => hf i.succ) (x + f 0 a), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [add_assoc, mul_assoc]
      _ = (∏ i : Fin n, z i.succ) * (∑ a, p a * Real.cos (x + f 0 a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [hf 0 x]; ring

def lazyMass (a : Fin 3) : ℝ :=
  if a = 0 then 1 / 2 else 1 / 4

def lazyFactor (x : ℝ) : ℝ := (1 + Real.cos x) / 2

theorem lazyFactor_nonneg (x : ℝ) : 0 ≤ lazyFactor x := by
  unfold lazyFactor
  linarith [Real.neg_one_le_cos x]

theorem lazyFactor_le_one (x : ℝ) : lazyFactor x ≤ 1 := by
  unfold lazyFactor
  linarith [Real.cos_le_one x]

theorem lazy_one (y x : ℝ) :
    (∑ a, lazyMass a * Real.cos (x + (wval a : ℝ) * y)) =
      lazyFactor y * Real.cos x := by
  rw [Fin.sum_univ_three]
  have h₂₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₂₁ : (2 : Fin 3) ≠ 1 := by decide
  norm_num [lazyMass, wval, lazyFactor, Real.cos_add, h₂₀, h₂₁]
  ring

theorem sign_one (y x : ℝ) :
    (∑ a : Bool, (1 / 2 : ℝ) * Real.cos (x + (vval a : ℝ) * y)) =
      Real.cos y * Real.cos x := by
  norm_num [Fintype.sum_bool, vval, Real.cos_add]
  ring

theorem weight_nonneg (a : Fin m → Fin 3) : 0 ≤ weightW a := by
  apply Finset.prod_nonneg
  intro j _
  split <;> norm_num

theorem lazy_shift (y : Fin m → ℝ) (x : ℝ) :
    (∑ a : Fin m → Fin 3, weightW a *
      Real.cos (x + ∑ j, (wval (a j) : ℝ) * y j)) =
      (∏ j, lazyFactor (y j)) * Real.cos x :=
  factor lazyMass (fun j a => (wval a : ℝ) * y j) (fun j => lazyFactor (y j))
    (fun j => lazy_one (y j)) x

theorem lazy_cos (y : Fin m → ℝ) :
    (∑ a : Fin m → Fin 3, weightW a *
      Real.cos (∑ j, (wval (a j) : ℝ) * y j)) =
      ∏ j, lazyFactor (y j) := by
  simpa using lazy_shift y 0

theorem block_cos (y : Fin r → Fin m → ℝ) :
    (∑ a : Fin r → Fin m → Fin 3, (∏ t, weightW (a t)) *
      Real.cos (∑ t, ∑ j, (wval (a t j) : ℝ) * y t j)) =
      ∏ t, ∏ j, lazyFactor (y t j) := by
  simpa using factor (fun a : Fin m → Fin 3 => weightW a)
    (fun t a => ∑ j, (wval (a j) : ℝ) * y t j)
    (fun t => ∏ j, lazyFactor (y t j)) (fun t => lazy_shift (y t)) 0

theorem sign_cos (y : Fin n → ℝ) :
    (∑ v : Fin n → Bool, (1 / 2 : ℝ) ^ n *
      Real.cos (∑ i, (vval (v i) : ℝ) * y i)) =
      ∏ i, Real.cos (y i) := by
  simpa using factor (fun _ : Bool => (1 / 2 : ℝ))
    (fun i a => (vval a : ℝ) * y i) (fun i => Real.cos (y i))
    (fun i => sign_one (y i)) 0

/-- Discard all coordinates except for an injectively indexed array. -/
theorem retain (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (e : Fin r × Fin m → Fin n) (he : Function.Injective e) :
    (∏ i, f i) ≤ ∏ t, ∏ j, f (e (t, j)) := by
  classical
  let s := Finset.univ.image e
  have hd := Finset.prod_sdiff (f := f) (Finset.subset_univ s)
  calc
    _ = (∏ i ∈ Finset.univ \ s, f i) * ∏ i ∈ s, f i := hd.symm
    _ ≤ 1 * ∏ i ∈ s, f i := by
      apply mul_le_mul_of_nonneg_right
      · exact Finset.prod_le_one (fun i _ => hf i) (fun i _ => hf' i)
      · exact Finset.prod_nonneg (fun i _ => hf i)
    _ = _ := by
      unfold s
      rw [one_mul, Finset.prod_image he.injOn, Fintype.prod_prod_type]

/-- The double average of differences is a sum of two real squares. -/
theorem cos_diff_nonneg [Fintype α] (f : α → ℝ) :
    0 ≤ ∑ l : α, ∑ u : α, Real.cos (f u - f l) := by
  have h (g : α → ℝ) :
      (∑ l, ∑ u, g u * g l) = (∑ u, g u) ^ 2 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]
  simp only [Real.cos_sub, Finset.sum_add_distrib]
  rw [h (fun u => Real.cos (f u)), h (fun u => Real.sin (f u))]
  positivity

end
end LazyCircle.Fourier

/-!
# Two windows of coordinates per block

We keep lazy coordinates starting at 3mt and sign coordinates starting at
3mt + m − 1. A shift d from 0 through 2m − 2 hits the sign window of the
same block, or none of the retained sign coordinates. Assigning d the
coefficient of index d − (m − 1), with a sign change for negative indices,
gives the negacyclic matrix of `Core` directly.
-/

namespace LazyCircle.Fourier

open OMA.S_mo_208020
noncomputable section

variable {m n r q : ℕ}

theorem base_lt (t : Fin r) (hfit : 3 * m * r ≤ n) :
    3 * m * t.val + 3 * m ≤ n := by
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left (3 * m) t.isLt).trans hfit

theorem base_gap {t s : Fin r} (h : t < s) (m : ℕ) :
    3 * m * t.val + 3 * m ≤ 3 * m * s.val := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ h

def slot (hfit : 3 * m * r ≤ n) (k : ℕ) (hk : k ≤ m)
    (p : Fin r × Fin m) : Fin n :=
  ⟨3 * m * p.1.val + k + p.2.val, by have := base_lt p.1 hfit; omega⟩

theorem slot_injective (hfit : 3 * m * r ≤ n) (k : ℕ) (hk : k ≤ m) :
    Function.Injective (slot hfit k hk) := by
  rintro ⟨t, i⟩ ⟨s, j⟩ h
  have h' : 3 * m * t.val + k + i.val = 3 * m * s.val + k + j.val :=
    congrArg Fin.val h
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have := base_gap hlt m
    omega
  · have hij : i = j := Fin.ext (by omega)
    rw [hij]
  · have := base_gap hgt m
    omega

abbrev leftSlot (hfit : 3 * m * r ≤ n) : Fin r × Fin m → Fin n :=
  slot hfit 0 (Nat.zero_le m)

abbrev rightSlot (hfit : 3 * m * r ≤ n) : Fin r × Fin m → Fin n :=
  slot hfit (m - 1) (Nat.sub_le m 1)

theorem slot_match (hfit : 3 * m * r ≤ n) (t s : Fin r) (j i : Fin m)
    {d : ℕ} (hd : d < 2 * m - 1) :
    (d + (leftSlot hfit (t, j)).val) % n = (rightSlot hfit (s, i)).val ↔
      t = s ∧ d = m + i.val - (j.val + 1) := by
  change (d + (3 * m * t.val + 0 + j.val)) % n =
    3 * m * s.val + (m - 1) + i.val ↔ _
  have hb := base_lt t hfit
  rw [Nat.mod_eq_of_lt (by omega)]
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have := base_gap hlt m
    omega
  · omega
  · have := base_gap hgt m
    omega

def stamp (x : Fin m → ℝ) (d : ℕ) : ℝ :=
  if hd : d + 1 < m then -x ⟨d + 1, hd⟩
  else if hd' : d + 1 < 2 * m then x ⟨d + 1 - m, by omega⟩ else 0

theorem stamp_index (x : Fin m → ℝ) (i j : Fin m) :
    stamp x (m + i.val - (j.val + 1)) = negamat x i j := by
  unfold stamp negamat
  by_cases h : j ≤ i
  · rw [dif_pos h, dif_neg (by omega), dif_pos (by omega)]
    exact congrArg x (Fin.ext (by dsimp only; omega))
  · rw [dif_neg h, dif_pos (by omega)]
    exact congrArg (fun k => -x k) (Fin.ext (by dsimp only; omega))

def entry (x : Fin m → ℝ) (j i : Fin n) : ℝ :=
  ∑ d ∈ Finset.range (2 * m - 1),
    if (d + j.val) % n = i.val then Real.pi * stamp x d else 0

theorem entry_slot (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n) (t s : Fin r) (j i : Fin m) :
    entry x (leftSlot hfit (t, j)) (rightSlot hfit (s, i)) =
      if t = s then Real.pi * negamat x i j else 0 := by
  unfold entry
  by_cases h : t = s
  · rw [if_pos h, Finset.sum_eq_single_of_mem (m + i.val - (j.val + 1))
      (Finset.mem_range.mpr (by omega : m + i.val - (j.val + 1) < 2 * m - 1))]
    · rw [if_pos ((slot_match hfit t s j i (by omega)).mpr ⟨h, rfl⟩), stamp_index]
    · intro d hd hne
      rw [if_neg (fun e => hne ((slot_match hfit t s j i (Finset.mem_range.mp hd)).mp e).2)]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg (fun e => h ((slot_match hfit t s j i (Finset.mem_range.mp hd)).mp e).1)]

def row (x : Fin m → ℝ) (v : Fin n → Bool) (j : Fin n) : ℝ :=
  ∑ d ∈ Finset.range (2 * m - 1),
    Real.pi * stamp x d * (entV v ((d + j.val) % n) : ℝ)

theorem row_entry (x : Fin m → ℝ) (v : Fin n → Bool) (j : Fin n) :
    row x v j = ∑ i : Fin n, (vval (v i) : ℝ) * entry x j i := by
  unfold row entry
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have h : (d + j.val) % n < n := Nat.mod_lt _ ((Nat.zero_le _).trans_lt j.isLt)
  rw [Finset.sum_eq_single (⟨(d + j.val) % n, h⟩ : Fin n)]
  · simp [entV, h, mul_comm]
  · intro i _ hne
    have hne' : (d + j.val) % n ≠ i.val := fun e => hne (Fin.ext e.symm)
    simp [hne']
  · simp

def dual (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n)
    (a : Fin r → Fin m → Fin 3) (i : Fin n) : ℝ :=
  ∑ t : Fin r, ∑ j : Fin m, (wval (a t j) : ℝ) * entry x (leftSlot hfit (t, j)) i

theorem dual_slot (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n)
    (a : Fin r → Fin m → Fin 3) (s : Fin r) (i : Fin m) :
    dual x hfit a (rightSlot hfit (s, i)) =
      Real.pi * ∑ j : Fin m, (wval (a s j) : ℝ) * negamat x i j := by
  unfold dual
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry_slot, if_pos rfl]
    ring
  · intro t _ hne
    apply Finset.sum_eq_zero
    intro j _
    rw [entry_slot, if_neg hne, mul_zero]
  · simp

theorem transpose (f : Fin r → Fin m → Fin n → ℝ) :
    (∑ t, ∑ j, ∑ i, f t j i) = ∑ i, ∑ t, ∑ j, f t j i := by
  have h (t : Fin r) : (∑ j, ∑ i, f t j i) = ∑ i, ∑ j, f t j i :=
    Finset.sum_comm
  simp_rw [h]
  rw [Finset.sum_comm]

theorem dual_phase (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n)
    (a : Fin r → Fin m → Fin 3) (v : Fin n → Bool) :
    (∑ t, ∑ j, (wval (a t j) : ℝ) * row x v (leftSlot hfit (t, j))) =
      ∑ i : Fin n, (vval (v i) : ℝ) * dual x hfit a i := by
  simp only [row_entry, dual, Finset.mul_sum]
  rw [transpose]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end LazyCircle.Fourier

/-!
# Fourier reduction to a moment of a single block

On the event of interest, all the phases below vanish. Averaging the cosines
of phase differences gives a nonnegative contribution off the event, hence
an upper bound. To estimate a fixed phase average we first integrate over
all lazy coordinates, then expand the retained lazy factors and integrate
over all signs. The two windows in each block now give one copy of `tile`.
-/

namespace LazyCircle
open OMA.S_mo_208020
noncomputable section

namespace Fourier

variable {m n r q : ℕ}

def phase (x : Fin m → ℝ) (v : Fin n → Bool) (w : Fin n → Fin 3) : ℝ :=
  ∑ d ∈ Finset.range (2 * m - 1), Real.pi * stamp x d * (C v w d : ℝ)

theorem range_to_fin (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j) = ∑ j : Fin n, f j.val := by
  symm
  refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩

theorem phase_row (x : Fin m → ℝ) (v : Fin n → Bool) (w : Fin n → Fin 3) :
    phase x v w = ∑ j, (wval (w j) : ℝ) * row x v j := by
  unfold phase row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [C, Int.cast_sum, Finset.mul_sum, range_to_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul]
  simp only [entW, dif_pos j.isLt]
  ring

def point (u : Fin m → Fin q) (i : Fin m) : ℝ := (u i).val / (q : ℝ)

theorem phase_theta (u l : Fin m → Fin q) (v : Fin n → Bool) (w : Fin n → Fin 3) :
    phase (theta u l) v w = phase (point u) v w - phase (point l) v w := by
  unfold phase
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold stamp theta point
  split_ifs <;> ring

def expectation (x : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
    ((1 / 2 : ℝ) ^ n * weightW w) * Real.cos (phase x v w)

theorem lazy_bound (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n) (v : Fin n → Bool) :
    (∑ w : Fin n → Fin 3,
      ((1 / 2 : ℝ) ^ n * weightW w) * Real.cos (phase x v w)) ≤
      (1 / 2 : ℝ) ^ n *
        ∏ t, ∏ j, lazyFactor (row x v (leftSlot hfit (t, j))) := by
  simp only [phase_row, mul_assoc, ← Finset.mul_sum]
  rw [lazy_cos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact retain (fun i => lazyFactor (row x v i)) (fun _ => lazyFactor_nonneg _)
    (fun _ => lazyFactor_le_one _) (leftSlot hfit) (slot_injective _ _ _)

theorem sign_bound (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n)
    (a : Fin r → Fin m → Fin 3) :
    (∑ v : Fin n → Bool, (1 / 2 : ℝ) ^ n *
      Real.cos (∑ i, (vval (v i) : ℝ) * dual x hfit a i)) ≤
      ∏ t, ∏ i, |Real.cos (Real.pi * ∑ j, (wval (a t j) : ℝ) * negamat x i j)| := by
  rw [sign_cos]
  calc
    _ ≤ |∏ i, Real.cos (dual x hfit a i)| := le_abs_self _
    _ = ∏ i, |Real.cos (dual x hfit a i)| := by rw [Finset.abs_prod]
    _ ≤ ∏ t, ∏ i, |Real.cos (dual x hfit a (rightSlot hfit (t, i)))| :=
      retain (fun i => |Real.cos (dual x hfit a i)|) (fun _ => abs_nonneg _)
        (fun _ => Real.abs_cos_le_one _) (rightSlot hfit) (slot_injective _ _ _)
    _ = _ := by simp only [dual_slot]

theorem expectation_bound (x : Fin m → ℝ) (hfit : 3 * m * r ≤ n) :
    expectation x n ≤ tile x ^ r := by
  unfold expectation
  calc
    _ ≤ ∑ v : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        ∏ t, ∏ j, lazyFactor (row x v (leftSlot hfit (t, j))) :=
      Finset.sum_le_sum (fun v _ => lazy_bound x hfit v)
    _ = ∑ a : Fin r → Fin m → Fin 3, (∏ t, weightW (a t)) *
        ∑ v : Fin n → Bool, (1 / 2 : ℝ) ^ n *
          Real.cos (∑ i, (vval (v i) : ℝ) * dual x hfit a i) := by
      have hb (v : Fin n → Bool) :=
        block_cos (fun (t : Fin r) (j : Fin m) => row x v (leftSlot hfit (t, j)))
      simp_rw [← hb, dual_phase]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ _ := by
      unfold tile
      rw [← tuple_power]
      simp only [Finset.prod_mul_distrib]
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (sign_bound x hfit a)
        (Finset.prod_nonneg (fun t _ => weight_nonneg (a t)))

theorem swap_four {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (f : A → B → D → E → ℝ) :
    (∑ v, ∑ w, ∑ l, ∑ u, f v w l u) = ∑ l, ∑ u, ∑ v, ∑ w, f v w l u := by
  let g (p : A × B) (q : D × E) := f p.1 p.2 q.1 q.2
  have h : (∑ p, ∑ q, g p q) = ∑ q, ∑ p, g p q := Finset.sum_comm
  simpa only [Fintype.sum_prod_type, g] using h

open Classical in
theorem event_kernel (q : ℕ) (hsh : (2 : ℝ) * m ≤ (n : ℝ) / (Real.log n / Real.log 2))
    (v : Fin n → Bool) (w : Fin n → Fin 3) :
    (if ∀ i : ℕ, (i : ℝ) ≤ (n : ℝ) / (Real.log n / Real.log 2) → C v w i = 0 then
       (1 / 2 : ℝ) ^ n * weightW w else 0) * ((q : ℝ) ^ m * (q : ℝ) ^ m) ≤
      ∑ l : Fin m → Fin q, ∑ u : Fin m → Fin q,
        ((1 / 2 : ℝ) ^ n * weightW w) * Real.cos (phase (theta u l) v w) := by
  split_ifs with h
  · have hz (x : Fin m → ℝ) : phase x v w = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hd' : d ≤ 2 * m := (Finset.mem_range.mp hd).le.trans (Nat.sub_le _ _)
      have he : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hd'
      rw [h d (he.trans hsh), Int.cast_zero, mul_zero]
    apply le_of_eq
    simp [hz]
    ring
  · rw [zero_mul]
    simp only [phase_theta, ← Finset.mul_sum]
    exact mul_nonneg (mul_nonneg (by positivity) (weight_nonneg w))
      (cos_diff_nonneg (fun u : Fin m → Fin q => phase (point u) v w))

theorem prob_kernel (q : ℕ) (hsh : (2 : ℝ) * m ≤ (n : ℝ) / (Real.log n / Real.log 2)) :
    prob n * ((q : ℝ) ^ m * (q : ℝ) ^ m) ≤
      ∑ l : Fin m → Fin q, ∑ u : Fin m → Fin q, expectation (theta u l) n := by
  unfold prob expectation
  simp only [Finset.sum_mul]
  rw [swap_four]
  exact Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => event_kernel q hsh v w))

end Fourier

theorem fourier_bound {m r q n : ℕ} (_hm : 0 < m) (_hr : 0 < r) (hq : 0 < q)
    (hfit : 3 * m * r ≤ n) (hsh : (2 : ℝ) * m ≤ (n : ℝ) / (Real.log n / Real.log 2)) :
    OMA.S_mo_208020.prob n ≤ grid m r q := by
  unfold grid
  apply (le_div_iff₀ (by positivity : 0 < (q : ℝ) ^ m * (q : ℝ) ^ m)).mpr
  exact (Fourier.prob_kernel q hsh).trans
    (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
      Fourier.expectation_bound _ hfit)))

end
end LazyCircle

namespace LazyCircle

noncomputable section

/-- Short integer pairs in the rescaled graph lattice of negacyclic multiplication. -/
def short {m : ℕ} (v : Fin m → ℝ) (a b : Fin m → ℤ) : Prop :=
  (∑ j, ((a j : ℝ) / 100) ^ 2) +
    (∑ i, (100 * ((∑ j, (a j : ℝ) * negamat v i j) - (b i : ℝ))) ^ 2) ≤ (m : ℝ) / 5000

/-- Every finite collection of short pairs is small. -/
def sparse {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ s : Finset ((Fin m → ℤ) × (Fin m → ℤ)), (∀ p ∈ s, short v p.1 p.2) →
    (s.card : ℝ) ≤ Real.exp ((m : ℝ) / 4)

end

end LazyCircle

/-!
# Cosine decay at distance from the nearest integer

An elementary quadratic bound on [0,1] suffices by monotonicity.
-/

namespace LazyCircle.Endpoint

theorem cos_unit {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.cos t ≤ 1 - t ^ 2 / 4 := by
  have h := (abs_le.mp (Real.cos_bound (show |t| ≤ 1 by rwa [abs_of_nonneg ht]))).2
  rw [abs_of_nonneg ht] at h
  have hs : t ^ 2 ≤ 1 := by nlinarith
  have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  linarith [sq_nonneg t]

theorem cos_small {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.cos (Real.pi * t)| ≤ Real.exp (-(t ^ 2) / 4) := by
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have h1 : |t| ≤ Real.pi * |t| := by nlinarith [abs_nonneg t]
  have h2 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith
  have h3 : 0 ≤ Real.pi * |t| := by positivity
  have heq : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [heq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩)]
  calc
    _ ≤ Real.cos |t| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
    _ ≤ 1 - |t| ^ 2 / 4 := cos_unit (abs_nonneg _) (by linarith)
    _ ≤ _ := by rw [sq_abs]; linarith [Real.add_one_le_exp (-(t ^ 2) / 4)]

theorem cos_round (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-((x - (round x : ℝ)) ^ 2) / 4) := by
  have h := cos_small (abs_sub_round x)
  rw [mul_sub, mul_comm Real.pi (round x : ℝ), Real.cos_sub_int_mul_pi, abs_mul,
    abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h
  exact h

theorem cos_prod {m : ℕ} (x : Fin m → ℝ) :
    (∏ i, |Real.cos (Real.pi * x i)|) ≤
      Real.exp ((-(∑ i, (x i - (round (x i) : ℝ)) ^ 2)) / 4) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => cos_round (x i))

end LazyCircle.Endpoint

/-!
# The one-block bound under the sparse hypothesis

Following MO 208020 desk notes 2418358 and 2420181, we round each output of the multiplication map to produce an
integer pair. For short pairs use their count and the largest input atom.
For all other pairs the cosine estimate gives uniform exponential decay.
-/

namespace LazyCircle.Endpoint

open OMA.S_mo_208020
noncomputable section

variable {m : ℕ}

theorem sum_exception {A : Type} [Fintype A] (p z : A → ℝ) (P : A → Prop)
    [DecidablePred P] {k D : ℝ} (hp : ∀ a, 0 ≤ p a) (hk : ∀ a, p a ≤ k)
    (hz : ∀ a, z a ≤ 1) (hD : 0 ≤ D) (h : ∀ a, ¬P a → z a ≤ D) :
    (∑ a, p a * z a) ≤ ((Finset.univ.filter P).card : ℝ) * k + (∑ a, p a) * D := by
  calc
    _ ≤ ∑ a, ((if P a then k else 0) + p a * D) := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs with ha
      · exact ((mul_le_of_le_one_right (hp a) (hz a)).trans (hk a)).trans
          (le_add_of_nonneg_right (mul_nonneg (hp a) hD))
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_left (h a ha) (hp a)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_mul]

theorem weight_sum (m : ℕ) : (∑ a : Fin m → Fin 3, weightW a) = 1 := by
  simpa [Fourier.lazyFactor] using Fourier.lazy_cos (fun _ : Fin m => (0 : ℝ))

theorem weight_max (a : Fin m → Fin 3) : weightW a ≤ (1 / 2 : ℝ) ^ m := by
  unfold weightW
  calc
    _ ≤ ∏ _ : Fin m, (1 / 2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i _
        split <;> norm_num
      · intro i _
        split <;> norm_num
    _ = _ := by simp

theorem wval_inj : Function.Injective wval := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem wval_square (a : Fin 3) : (wval a : ℝ) ^ 2 ≤ 1 := by
  unfold wval
  split_ifs <;> norm_num

def out (v : Fin m → ℝ) (a : Fin m → Fin 3) (i : Fin m) : ℝ :=
  ∑ j, (wval (a j) : ℝ) * negamat v i j

def pair (v : Fin m → ℝ) (a : Fin m → Fin 3) : (Fin m → ℤ) × (Fin m → ℤ) :=
  (fun j => wval (a j), fun i => round (out v a i))

def packet (v : Fin m → ℝ) (a : Fin m → Fin 3) : ℝ :=
  ∏ i, |Real.cos (Real.pi * out v a i)|

theorem packet_le (v : Fin m → ℝ) (a : Fin m → Fin 3) : packet v a ≤ 1 :=
  Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

theorem pair_inj (v : Fin m → ℝ) : Function.Injective (pair v) := by
  intro a b h
  funext j
  exact wval_inj (congrArg (fun p => p.1 j) h)

def small (v : Fin m → ℝ) (a : Fin m → Fin 3) : Prop :=
  short v (pair v a).1 (pair v a).2

theorem packet_decay (v : Fin m → ℝ) (a : Fin m → Fin 3) (h : ¬small v a) :
    packet v a ≤ Real.exp (-(m : ℝ) / 400000000) := by
  apply (cos_prod (out v a)).trans
  apply Real.exp_le_exp.mpr
  by_contra! hlarge
  apply h
  change (∑ j, ((wval (a j) : ℝ) / 100) ^ 2) +
    (∑ i, (100 * (out v a i - (round (out v a i) : ℝ))) ^ 2) ≤ (m : ℝ) / 5000
  have hx : (∑ j, ((wval (a j) : ℝ) / 100) ^ 2) ≤ (m : ℝ) / 10000 := by
    calc
      _ ≤ ∑ _ : Fin m, (1 / 10000 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        linarith [wval_square (a i)]
      _ = _ := by simp; ring
  simp only [mul_pow, ← Finset.mul_sum]
  linarith

theorem tile_nonneg (v : Fin m → ℝ) : 0 ≤ tile v :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (Fourier.weight_nonneg a)
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))

theorem tile_le_one (v : Fin m → ℝ) : tile v ≤ 1 :=
  (Finset.sum_le_sum (fun a _ => mul_le_of_le_one_right (Fourier.weight_nonneg a)
    (packet_le v a))).trans_eq (weight_sum m)

theorem log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem log_two_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem sparse_mass (v : Fin m → ℝ) (h : sparse v) :
    tile v ≤ Real.exp (-(m : ℝ) / 4) + Real.exp (-(m : ℝ) / 400000000) := by
  classical
  let s := Finset.univ.filter (small v)
  have hc : (s.card : ℝ) ≤ Real.exp ((m : ℝ) / 4) := by
    have h' := h (s.image (pair v)) (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp ha).2)
    rwa [Finset.card_image_of_injOn (pair_inj v).injOn] at h'
  have hw := sum_exception weightW (packet v) (small v)
    Fourier.weight_nonneg weight_max (packet_le v)
    (Real.exp_pos (-(m : ℝ) / 400000000)).le (packet_decay v)
  rw [weight_sum, one_mul] at hw
  apply hw.trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)).trans
  have hid : (1 / 2 : ℝ) ^ m = Real.exp ((m : ℝ) * (-Real.log 2)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hid, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [log_two])

theorem absorb_two {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-2 * x) + Real.exp (-2 * x) ≤ Real.exp (-x) := by
  rw [← two_mul]
  have h : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem tile_sparse (v : Fin m → ℝ) (h : sparse v) (hm : (800000000 : ℝ) ≤ m) :
    tile v ≤ Real.exp (-(m : ℝ) / 800000000) := by
  have h' := absorb_two (show (1 : ℝ) ≤ m / 800000000 by linarith)
  rw [← neg_div] at h'
  exact (sparse_mass v h).trans
    ((add_le_add (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by linarith))).trans h')

end
end LazyCircle.Endpoint

/-!
# Bounding the grid average

Separate sparse points, for which the r-th power decays, and the rest,
whose number is controlled by the counting hypothesis.
-/

namespace LazyCircle.Endpoint

variable {m q : ℕ}

theorem row_bound (r : ℕ) (C : ℝ) (hm : (800000000 : ℝ) ≤ m) (l : Fin m → Fin q)
    (hbad : ∀ s : Finset (Fin m → Fin q), (∀ u ∈ s, ¬ sparse (theta u l)) →
      (s.card : ℝ) ≤ (C * q / Real.sqrt m) ^ m) :
    (∑ u : Fin m → Fin q, tile (theta u l) ^ r) ≤ (q : ℝ) ^ m *
      ((C / Real.sqrt m) ^ m + Real.exp (-(m : ℝ) * r / 800000000)) := by
  classical
  let P := fun u => ¬ sparse (theta u l)
  have hcount : ((Finset.univ.filter P).card : ℝ) ≤ (C * q / Real.sqrt m) ^ m :=
    hbad _ (fun _ hu => (Finset.mem_filter.mp hu).2)
  have hgood (u : Fin m → Fin q) (hu : ¬P u) :
      tile (theta u l) ^ r ≤ Real.exp (-(m : ℝ) * r / 800000000) := by
    rw [show -(m : ℝ) * r / 800000000 = r * (-(m : ℝ) / 800000000) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (tile_nonneg _) (tile_sparse _ (not_not.mp hu) hm) r
  have hs := sum_exception (fun _ => (1 : ℝ)) (fun u => tile (theta u l) ^ r) P
    (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => pow_le_one₀ (tile_nonneg _) (tile_le_one _))
    (Real.exp_pos _).le hgood
  simp only [one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hs
  apply hs.trans
  rw [mul_add, ← mul_pow, show (q : ℝ) * (C / Real.sqrt m) = C * q / Real.sqrt m by ring]
  exact add_le_add_left hcount _

theorem grid_bound (r : ℕ) (C : ℝ) (hm : (800000000 : ℝ) ≤ m) (hq : 0 < q)
    (hbad : ∀ (l : Fin m → Fin q) (s : Finset (Fin m → Fin q)),
      (∀ u ∈ s, ¬ sparse (theta u l)) → (s.card : ℝ) ≤ (C * q / Real.sqrt m) ^ m) :
    grid m r q ≤ (C / Real.sqrt m) ^ m + Real.exp (-(m : ℝ) * r / 800000000) := by
  unfold grid
  apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ m * (q : ℝ) ^ m)).mpr
  apply (Finset.sum_le_sum (s := Finset.univ) (fun l _ => row_bound r C hm l (hbad l))).trans
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  ring

end LazyCircle.Endpoint

/-!
# A dyadic block size and an explicit count of whole blocks

Take the largest power of two at most n/(8 log n), leaving room for
all requested shifts. The elementary bound on log n below shows that
this power is at least the square root of n once n is large.
-/

namespace LazyCircle.Endpoint

theorem log_small {x : ℝ} (hx : (800000000 : ℝ) ^ 2 ≤ x) :
    Real.log x ≤ Real.sqrt x / 16 := by
  have hx0 : 0 < x := by linarith
  have hs : (800000000 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx0.le).mpr hx
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.sqrt x / 64 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)]

theorem block_count {m n : ℕ} (hm : 0 < m) (hfit : 3 * m ≤ n) :
    ∃ r : ℕ, 0 < r ∧ 3 * m * r ≤ n ∧ (n : ℝ) ≤ 6 * m * r := by
  have hpos : 0 < 3 * m := by omega
  have hr := Nat.div_pos hfit hpos
  refine ⟨n / (3 * m), hr, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  · have h := Nat.div_add_mod n (3 * m)
    have h' := Nat.mod_lt n hpos
    have h'' : 3 * m * 1 ≤ 3 * m * (n / (3 * m)) := Nat.mul_le_mul_left _ hr
    have he : n ≤ 6 * m * (n / (3 * m)) := by
      rw [show 6 * m * (n / (3 * m)) = 2 * (3 * m * (n / (3 * m))) by ring]
      omega
    exact_mod_cast he

theorem choose_scale {n : ℕ} (hn : (800000000 : ℝ) ^ 2 ≤ n) (hl : 1 ≤ Real.log n)
    (htwo : (1 : ℝ) / 2 ≤ Real.log 2) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ (∃ k : ℕ, m = 2 ^ k) ∧
      3 * m * r ≤ n ∧ (2 : ℝ) * m ≤ (n : ℝ) / (Real.log n / Real.log 2) ∧
      (800000000 : ℝ) ≤ m ∧ Real.sqrt n ≤ m ∧
      (n : ℝ) ≤ 16 * m * Real.log n ∧ (n : ℝ) ≤ 6 * m * r := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < Real.log n := by linarith
  have ht0 : 0 < Real.log 2 := by linarith
  have hs : (800000000 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) hn0.le).mpr hn
  have hsl : Real.sqrt n * (16 * Real.log n) ≤ (n : ℝ) := by
    nlinarith [Real.sq_sqrt hn0.le,
      mul_le_mul_of_nonneg_left (log_small hn) (Real.sqrt_nonneg (n : ℝ))]
  have hy : 2 * Real.sqrt n ≤ (n : ℝ) / (8 * Real.log n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ (n : ℝ) / (8 * Real.log n) by linarith) (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := 2 ^ k
  have hm : 0 < m := by unfold m; positivity
  have hm' : (m : ℝ) = 2 ^ k := by simp [m]
  rw [← hm', le_div_iff₀ (by positivity)] at hk
  rw [pow_succ, ← hm'] at hk'
  have hms : Real.sqrt n ≤ m := by linarith
  have hf : (3 : ℝ) * m ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨r, hr, hfit, hmr⟩ := block_count (n := n) hm (by exact_mod_cast hf)
  refine ⟨m, r, hm, hr, ⟨k, rfl⟩, hfit, ?_, hs.trans hms, hms, ?_, hmr⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_left htwo hn0.le]
  · rw [div_lt_iff₀ (by positivity)] at hk'
    linarith

theorem exceptional_decay {n m : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hn : (0 : ℝ) < n) (hc : 8 * Real.log C ≤ Real.log n) (hs : Real.sqrt n ≤ m)
    (hm : (n : ℝ) ≤ 16 * m * Real.log n) :
    (C / Real.sqrt m) ^ m ≤ Real.exp (-(n : ℝ) / 128) := by
  have hs' : 0 < Real.sqrt n := by positivity
  have hm' : (0 : ℝ) < m := hs'.trans_le hs
  have hC' : 0 < C := by linarith
  have hl := Real.log_le_log hs' hs
  rw [Real.log_sqrt hn.le] at hl
  have hd : Real.log (C / Real.sqrt m) ≤ -Real.log n / 8 := by
    rw [Real.log_div hC'.ne' (by positivity), Real.log_sqrt hm'.le]
    linarith
  have he := Real.exp_log (show 0 < C / Real.sqrt m by positivity)
  calc
    _ = Real.exp ((m : ℝ) * Real.log (C / Real.sqrt m)) := by rw [Real.exp_nat_mul, he]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd hm'.le])

end LazyCircle.Endpoint

/-!
# From exceptional grid counts to exponential decay
-/

namespace LazyCircle
open OMA.S_mo_208020

namespace Endpoint

theorem decay_sum {n m r : ℕ} (hn : (800000000 : ℝ) ^ 2 ≤ n)
    (hmr : (n : ℝ) ≤ 6 * m * r) :
    Real.exp (-(n : ℝ) / 128) + Real.exp (-(m : ℝ) * r / 800000000) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 9600000000) := by
  have ha := absorb_two (show (1 : ℝ) ≤ n / 9600000000 by linarith)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : -((n : ℝ) / 9600000000) ≤ Real.log 2 * (-(n : ℝ) / 9600000000) := by
    nlinarith [mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans _ (ha.trans (Real.exp_le_exp.mpr hb))
  exact add_le_add (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_le_exp.mpr (by linarith))

theorem large_inputs (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (800000000 : ℝ) ^ 2 ≤ n ∧ 1 ≤ Real.log n ∧ 8 * Real.log C ≤ Real.log n := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((800000000 : ℝ) ^ 2) (Real.exp (max 1 (8 * Real.log C))))
  refine ⟨N, ?_⟩
  intro n hn
  have h := max_le_iff.mp (hN.le.trans (Nat.cast_le.mpr hn))
  have hlog := Real.log_le_log (Real.exp_pos _) h.2
  rw [Real.log_exp] at hlog
  exact ⟨h.1, max_le_iff.mp hlog⟩

end Endpoint

open Endpoint

theorem complete (C : ℝ) (hC : 1 ≤ C)
    (hbad : ∀ m q : ℕ, 0 < m → (∃ k : ℕ, m = 2 ^ k) → q = (m + 1) ^ 2 →
      ∀ (l : Fin m → Fin q) (s : Finset (Fin m → Fin q)),
      (∀ u ∈ s, ¬ sparse (theta u l)) → (s.card : ℝ) ≤ (C * q / Real.sqrt m) ^ m) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → prob n ≤ (2 : ℝ) ^ (-(n : ℝ) / c) := by
  obtain ⟨N, hN⟩ := large_inputs C
  refine ⟨9600000000, by norm_num, N, ?_⟩
  intro n hn
  obtain ⟨hn', hl, hc⟩ := hN n hn
  obtain ⟨m, r, hm, hr, hdy, hfit, hsh, hbig, hs, hml, hmr⟩ := choose_scale hn' hl log_two
  let q := (m + 1) ^ 2
  have hq : 0 < q := by unfold q; positivity
  exact (fourier_bound hm hr hq hfit hsh).trans
    ((grid_bound r C hbig hq (hbad m q hm hdy rfl)).trans
      ((add_le_add_left (exceptional_decay hC (by linarith) hc hs hml) _).trans
        (decay_sum hn' hmr)))

end LazyCircle

/-!
Finite counting for products of quadratic weights. This replaces separate
estimates for small denominators, Fourier bins and points within a bin.
-/

namespace LazyCircle
open Finset

private noncomputable def boxF (L : ℕ) (k : ℤ) : ℝ :=
  (L : ℝ) * (k : ℝ) / (L + |(k : ℝ)|)

private noncomputable def boxW (L : ℕ) (k : ℤ) : ℝ :=
  boxF L (k + 1) - boxF L k

private theorem boxF_abs (L : ℕ) (hL : 0 < L) (k : ℤ) : |boxF L k| ≤ L := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold boxF
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (show 0 < (L : ℝ) + |(k : ℝ)| by positivity)]
  rw [div_le_iff₀ (by positivity : 0 < (L : ℝ) + |(k : ℝ)|)]
  nlinarith [sq_nonneg (L : ℝ)]

private theorem boxW_bound (L : ℕ) (hL : 0 < L) (k : ℤ) :
    1 ≤ 4 * (1 + ((k : ℝ) / L)^2) * boxW L k := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hp1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  by_cases hk : 0 ≤ k
  · have hn : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    have ht : boxW L k = (L : ℝ)^2 / ((L + k + 1) * (L + k)) := by
      unfold boxW boxF
      push_cast
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ k + 1), abs_of_nonneg hn]
      field_simp
      ring
    rw [ht]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (L : ℝ) + k by linarith)
      (show 0 ≤ (L : ℝ) + k - 1 by linarith), sq_nonneg ((L : ℝ) - k)]
  · have hn : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
    have h₁ : 0 < (L : ℝ) + (-((k : ℝ) + 1)) := by linarith
    have h₂ : 0 < (L : ℝ) + (-(k : ℝ)) := by linarith
    have ht : boxW L k =
        (L : ℝ)^2 / ((L + (-((k : ℝ) + 1))) * (L + (-(k : ℝ)))) := by
      unfold boxW boxF
      push_cast
      rw [abs_of_nonpos hn, abs_of_nonpos (by linarith : (k : ℝ) ≤ 0)]
      field_simp
      ring
    rw [ht]
    field_simp
    nlinarith [sq_nonneg ((L : ℝ) + k), sq_nonneg ((L : ℝ) - k)]

private theorem boxW_nonneg (L : ℕ) (hL : 0 < L) (k : ℤ) : 0 ≤ boxW L k := by
  by_contra! hk
  exact (not_lt.mpr (boxW_bound L hL k)) (by
    have := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * (1 + ((k : ℝ) / L)^2) by positivity) hk
    linarith)

private theorem boxW_sum (L : ℕ) (hL : 0 < L) (t : Finset ℤ) :
    ∑ k ∈ t, boxW L k ≤ 2 * L := by
  obtain ⟨a, ha⟩ := t.bddBelow
  obtain ⟨b, hb⟩ := t.bddAbove
  let N := (b + 1 - a).toNat
  let f : ℕ → ℤ := fun i => a + i
  have hsub : t ⊆ (range N).image f := by
    intro k hk
    have hka : a ≤ k := ha hk
    have hkb : k ≤ b := hb hk
    apply mem_image.mpr
    refine ⟨(k - a).toNat, mem_range.mpr ?_, ?_⟩
    · unfold N
      omega
    · unfold f
      omega
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  calc
    ∑ k ∈ t, boxW L k ≤ ∑ k ∈ (range N).image f, boxW L k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => boxW_nonneg L hL k)
    _ = ∑ i ∈ range N, (boxF L (f (i + 1)) - boxF L (f i)) := by
      rw [sum_image hinj.injOn]
      simp [boxW, f, add_assoc]
    _ = boxF L (f N) - boxF L (f 0) := sum_range_sub (fun i => boxF L (f i)) N
    _ ≤ 2 * L := by
      linarith [(abs_le.mp (boxF_abs L hL (f N))).2, (abs_le.mp (boxF_abs L hL (f 0))).1]

/-- Finite product-weight counting bound for integer vectors, at scale L. -/
theorem count_box {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ)) (L : ℕ) (hL : 0 < L)
    (B : ℝ) (hs : ∀ u ∈ s, ∏ i, (1 + ((u i : ℝ) / L)^2) ≤ B) (hB : 0 ≤ B) :
    (s.card : ℝ) ≤ B * (8 * L) ^ Fintype.card ι := by
  classical
  let t : ι → Finset ℤ := fun i => s.image (fun u => u i)
  have hsub : s ⊆ Fintype.piFinset t := by
    intro u hu
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun z => z i) hu)
  have hsum : ∑ u ∈ s, ∏ i, boxW L (u i) ≤ (2 * (L : ℝ)) ^ Fintype.card ι := by
    calc
      _ ≤ ∑ u ∈ Fintype.piFinset t, ∏ i, boxW L (u i) :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => prod_nonneg (fun _ _ => boxW_nonneg L hL _))
      _ = ∏ i, ∑ k ∈ t i, boxW L k := (prod_univ_sum t (fun _ => boxW L)).symm
      _ ≤ ∏ _i : ι, 2 * (L : ℝ) :=
        prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => boxW_nonneg L hL _))
          (fun i _ => boxW_sum L hL (t i))
      _ = _ := by simp
  have hpt (u : ι → ℤ) (hu : u ∈ s) :
      1 ≤ (4 : ℝ) ^ Fintype.card ι * B * ∏ i, boxW L (u i) := by
    calc
      _ = ∏ _i : ι, (1 : ℝ) := by simp
      _ ≤ ∏ i, (4 * (1 + ((u i : ℝ) / L)^2) * boxW L (u i)) :=
        prod_le_prod (fun _ _ => by norm_num) (fun i _ => boxW_bound L hL (u i))
      _ = (4 : ℝ) ^ Fintype.card ι * (∏ i, (1 + ((u i : ℝ) / L)^2)) *
          ∏ i, boxW L (u i) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs u hu) (by positivity))
          (prod_nonneg (fun _ _ => boxW_nonneg L hL _))
  calc
    (s.card : ℝ) = ∑ _u ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ s, (4 : ℝ) ^ Fintype.card ι * B * ∏ i, boxW L (u i) :=
      sum_le_sum hpt
    _ = (4 : ℝ) ^ Fintype.card ι * B * ∑ u ∈ s, ∏ i, boxW L (u i) := by
      rw [mul_sum]
    _ ≤ (4 : ℝ) ^ Fintype.card ι * B * (2 * L) ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [show (8 : ℝ) * L = 4 * (2 * L) by ring, mul_pow 4]
      ring

end LazyCircle

/-!
# Small denominator classes of negacyclic matrices

We adapt the finite image viewpoint of desk note #2590687. Instead of
classifying the finite abelian group, we encode its successive cyclic
quotients as the columns of the matrix are exposed in order.
-/

namespace LazyCircle
namespace DigitProof
open Finset
noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- Integer combinations of the first j columns. -/
def lin (c : ℕ → G) (j : ℕ) (a : ℕ → ℤ) : G :=
  ∑ i ∈ range j, a i • c i

theorem lin_succ (c : ℕ → G) (j : ℕ) (a : ℕ → ℤ) :
    lin c (j+1) a = lin c j a + a j • c j :=
  sum_range_succ _ _

theorem lin_sub (c : ℕ → G) (j : ℕ) (a b : ℕ → ℤ) :
    lin c j (fun i => a i - b i) = lin c j a - lin c j b := by
  simp [lin, sub_smul, sum_sub_distrib]

theorem lin_mul (c : ℕ → G) (j : ℕ) (q : ℤ) (a : ℕ → ℤ) :
    lin c j (fun i => q * a i) = q • lin c j a := by
  simp [lin, mul_smul, Finset.smul_sum]

theorem lin_add_mul (c : ℕ → G) (j : ℕ) (a b : ℕ → ℤ) (q : ℤ) :
    lin c j (fun i => a i + q * b i) = lin c j a + q • lin c j b := by
  simp [lin, add_smul, mul_smul, Finset.smul_sum, sum_add_distrib]

theorem lin_congr (c : ℕ → G) {j : ℕ} {a b : ℕ → ℤ}
    (h : ∀ i < j, a i = b i) : lin c j a = lin c j b := by
  exact sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

def extend (a : ℕ → ℤ) (j : ℕ) (r : ℤ) : ℕ → ℤ :=
  fun i => if i = j then r else a i

theorem lin_extend (c : ℕ → G) (a : ℕ → ℤ) (j : ℕ) (r : ℤ) :
    lin c (j+1) (extend a j r) = lin c j a + r • c j := by
  rw [lin_succ, lin_congr c (a := extend a j r) (b := a) (j := j)
    (fun i hi => by simp [extend, hi.ne])]
  simp [extend]

/-- A period of the jth column modulo the preceding columns. -/
def Period (c : ℕ → G) (j d : ℕ) : Prop :=
  0 < d ∧ ∃ a : ℕ → ℤ, (d : ℤ) • c j = lin c j a

theorem period_exists (c : ℕ → G) (j : ℕ)
    (hf : (Set.range fun k : ℕ => (k : ℤ) • c j).Finite) :
    ∃ d, Period c j d := by
  let f : ℕ → G := fun k => (k : ℤ) • c j
  have hnot : ¬ Function.Injective f := by
    intro h
    exact (Set.infinite_range_of_injective h) hf
  obtain ⟨k, l, hkl, hne⟩ : ∃ k l : ℕ, f k = f l ∧ k ≠ l := by
    unfold Function.Injective at hnot
    push Not at hnot
    exact hnot
  have aux (i t : ℕ) (hlt : i < t) (heq : f t = f i) : ∃ d, Period c j d := by
    refine ⟨t-i, Nat.sub_pos_of_lt hlt, fun _ => 0, ?_⟩
    unfold f at heq
    rw [Nat.cast_sub hlt.le, sub_smul, heq]
    simp [lin]
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux k l h hkl.symm
  · exact aux l k h hkl

theorem lin_repr (c : ℕ → G) (d : ℕ → ℕ) (h : ∀ i, Period c i (d i))
    (j : ℕ) (a : ℕ → ℤ) :
    ∃ b : ℕ → ℤ, (∀ i < j, 0 ≤ b i ∧ b i < (d i : ℤ)) ∧ lin c j a = lin c j b := by
  induction j generalizing a with
  | zero => exact ⟨a, by simp, rfl⟩
  | succ j ih =>
    obtain ⟨hd, x, hx⟩ := h j
    have hdp : 0 < (d j : ℤ) := by exact_mod_cast hd
    let q := a j / (d j : ℤ)
    let r := a j % (d j : ℤ)
    have hr : 0 ≤ r ∧ r < (d j : ℤ) :=
      ⟨Int.emod_nonneg _ hdp.ne', Int.emod_lt_of_pos _ hdp⟩
    obtain ⟨b, hb, he⟩ := ih (fun i => a i + q * x i)
    refine ⟨extend b j r, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = j
      · subst i
        simpa [extend] using hr
      · simpa [extend, hij] using hb i (by omega)
    · have hdiv : a j = q * (d j : ℤ) + r := by
        unfold q r
        linarith [Int.emod_add_mul_ediv (a j) (d j : ℤ)]
      rw [lin_extend, ← he, lin_add_mul, ← hx, lin_succ, hdiv, add_smul, mul_smul, add_assoc]

/-- The relation period and its unique reduced right side. -/
structure Radix (c : ℕ → G) where
  d : ℕ → ℕ
  a : ℕ → ℕ → ℤ
  pos : ∀ j, 0 < d j
  bound : ∀ j i, i < j → 0 ≤ a j i ∧ a j i < (d i : ℤ)
  rel : ∀ j, (d j : ℤ) • c j = lin c j (a j)
  dvd : ∀ j (k : ℤ) (x : ℕ → ℤ), k • c j = lin c j x → (d j : ℤ) ∣ k

theorem has_radix (c : ℕ → G)
    (hf : ∀ j, (Set.range fun k : ℕ => (k : ℤ) • c j).Finite) :
    Nonempty (Radix c) := by
  classical
  have hex := fun j => period_exists c j (hf j)
  let d := fun j => Nat.find (hex j)
  have hd : ∀ j, Period c j (d j) := fun j => Nat.find_spec (hex j)
  have hrepr (j : ℕ) : ∃ a : ℕ → ℤ, (∀ i < j, 0 ≤ a i ∧ a i < (d i : ℤ)) ∧
      (d j : ℤ) • c j = lin c j a := by
    obtain ⟨_, a, he⟩ := hd j
    obtain ⟨b, hb, he'⟩ := lin_repr c d hd j a
    exact ⟨b, hb, he.trans he'⟩
  choose a hba hrel using hrepr
  refine ⟨⟨d, a, fun j => (hd j).1, hba, hrel, ?_⟩⟩
  intro j k x hk
  have hdp : 0 < (d j : ℤ) := by exact_mod_cast (hd j).1
  have hnn := Int.emod_nonneg k hdp.ne'
  have hlt := Int.emod_lt_of_pos k hdp
  by_contra hn
  have hn' : k % (d j : ℤ) ≠ 0 := fun he => hn (Int.dvd_of_emod_eq_zero he)
  have hs : Period c j (k % (d j : ℤ)).toNat := by
    refine ⟨by omega, fun i => x i - (k / (d j : ℤ)) * a j i, ?_⟩
    rw [Int.toNat_of_nonneg hnn, lin_sub, lin_mul, ← hrel, ← hk, ← mul_smul,
      ← sub_smul]
    congr 1
    linarith [Int.emod_add_mul_ediv k (d j : ℤ)]
  have hmin : d j ≤ (k % (d j : ℤ)).toNat := Nat.find_min' (hex j) hs
  omega


variable {c c' : ℕ → G}

/-- A small relation on the first j columns must vanish coefficientwise. -/
theorem Radix.small (D : Radix c) {j : ℕ} (x : ℕ → ℤ)
    (hb : ∀ i < j, -(D.d i : ℤ) < x i ∧ x i < (D.d i : ℤ))
    (hx : lin c j x = 0) : ∀ i < j, x i = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [lin_succ] at hx
    have hd : (D.d j : ℤ) ∣ x j := by
      apply D.dvd j (x j) (fun i => -x i)
      have hl : lin c j (fun i => -x i) = -lin c j x := by
        simp [lin, neg_smul]
      rw [hl]
      exact eq_neg_of_add_eq_zero_right hx
    have hzero : x j = 0 := by
      obtain ⟨h₁, h₂⟩ := hb j (by omega)
      by_contra hn
      have hd' : (D.d j : ℤ) ∣ |x j| := by
        rcases le_total 0 (x j) with hn | hn
        · rwa [abs_of_nonneg hn]
        · rwa [abs_of_nonpos hn, dvd_neg]
      have hh := Int.le_of_dvd (abs_pos.mpr hn) hd'
      exact (not_lt.mpr hh) (abs_lt.mpr ⟨h₁, h₂⟩)
    rw [hzero, zero_smul, add_zero] at hx
    intro i hi
    by_cases hij : i = j
    · exact hij.symm ▸ hzero
    · exact ih (fun l hl => hb l (by omega)) hx i (by omega)

/-- If the preceding periods and reduced relations agree, every integer
identity among the preceding columns transfers between the two sequences. -/
theorem Radix.transfer (D : Radix c) (D' : Radix c') {j : ℕ}
    (hd : ∀ i < j, D.d i = D'.d i)
    (ha : ∀ i < j, ∀ l < i, D.a i l = D'.a i l)
    (x : ℕ → ℤ) (hx : lin c j x = 0) : lin c' j x = 0 := by
  induction j generalizing x with
  | zero => simp [lin]
  | succ j ih =>
    have hdvd : (D.d j : ℤ) ∣ x j := by
      apply D.dvd j (x j) (fun i => -x i)
      rw [lin_succ] at hx
      have hl : lin c j (fun i => -x i) = -lin c j x := by
        simp [lin, neg_smul]
      rw [hl]
      exact eq_neg_of_add_eq_zero_right hx
    obtain ⟨q, hq⟩ := hdvd
    rw [lin_succ, hq, mul_comm, mul_smul, D.rel] at hx
    have hr := ih (fun i hi => hd i (by omega)) (fun i hi => ha i (by omega))
      (fun i => x i + q * D.a j i) (by rw [lin_add_mul]; exact hx)
    rw [lin_add_mul, lin_congr c' (ha j (by omega)), ← D'.rel] at hr
    rw [lin_succ, hq, mul_comm, mul_smul, hd j (by omega)]
    exact hr

/-- The mixed-radix box injects into the subgroup generated by the first m columns. -/
theorem Radix.prod_le (D : Radix c) (m : ℕ) (hf : (Set.range (lin c m)).Finite) :
    (∏ i ∈ range m, D.d i) ≤ (Set.range (lin c m)).ncard := by
  classical
  let X := (i : Fin m) → Fin (D.d i.val)
  let a (x : X) (i : ℕ) : ℤ := if hi : i < m then (x ⟨i,hi⟩).val else 0
  let f : X → Set.range (lin c m) := fun x => ⟨lin c m (a x), a x, rfl⟩
  have hinj : Function.Injective f := by
    intro x y he
    have heq : lin c m (a x) = lin c m (a y) := congrArg Subtype.val he
    have hsmall := D.small (j := m) (fun i => a x i - a y i) (by
      intro i hi
      have hx : (x ⟨i,hi⟩).val < D.d i := (x ⟨i,hi⟩).isLt
      have hy : (y ⟨i,hi⟩).val < D.d i := (y ⟨i,hi⟩).isLt
      simp only [a, dif_pos hi]
      omega) (by rw [lin_sub, heq, sub_self])
    funext i
    have h := hsmall i.val i.isLt
    simp [a, i.isLt] at h
    exact Fin.ext (by omega)
  let := hf.fintype
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Set.ncard_eq_toFinset_card']
  simpa [X, Fintype.card_pi, Fin.prod_univ_eq_prod_range] using hcard


/-- Consecutive columns are related by an endomorphism. -/
def Follows (c : ℕ → G) (m : ℕ) : Prop :=
  ∃ S : G →+ G, ∀ i, i + 1 < m → c (i+1) = S (c i)

def advance (a : ℕ → ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else a (i-1)

theorem Radix.advanced (D : Radix c) {m j : ℕ} (hc : Follows c m) (hj : j + 1 < m) :
    (D.d j : ℤ) • c (j+1) = lin c (j+1) (advance (D.a j)) := by
  obtain ⟨S, hS⟩ := hc
  rw [hS j hj, ← map_zsmul, D.rel]
  unfold lin
  rw [map_sum, sum_range_succ']
  simp only [advance, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_smul, add_zero]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [hS i (by omega), map_zsmul]

theorem Radix.next_dvd (D : Radix c) {m j : ℕ} (hc : Follows c m) (hj : j + 1 < m) :
    D.d (j+1) ∣ D.d j := by
  exact_mod_cast D.dvd _ _ _ (D.advanced hc hj)

/-- The relative drop in consecutive periods. -/
def drop (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => d j / d (j+1)

theorem Radix.drop_eq (D : Radix c) {m j : ℕ} (hc : Follows c m) (hj : j + 1 < m) :
    drop D.d (j+1) * D.d (j+1) = D.d j :=
  Nat.div_mul_cancel (D.next_dvd hc hj)

theorem Radix.drop_pos (D : Radix c) {m j : ℕ} (hc : Follows c m) (hj : j < m) :
    0 < drop D.d j := by
  cases j with
  | zero => exact Nat.zero_lt_one
  | succ j =>
    by_contra! h
    have he := D.drop_eq hc hj
    rw [show drop D.d (j+1) = 0 by omega, zero_mul] at he
    exact (D.pos j).ne he

theorem Radix.step (D : Radix c) {m j : ℕ} (hc : Follows c m) (hj : j + 1 < m) :
    lin c (j+1) (fun i => (drop D.d (j+1) : ℤ) * D.a (j+1) i -
      advance (D.a j) i) = 0 := by
  rw [lin_sub, lin_mul, ← D.rel, ← mul_smul, ← Nat.cast_mul, D.drop_eq hc hj,
    D.advanced hc hj, sub_self]


/-- Coarsen a digit in [0,d) into one of t equal intervals. -/
def coarse (t d : ℕ) (a : ℤ) : ℕ := ((t : ℤ) * a / (d : ℤ)).toNat

theorem coarse_bounds {t d : ℕ} {a : ℤ} (hd : 0 < d) (ha : 0 ≤ a) :
    (d : ℤ) * (coarse t d a : ℤ) ≤ (t : ℤ) * a ∧
      (t : ℤ) * a < (d : ℤ) * (coarse t d a : ℤ) + d := by
  have hp : 0 < (d : ℤ) := by exact_mod_cast hd
  have hnn : 0 ≤ (t : ℤ) * a / (d : ℤ) := Int.ediv_nonneg (by positivity) hp.le
  unfold coarse
  rw [Int.toNat_of_nonneg hnn]
  constructor <;> linarith [Int.emod_nonneg ((t : ℤ) * a) hp.ne',
    Int.emod_lt_of_pos ((t : ℤ) * a) hp, Int.emod_add_mul_ediv ((t : ℤ) * a) (d : ℤ)]

theorem coarse_lt {t d : ℕ} {a : ℤ} (ht : 0 < t) (hd : 0 < d)
    (ha : 0 ≤ a ∧ a < (d : ℤ)) : coarse t d a < t := by
  have hp : 0 < (t : ℤ) := by exact_mod_cast ht
  have he := (coarse_bounds (t := t) hd ha.1).1
  by_contra! h
  have h' : (t : ℤ) ≤ (coarse t d a : ℤ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg d),
    mul_lt_mul_of_pos_left ha.2 hp]

theorem coarse_same {t d : ℕ} {a b : ℤ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : coarse t d a = coarse t d b) :
    -(d : ℤ) < (t : ℤ) * a - (t : ℤ) * b ∧ (t : ℤ) * a - (t : ℤ) * b < d := by
  have hx := coarse_bounds (t := t) hd ha
  have hy := coarse_bounds (t := t) hd hb
  rw [h] at hx
  constructor <;> linarith

def Radix.bin (D : Radix c) (j i : ℕ) : ℕ :=
  coarse (drop D.d j) (D.d i) (D.a j i)

theorem drop_congr {d d' : ℕ → ℕ} {m : ℕ} (hd : ∀ i < m, d i = d' i)
    {j : ℕ} (hj : j < m) : drop d j = drop d' j := by
  cases j with
  | zero => rfl
  | succ j => simp only [drop, hd j (by omega), hd (j+1) hj]

/-- The smaller code determines every coefficient, by shifting the previous
relation and transferring it between the two column sequences. -/
theorem Radix.recover (D : Radix c) (D' : Radix c') {m : ℕ}
    (hc : Follows c m) (hc' : Follows c' m)
    (hd : ∀ i < m, D.d i = D'.d i)
    (hb : ∀ j < m, ∀ i < j, D.bin j i = D'.bin j i) :
    ∀ j < m, ∀ i < j, D.a j i = D'.a j i := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp
    | succ j =>
      have hprev : ∀ i < j+1, ∀ l < i, D.a i l = D'.a i l :=
        fun i hi => ih i hi (by omega)
      have hstep := D'.transfer D (j := j+1)
        (fun i hi => (hd i (by omega)).symm)
        (fun i hi l hl => (hprev i hi l hl).symm) _ (D'.step hc' hj)
      rw [← drop_congr hd hj] at hstep
      have hshift : lin c (j+1) (advance (D.a j)) = lin c (j+1) (advance (D'.a j)) := by
        apply lin_congr
        intro i hi
        unfold advance
        split
        · rfl
        · exact hprev j (by omega) _ (by omega)
      rw [lin_sub, sub_eq_zero] at hstep
      have he := D.step hc hj
      rw [lin_sub, sub_eq_zero, hshift, ← hstep] at he
      have hzero := D.small (j := j+1)
        (fun i => (drop D.d (j+1) : ℤ) * D.a (j+1) i -
          (drop D.d (j+1) : ℤ) * D'.a (j+1) i) (by
            intro i hi
            have hh := hb (j+1) hj i hi
            unfold Radix.bin at hh
            rw [← drop_congr hd hj, ← hd i (by omega)] at hh
            exact coarse_same (D.pos i) (D.bound _ _ hi).1 (D'.bound _ _ hi).1 hh)
          (by rw [lin_sub, he, sub_self])
      intro i hi
      have hp : (0 : ℤ) < drop D.d (j+1) := by exact_mod_cast D.drop_pos hc hj
      exact mul_left_cancel₀ hp.ne' (sub_eq_zero.mp (hzero i hi))

theorem Radix.size_aux (D : Radix c) {m : ℕ} (hc : Follows c m) (n : ℕ) (hn : n ≤ m) :
    (∏ j ∈ range n, drop D.d j ^ j) * D.d (n-1) ^ n = ∏ j ∈ range n, D.d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    rw [prod_range_succ, prod_range_succ, ← ih, Nat.add_sub_cancel, pow_succ]
    by_cases hz : n = 0
    · simp [hz]
    · have he : drop D.d n * D.d n = D.d (n-1) := by
        cases n with
        | zero => contradiction
        | succ i => exact D.drop_eq hc (by omega)
      rw [← he, mul_pow]
      ring

theorem Radix.size (D : Radix c) {m : ℕ} (hc : Follows c m) :
    (∏ j ∈ range m, drop D.d j ^ j) ≤ ∏ j ∈ range m, D.d j := by
  have he := D.size_aux hc m le_rfl
  rw [← he]
  exact Nat.le_mul_of_pos_right _ (pow_pos (D.pos _) _)


/-! Transport from real negacyclic matrices to columns modulo one. -/

abbrev Residue := AddCircle (1 : ℝ)

def project : ℝ →+ Residue := QuotientAddGroup.mk' _

theorem project_fract (x : ℝ) : project (Int.fract x) = project x :=
  AddCircle.coe_fract x

variable {m : ℕ}

def columns (v : Fin m → ℝ) (j : ℕ) (i : Fin m) : Residue :=
  if h : j < m then project (negamat v i ⟨j, h⟩) else 0

def roll (hm : 0 < m) : (Fin m → Residue) →+ (Fin m → Residue) where
  toFun := shift hm
  map_zero' := by ext i; simp [shift]
  map_add' := by
    intro x y
    funext i
    simp only [shift, Pi.add_apply]
    split <;> simp [add_comm]

theorem columns_follow (hm : 0 < m) (v : Fin m → ℝ) :
    Follows (columns v) m := by
  refine ⟨roll hm, ?_⟩
  intro j hj
  funext i
  change columns v (j+1) i = shift hm (columns v j) i
  have hj' : j < m := by omega
  rw [columns, dif_pos hj, shift]
  by_cases hi : i.val = 0
  · rw [if_pos hi, columns, dif_pos hj', ← map_neg]
    congr 1
    unfold negamat
    rw [dif_neg (by simp only [Fin.le_def, hi]; omega),
      dif_pos (by simp only [Fin.le_def]; omega)]
    apply congrArg Neg.neg
    apply congrArg v
    apply Fin.ext
    simp only [hi]
    omega
  · rw [if_neg hi, columns, dif_pos hj']
    congr 1
    unfold negamat
    by_cases hs : j + 1 ≤ i.val
    · rw [dif_pos (by exact hs), dif_pos (by simp only [Fin.le_def]; omega)]
      apply congrArg v
      apply Fin.ext
      simp only
      omega
    · rw [dif_neg (by exact hs), dif_neg (by simp only [Fin.le_def]; omega)]
      apply congrArg Neg.neg
      apply congrArg v
      apply Fin.ext
      simp only
      omega

theorem lin_columns (v : Fin m → ℝ) (a : ℕ → ℤ) :
    lin (columns v) m a =
      (fun x : Fin m → ℝ => fun i => project (x i)) (negamap v (fun j => a j.val)) := by
  rw [lin, ← Fin.sum_univ_eq_sum_range (fun j => a j • columns v j)]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, columns, Fin.isLt, dif_pos, negamap,
    project_fract, map_sum, ← zsmul_eq_mul, map_zsmul]

theorem columns_bound (v : Fin m → ℝ) (hf : (Set.range (negamap v)).Finite) :
    (Set.range (lin (columns v) m)).Finite ∧
    (Set.range (lin (columns v) m)).ncard ≤ (Set.range (negamap v)).ncard := by
  let f : (Fin m → ℝ) → Fin m → Residue := fun x i => project (x i)
  have hsub : Set.range (lin (columns v) m) ⊆ f '' Set.range (negamap v) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨fun j => a j.val, rfl⟩, (lin_columns v a).symm⟩
  exact ⟨(hf.image f).subset hsub,
    (Set.ncard_le_ncard hsub (hf.image f)).trans (Set.ncard_image_le hf)⟩

theorem radix_exists (v : Fin m → ℝ) (hf : (Set.range (negamap v)).Finite) :
    Nonempty (Radix (columns v)) := by
  apply has_radix
  intro j
  by_cases hj : j < m
  · apply (columns_bound v hf).1.subset
    rintro _ ⟨k, rfl⟩
    refine ⟨fun i => if i = j then k else 0, ?_⟩
    unfold lin
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro i _ hi
      simp [hi]
  · have hz : columns v j = 0 := by
      funext i
      simp [columns, hj]
    simp [hz]

/-- Evaluation at the last coordinate reads off a reversed column index. -/
def mirror (i : Fin m) : Fin m := ⟨m - 1 - i.val, by omega⟩

theorem mirror_twice (i : Fin m) : mirror (mirror i) = i := by
  ext
  simp [mirror]
  omega

theorem last_entry (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) :
    columns v i.val ⟨m-1, by omega⟩ = project (v (mirror i)) := by
  rw [columns, dif_pos i.isLt, negamat, dif_pos (by simp only [Fin.le_def]; omega)]
  rfl

/-- The scalar code records the integer part of the rescaled last entry. -/
def scalar (d : ℕ) (x : ℝ) : ℕ := ⌊(d : ℝ) * x⌋.toNat

theorem scalar_lt {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    scalar d x < d := by
  have ht : ⌊(d : ℝ) * x⌋ < (d : ℤ) := by
    rw [Int.floor_lt]
    push_cast
    exact (mul_lt_mul_of_pos_left hx.2 (show (0 : ℝ) < d by exact_mod_cast hd)).trans_eq
      (mul_one _)
  unfold scalar
  omega

theorem scalar_inj {d : ℕ} (hd : 0 < d) {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (he : (d : ℤ) • project x = (d : ℤ) • project y)
    (hb : scalar d x = scalar d y) : x = y := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hf (a : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
      0 ≤ ⌊(d : ℝ) * a⌋ := Int.floor_nonneg.mpr (mul_nonneg hp.le ha.1)
  have hfloor : ⌊(d : ℝ) * x⌋ = ⌊(d : ℝ) * y⌋ := by
    unfold scalar at hb
    have := hf x hx
    have := hf y hy
    omega
  have eq : project ((d : ℝ) * x) = project ((d : ℝ) * y) := by
    simpa only [← map_zsmul, zsmul_eq_mul, Int.cast_natCast] using he
  rw [← project_fract, ← project_fract ((d : ℝ) * y)] at eq
  have hf' (a : ℝ) : Int.fract a ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simpa using And.intro (Int.fract_nonneg a) (Int.fract_lt_one a)
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hfract := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hf' ((d : ℝ) * x))
    (hf' ((d : ℝ) * y))).mp eq
  unfold Int.fract at hfract
  rw [hfloor] at hfract
  exact mul_left_cancel₀ hp.ne' (sub_left_inj.mp hfract)


theorem recover_vec (hm : 0 < m) {v w : Fin m → ℝ}
    (hv : ∀ i, v i ∈ Set.Ico (0 : ℝ) 1) (hw : ∀ i, w i ∈ Set.Ico (0 : ℝ) 1)
    (D : Radix (columns v)) (E : Radix (columns w))
    (hd : ∀ j < m, D.d j = E.d j)
    (hb : ∀ j < m, ∀ i < j, D.bin j i = E.bin j i)
    (hs : ∀ j : Fin m, scalar (D.d j.val) (v (mirror j)) =
      scalar (E.d j.val) (w (mirror j))) : v = w := by
  have ha := D.recover E (columns_follow hm v) (columns_follow hm w) hd hb
  have hrec : ∀ (j : ℕ) (hj : j < m), v (mirror ⟨j,hj⟩) = w (mirror ⟨j,hj⟩) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      apply scalar_inj (D.pos j) (hv _) (hw _)
      · have hl := congrFun (D.rel j) (⟨m-1, by omega⟩ : Fin m)
        have hr := congrFun (E.rel j) (⟨m-1, by omega⟩ : Fin m)
        rw [Pi.smul_apply, last_entry hm v ⟨j,hj⟩] at hl
        rw [Pi.smul_apply, last_entry hm w ⟨j,hj⟩] at hr
        rw [hl, hd j hj, hr, lin, lin, Finset.sum_apply, Finset.sum_apply]
        refine sum_congr rfl ?_
        intro i hi
        have hi' := mem_range.mp hi
        have him : i < m := by omega
        rw [Pi.smul_apply, Pi.smul_apply, ha j hj i hi',
          last_entry hm v ⟨i,him⟩, last_entry hm w ⟨i,him⟩, ih i hi' him]
      · rw [hd j hj]
        exact (hd j hj) ▸ hs ⟨j,hj⟩
  funext i
  rw [← mirror_twice i]
  exact hrec (mirror i).val (mirror i).isLt

/-- A finite code for a fixed list of periods. -/
abbrev Code (m : ℕ) (p : ℕ → ℕ) :=
  (j : Fin m) → Fin (p j.val) × (Fin j.val → Fin (drop p j.val))

def encode (hm : 0 < m) (v : Fin m → ℝ) (hv : ∀ i, v i ∈ Set.Ico (0 : ℝ) 1)
    (D : Radix (columns v)) (p : ℕ → ℕ) (hp : ∀ i < m, D.d i = p i) : Code m p :=
  fun j => (⟨scalar (D.d j.val) (v (mirror j)), by
    rw [← hp _ j.isLt]
    exact scalar_lt (D.pos _) (hv _)⟩, fun i => ⟨D.bin j.val i.val, by
      rw [← drop_congr hp j.isLt]
      exact coarse_lt (D.drop_pos (columns_follow hm v) j.isLt) (D.pos _)
        (D.bound _ _ i.isLt)⟩)

theorem encode_inj (hm : 0 < m) {v w : Fin m → ℝ}
    (hv : ∀ i, v i ∈ Set.Ico (0 : ℝ) 1) (hw : ∀ i, w i ∈ Set.Ico (0 : ℝ) 1)
    (D : Radix (columns v)) (E : Radix (columns w))
    (p : ℕ → ℕ) (hp : ∀ i < m, D.d i = p i) (hp' : ∀ i < m, E.d i = p i)
    (he : encode hm v hv D p hp = encode hm w hw E p hp') : v = w := by
  apply recover_vec hm hv hw D E (fun i hi => (hp i hi).trans (hp' i hi).symm)
  · intro j hj i hi
    exact congrArg (fun f : Code m p => ((f ⟨j,hj⟩).2 ⟨i,hi⟩).val) he
  · intro j
    exact congrArg (fun f : Code m p => (f j).1.val) he

theorem code_card {v : Fin m → ℝ} (hm : 0 < m) (D : Radix (columns v)) (p : ℕ → ℕ)
    (hp : ∀ i < m, D.d i = p i) (hf : (Set.range (negamap v)).Finite)
    (hcard : (Set.range (negamap v)).ncard ≤ 100 ^ m) :
    Fintype.card (Code m p) ≤ (100 ^ m)^2 := by
  have hb := columns_bound v hf
  have hd := (D.prod_le m hb.1).trans (hb.2.trans hcard)
  have hdrop := (D.size (columns_follow hm v)).trans hd
  calc
    _ = ∏ i ∈ range m, p i * drop p i ^ i := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => p i * drop p i ^ i)]
      simp [Code, Fintype.card_pi]
    _ = ∏ i ∈ range m, D.d i * drop D.d i ^ i := by
      apply prod_congr rfl
      intro i hi
      rw [hp _ (mem_range.mp hi), drop_congr hp (mem_range.mp hi)]
    _ ≤ _ := by
      rw [prod_mul_distrib, sq]
      exact Nat.mul_le_mul hd hdrop


/-! Count the possible period tuples, then sum over the finite code fibers. -/

def tag (m : ℕ) (D : Radix c) (j : Fin m) : ℤ := D.d j.val

def readTag (p : Fin m → ℤ) (i : ℕ) : ℕ :=
  if h : i < m then (p ⟨i,h⟩).toNat else 1

theorem read_tag (m : ℕ) (D : Radix c) : ∀ i < m, D.d i = readTag (tag m D) i := by
  intro i hi
  simp [readTag, hi, tag]

theorem tag_box {v : Fin m → ℝ} (D : Radix (columns v))
    (hf : (Set.range (negamap v)).Finite) (hcard : (Set.range (negamap v)).ncard ≤ 100 ^ m) :
    ∏ i, (1 + ((tag m D i : ℝ) / (1 : ℕ))^2) ≤ (2 : ℝ)^m * (100 ^ m)^2 := by
  have hb := columns_bound v hf
  have hd := (D.prod_le m hb.1).trans (hb.2.trans hcard)
  have hd' : (∏ i : Fin m, (D.d i.val : ℝ)) ≤ 100 ^ m := by
    rw [Fin.prod_univ_eq_prod_range (fun i => (D.d i : ℝ))]
    exact_mod_cast hd
  calc
    _ ≤ ∏ i : Fin m, (2 : ℝ) * (D.d i.val : ℝ)^2 := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      have hi : 1 ≤ (D.d i.val : ℝ) := by exact_mod_cast D.pos i.val
      simp only [tag, Int.cast_natCast, Nat.cast_one, div_one]
      nlinarith
    _ = (2 : ℝ)^m * (∏ i : Fin m, (D.d i.val : ℝ))^2 := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← prod_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _) (by positivity)

theorem vector_count (hm : 0 < m) (s : Finset (Fin m → ℝ))
    (hs : ∀ v ∈ s, ∀ i, v i ∈ Set.Ico (0 : ℝ) 1)
    (hfin : ∀ v ∈ s, (Set.range (negamap v)).Finite)
    (hcard : ∀ v ∈ s, (Set.range (negamap v)).ncard ≤ 100 ^ m) :
    s.card ≤ (16 * 100 ^ 4) ^ m := by
  classical
  let R : ∀ v : s, Radix (columns v.val) :=
    fun v => Classical.choice (radix_exists v.val (hfin v.val v.property))
  let t : Finset (Fin m → ℤ) := univ.image (fun v : s => tag m (R v))
  have htag (v : s) : tag m (R v) ∈ t := mem_image_of_mem _ (mem_univ v)
  have hsize : t.card ≤ (16 * 100 ^ 2) ^ m := by
    have ht := count_box t 1 Nat.zero_lt_one ((2 : ℝ)^m * (100^m)^2) (by
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_image.mp hu
      exact tag_box (R v) (hfin _ v.property) (hcard _ v.property)) (by positivity)
    rw [Fintype.card_fin] at ht
    have he : (t.card : ℝ) ≤ (16 * 100 ^ 2 : ℝ) ^ m := by
      apply ht.trans
      rw [Nat.cast_one, mul_one, mul_pow, pow_right_comm (100 : ℝ) 2 m,
        show (16 : ℝ) = 2 * 8 by norm_num, mul_pow 2]
      exact le_of_eq (by ring)
    exact_mod_cast he
  let C (p : t) := Code m (readTag p.val)
  let f (v : s) : Σ p : t, C p :=
    ⟨⟨tag m (R v), htag v⟩, encode hm v.val (hs _ v.property) (R v) _ (read_tag m (R v))⟩
  have hf : Function.Injective f := by
    intro v w h
    have hsigma (p q : t)
        (hv : ∀ i < m, (R v).d i = readTag p.val i)
        (hw : ∀ i < m, (R w).d i = readTag q.val i)
        (he : (⟨p, encode hm v.val (hs _ v.property) (R v) _ hv⟩ : Σ p : t, C p) =
          ⟨q, encode hm w.val (hs _ w.property) (R w) _ hw⟩) : v = w := by
      obtain ⟨hp, heq⟩ := Sigma.mk.inj he
      subst q
      exact Subtype.ext (encode_inj hm (hs _ v.property) (hs _ w.property)
        (R v) (R w) _ hv hw (eq_of_heq heq))
    exact hsigma ⟨tag m (R v), htag v⟩ ⟨tag m (R w), htag w⟩
      (read_tag m (R v)) (read_tag m (R w)) h
  have hfiber (p : t) : Fintype.card (C p) ≤ (100 ^ m)^2 := by
    obtain ⟨v, _, he⟩ := mem_image.mp p.property
    change Fintype.card (Code m (readTag p.val)) ≤ _
    rw [← he]
    exact code_card hm (R v) _ (read_tag m (R v)) (hfin _ v.property) (hcard _ v.property)
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Σ p : t, C p) := Fintype.card_le_of_injective f hf
    _ = ∑ p : t, Fintype.card (C p) := Fintype.card_sigma
    _ ≤ ∑ _p : t, (100 ^ m)^2 := sum_le_sum (fun p _ => hfiber p)
    _ = t.card * (100 ^ m)^2 := by simp
    _ ≤ (16 * 100 ^ 2) ^ m * (100 ^ m)^2 := Nat.mul_le_mul_right _ hsize
    _ = _ := by
      rw [mul_pow, pow_right_comm 100 m 2, ← mul_pow, ← mul_pow]
      norm_num


end
end DigitProof

/-- Bound the number of normalized negacyclic coefficient vectors whose
integer orbit modulo one has at most 100^m points. -/
theorem digit_count {m : ℕ} (hm : 0 < m) (s : Finset (Fin m → ℝ))
    (hs : ∀ v ∈ s, ∀ i, v i ∈ Set.Ico (0 : ℝ) 1)
    (hfin : ∀ v ∈ s, (Set.range (negamap v)).Finite)
    (hcard : ∀ v ∈ s, (Set.range (negamap v)).ncard ≤ 100 ^ m) :
    s.card ≤ (16 * 100 ^ 4) ^ m :=
  DigitProof.vector_count hm s hs hfin hcard

end LazyCircle

/-!
# Counting the exceptional grid points

Adapted from the residual-grid argument in desk note #2590688. For each
normalized denominator class, record one orthogonal map and the integer
parts of the rescaled coordinates. Within a fiber record the integral
displacement from one fixed reference point.
-/

namespace LazyCircle
noncomputable section
open Finset

/-- The exceptional set for a family of m orthogonal changes of coordinates. -/
def inBin {m : ℕ} (U : Fin m → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin m → ℝ) : Prop :=
  ∃ α : Fin m → ℝ, (Set.range (negamap α)).Finite ∧
    (Set.range (negamap α)).ncard ≤ 100 ^ m ∧
    ∃ k : Fin m, ∏ i, (1 + (m : ℝ) * ((U k (v - α)) i)^2) ≤ (10000 : ℝ)^m

namespace BinProof
open DigitProof

variable {m q : ℕ}

def normalize (v : Fin m → ℝ) (i : Fin m) : ℝ := Int.fract (v i)

theorem normalize_mem (v : Fin m → ℝ) (i : Fin m) :
    normalize v i ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem normalize_map (v : Fin m → ℝ) : negamap (normalize v) = negamap v := by
  funext a i
  have hr (x : ℝ) : Int.fract x ∈ Set.Ico (0 : ℝ) (0+1) := by
    simpa using And.intro (Int.fract_nonneg x) (Int.fract_lt_one x)
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  unfold negamap
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (hr _) (hr _)).mp
  change project _ = project _
  rw [project_fract, project_fract]
  simp only [map_sum, ← zsmul_eq_mul, map_zsmul]
  refine sum_congr rfl ?_
  intro j _
  unfold negamat
  split <;> simp [normalize, project_fract]

def bin (v : Fin m → ℝ) (i : Fin m) : ℤ := ⌊Real.sqrt m * v i⌋

theorem bin_coord (v : Fin m → ℝ) (i : Fin m) :
    1 + (bin v i : ℝ)^2 ≤ 3 * (1 + (m : ℝ) * (v i)^2) := by
  have aux (x : ℝ) : 1 + (⌊x⌋ : ℝ)^2 ≤ 3 * (1 + x^2) := by
    have h₀ : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h₁ : x - (⌊x⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one x]
    have h₂ : (x - (⌊x⌋ : ℝ))^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (2*x - (⌊x⌋ : ℝ))]
  simpa only [bin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] using aux (Real.sqrt m * v i)

theorem bin_bound (v : Fin m → ℝ)
    (h : ∏ i, (1 + (m : ℝ) * (v i)^2) ≤ (10000 : ℝ)^m) :
    ∏ i, (1 + ((bin v i : ℝ) / (1 : ℕ))^2) ≤ (3 * 10000 : ℝ)^m := by
  simp only [Nat.cast_one, div_one]
  calc
    _ ≤ ∏ i, 3 * (1 + (m : ℝ) * (v i)^2) :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => bin_coord v i)
    _ = (3 : ℝ)^m * ∏ i, (1 + (m : ℝ) * (v i)^2) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Distance between preimages of points in the same unit bin after scaling. -/
theorem same_bin (hm : 0 < m) (U : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hU : ∀ x, (∑ i, ((U x) i)^2) = ∑ i, (x i)^2)
    (v w : Fin m → ℝ) (h : bin (U v) = bin (U w)) :
    ∑ i, ((v - w) i)^2 ≤ (1 : ℝ) := by
  have aux (x y : ℝ) (he : ⌊x⌋ = ⌊y⌋) : (x-y)^2 ≤ 1 := by
    have h₁ : x-y ≤ 1 := by
      have := Int.lt_floor_add_one x
      rw [he] at this
      linarith [Int.floor_le y]
    have h₂ : -1 ≤ x-y := by
      have := Int.lt_floor_add_one y
      rw [← he] at this
      linarith [Int.floor_le x]
    nlinarith
  rw [← hU, map_sub]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by exact_mod_cast hm)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      have he := aux (Real.sqrt m * (U v) i) (Real.sqrt m * (U w) i) (congrFun h i)
      rw [← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at he
      exact he
    _ = _ := by simp

/-- Integer coordinates before orthogonal binning, up to a common translate. -/
def lifted (u : Fin m → Fin q) (a : Fin m → ℝ) (i : Fin m) : ℤ :=
  ((u i).val : ℤ) - (q : ℤ) * ⌊a i⌋

theorem lifted_inj {u w : Fin m → Fin q} {a b : Fin m → ℝ}
    (he : lifted u a = lifted w b) : u = w := by
  funext i
  apply Fin.ext
  have h := congrFun he i
  unfold lifted at h
  have hd : (q : ℤ) ∣ ((u i).val : ℤ) - (w i).val := by
    refine ⟨⌊a i⌋ - ⌊b i⌋, ?_⟩
    linarith
  have hu := (u i).isLt
  have hw := (w i).isLt
  rcases lt_trichotomy (u i).val (w i).val with hl | hl | hl
  · have hh := Int.le_of_dvd (show (0 : ℤ) < -(((u i).val : ℤ) - (w i).val) by omega)
      (dvd_neg.mpr hd)
    omega
  · exact hl
  · have hh := Int.le_of_dvd (show (0 : ℤ) < ((u i).val : ℤ) - (w i).val by omega) hd
    omega

theorem lifted_diff (hq : 0 < q) (l u w : Fin m → Fin q) (a b : Fin m → ℝ)
    (hn : normalize a = normalize b) (i : Fin m) :
    (((lifted u a - lifted w b) i : ℤ) : ℝ) =
      (q : ℝ) * (((theta u l - a) - (theta w l - b)) i) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := congrFun hn i
  unfold normalize Int.fract at he
  simp only [Pi.sub_apply, lifted, theta]
  push_cast
  field_simp
  nlinarith [congrArg (fun x : ℝ => (q : ℝ) * x) he]

theorem error_norm (hq : 0 < q) (l u w : Fin m → Fin q) (a b : Fin m → ℝ)
    (hn : normalize a = normalize b)
    (h : ∑ i, (((theta u l - a) - (theta w l - b)) i)^2 ≤ (1 : ℝ)) :
    ∑ i, ((((lifted u a - lifted w b) i : ℤ) : ℝ))^2 ≤ (q : ℝ)^2 := by
  simp_rw [lifted_diff hq l u w a b hn, mul_pow]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (q : ℝ))).trans_eq (mul_one _)


/-- Choose the integer radius for the product box. -/
theorem scale_exists (hm : 0 < m) (hq : q = (m+1)^2) :
    ∃ L : ℕ, 0 < L ∧ (q : ℝ)^2 ≤ (m : ℝ) * (L : ℝ)^2 ∧
      (L : ℝ) ≤ 2 * q / Real.sqrt m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (m : ℝ) ≤ q := by
    rw [hq]
    push_cast
    nlinarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hp
  have hu : 1 ≤ (q : ℝ) / Real.sqrt m := by
    rw [le_div_iff₀ hs, one_mul]
    have hle : Real.sqrt m ≤ m := by nlinarith [Real.sq_sqrt hp.le]
    exact hle.trans hq'
  let L := ⌈(q : ℝ) / Real.sqrt m⌉₊
  have hl : (q : ℝ) / Real.sqrt m ≤ (L : ℝ) := Nat.le_ceil _
  have h1 : (1 : ℝ) ≤ L := hu.trans hl
  have h2 : (L : ℝ) < (q : ℝ) / Real.sqrt m + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨L, by exact_mod_cast h1, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg q) ((div_le_iff₀ hs).mp hl) 2
    rw [mul_pow, Real.sq_sqrt hp.le, mul_comm] at hh
    exact hh
  · rw [mul_div_assoc]
    linarith

theorem error_box {L : ℕ} (hL : 0 < L) (hs : (q : ℝ)^2 ≤ (m : ℝ) * (L : ℝ)^2)
    (a : Fin m → ℤ) (ha : ∑ i, ((a i : ℝ))^2 ≤ (q : ℝ)^2) :
    ∏ i, (1 + ((a i : ℝ) / L)^2) ≤ Real.exp 1 ^ m := by
  calc
    _ ≤ ∏ i, Real.exp (((a i : ℝ) / L)^2) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ i, ((a i : ℝ) / L)^2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_one]
      simp_rw [div_pow]
      rw [← Finset.sum_div, div_le_iff₀ (by positivity : 0 < (L : ℝ)^2)]
      exact ha.trans hs

/-- Count using four fields, of which the finite rotation has fixed range. -/
theorem card_four {X A K B D : Type} [Fintype X] [Fintype K] [DecidableEq A]
    [DecidableEq B] [DecidableEq D] (a : X → A) (k : X → K) (b : X → B) (d : X → D)
    (hinj : ∀ x y : X, a x = a y → k x = k y → b x = b y → d x = d y → x = y) :
    Fintype.card X ≤ (univ.image a).card * (Fintype.card K *
      ((univ.image b).card * (univ.image d).card)) := by
  let f : X → (univ.image a) × K × (univ.image b) × (univ.image d) := fun x =>
    (⟨a x, mem_image_of_mem _ (mem_univ _)⟩, k x, ⟨b x, mem_image_of_mem _ (mem_univ _)⟩,
     ⟨d x, mem_image_of_mem _ (mem_univ _)⟩)
  have h : Function.Injective f := by
    intro x y he
    exact hinj x y (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.1) he)
      (congrArg (fun p => p.2.2.1.val) he) (congrArg (fun p => p.2.2.2.val) he)
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f h

def cap : ℝ :=
  (16 * 100 ^ 4) * (2 * ((3 * 10000 * 8) * (Real.exp 1 * 8 * 2)))

theorem cap_ge : 1 ≤ cap := by
  unfold cap
  have := Real.add_one_le_exp 1
  linarith

theorem quantity {a b d L : ℕ} (hL : (L : ℝ) ≤ 2 * q / Real.sqrt m)
    (ha : a ≤ (16 * 100 ^ 4) ^ m)
    (hb : (b : ℝ) ≤ (3 * 10000 : ℝ)^m * (8 * (1 : ℕ))^m)
    (hd : (d : ℝ) ≤ Real.exp 1 ^ m * (8 * L)^m) :
    (a : ℝ) * (m * ((b : ℝ) * d)) ≤ (cap * q / Real.sqrt m)^m := by
  have ha' : (a : ℝ) ≤ (16 * 100 ^ 4 : ℝ)^m := by exact_mod_cast ha
  have hm : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hd' : (d : ℝ) ≤ Real.exp 1 ^ m * (8 * (2 * q / Real.sqrt m)) ^ m := by
    exact hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 8)) _) (by positivity))
  refine (mul_le_mul ha' (mul_le_mul hm (mul_le_mul hb hd' (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  rw [Nat.cast_one, mul_one]
  simp only [cap, mul_pow, div_pow]
  ring


/-- Select one comparison point for every occupied fiber. -/
theorem representatives {X Y : Type} (key : X → Y) :
    ∃ pick : X → X, (∀ x, key (pick x) = key x) ∧
      ∀ x y, key x = key y → pick x = pick y := by
  classical
  have hex (y : Set.range key) : ∃ x, key x = y.val := y.property
  choose rep hrep using hex
  refine ⟨fun x => rep ⟨key x, x, rfl⟩, fun x => hrep _, ?_⟩
  intro x y h
  exact congrArg rep (Subtype.ext h)

/-- Combine the denominator, rotation, bin and displacement fields. -/
theorem bound_by_codes {X : Type} [Fintype X] (hm : 0 < m) (hq : q = (m+1)^2)
    (U : Fin m → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hU : ∀ (k : Fin m) (x : Fin m → ℝ), (∑ i, ((U k x) i)^2) = ∑ i, (x i)^2)
    (l : Fin m → Fin q) (u : X → Fin m → Fin q) (hu : Function.Injective u)
    (a : X → Fin m → ℝ) (k : X → Fin m)
    (hf : ∀ x, (Set.range (negamap (a x))).Finite)
    (hc : ∀ x, (Set.range (negamap (a x))).ncard ≤ 100 ^ m)
    (hb : ∀ x, (∏ i, (1 + (m : ℝ) * ((U (k x) (theta (u x) l - a x)) i)^2)) ≤
      (10000 : ℝ)^m) :
    (Fintype.card X : ℝ) ≤ (cap * q / Real.sqrt m)^m := by
  classical
  let A (x : X) := normalize (a x)
  let b (x : X) := bin (U (k x) (theta (u x) l - a x))
  let key (x : X) := (A x, k x, b x)
  obtain ⟨pick, hpick, hpeq⟩ := representatives key
  let D (x : X) := lifted (u x) (a x) - lifted (u (pick x)) (a (pick x))
  have hinj (x y : X) (ha : A x = A y) (hk : k x = k y) (hb' : b x = b y)
      (hd : D x = D y) : x = y := by
    have he : pick x = pick y := hpeq x y (by simp only [key, ha, hk, hb'])
    unfold D at hd
    rw [he] at hd
    exact hu (lifted_inj (sub_left_inj.mp hd))
  have hsize := card_four A k b D hinj
  rw [Fintype.card_fin] at hsize
  have hA : (univ.image A).card ≤ (16 * 100 ^ 4)^m := by
    apply digit_count hm
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact normalize_mem (a x)
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      unfold A
      rw [normalize_map]
      exact hf x
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      unfold A
      rw [normalize_map]
      exact hc x
  have hbins := count_box (univ.image b) 1 Nat.zero_lt_one ((3 * 10000 : ℝ)^m) (by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact bin_bound _ (hb x)) (by positivity)
  rw [Fintype.card_fin] at hbins
  obtain ⟨L, hL, hLq, hscale⟩ := scale_exists hm hq
  have hdisp := count_box (univ.image D) L hL (Real.exp 1 ^ m) (by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    have he : A (pick x) = A x ∧ k (pick x) = k x ∧ b (pick x) = b x := by
      simpa only [key, Prod.mk.injEq] using hpick x
    have hbb := he.2.2
    unfold b at hbb
    rw [he.2.1] at hbb
    have hn := same_bin hm _ (hU (k x)) _ _ hbb.symm
    exact error_box hL hLq (D x)
      (error_norm (by rw [hq]; positivity) l (u x) (u (pick x)) (a x) (a (pick x))
        he.1.symm hn)) (by positivity)
  rw [Fintype.card_fin] at hdisp
  have hcast := (Nat.cast_le (α := ℝ)).mpr hsize
  push_cast at hcast
  exact hcast.trans (quantity hscale hA hbins hdisp)

end BinProof

theorem count_bins : ∃ C : ℝ, 1 ≤ C ∧ ∀ m q : ℕ, 0 < m → q = (m+1)^2 →
    ∀ U : Fin m → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ (k : Fin m) (x : Fin m → ℝ), (∑ i, ((U k x) i)^2) = ∑ i, (x i)^2) →
      ∀ (l : Fin m → Fin q) (s : Finset (Fin m → Fin q)),
      (∀ u ∈ s, inBin U (theta u l)) →
      (s.card : ℝ) ≤ (C * q / Real.sqrt m)^m := by
  refine ⟨BinProof.cap, BinProof.cap_ge, ?_⟩
  intro m q hm hq U hU l s hs
  have hex (x : s) := hs x.val x.property
  unfold inBin at hex
  choose a hf hc hrot using hex
  choose k hk using hrot
  have h := BinProof.bound_by_codes hm hq U hU l (fun x : s => x.val)
    Subtype.val_injective a k hf hc hk
  simpa only [Fintype.card_coe] using h

end
end LazyCircle

/-!
The signed shift and the negacyclic product.
For a positive dimension, the shift generates the algebra of negacyclic multiplication
operators. Its first m powers rotate the coefficients and negate the wrapped entries.
-/
namespace LazyCircle
noncomputable section
variable {m : ℕ}

def shiftLin (hm : 0 < m) : Module.End ℝ (Fin m → ℝ) where
  toFun := shift hm
  map_add' x y := by
    ext i
    simp only [shift, Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    ext i
    simp only [shift, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem shiftLin_apply (hm : 0 < m) (x : Fin m → ℝ) :
    shiftLin hm x = shift hm x := rfl

private theorem shiftLin_pow_aux (hm : 0 < m) (v : Fin m → ℝ) (n : ℕ) (hn : n ≤ m)
    (i : Fin m) : (shiftLin hm ^ n) v i =
    if _ : n ≤ i.val then v ⟨i.val-n, by omega⟩ else -v ⟨m+i.val-n, by omega⟩ := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, shiftLin_apply, shift]
    by_cases hi : i.val = 0
    · rw [if_pos hi, ih (by omega), dif_pos (by simp only; omega), dif_neg (by omega)]
      congr 2
      apply Fin.ext
      simp only
      omega
    · rw [if_neg hi, ih (by omega)]
      by_cases h : n + 1 ≤ i.val
      · rw [dif_pos (by simp only; omega), dif_pos h]
        apply congrArg v
        apply Fin.ext
        simp only
        omega
      · rw [dif_neg (by simp only; omega), dif_neg h]
        apply congrArg Neg.neg
        apply congrArg v
        apply Fin.ext
        simp only
        omega

theorem shiftLin_pow (hm : 0 < m) (v : Fin m → ℝ) (i j : Fin m) :
    (shiftLin hm ^ j.val) v i = negamat v i j := by
  rw [shiftLin_pow_aux hm v j.val j.isLt.le]
  rfl

theorem shiftLin_pow_m (hm : 0 < m) : shiftLin hm ^ m = -1 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [shiftLin_pow_aux hm v m le_rfl, dif_neg (not_le.mpr i.isLt)]
  simp

def negamul (x y : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, y j * negamat x i j

def negaOp (hm : 0 < m) (x : Fin m → ℝ) : Module.End ℝ (Fin m → ℝ) :=
  ∑ j : Fin m, x j • (shiftLin hm ^ j.val)

theorem negaOp_apply_flip (hm : 0 < m) (x y : Fin m → ℝ) :
    negaOp hm x y = negamul y x := by
  ext i
  simp only [negaOp, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, shiftLin_pow, negamul]

theorem negaOp_shift_commute (hm : 0 < m) (x : Fin m → ℝ) :
    Commute (negaOp hm x) (shiftLin hm) := by
  apply Commute.sum_left
  intro j _
  exact ((Commute.refl _).pow_left _).smul_left _

theorem negaOp_commute (hm : 0 < m) (x y : Fin m → ℝ) :
    Commute (negaOp hm x) (negaOp hm y) := by
  apply Commute.sum_right
  intro j _
  exact ((negaOp_shift_commute hm x).pow_right _).smul_right _

def negUnit (_hm : 0 < m) : Fin m → ℝ := fun i => if i.val = 0 then 1 else 0

theorem negaOp_unit (hm : 0 < m) (x : Fin m → ℝ) :
    negaOp hm x (negUnit hm) = x := by
  rw [negaOp_apply_flip]
  ext i
  unfold negamul
  rw [Finset.sum_eq_single i]
  · simp [negamat, negUnit]
  · intro j _ hne
    have : j.val ≠ i.val := fun h => hne (Fin.ext h)
    unfold negamat
    split <;> simp only [negUnit] <;> rw [if_neg (by omega)] <;> ring
  · simp

theorem negamul_comm (x y : Fin m → ℝ) : negamul x y = negamul y x := by
  by_cases hm : 0 < m
  · have h := DFunLike.congr_fun (negaOp_commute hm y x).eq (negUnit hm)
    rw [Module.End.mul_apply, Module.End.mul_apply, negaOp_unit, negaOp_unit,
      negaOp_apply_flip, negaOp_apply_flip] at h
    exact h
  · funext i
    exact (hm (Nat.zero_lt_of_lt i.isLt)).elim

theorem negaOp_apply (hm : 0 < m) (x y : Fin m → ℝ) :
    negaOp hm x y = negamul x y := by
  rw [negaOp_apply_flip, negamul_comm]

theorem negamul_assoc (x y z : Fin m → ℝ) :
    negamul (negamul x y) z = negamul x (negamul y z) := by
  by_cases hm : 0 < m
  · rw [← negaOp_apply_flip hm z, ← negaOp_apply hm x, ← negaOp_apply hm x,
      ← negaOp_apply_flip hm z]
    exact DFunLike.congr_fun (negaOp_commute hm z x).eq y
  · funext i
    exact (hm (Nat.zero_lt_of_lt i.isLt)).elim

theorem shift_negamul (hm : 0 < m) (x y : Fin m → ℝ) :
    shift hm (negamul x y) = negamul x (shift hm y) := by
  rw [← negaOp_apply hm, ← negaOp_apply hm]
  exact DFunLike.congr_fun (negaOp_shift_commute hm x).eq.symm y

end
end LazyCircle

/-!
At power-of-two dimension every nonzero integral vector is cyclic for the
signed shift. We use the irreducibility of the cyclotomic polynomial X^m+1
over the rationals, then evaluate a Bézout identity at the real signed shift.
-/
namespace LazyCircle
noncomputable section
open Polynomial
variable {m : ℕ}

private theorem cyclo_irred (hp : ∃ k : ℕ, m = 2 ^ k) :
    Irreducible (X ^ m + 1 : ℚ[X]) := by
  obtain ⟨k, rfl⟩ := hp
  have h := cyclotomic.irreducible_rat (show 0 < 2 ^ (k+1) by positivity)
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one, add_comm] using h

private def negPoly (a : Fin m → ℤ) : ℚ[X] :=
  ∑ i, C (a i : ℚ) * X ^ i.val

private theorem negPoly_eval (hm : 0 < m) (a : Fin m → ℤ) :
    aeval (shiftLin hm) ((negPoly a).map (algebraMap ℚ ℝ)) =
      negaOp hm (fun i => (a i : ℝ)) := by
  unfold negPoly negaOp
  rw [Polynomial.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    _root_.map_mul, _root_.map_pow, aeval_C, aeval_X, ← Algebra.smul_def]
  simp

private theorem negPoly_coprime (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (a : Fin m → ℤ) (ha : a ≠ 0) : IsCoprime (X ^ m + 1) (negPoly a) := by
  have hne : negPoly a ≠ 0 := by
    intro h
    have he := negPoly_eval hm a
    rw [h, Polynomial.map_zero, map_zero] at he
    have hz := negaOp_unit hm (fun i => (a i : ℝ))
    rw [← he, LinearMap.zero_apply] at hz
    apply ha
    funext i
    change a i = 0
    have hi : (a i : ℝ) = 0 := congrFun hz.symm i
    exact_mod_cast hi
  rw [(cyclo_irred hp).coprime_iff_not_dvd]
  intro h
  have hl := natDegree_le_of_dvd h hne
  rw [← C_1, natDegree_X_pow_add_C] at hl
  have hu : (negPoly a).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

/-- Nonzero integral coefficients give an invertible negacyclic matrix. -/
theorem negaOp_injective (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (a : Fin m → ℤ) (ha : a ≠ 0) :
    Function.Injective (negaOp hm (fun i => (a i : ℝ))) := by
  obtain ⟨p, q, h⟩ := negPoly_coprime hm hp a ha
  have h' := congrArg (fun r : ℚ[X] =>
    aeval (shiftLin hm) (r.map (algebraMap ℚ ℝ))) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, map_add, map_mul, map_pow, aeval_X, map_one, shiftLin_pow_m,
    neg_add_cancel, mul_zero, zero_add, negPoly_eval] at h'
  intro x y hxy
  calc
    x = (1 : Module.End ℝ (Fin m → ℝ)) x := rfl
    _ = y := by rw [← h', Module.End.mul_apply, hxy, ← Module.End.mul_apply, h']; rfl

/-- Every target is a linear combination of shifts of a nonzero integral vector. -/
theorem cyclic_span (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (a : Fin m → ℤ) (ha : a ≠ 0) (x : Fin m → ℝ) :
    ∃ t : Fin m → ℝ, negaOp hm t (fun i => (a i : ℝ)) = x := by
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective.mp (negaOp_injective hm hp a ha)) x
  exact ⟨t, by rw [negaOp_apply_flip, ← negaOp_apply hm, ht]⟩

/-- Shift invariance gives closure under simultaneous negacyclic products. -/
theorem negaOp_pair_mem (hm : 0 < m) (W : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W)
    (t : Fin m → ℝ) {x y : Fin m → ℝ} (h : (x,y) ∈ W) :
    (negaOp hm t x, negaOp hm t y) ∈ W := by
  have hp (n : ℕ) : ((shiftLin hm ^ n) x, (shiftLin hm ^ n) y) ∈ W := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact hinv _ _ ih
  have hs : ∑ j : Fin m, t j • ((shiftLin hm ^ j.val) x, (shiftLin hm ^ j.val) y) ∈ W :=
    W.sum_mem (fun j _ => W.smul_mem (t j) (hp j.val))
  convert hs using 1
  apply Prod.ext <;> simp [negaOp, LinearMap.sum_apply, Prod.fst_sum, Prod.snd_sum]

private abbrev intVec (a : Fin m → ℤ) : Fin m → ℝ := fun i => (a i : ℝ)

private theorem negaOp_integral (hm : 0 < m) (a b : Fin m → ℤ) :
    ∃ c : Fin m → ℤ, negaOp hm (intVec a) (intVec b) = intVec c := by
  refine ⟨fun i => ∑ j : Fin m, b j *
    (if _ : j ≤ i then a ⟨i.val-j.val, by omega⟩ else -a ⟨m+i.val-j.val, by omega⟩), ?_⟩
  rw [negaOp_apply]
  funext i
  simp only [negamul, intVec, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold negamat
  split <;> simp

private theorem axis_of_vertical (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (W : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W)
    {b : Fin m → ℤ} (hb : b ≠ 0) (h : (0, intVec b) ∈ W) (y : Fin m → ℝ) :
    (0,y) ∈ W := by
  obtain ⟨t, ht⟩ := cyclic_span hm hp b hb y
  have h' := negaOp_pair_mem hm W hinv t h
  change negaOp hm t (intVec b) = y at ht
  rwa [map_zero, ht] at h'

private theorem vertical_zero (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (W : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W)
    (hne : W ≠ ⊤) {a b : Fin m → ℤ} (ha : a ≠ 0)
    (hab : (intVec a, intVec b) ∈ W) {c : Fin m → ℤ} (hc : (0,intVec c) ∈ W) :
    intVec c = 0 := by
  by_cases hc0 : c = 0
  · funext i
    change (c i : ℝ) = 0
    simp [hc0]
  exfalso
  apply hne
  apply top_unique
  rintro ⟨x,y⟩ _
  obtain ⟨t, ht⟩ := cyclic_span hm hp a ha x
  have h := negaOp_pair_mem hm W hinv t hab
  change negaOp hm t (intVec a) = x at ht
  rw [ht] at h
  have hv := axis_of_vertical hm hp W hinv hc0 hc (y - negaOp hm t (intVec b))
  simpa using W.add_mem h hv

/-- Cross multiplication eliminates the first coordinate without introducing
any denominators. The remaining integral vertical vector must vanish. -/
private theorem cross_equal (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (W : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W)
    (hne : W ≠ ⊤) {a b c d : Fin m → ℤ} (ha : a ≠ 0)
    (hab : (intVec a, intVec b) ∈ W) (hcd : (intVec c, intVec d) ∈ W) :
    negaOp hm (intVec a) (intVec d) = negaOp hm (intVec c) (intVec b) := by
  obtain ⟨u, hu⟩ := negaOp_integral hm a d
  obtain ⟨v, hv⟩ := negaOp_integral hm c b
  have h := W.sub_mem (negaOp_pair_mem hm W hinv (intVec a) hcd)
    (negaOp_pair_mem hm W hinv (intVec c) hab)
  have huv : intVec u - intVec v = intVec (u - v) := by ext; simp [intVec]
  rw [Prod.mk_sub_mk, hu, hv, huv, negaOp_apply hm (intVec a),
    negaOp_apply_flip hm (intVec c), sub_self] at h
  rw [← sub_eq_zero, hu, hv, huv]
  exact vertical_zero hm hp W hinv hne ha hab h

/-- Classify the integral points of any invariant real subspace containing
a nonzero integral point. No rationality assumption on the subspace is needed. -/
theorem classify {m : ℕ} (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (W : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ)))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W)
    (hne : ∃ a b : Fin m → ℤ, ((fun i => (a i : ℝ)), (fun i => (b i : ℝ))) ∈ W ∧
      (a ≠ 0 ∨ b ≠ 0)) :
    W = ⊤ ∨ ((∀ y, (0,y) ∈ W) ∧ (∀ a b : Fin m → ℤ,
      ((fun i => (a i : ℝ)), (fun i => (b i : ℝ))) ∈ W → a = 0)) ∨
      (∃ α : Fin m → ℝ, (∀ x : Fin m → ℝ, (x,fun i => ∑ j, x j * negamat α i j) ∈ W) ∧
        (∀ a b : Fin m → ℤ, ((fun i => (a i : ℝ)), (fun i => (b i : ℝ))) ∈ W →
          ∀ i, (b i : ℝ) = ∑ j, (a j : ℝ) * negamat α i j)) := by
  by_cases htop : W = ⊤
  · exact Or.inl htop
  right
  by_cases hf : ∃ a b : Fin m → ℤ, (intVec a, intVec b) ∈ W ∧ a ≠ 0
  · right
    obtain ⟨a,b,hab,ha⟩ := hf
    obtain ⟨t, ht⟩ := cyclic_span hm hp a ha (negUnit hm)
    change negaOp hm t (intVec a) = negUnit hm at ht
    let α := negaOp hm t (intVec b)
    have hα : (negUnit hm, α) ∈ W := by
      rw [← ht]
      exact negaOp_pair_mem hm W hinv t hab
    have he : negaOp hm (intVec a) α = intVec b := by
      unfold α
      rw [negaOp_apply, negaOp_apply, ← negamul_assoc, ← negaOp_apply_flip hm t,
        ht, ← negaOp_apply_flip hm, negaOp_unit]
    refine ⟨α, ?_, ?_⟩
    · intro x
      have hx := negaOp_pair_mem hm W hinv x hα
      rw [negaOp_unit, negaOp_apply_flip] at hx
      exact hx
    · intro c d hcd i
      have hd : intVec d = negaOp hm (intVec c) α := by
        apply negaOp_injective hm hp a ha
        change negaOp hm (intVec a) (intVec d) =
          negaOp hm (intVec a) (negaOp hm (intVec c) α)
        rw [cross_equal hm hp W hinv htop ha hab (c := c) (d := d) hcd, ← he]
        exact DFunLike.congr_fun (negaOp_commute hm (intVec c) (intVec a)).eq α
      rw [negaOp_apply_flip] at hd
      exact congrFun hd i
  · left
    have hz (a b : Fin m → ℤ) (h : (intVec a, intVec b) ∈ W) : a = 0 :=
      by_contra fun ha => hf ⟨a,b,h,ha⟩
    refine ⟨?_, hz⟩
    obtain ⟨a,b,hab,h⟩ := hne
    have ha := hz a b hab
    have hb := h.resolve_left (not_not.mpr ha)
    subst a
    apply axis_of_vertical hm hp W hinv hb
    simpa using! hab

end
end LazyCircle

/-!
The rescaled graph lattice and its orthogonal cyclic symmetry.
-/

namespace LazyCircle
noncomputable section

abbrev Idx (m : ℕ) := Fin m ⊕ Fin m
abbrev IZ (m : ℕ) := (Fin m → ℤ) × (Fin m → ℤ)
abbrev IR (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

variable {m : ℕ}

def zpair (k : IZ m) : IR m := (fun i => (k.1 i : ℝ), fun i => (k.2 i : ℝ))

def phys (v : Fin m → ℝ) : IR m →ₗ[ℝ] (Idx m → ℝ) where
  toFun x := Sum.elim (fun j => x.1 j / 100)
    (fun i => 100 * ((∑ j, x.1 j * negamat v i j) - x.2 i))
  map_add' x y := by
    funext i
    cases i <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp [mul_assoc, ← Finset.mul_sum] <;> ring

def embed (v : Fin m → ℝ) : IZ m →+ (Idx m → ℝ) where
  toFun k := phys v (zpair k)
  map_zero' := by
    have h : zpair (0 : IZ m) = 0 := by ext i <;> simp [zpair]
    rw [h, map_zero]
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i <;> simp [zpair]

theorem phys_inl (v : Fin m → ℝ) (x : IR m) (j : Fin m) :
    phys v x (.inl j) = x.1 j / 100 := rfl

theorem phys_inr (v : Fin m → ℝ) (x : IR m) (i : Fin m) :
    phys v x (.inr i) = 100 * ((∑ j, x.1 j * negamat v i j) - x.2 i) := rfl

theorem phys_inj (v : Fin m → ℝ) : Function.Injective (phys v) := by
  intro x y h
  have h1 : x.1 = y.1 := by
    funext i
    have e := congrFun h (.inl i)
    rw [phys_inl, phys_inl] at e
    linarith
  refine Prod.ext h1 ?_
  funext i
  have e := congrFun h (.inr i)
  rw [phys_inr, phys_inr, h1] at e
  linarith

theorem embed_inj (v : Fin m → ℝ) : Function.Injective (embed v) := by
  intro k l h
  have hz : zpair k = zpair l := phys_inj v h
  ext i
  · exact Int.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst hz) i)
  · exact Int.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd hz) i)

private def prevIndex (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := if _ : i.val = 0 then ⟨m-1, by omega⟩ else ⟨i.val-1, by omega⟩
  invFun i := if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,hm⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val = 0
    · simp [h, show ¬m - 1 + 1 < m by omega]
    · simp [h, show i.val - 1 + 1 = i.val by omega, i.isLt]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val + 1 < m
    · simp [h]
    · simp [h, show m - 1 = i.val by omega]

private def signAt {A : Type*} [AddCommGroup A] (i : Fin m) (x : A) : A :=
  if i.val = 0 then -x else x

private theorem signAt_twice {A : Type*} [AddCommGroup A] (i : Fin m) (x : A) :
    signAt i (signAt i x) = x := by
  unfold signAt
  split <;> simp

private theorem shift_eq_sign {A : Type*} [AddCommGroup A] (hm : 0 < m)
    (x : Fin m → A) (i : Fin m) : shift hm x i = signAt i (x (prevIndex hm i)) := by
  unfold shift signAt
  by_cases h : i.val = 0 <;> simp [prevIndex, h]

def shiftPerm {A : Type*} [AddCommGroup A] (hm : 0 < m) : Equiv.Perm (Fin m → A) where
  toFun := shift hm
  invFun x i := signAt ((prevIndex hm).symm i) (x ((prevIndex hm).symm i))
  left_inv x := by
    funext i
    simp only [shift_eq_sign, Equiv.apply_symm_apply, signAt_twice]
  right_inv x := by
    funext i
    simp only [shift_eq_sign, Equiv.symm_apply_apply, signAt_twice]

theorem shift_dot (hm : 0 < m) (x y : Fin m → ℝ) :
    shift hm x ⬝ᵥ shift hm y = x ⬝ᵥ y := by
  unfold dotProduct
  rw [← Equiv.sum_comp (prevIndex hm) (fun i => x i * y i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [shift_eq_sign, shift_eq_sign]
  unfold signAt
  split <;> simp

def rot (hm : 0 < m) : Equiv.Perm (Idx m → ℝ) :=
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) ℝ
  (e.trans (Equiv.prodCongr (shiftPerm hm) (shiftPerm hm))).trans e.symm

def rotZ (hm : 0 < m) : Equiv.Perm (IZ m) :=
  Equiv.prodCongr (shiftPerm hm) (shiftPerm hm)

theorem rot_inl (hm : 0 < m) (x : Idx m → ℝ) (i : Fin m) :
    rot hm x (.inl i) = shift hm (x ∘ Sum.inl) i := rfl

theorem rot_inr (hm : 0 < m) (x : Idx m → ℝ) (i : Fin m) :
    rot hm x (.inr i) = shift hm (x ∘ Sum.inr) i := rfl

theorem rot_dot (hm : 0 < m) (x y : Idx m → ℝ) :
    rot hm x ⬝ᵥ rot hm y = x ⬝ᵥ y := by
  rw [dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (shift_dot hm (x ∘ Sum.inl) (y ∘ Sum.inl))
    (shift_dot hm (x ∘ Sum.inr) (y ∘ Sum.inr))

theorem rot_order (hm : 0 < m) (x : Idx m → ℝ) : (rot hm)^[2*m] x = x := by
  have h (s : Fin m → Idx m) (hs : ∀ y, rot hm y ∘ s = shift hm (y ∘ s))
      (n : ℕ) : (rot hm)^[n] x ∘ s = (shiftLin hm ^ n) (x ∘ s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hs, ih, pow_succ', Module.End.mul_apply]
      rfl
  have hp : shiftLin hm ^ (2*m) = 1 := by
    rw [Nat.mul_comm, pow_mul, shiftLin_pow_m, pow_two]
    apply LinearMap.ext
    intro y
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply, neg_neg]
  funext i
  cases i with
  | inl i =>
    have hh := h Sum.inl (fun _ => rfl) (2*m)
    rw [hp] at hh
    exact congrFun hh i
  | inr i =>
    have hh := h Sum.inr (fun _ => rfl) (2*m)
    rw [hp] at hh
    exact congrFun hh i

theorem phys_rot (hm : 0 < m) (v : Fin m → ℝ) (x : IR m) :
    phys v (shift hm x.1, shift hm x.2) = rot hm (phys v x) := by
  funext i
  cases i with
  | inl i =>
    rw [phys_inl, rot_inl]
    simp only [shift, Function.comp_apply, phys_inl]
    split <;> ring
  | inr i =>
    rw [phys_inr, rot_inr]
    change 100 * (negamul v (shift hm x.1) i - shift hm x.2 i) =
      shift hm (fun j => 100 * (negamul v x.1 j - x.2 j)) i
    rw [← shift_negamul]
    simp only [shift]
    split <;> ring

theorem embed_rot (hm : 0 < m) (v : Fin m → ℝ) (k : IZ m) :
    embed v (rotZ hm k) = rot hm (embed v k) := by
  change phys v (zpair (rotZ hm k)) = rot hm (phys v (zpair k))
  rw [← phys_rot]
  apply congrArg (phys v)
  change zpair (shift hm k.1, shift hm k.2) = _
  ext i <;> simp only [zpair, shift] <;> split <;> simp

end
end LazyCircle

/-!
Exponential decay on the graph lattice. The inverse on the image is bounded,
so a product of one-dimensional exponential tails dominates the lattice sum.
-/

namespace LazyCircle
noncomputable section

open Real

private theorem exponential_tail (d : ℝ) (hd : 0 < d) :
    Summable (fun z : ℤ => exp (-d * |(z : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [mul_comm] using
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd))

private def weight₁ {m : ℕ} (a : Fin m → ℤ) : ℝ := ∑ i, |(a i : ℝ)|

private theorem exponential_box (d : ℝ) (hd : 0 < d) (m : ℕ) :
    Summable (fun a : Fin m → ℤ => exp (-d * weight₁ a)) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    let g (a : Fin (m+1) → ℤ) := (a 0, fun i : Fin m => a i.succ)
    have hg : Function.Injective g := by
      intro a b h
      funext i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.fst h
      | succ j => exact congrFun (congrArg Prod.snd h) j
    have hs := (exponential_tail d hd).mul_of_nonneg ih
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    simpa only [Function.comp_def, g, weight₁, Fin.sum_univ_succ, mul_add, Real.exp_add]
      using hs.comp_injective hg

variable {m : ℕ}

private theorem weight_bound (k : IZ m) :
    weight₁ k.1 + weight₁ k.2 ≤ (2 * (m : ℝ) + 1) * ‖zpair k‖ := by
  have h (x : Fin m → ℤ) : weight₁ x ≤ (m : ℝ) * ‖fun i => (x i : ℝ)‖ := by
    simpa only [weight₁, Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul]
      using Pi.sum_norm_apply_le_norm (fun i => (x i : ℝ))
  have h₁ : weight₁ k.1 ≤ (m : ℝ) * ‖zpair k‖ :=
    (h k.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (zpair k)) (Nat.cast_nonneg _))
  have h₂ : weight₁ k.2 ≤ (m : ℝ) * ‖zpair k‖ :=
    (h k.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (zpair k)) (Nat.cast_nonneg _))
  linarith only [h₁, h₂, norm_nonneg (zpair k)]

theorem embed_decay (v : Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    Summable fun k => Real.exp (-c * ‖embed v k‖) := by
  obtain ⟨K, hK, h⟩ := (phys v).injective_iff_antilipschitz.mp (phys_inj v)
  have hk : 0 < (K : ℝ) := hK
  let A := (2 * (m : ℝ) + 1) * (K : ℝ)
  have hA : 0 < A := by unfold A; positivity
  let d := c / A
  have hd : 0 < d := div_pos hc hA
  have hs := exponential_box d hd m
  refine (hs.mul_of_nonneg hs (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)).of_nonneg_of_le
    (fun _ => (exp_pos _).le) (fun k => ?_)
  have he : ‖zpair k‖ ≤ (K : ℝ) * ‖embed v k‖ :=
    ZeroHomClass.bound_of_antilipschitz (phys v) h (zpair k)
  have hb : weight₁ k.1 + weight₁ k.2 ≤ A * ‖embed v k‖ := by
    unfold A
    rw [mul_assoc]
    exact (weight_bound k).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← exp_add, ← mul_add, exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  calc
    d * (weight₁ k.1 + weight₁ k.2) ≤ d * (A * ‖embed v k‖) :=
      mul_le_mul_of_nonneg_left hb hd.le
    _ = _ := by rw [← mul_assoc, show d * A = c from div_mul_cancel₀ _ hA.ne']

end
end LazyCircle

/-!
# A common basis for symmetric polynomials of an orthogonal matrix

Diagonalize the single matrix S + Sᵀ. A two-step recurrence shows that
the same basis diagonalizes Sⁿ + (Sᵀ)ⁿ for every n, hence every symmetric
matrix in the span of powers of S.
-/

namespace LazyCircle.SpectralProof
noncomputable section

open Matrix Finset

variable {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def InBasis (E A : Mat m) : Prop := ∃ d : Fin m → ℝ, Eᵀ * A * E = diagonal d

variable {E A B S : Mat m}

theorem InBasis.add (ha : InBasis E A) (hb : InBasis E B) : InBasis E (A + B) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact ⟨_, by rw [mul_add, add_mul, ha, hb, diagonal_add]⟩

theorem InBasis.sub (ha : InBasis E A) (hb : InBasis E B) : InBasis E (A - B) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact ⟨_, by rw [mul_sub, sub_mul, ha, hb, diagonal_sub]⟩

theorem InBasis.smul (ha : InBasis E A) (r : ℝ) : InBasis E (r • A) := by
  obtain ⟨a, ha⟩ := ha
  exact ⟨r • a, by rw [mul_smul_comm, smul_mul_assoc, ha, diagonal_smul]⟩

theorem InBasis.mul (ha : InBasis E A) (hb : InBasis E B) (he : E * Eᵀ = 1) :
    InBasis E (A * B) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hr : Eᵀ * (A * B) * E = (Eᵀ * A * E) * (Eᵀ * B * E) := by
    simp only [mul_assoc]
    rw [← mul_assoc E Eᵀ, he, one_mul]
  exact ⟨_, by rw [hr, ha, hb, diagonal_mul_diagonal]⟩

theorem InBasis.sum {ι : Type*} (s : Finset ι) (f : ι → Mat m) (hf : ∀ i, InBasis E (f i)) :
    InBasis E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i).add ih

theorem exists_basis (S : Mat m) :
    ∃ E : Mat m, Eᵀ * E = 1 ∧ E * Eᵀ = 1 ∧ InBasis E (S + Sᵀ) := by
  have h : IsHermitian (S + Sᵀ) := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
      add_comm]
  let u := h.eigenvectorUnitary
  refine ⟨u, ?_, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self u
  · simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self u
  · refine ⟨RCLike.ofReal ∘ h.eigenvalues, ?_⟩
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem power_recurrence (h₁ : Sᵀ * S = 1) (h₂ : S * Sᵀ = 1) (n : ℕ) :
    S ^ (n+2) + Sᵀ ^ (n+2) =
      (S ^ (n+1) + Sᵀ ^ (n+1)) * (S + Sᵀ) - (S ^ n + Sᵀ ^ n) := by
  rw [add_mul, mul_add, mul_add, ← pow_succ, ← pow_succ Sᵀ]
  rw [pow_succ S n, pow_succ Sᵀ n, mul_assoc, mul_assoc, h₁, h₂, mul_one, mul_one]
  abel

theorem inBasis_powers (he : Eᵀ * E = 1) (he' : E * Eᵀ = 1)
    (h₁ : Sᵀ * S = 1) (h₂ : S * Sᵀ = 1) (hs : InBasis E (S + Sᵀ)) (n : ℕ) :
    InBasis E (S ^ n + Sᵀ ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : InBasis E 1 := ⟨1, by rw [mul_one, he, diagonal_one']⟩
    rw [pow_zero, pow_zero]
    exact h.add h
  | one => simpa using hs
  | more n ih ih' =>
    rw [power_recurrence h₁ h₂]
    exact (ih'.mul hs he').sub ih

theorem inBasis_symmetric (he : Eᵀ * E = 1) (he' : E * Eᵀ = 1)
    (h₁ : Sᵀ * S = 1) (h₂ : S * Sᵀ = 1) (hs : InBasis E (S + Sᵀ))
    (ha : Aᵀ = A) (v : Fin m → ℝ) (hv : A = ∑ j : Fin m, v j • S ^ j.val) :
    InBasis E A := by
  have h : InBasis E (A + Aᵀ) := by
    rw [hv, transpose_sum, ← Finset.sum_add_distrib]
    apply InBasis.sum
    intro j
    rw [transpose_smul, transpose_pow, ← smul_add]
    exact (inBasis_powers he he' h₁ h₂ hs j.val).smul _
  rw [ha] at h
  have hh := h.smul (1/2)
  rwa [smul_add, ← add_smul, show (1/2 + 1/2 : ℝ) = 1 by norm_num, one_smul] at hh

theorem sum_sq_gram (M : Mat m) (x : Fin m → ℝ) :
    (∑ i, ((M *ᵥ x) i)^2) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

theorem sum_sq_orth {M : Mat m} (ho : Mᵀ * M = 1) (x : Fin m → ℝ) :
    (∑ i, ((M *ᵥ x) i)^2) = ∑ i, (x i)^2 := by
  rw [sum_sq_gram, ho, one_mulVec]
  simp only [dotProduct, sq]

theorem gram_diag (hn : Aᵀ * A = A * Aᵀ) (hb : InBasis E (Aᵀ * A)) :
    (A * E)ᵀ * (A * E) = diagonal (fun i => ∑ k, ((Eᵀ * A) i k)^2) := by
  obtain ⟨d, hd⟩ := hb
  have he : (Eᵀ * A) * (Eᵀ * A)ᵀ = diagonal d := by
    rw [← hd, hn, transpose_mul, transpose_transpose]
    simp only [mul_assoc]
  rw [transpose_mul, ← mul_assoc, mul_assoc Eᵀ, hd]
  apply congrArg diagonal
  funext i
  have h := congrArg (fun M : Mat m => M i i) he
  simpa only [diagonal_apply_eq, mul_apply, transpose_apply, sq] using h.symm

theorem weighted_sq (he : E * Eᵀ = 1) (hn : Aᵀ * A = A * Aᵀ)
    (hb : InBasis E (Aᵀ * A)) (x : Fin m → ℝ) :
    (∑ i, ((A *ᵥ x) i)^2) = ∑ i, (∑ k, ((Eᵀ * A) i k)^2) * ((Eᵀ *ᵥ x) i)^2 := by
  have h := sum_sq_gram (A * E) (Eᵀ *ᵥ x)
  rw [gram_diag hn hb, mulVec_mulVec, mul_assoc, he, mul_one] at h
  rw [h, dotProduct]
  exact sum_congr rfl (fun i _ => by rw [mulVec_diagonal]; ring)

def rad (d : Fin m → ℝ) (i : Fin m) : ℝ := Real.sqrt (1 / 10000 + 10000 * d i)

theorem rad_sq {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    (rad d i)^2 = 1 / 10000 + 10000 * d i :=
  Real.sq_sqrt (by have := hd i; positivity)

theorem matrix_sq (he : E * Eᵀ = 1) (hn : Aᵀ * A = A * Aᵀ)
    (hb : InBasis E (Aᵀ * A)) (d : Fin m → ℝ) (hd : ∀ i, d i = ∑ k, ((Eᵀ * A) i k)^2)
    (x : Fin m → ℝ) :
    (∑ i, (((diagonal (rad d) * Eᵀ) *ᵥ x) i)^2) =
      (∑ i, (x i / 100)^2) + ∑ i, (100 * ((A *ᵥ x) i))^2 := by
  have he' : Eᵀᵀ * Eᵀ = 1 := by rw [transpose_transpose, he]
  have hp (i) : 0 ≤ d i := by rw [hd]; positivity
  simp only [← mulVec_mulVec, mulVec_diagonal, mul_pow, div_pow]
  rw [← sum_div, ← Finset.mul_sum, weighted_sq he hn hb, ← sum_sq_orth he',
    Finset.sum_div, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [rad_sq hp i, hd]
  ring

theorem det_formula (he : E * Eᵀ = 1) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    |(diagonal (rad d) * Eᵀ).det| ^ 2 = ∏ i, (1 / 10000 + 10000 * d i) := by
  have h : E.det ^ 2 = 1 := by
    rw [sq]
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det he
  rw [sq_abs, det_mul, det_transpose, mul_pow, h, mul_one, det_diagonal, ← prod_pow]
  exact prod_congr rfl (fun i _ => rad_sq hd i)


theorem row_geomean (b : Fin m → ℝ) :
    ∏ k, (1 + (m : ℝ) * (b k)^2) ≤ (1 + ∑ k, (b k)^2)^m := by
  let r := 1 + ∑ k, (b k)^2
  have hr : 0 < r := by unfold r; positivity
  let t (k) := (1 + (m : ℝ) * (b k)^2) / r - 1
  have ht : ∑ k, t k = 0 := by
    unfold t
    rw [sum_sub_distrib, ← sum_div, sum_add_distrib, ← Finset.mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_eq_zero, div_eq_iff hr.ne']
    unfold r
    ring
  calc
    _ ≤ ∏ k, (r * Real.exp (t k)) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro k _
      rw [mul_comm r, ← div_le_iff₀ hr]
      simpa only [t, sub_add_cancel] using Real.add_one_le_exp (t k)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ht,
        Real.exp_zero, mul_one]

theorem choose_column (hm : 0 < m) (B : Mat m)
    (hd : ∏ i, (1 / 10000 + 10000 * ∑ k, (B i k)^2) ≤ 1) :
    ∃ k, ∏ i, (1 + (m : ℝ) * (B i k)^2) ≤ (10000 : ℝ)^m := by
  have hprod : ∏ i, (1 + ∑ k, (B i k)^2) ≤ (10000 : ℝ)^m := by
    calc
      _ ≤ ∏ i, ((10000 : ℝ) * (1 / 10000 + 10000 * ∑ k, (B i k)^2)) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro i _
        linarith [show 0 ≤ ∑ k, (B i k)^2 by positivity]
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (mul_one _)
  have h : (∏ k, ∏ i, (1 + (m : ℝ) * (B i k)^2)) ≤ ((10000 : ℝ)^m)^m := by
    rw [prod_comm]
    calc
      _ ≤ ∏ i, (1 + ∑ k, (B i k)^2)^m :=
        prod_le_prod (fun _ _ => by positivity) (fun i _ => row_geomean (B i))
      _ ≤ _ := by
        rw [prod_pow]
        exact pow_le_pow_left₀ (by positivity) hprod m
  by_contra! hh
  have hlt := prod_lt_prod_of_nonempty (s := (univ : Finset (Fin m)))
    (fun _ _ => by positivity : ∀ _k ∈ (univ : Finset (Fin m)), 0 < (10000 : ℝ)^m)
    (fun k _ => hh k) ⟨⟨0, hm⟩, mem_univ _⟩
  rw [prod_const, card_univ, Fintype.card_fin] at hlt
  exact h.not_gt hlt

theorem det_lower (he : E * Eᵀ = 1) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    1 / 100 ^ m ≤ |(diagonal (rad d) * Eᵀ).det| := by
  have hs : ((1 : ℝ) / 100 ^ m)^2 ≤ |(diagonal (rad d) * Eᵀ).det|^2 := by
    rw [det_formula he d hd]
    calc
      _ = ∏ _i : Fin m, ((1 : ℝ) / 10000) := by
        rw [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow, ← pow_mul,
          Nat.mul_comm, pow_mul, div_pow, one_pow]
        norm_num
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num)
        (fun i _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (hd i)))
  nlinarith [abs_nonneg (diagonal (rad d) * Eᵀ).det]

end
end LazyCircle.SpectralProof

/-!
# Spectral estimate for the signed cyclic shift

The shift has a cyclic vector. Thus its commutant consists exactly of
negacyclic multiplication matrices. This also applies to the transpose
and Gram matrix of each such multiplication matrix, so the common basis
in SpectralBasis diagonalizes each Gram matrix.
-/

namespace LazyCircle
noncomputable section
open Matrix Finset

namespace SpectralProof
variable {m : ℕ}

def S (hm : 0 < m) : Mat m := LinearMap.toMatrixAlgEquiv' (shiftLin hm)
def T (hm : 0 < m) (x : Fin m → ℝ) : Mat m := LinearMap.toMatrixAlgEquiv' (negaOp hm x)

theorem S_apply (hm : 0 < m) (x : Fin m → ℝ) : S hm *ᵥ x = shift hm x :=
  LinearMap.toMatrix'_mulVec (shiftLin hm) x

theorem S_pow (hm : 0 < m) (x : Fin m → ℝ) (i k : Fin m) :
    ((S hm ^ k.val) *ᵥ x) i = negamat x i k := by
  rw [S, ← map_pow, ← shiftLin_pow hm]
  exact congrFun (LinearMap.toMatrix'_mulVec (shiftLin hm ^ k.val) x) i

theorem S_orth (hm : 0 < m) : (S hm)ᵀ * S hm = 1 := by
  apply ext_iff_mulVec.mpr
  intro x
  funext i
  rw [one_mulVec, ← mulVec_mulVec, ← single_one_dotProduct i ((S hm)ᵀ *ᵥ (S hm *ᵥ x)),
    dotProduct_transpose_mulVec, S_apply, S_apply, shift_dot, dotProduct_single_one]

theorem S_orth' (hm : 0 < m) : S hm * (S hm)ᵀ = 1 := mul_eq_one_comm.mp (S_orth hm)

theorem S_pow_orth (hm : 0 < m) (n : ℕ) : (S hm ^ n)ᵀ * S hm ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, transpose_mul, mul_assoc, ← mul_assoc _ (S hm ^ n), ih, one_mul, S_orth]

theorem T_apply (hm : 0 < m) (x y : Fin m → ℝ) :
    T hm x *ᵥ y = negamul x y :=
  (LinearMap.toMatrix'_mulVec (negaOp hm x) y).trans (negaOp_apply hm x y)

theorem T_entry (hm : 0 < m) (x : Fin m → ℝ) (i k : Fin m) : T hm x i k = negamat x i k := by
  change LinearMap.toMatrix' (negaOp hm x) i k = _
  rw [LinearMap.toMatrix'_apply, negaOp_apply]
  simp [negamul, Pi.single_apply]

theorem T_poly (hm : 0 < m) (x : Fin m → ℝ) : T hm x = ∑ j, x j • (S hm ^ j.val) := by
  simp only [T, negaOp, map_sum, map_smul, map_pow, S]

theorem T_comm (hm : 0 < m) (x : Fin m → ℝ) : Commute (T hm x) (S hm) :=
  (negaOp_shift_commute hm x).map LinearMap.toMatrixAlgEquiv'

theorem comm_T (hm : 0 < m) {P : Mat m} (h : Commute P (S hm)) (x : Fin m → ℝ) :
    Commute P (T hm x) := by
  rw [T_poly]
  apply Commute.sum_right
  intro j _
  exact (h.pow_right _).smul_right _

theorem comm_form (hm : 0 < m) {P : Mat m} (h : Commute P (S hm)) :
    P = T hm (P *ᵥ negUnit hm) := by
  apply ext_iff_mulVec.mpr
  intro x
  rw [T_apply, negamul_comm, ← T_apply hm, mulVec_mulVec, ← (comm_T hm h x).eq,
    ← mulVec_mulVec]
  have hx : T hm x *ᵥ negUnit hm = x :=
    (LinearMap.toMatrix'_mulVec (negaOp hm x) _).trans (negaOp_unit hm x)
  rw [hx]

theorem transpose_comm (hm : 0 < m) {P : Mat m} (h : Commute P (S hm)) :
    Commute Pᵀ (S hm) := by
  have hc := congrArg Matrix.transpose h.eq
  rw [transpose_mul, transpose_mul] at hc
  show Pᵀ * S hm = S hm * Pᵀ
  calc
    _ = (S hm * (S hm)ᵀ) * (Pᵀ * S hm) := by rw [S_orth', one_mul]
    _ = _ := by
      rw [mul_assoc, ← mul_assoc (S hm)ᵀ, hc, mul_assoc Pᵀ, S_orth, mul_one]

theorem gram_basis (hm : 0 < m) (x : Fin m → ℝ) {E : Mat m}
    (he : Eᵀ * E = 1) (he' : E * Eᵀ = 1) (hs : InBasis E (S hm + (S hm)ᵀ)) :
    InBasis E ((T hm x)ᵀ * T hm x) := by
  have h := (transpose_comm hm (T_comm hm x)).mul_left (T_comm hm x)
  apply inBasis_symmetric he he' (S_orth hm) (S_orth' hm) hs
    (by rw [transpose_mul, transpose_transpose]) (((T hm x)ᵀ * T hm x) *ᵥ negUnit hm)
  exact (comm_form hm h).trans (T_poly hm _)

def coords (hm : 0 < m) (E : Mat m) (k : Fin m) : Module.End ℝ (Fin m → ℝ) :=
  Matrix.toLin' (Eᵀ * S hm ^ k.val)

theorem coords_orth (hm : 0 < m) (E : Mat m) (he' : E * Eᵀ = 1) (k : Fin m)
    (x : Fin m → ℝ) : (∑ i, ((coords hm E k x) i)^2) = ∑ i, (x i)^2 := by
  rw [coords, toLin'_apply, ← mulVec_mulVec,
    sum_sq_orth (M := Eᵀ) (by rw [transpose_transpose, he']), sum_sq_orth (S_pow_orth hm k.val)]

theorem coords_entry (hm : 0 < m) (E : Mat m) (k : Fin m) (x : Fin m → ℝ) (i : Fin m) :
    (coords hm E k x) i = (Eᵀ * T hm x) i k := by
  rw [coords, toLin'_apply, ← mulVec_mulVec, mulVec_apply_eq_sum, mul_apply]
  simp only [S_pow, T_entry]

end SpectralProof

open SpectralProof

theorem spectral {m : ℕ} (hm : 0 < m) :
    ∃ U : Fin m → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ k x, (∑ i, ((U k x) i)^2) = ∑ i, (x i)^2) ∧
      ∀ z : Fin m → ℝ, ∃ M : Matrix (Fin m) (Fin m) ℝ,
        (∀ x : Fin m → ℝ, (∑ i, ((M *ᵥ x) i)^2) =
          (∑ i, (x i / 100)^2) + ∑ i, (100 * (∑ j, x j * negamat z i j))^2) ∧
        (1 : ℝ) / 100^m ≤ |M.det| ∧
        (|M.det| ≤ 1 → ∃ k : Fin m,
          ∏ i, (1 + (m : ℝ) * ((U k z) i)^2) ≤ (10000 : ℝ)^m) := by
  obtain ⟨E, he, he', hs⟩ := exists_basis (S hm)
  refine ⟨coords hm E, coords_orth hm E he', ?_⟩
  intro z
  let d (i : Fin m) := ∑ k, ((Eᵀ * T hm z) i k)^2
  have hd (i : Fin m) : 0 ≤ d i := by unfold d; positivity
  refine ⟨diagonal (rad d) * Eᵀ, ?_, det_lower he' d hd, ?_⟩
  · intro x
    have hn := (comm_T hm (transpose_comm hm (T_comm hm z)) z).eq
    rw [matrix_sq he' hn (gram_basis hm z he he' hs) d (fun _ => rfl), T_apply]
    rfl
  · intro h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [det_formula he' d hd, one_pow] at hh
    obtain ⟨k, hk⟩ := choose_column hm (Eᵀ * T hm z) hh
    exact ⟨k, by simpa only [coords_entry] using hk⟩

end
end LazyCircle

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

/-!
We use the variational form of a Gaussian of possibly singular covariance,
following the idea of Letwin–Reis–Rothvoss and desk
notes 2590554 and 2590555. Only the range contributes. No choice of
generalized inverse enters the definition.
-/

def qf (A : Matrix I I ℝ) (u : I → ℝ) : ℝ := u ⬝ᵥ (A *ᵥ u)
def sq (x : I → ℝ) : ℝ := x ⬝ᵥ x
def form (A : Matrix I I ℝ) : Prop :=
  (∀ u v, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u)) ∧ (∀ u, 0 ≤ qf A u)

def mass (A : Matrix I I ℝ) (x : I → ℝ) :=
  ⨅ u : I → ℝ, exp (π * (qf A u - 2 * (u ⬝ᵥ x)))

lemma sq_eq (x : I → ℝ) : sq x = ∑ i, x i ^ 2 := by simp [sq, dotProduct, pow_two]
lemma sq_pos (x : I → ℝ) : 0 ≤ sq x := by
  rw [sq_eq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma mass_pos (A : Matrix I I ℝ) (x : I → ℝ) : 0 ≤ mass A x :=
  le_ciInf fun _ => (exp_pos _).le

lemma mass_test (A : Matrix I I ℝ) (x u : I → ℝ) :
    mass A x ≤ exp (π * (qf A u - 2 * (u ⬝ᵥ x))) :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact (exp_pos _).le⟩ u

variable {A : Matrix I I ℝ}

lemma expansion (h : form A) (u v : I → ℝ) :
    qf A (u - v) = qf A u - 2 * (u ⬝ᵥ (A *ᵥ v)) + qf A v := by
  simp only [qf, mulVec_sub, sub_dotProduct, dotProduct_sub, h.1 v u]
  ring

lemma hit (h : form A) (v : I → ℝ) : mass A (A *ᵥ v) = exp (-π * qf A v) := by
  apply le_antisymm
  · exact (mass_test _ _ v).trans (exp_le_exp.mpr (by unfold qf; apply le_of_eq; ring))
  · refine le_ciInf fun u => exp_le_exp.mpr ?_
    have p := h.2 (u - v)
    rw [expansion h] at p
    nlinarith [mul_nonneg pi_pos.le p]

variable [DecidableEq I]

lemma out (x : I → ℝ) (hx : x ∉ LinearMap.range A.mulVecLin) :
    mass A x = 0 := by
  apply le_antisymm _ (mass_pos _ _)
  by_contra! h
  obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ I).surjective f
  change u ⬝ᵥ x ≠ 0 at hf
  have hu : u ⬝ᵥ (A *ᵥ u) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hzero]
    exact ⟨A *ᵥ u, ⟨u, rfl⟩, rfl⟩
  let r := (1 - log (mass A x)) / (2 * π * (u ⬝ᵥ x))
  have hh := (Real.log_le_iff_le_exp h).mpr (mass_test A x (r • u))
  simp only [qf, mulVec_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul,
    mul_zero, zero_sub] at hh
  have he : π * -(2 * (r * (u ⬝ᵥ x))) = log (mass A x) - 1 := by
    unfold r
    field_simp [pi_ne_zero, hf]
    ring
  linarith

lemma single_qf (A : Matrix I I ℝ) (i : I) :
    qf A (Pi.single i (1 : ℝ)) = A i i := by
  simp [qf, single_dotProduct]

lemma diag_le (h : form A) (i : I) : A i i ≤ A.trace := by
  have hp : ∀ k, 0 ≤ A k k := by intro k; rw [← single_qf A k]; exact h.2 _
  exact Finset.single_le_sum (f := fun j => A j j) (fun j _ => hp j) (mem_univ i)

lemma tr_nn (h : form A) : 0 ≤ A.trace := by
  exact Finset.sum_nonneg (f := fun j => A j j) fun j _ => by
    rw [← single_qf A j]
    exact h.2 _

omit [DecidableEq I] in
lemma max_coord [Nonempty I] (x : I → ℝ) : ∃ i, |x i| = ‖x‖ := by
  obtain ⟨i, _, h⟩ := Finset.exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  refine ⟨i, ?_⟩
  rw [← Real.norm_eq_abs]
  exact le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => h _ (mem_univ j))

lemma norm_test [Nonempty I] (h : form A) (x : I → ℝ) :
    ∃ u : I → ℝ, u ⬝ᵥ x = ‖x‖ ∧ qf A u ≤ A.trace := by
  obtain ⟨i, hi⟩ := max_coord x
  by_cases hxi : 0 ≤ x i
  · refine ⟨Pi.single i 1, ?_, by rw [single_qf]; exact diag_le h i⟩
    rw [single_dotProduct, one_mul, ← hi, abs_of_nonneg hxi]
  · refine ⟨-Pi.single i 1, ?_, ?_⟩
    · rw [neg_dotProduct, single_dotProduct, one_mul, ← hi, abs_of_neg (lt_of_not_ge hxi)]
    · simpa [qf, mulVec_neg, neg_dotProduct, dotProduct_neg] using
        (show qf A (Pi.single i 1) ≤ A.trace by rw [single_qf]; exact diag_le h i)

lemma mass_bound [Nonempty I] (h : form A) (x : I → ℝ) :
    mass A x ≤ exp (π * A.trace) * exp (-(2 * π) * ‖x‖) := by
  obtain ⟨u, hux, hu⟩ := norm_test h x
  apply (mass_test A x u).trans
  rw [← exp_add, hux, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le]

end Heat
end LazyCircle
end

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

open Filter Topology
/-!
Trace never increases in the perturbations below. We can therefore maximize on a
fixed compact trace interval, even when the covariance is singular. We impose
the symmetry at the outset, so the resulting range is invariant automatically.
-/

def symmetricUnder (R : (I → ℝ) → (I → ℝ)) (A : Matrix I I ℝ) : Prop :=
  ∀ u v, R u ⬝ᵥ (A *ᵥ R v) = u ⬝ᵥ (A *ᵥ v)

def feasible (R : (I → ℝ) → (I → ℝ)) (b : ℝ) (A : Matrix I I ℝ) :=
  form A ∧ symmetricUnder R A ∧ A.trace ≤ b

lemma coord_le [DecidableEq I] {A : Matrix I I ℝ} (h : form A) (i j : I) :
    |A i j| ≤ A.trace := by
  let e : I → I → ℝ := fun i => Pi.single i 1
  have eval : ∀ i j, e i ⬝ᵥ (A *ᵥ e j) = A i j := by
    intro i j
    simp [e, single_dotProduct]
  have h1 := h.2 (e i - e j)
  have h2 := h.2 (e i + e j)
  have h3 := h.1 (e i) (e j)
  simp only [qf, mulVec_sub, sub_dotProduct, dotProduct_sub,
    mulVec_add, add_dotProduct, dotProduct_add, eval] at h1 h2 h3
  have ha := diag_le h i
  have hb := diag_le h j
  rw [abs_le]
  constructor <;> linarith

lemma cont_pair (u v : I → ℝ) :
    Continuous fun M : I → I → ℝ => u ⬝ᵥ ((Matrix.of M) *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  fun_prop

lemma cont_tr : Continuous fun M : I → I → ℝ => (Matrix.of M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  fun_prop

lemma closed_forall {α β : Type} [TopologicalSpace α] {P : α → β → Prop}
    (h : ∀ y, IsClosed {x | P x y}) : IsClosed {x | ∀ y, P x y} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma compact_feasible (R : (I → ℝ) → (I → ℝ)) (b : ℝ) :
    IsCompact {M : I → I → ℝ | feasible R b (Matrix.of M)} := by
  classical
  let l : I → I → ℝ := fun _ _ => -b
  let r : I → I → ℝ := fun _ _ => b
  refine (isCompact_Icc (a := l) (b := r)).of_isClosed_subset ?_ ?_
  · unfold feasible form symmetricUnder
    simp only [Set.ofPred_and]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · exact closed_forall fun u => closed_forall fun v =>
        isClosed_eq (cont_pair u v) (cont_pair v u)
    · exact closed_forall fun u => isClosed_le continuous_const (cont_pair u u)
    · exact closed_forall fun u => closed_forall fun v =>
        isClosed_eq (cont_pair (R u) (R v)) (cont_pair u v)
    · exact isClosed_le cont_tr continuous_const
  · intro M h
    have H : ∀ i j, -b ≤ M i j ∧ M i j ≤ b :=
      fun i j => abs_le.mp ((coord_le h.1 i j).trans h.2.2)
    exact ⟨fun i j => (H i j).1, fun i j => (H i j).2⟩

def pointScore (x : I → ℝ) (M : I → I → ℝ) :=
  mass (Matrix.of M) x * exp (-8 * (Matrix.of M).trace)

lemma upper_score (x : I → ℝ) : UpperSemicontinuous (pointScore x) := by
  intro M y hy
  unfold pointScore at hy
  have hl := (lt_div_iff₀ (exp_pos _)).mpr hy
  obtain ⟨u, hu⟩ : ∃ u : I → ℝ, exp (π * (qf (Matrix.of M) u - 2 * (u ⬝ᵥ x))) <
        y / exp (-8 * (Matrix.of M).trace) := by
    by_contra! he
    exact hl.not_ge (le_ciInf he)
  let f := fun N : I → I → ℝ => exp (π * (qf (Matrix.of N) u - 2 * (u ⬝ᵥ x))) *
    exp (-8 * (Matrix.of N).trace)
  have hc : Continuous f := by
    exact (continuous_const.mul ((cont_pair u u).sub continuous_const)).rexp.mul
      (continuous_const.mul cont_tr).rexp
  have hM : f M < y := (lt_div_iff₀ (exp_pos _)).mp hu
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hM)] with N hN
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mass_test _ x u) (exp_pos _).le) hN

lemma usc_sum {X G : Type} [TopologicalSpace X] {f : G → X → ℝ}
    (hf : ∀ j, UpperSemicontinuous (f j)) (s : Finset G) :
    UpperSemicontinuous fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const (X := X) (y := (0 : ℝ))).upperSemicontinuous
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma usc_tsum {X G : Type} [TopologicalSpace X] {f : G → X → ℝ}
    {s : Set X} {d : G → ℝ} (hf : ∀ j, UpperSemicontinuous (f j))
    (hd : Summable d) (hb : ∀ x ∈ s, ∀ i, 0 ≤ f i x ∧ f i x ≤ d i) :
    UpperSemicontinuousOn (fun x => ∑' j, f j x) s := by
  have hs : ∀ x ∈ s, Summable fun i => f i x :=
    fun x hx => Summable.of_nonneg_of_le (fun i => (hb x hx i).1)
      (fun i => (hb x hx i).2) hd
  intro x hx r hr
  let F := fun y => ∑' i, f i y
  let D := ∑' i, d i
  have hlt : D - (r - F x) < D := sub_lt_self _ (sub_pos.mpr hr)
  obtain ⟨t, ht⟩ := (hd.hasSum.eventually (lt_mem_nhds hlt)).exists
  change D - (r - F x) < ∑ i ∈ t, d i at ht
  let e := D - ∑ i ∈ t, d i
  have hne : (∑ i ∈ t, f i x) < r - e := by
    have hz : (∑ i ∈ t, f i x) ≤ F x :=
      (hs x hx).sum_le_tsum _ fun i _ => (hb x hx i).1
    unfold e
    linarith
  have hn := (usc_sum hf t) x (r-e) hne
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hyy
  have hdy := hd.sub (hs y hy)
  have hle := hdy.sum_le_tsum t (fun i _ => sub_nonneg.mpr (hb y hy i).2)
  rw [Finset.sum_sub_distrib, hd.tsum_sub (hs y hy)] at hle
  change (∑ i ∈ t, f i y) < r-e at hyy
  unfold e D at hyy
  linarith

variable {G : Type} [Nonempty I]

def decay (F : G → I → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Summable fun k => exp (-c * ‖F k‖)

def total (F : G → I → ℝ) (A : Matrix I I ℝ) := ∑' k, mass A (F k)

lemma total_sum [DecidableEq I] {F : G → I → ℝ} (hF : decay F)
    {A : Matrix I I ℝ} (hA : form A) :
    Summable fun k => mass A (F k) :=
  Summable.of_nonneg_of_le (fun _ => mass_pos _ _) (fun k => mass_bound hA (F k))
    ((hF _ (by positivity : 0 < 2 * π)).mul_left (exp (π * A.trace)))

lemma optimize {F : G → I → ℝ} (hF : decay F)
    {R : (I → ℝ) → (I → ℝ)} {A₀ : Matrix I I ℝ}
    (ha : form A₀) (hs : symmetricUnder R A₀) :
    ∃ A, feasible R A₀.trace A ∧
      ∀ B, feasible R A₀.trace B →
        total F B * exp (-8 * B.trace) ≤ total F A * exp (-8 * A.trace) := by
  classical
  let s := {M : I → I → ℝ | feasible R A₀.trace (Matrix.of M)}
  let d := fun k => exp (π * A₀.trace) * exp (-(2 * π) * ‖F k‖)
  have hd : Summable d := (hF _ (by positivity : 0 < 2 * π)).mul_left _
  have hb : ∀ M ∈ s, ∀ i, 0 ≤ pointScore (F i) M ∧ pointScore (F i) M ≤ d i := by
    intro M hM i
    unfold pointScore
    refine ⟨mul_nonneg (mass_pos _ _) (exp_pos _).le, ?_⟩
    have ht : exp (-8 * (Matrix.of M).trace) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (tr_nn hM.1)
    apply (mul_le_of_le_one_right (mass_pos _ _) ht).trans
    apply (mass_bound hM.1 (F i)).trans
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM.2.2 pi_pos.le)) (exp_pos _).le
  have hus := usc_tsum (fun i => upper_score (F i)) hd hb
  have hne : s.Nonempty := ⟨A₀, ha, hs, le_rfl⟩
  obtain ⟨M, hM, hmax⟩ := hus.exists_isMaxOn hne (compact_feasible _ _)
  refine ⟨Matrix.of M, hM, fun B hB => ?_⟩
  have hv := hmax (show (fun i j => B i j) ∈ s from hB)
  simp only [pointScore, tsum_mul_right] at hv
  exact hv

end Heat
end LazyCircle
end

/-!
The Regev–Stephens-Davidowitz square inequality and dyadic amplification.
The argument follows LeftToSolve notes #2590554 and #2590555.
The scalar lemmas below are adapted from the same contributor's Lean source in #2590690.
-/

namespace LazyCircle
open Real
noncomputable section

section Parity
variable {G : Type*} [AddCommGroup G]

private def parityClass (x : G) : Set G := {y | ∃ z, x - y = z + z}

private theorem sameParity (x y : G) :
    parityClass x = parityClass y ↔ ∃ z, x - y = z + z := by
  constructor
  · intro h
    have hy : y ∈ parityClass y := ⟨0, by abel⟩
    rw [← h] at hy
    exact hy
  · rintro ⟨z, hz⟩
    ext w
    change (∃ t, x - w = t + t) ↔ ∃ t, y - w = t + t
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t - z, ?_⟩
      rw [show y - w = (x - w) - (x - y) by abel, ht, hz]
      abel
    · rintro ⟨t, ht⟩
      refine ⟨z + t, ?_⟩
      rw [show x - w = (x - y) + (y - w) by abel, hz, ht]
      abel

private abbrev InParity (S : Set G) := {x : G // parityClass x = S}
private abbrev ParityPairs (G : Type*) [AddCommGroup G] :=
  Σ S : Set G, InParity S × InParity S

private def parityPair (p : G × G) : ParityPairs G :=
  ⟨parityClass (p.1 + p.2), ⟨p.1 + p.2, rfl⟩,
    ⟨p.1 - p.2, ((sameParity _ _).2 ⟨p.2, by abel⟩).symm⟩⟩

private def unpackPair (p : ParityPairs G) : G × G := (p.2.1.val, p.2.2.val)

private theorem unpackPair_injective : Function.Injective (unpackPair (G := G)) := by
  rintro ⟨_, ⟨x, rfl⟩, ⟨y, hy⟩⟩ ⟨_, ⟨u, rfl⟩, ⟨v, hv⟩⟩ h
  change (x, y) = (u, v) at h
  cases h
  rfl

private theorem parityPair_bijective [IsAddTorsionFree G] :
    Function.Bijective (parityPair (G := G)) := by
  constructor
  · rintro ⟨x, y⟩ ⟨u, v⟩ h
    have h' : (x + y, x - y) = (u + v, u - v) := congrArg unpackPair h
    obtain ⟨hp, hm⟩ := Prod.mk.inj h'
    have hx : x = u := by
      apply (nsmul_right_inj (show (2 : ℕ) ≠ 0 by decide)).mp
      rw [two_nsmul, two_nsmul, show x + x = (x + y) + (x - y) by abel, hp, hm]
      abel
    subst u
    exact Prod.ext rfl (add_left_cancel hp)
  · rintro ⟨S, ⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨z, hz⟩ := (sameParity u v).1 (hu.trans hv.symm)
    refine ⟨(v + z, z), unpackPair_injective ?_⟩
    change (v + z + z, v + z - z) = (u, v)
    rw [add_assoc, ← hz, add_sub_cancel_right, add_sub_cancel]

end Parity

private theorem cauchy_hasSum {ι : Type*} (f g : ι → ℝ) {a b c : ℝ}
    (hf : HasSum (fun i => f i * f i) a) (hg : HasSum (fun i => g i * g i) b)
    (hfg : HasSum (fun i => f i * g i) c) : c^2 ≤ a * b := by
  have ha : HasSum (fun i => f i ^ 2) a := by simpa only [sq] using hf
  have hb : HasSum (fun i => g i ^ 2) b := by simpa only [sq] using hg
  exact le_of_tendsto_of_tendsto' (hfg.pow 2) (Filter.Tendsto.mul ha hb)
    (fun s => Finset.sum_mul_sq_le_sq_mul_sq s f g)

private theorem hasSum_exp_mul {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun x => exp (f x))) (hg : Summable (fun x => exp (g x))) :
    HasSum (fun p : ι × ι => exp (f p.1) * exp (g p.2))
      ((∑' x, exp (f x)) * (∑' x, exp (g x))) :=
  hf.hasSum.mul hg.hasSum (hf.mul_of_nonneg hg (fun x => (exp_pos (f x)).le)
    (fun x => (exp_pos (g x)).le))

/-- The fourth-power tilt inequality for a Gaussian on a torsion-free group. -/
theorem tilt_square {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] (Q L : G → ℝ)
    (hQ : ∀ x y, Q (x+y) + Q (x-y) = 2 * (Q x + Q y))
    (hL : ∀ x y, L (x+y) = L x + L y)
    (hs : ∀ a b : ℝ, 0 < a → Summable (fun x : G => Real.exp (-a * Q x + b * L x))) :
    (∑' x : G, Real.exp (-Q x + L x))^4 ≤
      (∑' x : G, Real.exp (-Q x + 2 * L x)) * (∑' x : G, Real.exp (-Q x))^3 := by
  let F (b : ℝ) (x : G) := exp (-Q x + b * L x)
  let D (b : ℝ) (x : G) := exp (-(1/2) * Q x + b * L x)
  let Z (b : ℝ) := ∑' x, F b x
  let B (b : ℝ) (S : Set G) := ∑' x : InParity S, D b x
  have hF (b : ℝ) : Summable (F b) := by
    simpa only [F, neg_mul, one_mul] using hs 1 b one_pos
  have hD (b : ℝ) (S : Set G) : Summable (fun x : InParity S => D b x) :=
    (hs (1/2) b (by norm_num)).subtype _
  have hsub (x y : G) : L (x-y) = L x - L y := by
    rw [eq_sub_iff_add_eq, ← hL, sub_add_cancel]
  have split (b c : ℝ) : HasSum (fun S => B b S * B c S) (Z (b+c) * Z (b-c)) := by
    let f (p : ParityPairs G) := D b p.2.1 * D c p.2.2
    let e := Equiv.ofBijective (parityPair (G := G)) parityPair_bijective
    have he : f ∘ e = fun p : G × G => F (b+c) p.1 * F (b-c) p.2 := by
      funext p
      obtain ⟨x,y⟩ := p
      change D b (x+y) * D c (x-y) = F (b+c) x * F (b-c) y
      unfold D F
      rw [← exp_add, ← exp_add, hsub, hL]
      congr 1
      linarith only [hQ x y]
    have h : HasSum f (Z (b+c) * Z (b-c)) := by
      rw [← e.hasSum_iff, he]
      exact hasSum_exp_mul (hF (b+c)) (hF (b-c))
    refine h.sigma (fun S => ?_)
    exact hasSum_exp_mul (hD b S) (hD c S)
  have h := cauchy_hasSum (B 1) (B 0) (split 1 1) (split 0 0) (split 1 0)
  norm_num [Z, F] at h
  convert h using 1 <;> ring

theorem small_gain {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/4) :
    exp x + exp (-(4*x)) ≤ 2 := by
  have A := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_pos x).le
  have B := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*x)) (exp_pos (-(4*x))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at A
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at B
  have h₁ : exp x ≤ 1+2*x := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
    nlinarith
  have h₂ : exp (-(4*x)) ≤ 1-2*x := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+4*x by linarith)
    nlinarith
  linarith

theorem amplify (g : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ j : ℕ, g (j+1)^4 ≤ g j)
    (hg : ∀ j : ℕ, 2 - exp (-(8*a / ((4:ℝ)^j+b))) ≤ g j) :
    exp a ≤ g 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4*a+b) (show (1:ℝ) < 4 by norm_num)
  have step : ∀ j : ℕ, exp (a / (4:ℝ)^j) ≤ g j → exp a ≤ g 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      apply ih
      have e : a / (4:ℝ)^j = (4:ℕ) * (a / (4:ℝ)^(j+1)) := by
        rw [pow_succ, div_mul_eq_div_div]
        push_cast
        ring
      rw [e, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h 4).trans (hd j)
  apply step n
  refine le_trans ?_ (hg n)
  have ha' : a / (4:ℝ)^n ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4^n)]
    linarith
  have e : exp (-(8*a / ((4:ℝ)^n+b))) ≤ exp (-(4*(a / (4:ℝ)^n))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show b ≤ (4:ℝ)^n by linarith) ha]
  linarith [small_gain (by positivity) ha']

end
end LazyCircle

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

/-!
The inverse quadratic form is needed only on the supported points. On
this subgroup it satisfies the parallelogram law, and its exponential
moments of every order converge absolutely.
-/

def val (A : Matrix I I ℝ) (x : I → ℝ) := -log (mass A x)
def lin (u x : I → ℝ) := -(2 * π) * (u ⬝ᵥ x)
def held (A : Matrix I I ℝ) (x : I → ℝ) := ∃ v, A *ᵥ v = x

variable {A : Matrix I I ℝ}

lemma val_hit (hA : form A) (v : I → ℝ) :
    val A (A *ᵥ v) = π * qf A v := by
  rw [val, hit hA, log_exp]; ring

lemma mass_held (hA : form A) {x : I → ℝ} (h : held A x) :
    mass A x = exp (-val A x) := by
  obtain ⟨v, rfl⟩ := h
  rw [hit hA, val_hit hA, neg_mul]

lemma para (hA : form A) {x y : I → ℝ} (hx : held A x) (hy : held A y) :
    val A (x + y) + val A (x - y) = 2 * (val A x + val A y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← mulVec_add, ← mulVec_sub, val_hit hA, val_hit hA, val_hit hA, val_hit hA]
  simp only [qf, mulVec_add, add_dotProduct, dotProduct_add,
    mulVec_sub, sub_dotProduct, dotProduct_sub]
  ring

lemma shift_mass (hA : form A) {x : I → ℝ} (hx : held A x) (u : I → ℝ) :
    mass A (A *ᵥ u + x) = mass A (A *ᵥ u) * (mass A x * exp (lin u x)) := by
  obtain ⟨v,rfl⟩ := hx
  rw [← mulVec_add, hit hA, hit hA, hit hA, ← exp_add, ← exp_add]
  simp only [lin, qf, mulVec_add, add_dotProduct, dotProduct_add, hA.1 v u]
  congr 1
  ring

lemma translate_est (hA : form A) {x : I → ℝ} (hx : held A x) (u : I → ℝ)
    (a b : ℝ) (ha : 0 < a) :
    -a * val A x + b * lin u x ≤ -a / 2 * val A x + 2*b^2/a * π * qf A u := by
  obtain ⟨v, rfl⟩ := hx
  rw [val_hit hA, lin]
  have h := hA.2 (a • v + (2*b) • u)
  have hr : qf A (a • v + (2*b) • u) =
      a^2 * qf A v + 4*a*b * (u ⬝ᵥ (A *ᵥ v)) + 4*b^2 * qf A u := by
    simp only [qf, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hA.1 v u]
    ring
  rw [hr] at h
  field_simp
  linarith only [h]

variable {G : Type} [AddCommGroup G] {F : G →+ (I → ℝ)}

def tilted (A : Matrix I I ℝ) (u x : I → ℝ) := mass A x * exp (lin u x)
def moment (F : G →+ (I → ℝ)) (A : Matrix I I ℝ) (u : I → ℝ) :=
  ∑' k, tilted A u (F k)

variable [Nonempty I]

lemma sums_all (hF : decay F) (hA : form A) (hx : ∀ k, held A (F k)) (u : I → ℝ)
    (a b : ℝ) (ha : 0 < a) :
    Summable fun k => exp (-a * val A (F k) + b * lin u (F k)) := by
  classical
  let c := a / 2 * (π * A.trace) + 2*b^2/a * π * qf A u
  apply Summable.of_nonneg_of_le (fun k => (exp_pos _).le) _
    ((hF (a * π) (by positivity)).mul_left (exp c))
  intro k
  apply (exp_le_exp.mpr (translate_est hA (hx k) u a b ha)).trans
  rw [← exp_add, exp_le_exp]
  have h := mass_bound hA (F k)
  rw [mass_held hA (hx k), ← exp_add, exp_le_exp] at h
  unfold c
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

lemma moment_sum (hF : decay F) (hA : form A) (hx : ∀ k, held A (F k)) (u : I → ℝ) :
    HasSum (fun k => tilted A u (F k)) (moment F A u) := by
  have h : Summable fun k => tilted A u (F k) := by
    have he : (fun k => tilted A u (F k)) =
        (fun k => exp (-(1 : ℝ) * val A (F k) + 1 * lin u (F k))) := by
      funext k
      rw [tilted, mass_held hA (hx k), ← exp_add, neg_one_mul, one_mul]
    rw [he]
    exact sums_all hF hA hx u 1 1 one_pos
  exact h.hasSum

lemma moment_square [IsAddTorsionFree G] (hF : decay F) (hA : form A)
    (hx : ∀ k, held A (F k)) (u : I → ℝ) :
    moment F A u ^ 4 ≤ moment F A (2 • u) * total F A ^ 3 := by
  have hq : ∀ k l, val A (F (k+l)) + val A (F (k-l)) =
      2 * (val A (F k) + val A (F l)) := by
    intro k l
    rw [map_add, map_sub]
    exact para hA (hx k) (hx l)
  have hl : ∀ k l, lin u (F (k+l)) = lin u (F k) + lin u (F l) := by
    intro k l; simp only [map_add, lin, dotProduct_add, mul_add]
  have h := tilt_square (fun k => val A (F k)) (fun k => lin u (F k)) hq hl
    (sums_all hF hA hx u)
  have ht (k : G) : exp (-val A (F k)) = mass A (F k) := (mass_held hA (hx k)).symm
  have hd (k : G) : lin (2 • u) (F k) = 2 * lin u (F k) := by
    simp only [two_smul, lin, add_dotProduct]
    ring
  simp only [exp_add, ht] at h
  simpa only [moment, tilted, total, hd] using h

end Heat
end LazyCircle
end

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

/-!
A rank-one perturbation would break cyclic symmetry. Average its matrix
over the orbit. For the exponent this averages the losses at a fixed
variational test vector, so no operator-convexity result is required.
-/

def av (n : ℕ) (f : ℕ → ℝ) := (n : ℝ)⁻¹ * ∑ i ∈ range n, f i

variable {n : ℕ}

lemma av_const (hn : 0 < n) (c : ℝ) : av n (fun _ => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [av, inv_mul_cancel_left₀ hn']

lemma av_le {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) : av n f ≤ av n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma av_add (n : ℕ) (f g : ℕ → ℝ) :
    av n (fun i => f i + g i) = av n f + av n g := by
  rw [av, av, av, Finset.sum_add_distrib, mul_add]

lemma av_sub (n : ℕ) (f g : ℕ → ℝ) :
    av n (fun i => f i - g i) = av n f - av n g := by
  rw [av, av, av, Finset.sum_sub_distrib, mul_sub]

lemma av_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    av n (fun i => c * f i) = c * av n f := by
  rw [av, av, ← Finset.mul_sum]
  ring

lemma av_congr {f g : ℕ → ℝ} (h : ∀ i, f i = g i) : av n f = av n g :=
  congrArg (av n) (funext h)

lemma av_shift (f : ℕ → ℝ) (h : f n = f 0) :
    av n (fun i => f (i + 1)) = av n f := by
  have e := Finset.sum_range_sub f n
  rw [sum_sub_distrib, h, sub_self, sub_eq_zero] at e
  exact congrArg (fun t => (n : ℝ)⁻¹ * t) e

variable {A : Matrix I I ℝ} {R : (I → ℝ) ≃ (I → ℝ)}

def orth (R : (I → ℝ) ≃ (I → ℝ)) := ∀ u v, R u ⬝ᵥ R v = u ⬝ᵥ v

lemma acts (ho : orth R) (hs : symmetricUnder R A) (u : I → ℝ) :
    A *ᵥ R u = R (A *ᵥ u) := by
  classical
  have eq : ∀ z, z ⬝ᵥ (A *ᵥ R u) = z ⬝ᵥ R (A *ᵥ u) := by
    intro z
    obtain ⟨v, rfl⟩ := R.surjective z
    rw [ho, hs]
  ext i
  simpa [single_dotProduct] using eq (Pi.single i 1)

lemma orbit_qf (hs : symmetricUnder R A) (u : I → ℝ) (i : ℕ) :
    qf A (R^[i] u) = qf A u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hs _ _).trans ih

lemma orbit_sq (ho : orth R) (hs : symmetricUnder R A) (u : I → ℝ) (i : ℕ) :
    sq (A *ᵥ R^[i] u) = sq (A *ᵥ u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', acts ho hs]
    exact (ho _ _).trans ih

def shrink (A : Matrix I I ℝ) (R : (I → ℝ) ≃ (I → ℝ)) (n : ℕ) (u : I → ℝ) :=
  A - (π / (1 + π * qf A u) * (n : ℝ)⁻¹) •
    ∑ i ∈ range n, vecMulVec (A *ᵥ R^[i] u) (A *ᵥ R^[i] u)

lemma outer_pair (x y z : I → ℝ) :
    x ⬝ᵥ (vecMulVec z z *ᵥ y) = (x ⬝ᵥ z) * (y ⬝ᵥ z) := by
  have H : vecMulVec z z *ᵥ y = (z ⬝ᵥ y) • z := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm _ (z i), Finset.mul_sum]
    simp only [mul_assoc]
  rw [H, dotProduct_smul, smul_eq_mul, dotProduct_comm z y, mul_comm]

lemma shrink_pair (A : Matrix I I ℝ) (R : (I → ℝ) ≃ (I → ℝ)) (n : ℕ) (u x y : I → ℝ) :
    x ⬝ᵥ (shrink A R n u *ᵥ y) = x ⬝ᵥ (A *ᵥ y) -
      π / (1 + π * qf A u) * av n (fun i => (x ⬝ᵥ (A *ᵥ R^[i] u)) * (y ⬝ᵥ (A *ᵥ R^[i] u))) := by
  simp only [shrink, av, sub_mulVec, smul_mulVec, sum_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_sum, outer_pair, mul_assoc]

lemma shrink_trace (ho : orth R) (hs : symmetricUnder R A) (hn : 0 < n) (u : I → ℝ) :
    (shrink A R n u).trace = A.trace - π * sq (A *ᵥ u) / (1 + π * qf A u) := by
  simp only [shrink, trace_sub, trace_smul, trace_sum, trace_vecMulVec, smul_eq_mul]
  have ht : av n (fun i => sq (A *ᵥ R^[i] u)) = sq (A *ᵥ u) :=
    (av_congr (orbit_sq ho hs u)).trans (av_const hn _)
  unfold av sq at ht
  rw [mul_assoc, ht]
  unfold sq
  ring

lemma shrink_invariant (hs : symmetricUnder R A) (hp : ∀ x, R^[n] x = x) (u : I → ℝ) :
    symmetricUnder R (shrink A R n u) := by
  intro v w
  rw [shrink_pair, shrink_pair, hs]
  let f := fun i : ℕ => (R v ⬝ᵥ (A *ᵥ R^[i] u)) * (R w ⬝ᵥ (A *ᵥ R^[i] u))
  have he : f n = f 0 := by simp [f, hp]
  congr 2
  apply (av_shift f he).symm.trans
  apply av_congr
  intro i
  simp only [f, Function.iterate_succ_apply']
  rw [hs, hs]

def loss (n : ℕ) (R : (I → ℝ) ≃ (I → ℝ)) (u x : I → ℝ) :=
  av n (fun i => (π * (R^[i] u ⬝ᵥ x)) ^ 2)

/-- Completion of a square at a translated test vector. -/
lemma rank_test (ha : form A) (u x v : I → ℝ) (hx : 0 < mass A x) :
    log (mass A x) - (π * (u ⬝ᵥ x)) ^ 2 ≤
      π * (qf A v - π / (1 + π * qf A u) * (v ⬝ᵥ (A *ᵥ u)) ^ 2 - 2 * (v ⬝ᵥ x)) := by
  let c := π / (1 + π * qf A u)
  let t := c * (v ⬝ᵥ (A *ᵥ u))
  have e : c * (1 + π * qf A u) = π :=
    div_mul_cancel₀ _ (by have := ha.2 u; positivity)
  have h := (Real.log_le_iff_le_exp hx).mpr (mass_test A x (v - t • u))
  rw [expansion ha] at h
  have hq : qf A (t • u) = t ^ 2 * qf A u := by
    simp only [qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hq, mulVec_smul, dotProduct_smul, smul_eq_mul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul] at h
  have ht : t ^ 2 * (1 + π * qf A u) = π * c * (v ⬝ᵥ (A *ᵥ u)) ^ 2 := by
    calc
      _ = (c * (1 + π * qf A u)) * c * (v ⬝ᵥ (A *ᵥ u)) ^ 2 := by unfold t; ring
      _ = _ := by rw [e]
  change _ ≤ π * (qf A v - c * (v ⬝ᵥ (A *ᵥ u)) ^ 2 - 2 * (v ⬝ᵥ x))
  have hsq := sq_nonneg (t - π * (u ⬝ᵥ x))
  unfold t at h ht hsq
  linarith only [h, ht, hsq]

lemma orbit_test (ha : form A) (hs : symmetricUnder R A) (hn : 0 < n)
    (u x v : I → ℝ) (hx : 0 < mass A x) :
    log (mass A x) - loss n R u x ≤
      π * (qf (shrink A R n u) v - 2 * (v ⬝ᵥ x)) := by
  have h := av_le (n := n) (fun i => rank_test ha (R^[i] u) x v hx)
  simp only [orbit_qf hs, av_sub, av_mul, av_const hn] at h
  rw [qf, shrink_pair]
  simpa only [loss, qf, pow_two] using h

lemma mass_shrink (ha : form A) (hs : symmetricUnder R A) (hn : 0 < n)
    (u x : I → ℝ) : mass A x * exp (-loss n R u x) ≤ mass (shrink A R n u) x := by
  rcases (mass_pos A x).eq_or_lt with hz | hx
  · rw [← hz, zero_mul]; exact mass_pos _ _
  refine le_ciInf fun v => ?_
  have h := exp_le_exp.mpr (orbit_test ha hs hn u x v hx)
  rwa [sub_eq_add_neg, exp_add, exp_log hx] at h

lemma shrink_form (ha : form A) (hs : symmetricUnder R A) (hn : 0 < n)
    (u : I → ℝ) : form (shrink A R n u) := by
  constructor
  · intro x y
    rw [shrink_pair, shrink_pair, ha.1 x y]
    congr 2
    exact av_congr fun i => mul_comm _ _
  · intro v
    have h0 : mass A 0 = 1 := by simpa [qf] using hit ha 0
    have h := orbit_test ha hs hn u 0 v (by rw [h0]; exact one_pos)
    simp only [h0, log_one, loss, dotProduct_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, av_const hn, sub_zero] at h
    exact nonneg_of_mul_nonneg_right h pi_pos

end Heat
end LazyCircle
end

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

/-!
At the maximizer an orbit perturbation tests all the exponential moments
needed in dyadic amplification. We take the average *before* using the
elementary bound exp(-t) ≥ 1-t.
-/

variable {A : Matrix I I ℝ} {R : Equiv.Perm (I → ℝ)} {n : ℕ}
  {G : Type} [AddCommGroup G] {F : G →+ (I → ℝ)} {P : Equiv.Perm G}

def mid (A : Matrix I I ℝ) (v x : I → ℝ) := (1/2 : ℝ) * (tilted A v x + tilted A (-v) x)

lemma mid_cost (A : Matrix I I ℝ) (v x : I → ℝ) :
    mass A x * (1 + (π * (v ⬝ᵥ x))^2) ≤ mid A v x := by
  have hs (z : ℝ) : 1 + z^2 ≤ (1/2 : ℝ) * (exp (-(2*z)) + exp (2*z)) := by
    by_cases h : 0 ≤ 2*z
    · nlinarith [Real.quadratic_le_exp_of_nonneg h, Real.add_one_le_exp (-(2*z))]
    · nlinarith [Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr (le_of_not_ge h)),
        Real.add_one_le_exp (2*z)]
  apply (mul_le_mul_of_nonneg_left (hs _) (mass_pos A x)).trans
  unfold mid tilted lin
  rw [neg_dotProduct]
  have he : -(2 * π) * (v ⬝ᵥ x) = -(2 * (π * (v ⬝ᵥ x))) := by ring
  rw [mul_neg, he, neg_neg]
  exact le_of_eq (by ring)

lemma point_gain (ha : form A) (hs : symmetricUnder R A) (hn : 0 < n) (u x : I → ℝ) :
    2 * mass A x ≤ av n (fun i => mid A (R^[i] u) x) + mass (shrink A R n u) x := by
  have hs1 := av_le (n := n) (fun i => mid_cost A (R^[i] u) x)
  rw [av_mul, av_add, av_const hn] at hs1
  have hs2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-loss n R u x)) (mass_pos A x)
  have hs3 := mass_shrink ha hs hn u x
  unfold loss at hs2 hs3
  linarith only [hs1, hs2, hs3]

lemma mass_neg (ha : form A) {x : I → ℝ} (hx : held A x) : mass A (-x) = mass A x := by
  obtain ⟨v,rfl⟩ := hx
  rw [← mulVec_neg, hit ha, hit ha]
  simp only [qf, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

lemma mass_rot (ha : form A) (ho : orth R) (hs : symmetricUnder R A)
    {x : I → ℝ} (hx : held A x) : mass A (R x) = mass A x := by
  obtain ⟨v,rfl⟩ := hx
  rw [← acts ho hs, hit ha, hit ha, qf, hs, qf]

lemma moment_neg (ha : form A) (hx : ∀ k, held A (F k)) (u : I → ℝ) :
    moment F A (-u) = moment F A u := by
  unfold moment
  rw [← (Equiv.neg G).tsum_eq (fun k => tilted A (-u) (F k))]
  apply tsum_congr
  intro k
  change tilted A (-u) (F (-k)) = _
  rw [map_neg, tilted, tilted, mass_neg ha (hx k)]
  simp only [lin, neg_dotProduct, dotProduct_neg, neg_neg]

lemma moment_rot (ha : form A) (hx : ∀ k, held A (F k)) (ho : orth R)
    (hs : symmetricUnder R A) (hr : ∀ k, F (P k) = R (F k)) (u : I → ℝ) :
    moment F A (R u) = moment F A u := by
  unfold moment
  rw [← P.tsum_eq (fun k => tilted A (R u) (F k))]
  apply tsum_congr
  intro k
  rw [hr, tilted, tilted, mass_rot ha ho hs (hx k), lin, ho, lin]

variable [Nonempty I]

lemma mid_sum (hF : decay F) (ha : form A) (hx : ∀ k, held A (F k)) (u : I → ℝ) :
    HasSum (fun k => mid A u (F k)) (moment F A u) := by
  have h := ((moment_sum hF ha hx u).add (moment_sum hF ha hx (-u))).mul_left (1/2 : ℝ)
  rw [moment_neg ha hx, show (1/2 : ℝ) * (moment F A u + moment F A u) =
    moment F A u by ring] at h
  exact h

omit [AddCommGroup G] in
lemma av_hasSum {f : ℕ → G → ℝ} {c : ℝ} (hn : 0 < n)
    (h : ∀ i, HasSum (f i) c) : HasSum (fun k => av n (fun i => f i k)) c := by
  have ha := (hasSum_sum (s := range n) (f := f) (a := fun _ => c)
    (fun i _ => h i)).mul_left (n : ℝ)⁻¹
  exact (av_const hn c) ▸ ha

lemma sum_gain (hF : decay F) (ha : form A) (hx : ∀ k, held A (F k))
    (ho : orth R) (hs : symmetricUnder R A) (hr : ∀ k, F (P k) = R (F k)) (hn : 0 < n)
    (u : I → ℝ) :
    2 * total F A ≤ moment F A u + total F (shrink A R n u) := by
  classical
  have hs1 : ∀ i : ℕ, moment F A (R^[i] u) = moment F A u := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (moment_rot ha hx ho hs hr _).trans ih
  have hs2 : HasSum (fun k => av n (fun i => mid A (R^[i] u) (F k))) (moment F A u) := by
    refine av_hasSum hn (f := fun i k => mid A (R^[i] u) (F k)) fun i => ?_
    rw [← hs1 i]
    exact mid_sum hF ha hx _
  exact hasSum_le (fun k => point_gain ha hs hn u (F k))
    ((total_sum hF ha).hasSum.mul_left 2)
    (hs2.add (total_sum hF (shrink_form ha hs hn u)).hasSum)

end Heat
end LazyCircle
end

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

variable {A : Matrix I I ℝ} {R : Equiv.Perm (I → ℝ)} {n : ℕ}
  {G : Type} [AddCommGroup G] {F : G →+ (I → ℝ)} {P : Equiv.Perm G}

def rate (A : Matrix I I ℝ) (u : I → ℝ) :=
  8 * (π * sq (A *ᵥ u)) / (1 + π * qf A u)

lemma rate_rescale (hA : form A) (u : I → ℝ) (j : ℕ) :
    rate A (((2 : ℝ)^j)⁻¹ • u) =
      8 * (π * sq (A *ᵥ u)) / ((4 : ℝ)^j + π * qf A u) := by
  have hs (r : ℝ) : sq (A *ᵥ (r • u)) = r^2 * sq (A *ᵥ u) := by
    simp only [sq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hq (r : ℝ) : qf A (r • u) = r^2 * qf A u := by
    simp only [qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hp := hA.2 u
  have he : (4 : ℝ)^j = ((2 : ℝ)^j)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [rate, hs, hq, he, inv_pow]
  field_simp

def competitive (F : G →+ (I → ℝ)) (A : Matrix I I ℝ) (R : Equiv.Perm (I → ℝ)) (n : ℕ) :=
  ∀ u, total F (shrink A R n u) ≤ total F A * exp (-rate A u)

variable [Nonempty I] [IsAddTorsionFree G]

lemma strong_moment (hF : decay F) (ha : form A) (hx : ∀ k, held A (F k))
    (ho : orth R) (hs : symmetricUnder R A) (hr : ∀ k, F (P k) = R (F k)) (hn : 0 < n)
    (hz : 0 < total F A) (hopt : competitive F A R n) (u : I → ℝ) :
    exp (π * sq (A *ᵥ u)) * total F A ≤ moment F A u := by
  let v := fun j : ℕ => ((2 : ℝ)^j)⁻¹ • u
  let g := fun j => moment F A (v j) / total F A
  have hd : ∀ j : ℕ, g (j+1) ^ 4 ≤ g j := by
    intro j
    have e : 2 • v (j+1) = v j := by
      unfold v
      rw [two_smul, ← add_smul]
      have hc : ((2 : ℝ)^(j+1))⁻¹ + ((2 : ℝ)^(j+1))⁻¹ = ((2 : ℝ)^j)⁻¹ := by
        rw [pow_succ]; field_simp; ring
      rw [hc]
    have he := moment_square hF ha hx (v (j+1))
    rw [e] at he
    unfold g
    rw [div_pow, div_le_div_iff₀ (by positivity) hz]
    convert mul_le_mul_of_nonneg_right he hz.le using 1
    ring
  have hg : ∀ j : ℕ, 2 - exp (-(8 * (π * sq (A *ᵥ u)) /
      ((4:ℝ)^j + π * qf A u))) ≤ g j := by
    intro j
    unfold g v
    rw [← rate_rescale ha, le_div_iff₀ hz]
    have he := sum_gain hF ha hx ho hs hr hn (v j)
    have he' := hopt (v j)
    unfold v at he he'
    linarith only [he, he']
  have h := amplify g (π * sq (A *ᵥ u)) (π * qf A u)
    (mul_nonneg pi_pos.le (sq_pos _)) (mul_nonneg pi_pos.le (ha.2 _)) hd hg
  simpa only [g, v, pow_zero, inv_one, one_smul, le_div_iff₀ hz] using h

omit [IsAddTorsionFree G] in
lemma period_sum (hF : decay F) (ha : form A) (hx : ∀ k, held A (F k)) (v : I → ℝ) :
    HasSum (fun k => mass A (A *ᵥ v + F k)) (mass A (A *ᵥ v) * moment F A v) := by
  have he : (fun k => mass A (A *ᵥ v + F k)) =
      (fun k => mass A (A *ᵥ v) * tilted A v (F k)) := by
    funext k
    exact shift_mass ha (hx k) v
  rw [he]
  exact (moment_sum hF ha hx v).mul_left _

/-- A finite strict witness avoids interchanging the infinite integral
and the series when we later unfold the period on the unit cube. -/
lemma cover (hF : decay F) (ha : form A) (hx : ∀ k, held A (F k))
    (ho : orth R) (hs : symmetricUnder R A) (hr : ∀ k, F (P k) = R (F k)) (hn : 0 < n)
    (hz : 1 < total F A) (hopt : competitive F A R n) {y : I → ℝ} (hy : held A y) :
    ∃ s : Finset G, 1 < ∑ k ∈ s, exp (-π * sq (y + F k)) := by
  obtain ⟨u,rfl⟩ := hy
  let T := mass A (A *ᵥ u) * moment F A u
  have hz' : 0 < total F A := one_pos.trans hz
  have hm (v : I → ℝ) := strong_moment hF ha hx ho hs hr hn hz' hopt v
  have ht : 0 < T := by
    have hpos : 0 < moment F A u := (mul_pos (exp_pos _) hz').trans_le (hm u)
    unfold T
    rw [hit ha]
    positivity
  have hp : HasSum (fun k => mass A (A *ᵥ u + F k)) T := period_sum hF ha hx u
  have hb (k : G) : mass A (A *ᵥ u + F k) * total F A ≤
      T * exp (-π * sq (A *ᵥ u + F k)) := by
    obtain ⟨w,hw⟩ := hx k
    have he : A *ᵥ (u + w) = A *ᵥ u + F k := by rw [mulVec_add, hw]
    have hT : T = mass A (A *ᵥ (u + w)) * moment F A (u + w) := by
      have hv := (Equiv.addLeft k).hasSum_iff.mpr hp
      apply HasSum.unique _ (period_sum hF ha hx (u+w))
      rw [he]
      simpa only [Function.comp_def, Equiv.coe_addLeft, map_add, add_assoc] using hv
    rw [← he, hT]
    have ht' := mul_le_mul_of_nonneg_left (hm (u+w)) (mass_pos A (A *ᵥ (u+w)))
    apply le_of_mul_le_mul_right _ (exp_pos (π * sq (A *ᵥ (u+w))))
    rw [mul_assoc _ (exp _) (exp _), ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
    convert ht' using 1
    ring
  have hgt : T < T * total F A := lt_mul_of_one_lt_right ht hz
  obtain ⟨s, he⟩ := ((hp.mul_right (total F A)).eventually (lt_mem_nhds hgt)).exists
  change T < ∑ k ∈ s, mass A (A *ᵥ u + F k) * total F A at he
  have h := he.trans_le (sum_le_sum (s := s) (fun k _ => hb k))
  rw [← mul_sum] at h
  refine ⟨s, ?_⟩
  exact lt_of_mul_lt_mul_left (by rwa [mul_one]) ht.le

end Heat
end LazyCircle
end

noncomputable section
open Matrix Finset Real
open scoped BigOperators
namespace LazyCircle
namespace Heat

variable {I : Type} [Fintype I]

/-!
Pass to the actual support only after optimization. It is an additive
subgroup, and every competing sum over this subgroup is bounded by the
sum over the original lattice. This avoids having to identify the range
of the optimizer with the span of any prescribed rational subspace.
-/

variable {A : Matrix I I ℝ} {R : Equiv.Perm (I → ℝ)} {n : ℕ}
  {G : Type} [AddCommGroup G] {F : G →+ (I → ℝ)} {P : Equiv.Perm G}

def base (F : G →+ (I → ℝ)) (A : Matrix I I ℝ) : AddSubgroup G :=
  AddSubgroup.comap F (LinearMap.range A.mulVecLin).toAddSubgroup

def part (F : G →+ (I → ℝ)) (A : Matrix I I ℝ) : base F A →+ (I → ℝ) :=
  F.comp (base F A).subtype

lemma total_part (F : G →+ (I → ℝ)) (A : Matrix I I ℝ) :
    total (part F A) A = total F A := by
  classical
  apply tsum_subtype_eq_of_support_subset (f := fun k => mass A (F k))
    (s := (base F A : Set G))
  intro k hk
  by_contra hn
  exact hk (out (F k) hn)

lemma held_iff (ho : orth R) (hs : symmetricUnder R A) (x : I → ℝ) :
    held A x ↔ held A (R x) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨R u, acts ho hs u⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := R.surjective v
    rw [acts ho hs] at hv
    exact ⟨u, R.injective hv⟩

def basePerm (ho : orth R) (hs : symmetricUnder R A) (hr : ∀ k, F (P k) = R (F k)) :
    Equiv.Perm (base F A) :=
  Equiv.subtypeEquiv P (fun k => by
    change held A (F k) ↔ held A (F (P k))
    rw [hr]
    exact held_iff ho hs _)

lemma competitor {b : ℝ} (ho : orth R) (hn : 0 < n) (hp : ∀ x, R^[n] x = x)
    (ha : feasible R b A)
    (hbest : ∀ B, feasible R b B →
      total F B * exp (-8 * B.trace) ≤ total F A * exp (-8 * A.trace)) :
    competitive F A R n := by
  intro u
  obtain ⟨ha, hs, ht⟩ := ha
  have hq := ha.2 u
  have hn' : 0 ≤ π * sq (A *ᵥ u) / (1 + π * qf A u) :=
    div_nonneg (mul_nonneg pi_pos.le (sq_pos _)) (by positivity)
  have he := hbest (shrink A R n u)
    ⟨shrink_form ha hs hn u, shrink_invariant hs hp u, by
      rw [shrink_trace ho hs hn]; exact (sub_le_self _ hn').trans ht⟩
  apply le_of_mul_le_mul_right _ (exp_pos (-8 * (shrink A R n u).trace))
  rw [mul_assoc (total F A), ← exp_add, shrink_trace ho hs hn]
  have hh : -rate A u + -8 * (A.trace - π * sq (A *ᵥ u) / (1 + π * qf A u)) =
      -8 * A.trace := by unfold rate; ring
  rw [hh]
  rwa [shrink_trace ho hs hn] at he

variable [Nonempty I]

lemma competitor_part (hF : decay F) (ha : form A) (hs : symmetricUnder R A)
    (hn : 0 < n) (hcomp : competitive F A R n) : competitive (part F A) A R n := by
  classical
  intro u
  rw [total_part]
  apply le_trans _ (hcomp u)
  exact Summable.tsum_subtype_le (f := fun k => mass (shrink A R n u) (F k))
    (base F A : Set G) (fun k => mass_pos _ _) (total_sum hF (shrink_form ha hs hn u))

theorem period_witness [IsAddTorsionFree G] (hF : decay F)
    (ho : orth R) (hr : ∀ k, F (P k) = R (F k))
    (hn : 0 < n) (hp : ∀ x, R^[n] x = x)
    (hlarge : ∃ A : Matrix I I ℝ, form A ∧ symmetricUnder R A ∧
      1 < total F A * exp (-8 * A.trace)) :
    ∃ A : Matrix I I ℝ, symmetricUnder R A ∧ ∀ y, held A y →
      ∃ s : Finset G, (∀ k ∈ s, held A (F k)) ∧
        1 < ∑ k ∈ s, exp (-π * sq (y + F k)) := by
  classical
  obtain ⟨A₀, hform, hsym, h0⟩ := hlarge
  obtain ⟨A, hA, hmax⟩ := optimize (F := F) (R := R) hF hform hsym
  have ha := hA.1
  have hs := hA.2.1
  have hcomp := competitor_part hF ha hs hn (competitor ho hn hp hA hmax)
  have hd : decay (part F A) := fun c hc => (hF c hc).subtype (fun x => x ∈ base F A)
  have hx : ∀ k, held A (part F A k) := fun k => k.property
  have hpr : ∀ k, part F A (basePerm ho hs hr k) = R (part F A k) :=
    fun k => hr k
  have hz : 1 < total (part F A) A := by
    rw [total_part]
    have h := h0.trans_le (hmax A₀ ⟨hform, hsym, le_rfl⟩)
    apply h.trans_le
    have ht : 0 ≤ total F A := tsum_nonneg (fun _ => mass_pos _ _)
    exact mul_le_of_le_one_right ht
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (tr_nn ha)))
  refine ⟨A, hs, ?_⟩
  intro y hy
  obtain ⟨s, he⟩ := cover hd ha hx ho hs hpr hn hz hcomp hy
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro k hk
    obtain ⟨z,_,rfl⟩ := mem_image.mp hk
    exact hx z
  · rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
    exact he

end Heat
end LazyCircle
end

/-!
A violation of the finite counting bound produces a positive definite witness
whose Gaussian sum exceeds the trace penalty. This uses the scalar covariance
from desk note #2590555.
-/

namespace LazyCircle
noncomputable section
open Matrix Real

private def testMatrix (m : ℕ) : Matrix (Idx m) (Idx m) ℝ := (1/100 : ℝ) • 1

variable {m : ℕ}

private theorem test_form (m : ℕ) : Heat.form (testMatrix m) := by
  constructor
  · intro x y
    rw [testMatrix, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, dotProduct_smul,
      dotProduct_smul, dotProduct_comm]
  · intro x
    rw [Heat.qf, testMatrix, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (Heat.sq_pos x)

private theorem test_trace (m : ℕ) : (testMatrix m).trace = (m : ℝ) / 50 := by
  simp [testMatrix, Matrix.trace_smul, Matrix.trace_one, Idx]
  ring

private theorem test_mass (x : Idx m → ℝ) :
    Heat.mass (testMatrix m) x = exp (-π * (100 * Heat.sq x)) := by
  have hx : testMatrix m *ᵥ ((100 : ℝ) • x) = x := by
    rw [testMatrix, smul_mulVec, one_mulVec, smul_smul]
    norm_num
  have h := Heat.hit (test_form m) ((100 : ℝ) • x)
  rw [Heat.qf, hx, smul_dotProduct, smul_eq_mul] at h
  exact h

private theorem short_mass (v : Fin m → ℝ) (k : IZ m) (h : short v k.1 k.2) :
    exp (-4 * (m : ℝ) / 50) ≤ Heat.mass (testMatrix m) (embed v k) := by
  have hx : Heat.sq (embed v k) ≤ (m : ℝ) / 5000 := by
    rw [Heat.sq_eq, Fintype.sum_sum_type]
    exact h
  rw [test_mass, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) m)]

theorem witness {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (h : ¬ sparse v) :
    ∃ A : Matrix (Idx m) (Idx m) ℝ, Heat.form A ∧ Heat.symmetricUnder (rot hm) A ∧
      1 < Heat.total (embed v) A * Real.exp (-8 * A.trace) := by
  let : Nonempty (Idx m) := ⟨Sum.inl ⟨0,hm⟩⟩
  refine ⟨testMatrix m, test_form m, ?_, ?_⟩
  · intro x y
    rw [testMatrix, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_smul, rot_dot]
  unfold sparse at h
  push Not at h
  obtain ⟨s, hs, hc⟩ := h
  have hsum := Heat.total_sum (F := embed v) (embed_decay v) (test_form m)
  have htot : exp ((m : ℝ) / 4) * exp (-4 * (m : ℝ) / 50) <
      Heat.total (embed v) (testMatrix m) := by
    calc
      _ < (s.card : ℝ) * exp (-4 * (m : ℝ) / 50) :=
        mul_lt_mul_of_pos_right hc (exp_pos _)
      _ = ∑ _k ∈ s, exp (-4 * (m : ℝ) / 50) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ s, Heat.mass (testMatrix m) (embed v k) :=
        Finset.sum_le_sum fun k hk => short_mass v k (hs k hk)
      _ ≤ _ := hsum.sum_le_tsum s fun k _ => Heat.mass_pos _ _
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right htot (exp_pos _))
  rw [test_trace, ← exp_add, ← exp_add, Real.one_le_exp_iff]
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end
end LazyCircle

/-!
# Integral of the Gaussian after a matrix substitution
-/

namespace LazyCircle.Period

open Matrix MeasureTheory
noncomputable section

variable {I : Type} [Fintype I]

def gaussian (y : I → ℝ) : ℝ :=
  Real.exp (-Real.pi * ∑ i, y i ^ 2)

theorem gaussian_cont : Continuous (gaussian (I := I)) := by
  unfold gaussian
  fun_prop

theorem gaussian_integral : (∫ y : I → ℝ, gaussian y) = 1 := by
  simp only [gaussian, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : I) (x : ℝ) => Real.exp (-Real.pi * x ^ 2))]
  simp only [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one, Finset.prod_const_one]

variable [DecidableEq I]

theorem matrix_integral (M : Matrix I I ℝ) (hM : M.det ≠ 0) :
    (∫ y : I → ℝ, gaussian (M *ᵥ y)) = |M.det|⁻¹ := by
  let L := Matrix.toLin' M
  have hdet : LinearMap.det L = M.det := by simp [L, LinearMap.det_toLin']
  have hL : Continuous L := L.continuous_of_finiteDimensional
  change (∫ y : I → ℝ, gaussian (L y)) = _
  rw [← integral_map hL.measurable.aemeasurable gaussian_cont.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hdet ▸ hM : LinearMap.det L ≠ 0),
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), gaussian_integral, hdet]
  simp

theorem matrix_integrable (M : Matrix I I ℝ) (hM : M.det ≠ 0) :
    Integrable (fun y : I → ℝ => gaussian (M *ᵥ y)) := by
  by_contra h
  have hz := integral_undef h
  rw [matrix_integral M hM] at hz
  exact (inv_ne_zero (abs_ne_zero.mpr hM)) hz

end
end LazyCircle.Period

/-!
# Finite sums on the unit cube and its translates

The compact closed cube gives one finite family witnessing a uniform lower
bound. Integrate that family on the half-open cube. Disjointness there
allows us to bound the integral by the integral over all of space.
-/

namespace LazyCircle.Period

open Set MeasureTheory

noncomputable section

variable {I : Type} [Fintype I]

theorem uniform_sum {X A : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (f : A → X → ℝ) (hf : ∀ a, Continuous (f a))
    (hpos : ∀ a x, 0 ≤ f a x) (c : ℝ)
    (h : ∀ x : X, ∃ s : Finset A, c < ∑ a ∈ s, f a x) :
    ∃ (s : Finset A) (d : ℝ), c < d ∧ ∀ x ∈ K, d ≤ ∑ a ∈ s, f a x := by
  classical
  let g (s : Finset A) (x : X) := ∑ a ∈ s, f a x
  have hg (s : Finset A) : Continuous (g s) :=
    continuous_finsetSum _ (fun a _ => hf a)
  let U (s : Finset A) := {x : X | c < g s x}
  have ho (s : Finset A) : IsOpen (U s) := isOpen_lt continuous_const (hg s)
  have hc : K ⊆ ⋃ s, U s := fun x _ => mem_iUnion.mpr (h x)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U ho hc
  let t := S.biUnion id
  obtain ⟨y, hy, hy'⟩ := hK.exists_isMinOn hne (hg t).continuousOn
  refine ⟨t, g t y, ?_, fun _ hx => hy' hx⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp (hS hy)
  have hs' : s ⊆ t := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩
  exact lt_of_lt_of_le (show c < g s y from hys)
    (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun a _ _ => hpos a y))

def box (I : Type) : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1)

theorem box_measurable : MeasurableSet (box I) :=
  (measurableSet_pi (Set.to_countable _)).mpr (Or.inl (fun _ _ => measurableSet_Ico))

theorem box_volume : volume (box I) = 1 := by
  unfold box
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

omit [Fintype I] in
theorem box_subset : box I ⊆ Set.Icc (0 : I → ℝ) 1 := by
  intro x hx
  exact ⟨fun i => (hx i (mem_univ i)).1, fun i => (hx i (mem_univ i)).2.le⟩

def vec (a : I → ℤ) : I → ℝ := fun i => a i

def shifted (a : I → ℤ) : Set (I → ℝ) := (fun x => x - vec a) ⁻¹' box I

theorem shifted_measurable (a : I → ℤ) : MeasurableSet (shifted a) :=
  box_measurable.preimage (continuous_id.sub continuous_const).measurable

omit [Fintype I] in
theorem shifted_floor {a : I → ℤ} {x : I → ℝ} (hx : x ∈ shifted a) :
    a = fun i => ⌊x i⌋ := by
  funext i
  have hi : x i - (a i : ℝ) ∈ Set.Ico (0 : ℝ) 1 := hx i (mem_univ i)
  exact (Int.floor_eq_iff.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩).symm

theorem shifted_integral (f : (I → ℝ) → ℝ) (a : I → ℤ) :
    (∫ y in box I, f (y + vec a)) = ∫ x, (shifted a).indicator f x := by
  rw [← integral_add_right_eq_self ((shifted a).indicator f) (vec a),
    ← integral_indicator box_measurable]
  apply integral_congr_ae
  filter_upwards with y
  have he : y + vec a ∈ shifted a ↔ y ∈ box I := by simp [shifted]
  by_cases hy : y ∈ box I
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (he.mpr hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt he.mp hy)]

omit [Fintype I] in
theorem shifted_sum_le (f : (I → ℝ) → ℝ) (hpos : ∀ x, 0 ≤ f x)
    (s : Finset (I → ℤ)) (x : I → ℝ) :
    (∑ a ∈ s, (shifted a).indicator f x) ≤ f x := by
  classical
  by_cases h : ∃ a ∈ s, x ∈ shifted a
  · obtain ⟨a, ha, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha, Set.indicator_of_mem hx]
    intro b _ hne
    exact Set.indicator_of_notMem
      (fun hb => hne ((shifted_floor hb).trans (shifted_floor hx).symm)) f
  · rw [Finset.sum_eq_zero]
    · exact hpos x
    · intro a ha
      exact Set.indicator_of_notMem (fun hx => h ⟨a, ha, hx⟩) f

theorem period_integral (f : (I → ℝ) → ℝ) (hc : Continuous f) (hf : Integrable f)
    (hpos : ∀ x, 0 ≤ f x) (c : ℝ)
    (h : ∀ y : I → ℝ, ∃ s : Finset (I → ℤ), c < ∑ a ∈ s, f (y + vec a)) :
    c < ∫ x, f x := by
  have hcomp (a : I → ℤ) : Continuous (fun y => f (y + vec a)) :=
    hc.comp (continuous_id.add continuous_const)
  obtain ⟨s, d, hd, hmin⟩ := uniform_sum (isCompact_Icc (a := (0 : I → ℝ)) (b := 1))
    (Set.nonempty_Icc.mpr zero_le_one) (fun a y => f (y + vec a)) hcomp
    (fun _ _ => hpos _) c h
  have hfi (a : I → ℤ) (_ : a ∈ s) :
      IntegrableOn (fun y => f (y + vec a)) (box I) :=
    ((hcomp a).continuousOn.integrableOn_compact isCompact_Icc).mono_set box_subset
  have hi (a : I → ℤ) (_ : a ∈ s) : Integrable ((shifted a).indicator f) :=
    hf.indicator (shifted_measurable a)
  calc
    c < d := hd
    _ = ∫ _y in box I, d := by rw [setIntegral_const, measureReal_def, box_volume]; simp
    _ ≤ ∫ y in box I, ∑ a ∈ s, f (y + vec a) :=
      setIntegral_mono_on (integrableOn_const (by rw [box_volume]; simp))
        (integrable_finsetSum s hfi) box_measurable (fun y hy => hmin y (box_subset hy))
    _ = ∑ a ∈ s, ∫ y in box I, f (y + vec a) := integral_finsetSum s hfi
    _ = ∑ a ∈ s, ∫ x, (shifted a).indicator f x := by simp_rw [shifted_integral]
    _ = ∫ x, ∑ a ∈ s, (shifted a).indicator f x := (integral_finsetSum s hi).symm
    _ ≤ ∫ x, f x := integral_mono (integrable_finsetSum s hi) hf (shifted_sum_le f hpos s)

end

end LazyCircle.Period

namespace LazyCircle
open Matrix

/-- A uniform strict lower bound on the periodized Gaussian forces an upper
bound on the determinant. Finite witnesses suffice at each point. -/
theorem period_det {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (hM : M.det ≠ 0) (c : ℝ)
    (h : ∀ y : I → ℝ, ∃ s : Finset (I → ℤ),
      c < ∑ a ∈ s, Real.exp (-Real.pi * ∑ i, ((M *ᵥ (fun j => y j + (a j : ℝ))) i) ^ 2)) :
    c * |M.det| < 1 := by
  have hc : Continuous (fun y : I → ℝ => Period.gaussian (M *ᵥ y)) :=
    Period.gaussian_cont.comp (Matrix.toLin' M).continuous_of_finiteDimensional
  have he := Period.period_integral _ hc (Period.matrix_integrable M hM)
    (fun _ => (Real.exp_pos _).le) c h
  rw [Period.matrix_integral M hM, ← one_div] at he
  exact (lt_div_iff₀ (abs_pos.mpr hM)).mp he

end LazyCircle

namespace LazyCircle

/-- Every translate in W has a finite collection of lattice points in W
whose Gaussian mass exceeds one. -/
def covers {m : ℕ} (v : Fin m → ℝ) (W : Submodule ℝ (IR m)) : Prop :=
  ∀ y ∈ W, ∃ s : Finset (IZ m), (∀ k ∈ s, zpair k ∈ W) ∧
    1 < ∑ k ∈ s, Real.exp (-Real.pi * ∑ i, (phys v (y + zpair k) i) ^ 2)

end LazyCircle

/-!
# Gaussian witnesses for the full and vertical spaces

The matrix on the full space is lower triangular in blocks, with diagonal
blocks (1/100)I and −100I. On the vertical axis only the second block occurs.
-/

namespace LazyCircle.Unfold

open Matrix
noncomputable section
variable {m : ℕ} {v : Fin m → ℝ} {W : Submodule ℝ (IR m)}

theorem has_point (hc : covers v W) :
    ∃ a b : Fin m → ℤ, (fun i => (a i : ℝ), fun i => (b i : ℝ)) ∈ W ∧
      (a ≠ 0 ∨ b ≠ 0) := by
  obtain ⟨s, hs, ht⟩ := hc 0 W.zero_mem
  by_contra! h
  have hsub : s ⊆ ({0} : Finset (IZ m)) := by
    intro p hp
    have hz := h p.1 p.2 (hs p hp)
    exact Finset.mem_singleton.mpr (Prod.ext hz.1 hz.2)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => Real.exp (-Real.pi * ∑ i, (phys v ((0 : IR m) + zpair k) i) ^ 2))
    hsub (fun _ _ _ => (Real.exp_pos _).le)
  have hz : zpair (0 : IZ m) = 0 := by ext i <;> simp [zpair]
  have h' := ht.trans_le hle
  simp [hz] at h'

def fullMatrix (v : Fin m → ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  Matrix.fromBlocks ((1 / 100 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0
    ((100 : ℝ) • Matrix.of (negamat v)) ((-100 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))

theorem fullMatrix_det (v : Fin m → ℝ) : |(fullMatrix v).det| = 1 := by
  rw [fullMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, mul_one, mul_one, ← mul_pow, abs_pow]
  norm_num

theorem fullMatrix_apply (v : Fin m → ℝ) (x : Idx m → ℝ) :
    fullMatrix v *ᵥ x = phys v (x ∘ Sum.inl, x ∘ Sum.inr) := by
  rw [fullMatrix, Matrix.fromBlocks_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  funext i
  cases i with
  | inl i =>
    change (1 / 100 : ℝ) * x (.inl i) = x (.inl i) / 100
    ring
  | inr i =>
    rw [phys_inr]
    change 100 * (∑ j, negamat v i j * x (.inl j)) + -100 * x (.inr i) =
      100 * ((∑ j, x (.inl j) * negamat v i j) - x (.inr i))
    rw [Finset.sum_congr rfl (fun j _ => mul_comm (negamat v i j) (x (.inl j)))]
    ring

theorem full_witness (hc : covers v ⊤) (y : Idx m → ℝ) :
    ∃ s : Finset (Idx m → ℤ), 1 < ∑ a ∈ s, Real.exp
      (-Real.pi * ∑ i, ((fullMatrix v *ᵥ (fun j => y j + (a j : ℝ))) i) ^ 2) := by
  obtain ⟨s, _, h⟩ := hc (y ∘ Sum.inl, y ∘ Sum.inr) (by simp)
  let e := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) ℤ).symm
  refine ⟨s.image e, ?_⟩
  rw [Finset.sum_image e.injective.injOn]
  simp only [fullMatrix_apply]
  exact h

def axisMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := (-100 : ℝ) • 1

theorem axisMatrix_det (m : ℕ) : |(axisMatrix m).det| = 100 ^ m := by
  rw [axisMatrix, Matrix.det_smul, Matrix.det_one, mul_one, abs_pow]
  simp

theorem axis_energy (v y : Fin m → ℝ) (p : IZ m) (hp : p.1 = 0) :
    (∑ i, (phys v ((0,y) + zpair p) i) ^ 2) =
      ∑ i, ((axisMatrix m *ᵥ (fun j => y j + (p.2 j : ℝ))) i) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [axisMatrix, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have e (i : Fin m) : 100 * (- (p.2 i : ℝ) + -y i) = -100 * (y i + (p.2 i : ℝ)) := by ring
  simp [phys_inl, phys_inr, zpair, hp, e]

theorem axis_witness (hc : covers v W) (hall : ∀ y, (0,y) ∈ W)
    (hz : ∀ a b : Fin m → ℤ, (fun i => (a i : ℝ), fun i => (b i : ℝ)) ∈ W → a = 0)
    (y : Fin m → ℝ) :
    ∃ s : Finset (Fin m → ℤ), 1 < ∑ a ∈ s, Real.exp
      (-Real.pi * ∑ i, ((axisMatrix m *ᵥ (fun j => y j + (a j : ℝ))) i) ^ 2) := by
  obtain ⟨s, hs, h⟩ := hc (0,y) (hall y)
  have he (p : IZ m) (hp : p ∈ s) : p.1 = 0 := hz _ _ (hs p hp)
  have hi : Set.InjOn Prod.snd (↑s : Set (IZ m)) := by
    intro p hp q hq heq
    exact Prod.ext ((he _ hp).trans (he _ hq).symm) heq
  refine ⟨s.image Prod.snd, ?_⟩
  rw [Finset.sum_image hi]
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro p hp
  rw [axis_energy v y p (he p hp)]

end
end LazyCircle.Unfold

/-!
# Disjoint translates from different residue classes

An integral point on the graph has second coordinate determined by the
first. Translating by its first coordinate preserves the fractional
negacyclic product. Hence representatives of different fractional values
give disjoint families in the periodized sum.
-/

namespace LazyCircle.Unfold

open Matrix
noncomputable section

variable {m : ℕ} {v α : Fin m → ℝ} {W : Submodule ℝ (IR m)}
  {M : Matrix (Fin m) (Fin m) ℝ}

def form (z : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∑ i, ((M *ᵥ x) i) ^ 2) =
    (∑ i, (x i / 100) ^ 2) + ∑ i, (100 * (∑ j, x j * negamat z i j)) ^ 2

def point (α x : Fin m → ℝ) : IR m := (x, fun i => ∑ j, x j * negamat α i j)

def onGraph (α : Fin m → ℝ) (p : IZ m) : Prop :=
  ∀ i, (p.2 i : ℝ) = ∑ j, (p.1 j : ℝ) * negamat α i j

theorem graph_inj (p q : IZ m) (hp : onGraph α p) (hq : onGraph α q) (h : p.1 = q.1) :
    p = q := by
  refine Prod.ext h ?_
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [hp i, hq i, h]

theorem same_value (r : Fin m → ℤ) (p : IZ m) (hp : onGraph α p) :
    negamap α (r + p.1) = negamap α r := by
  funext i
  simp only [negamap, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    ← hp i, Int.fract_add_intCast]

theorem point_add (x : Fin m → ℝ) (p : IZ m) (hp : onGraph α p) :
    point α x + zpair p = point α (fun i => x i + (p.1 i : ℝ)) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [point, zpair, Pi.add_apply, Prod.snd_add, add_mul, Finset.sum_add_distrib, hp i]

theorem negamat_sub (v α : Fin m → ℝ) (i j : Fin m) :
    negamat (v - α) i j = negamat v i j - negamat α i j := by
  unfold negamat
  split <;> simp [Pi.sub_apply]
  ring

theorem graph_energy (hM : form (v - α) M) (x : Fin m → ℝ) :
    (∑ i, (phys v (point α x) i) ^ 2) = ∑ i, ((M *ᵥ x) i) ^ 2 := by
  rw [hM x, Fintype.sum_sum_type]
  simp only [phys_inl, phys_inr, point, negamat_sub, mul_sub, Finset.sum_sub_distrib]

theorem graph_translate (hM : form (v - α) M) (y : Fin m → ℝ) (r : Fin m → ℤ)
    (p : IZ m) (hp : onGraph α p) :
    (∑ i, (phys v (point α (fun j => y j + (r j : ℝ)) + zpair p) i) ^ 2) =
      ∑ i, ((M *ᵥ (fun j => y j + ((r + p.1) j : ℝ))) i) ^ 2 := by
  rw [point_add _ _ hp, graph_energy hM]
  simp only [Pi.add_apply, Int.cast_add, add_assoc]

def term (M : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (a : Fin m → ℤ) : ℝ :=
  Real.exp (-Real.pi * ∑ i, ((M *ᵥ (fun j => y j + (a j : ℝ))) i) ^ 2)

theorem class_witness (hc : covers v W)
    (hall : ∀ x, point α x ∈ W) (hz : ∀ p, zpair p ∈ W → onGraph α p)
    (hM : form (v - α) M) (y : Fin m → ℝ) (r : Fin m → ℤ) :
    ∃ t : Finset (Fin m → ℤ), (∀ a ∈ t, negamap α a = negamap α r) ∧
      1 < ∑ a ∈ t, term M y a := by
  obtain ⟨s, hs, h⟩ := hc _ (hall (fun j => y j + (r j : ℝ)))
  let f (p : IZ m) := r + p.1
  have hp (p : IZ m) (h : p ∈ s) := hz p (hs p h)
  have hi : Set.InjOn f (↑s : Set (IZ m)) := by
    intro p h₁ q h₂ he
    exact graph_inj p q (hp p h₁) (hp q h₂) (add_left_cancel he)
  refine ⟨s.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp ha
    exact same_value r p (hp p hp')
  · rw [Finset.sum_image hi]
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro p hp'
    rw [graph_translate hM y r p (hp p hp')]
    rfl

theorem graph_witness (hc : covers v W)
    (hall : ∀ x, point α x ∈ W) (hz : ∀ p, zpair p ∈ W → onGraph α p)
    (hM : form (v - α) M) (s : Finset (Fin m → ℝ))
    (hs : (↑s : Set (Fin m → ℝ)) ⊆ Set.range (negamap α)) (hne : s.Nonempty)
    (y : Fin m → ℝ) :
    ∃ t : Finset (Fin m → ℤ), (s.card : ℝ) < ∑ a ∈ t, term M y a := by
  classical
  have h (b : Fin m → ℝ) : ∃ t : Finset (Fin m → ℤ), b ∈ s →
      (∀ a ∈ t, negamap α a = b) ∧ 1 < ∑ a ∈ t, term M y a := by
    by_cases hb : b ∈ s
    · obtain ⟨r, rfl⟩ := hs hb
      obtain ⟨t, ht⟩ := class_witness hc hall hz hM y r
      exact ⟨t, fun _ => ht⟩
    · exact ⟨∅, fun h' => False.elim (hb h')⟩
  choose t ht using h
  have hd : (↑s : Set (Fin m → ℝ)).PairwiseDisjoint t := by
    intro a ha b hb hne'
    exact Finset.disjoint_left.mpr (fun r hra hrb =>
      hne' (((ht a ha).1 r hra).symm.trans ((ht b hb).1 r hrb)))
  refine ⟨s.biUnion t, ?_⟩
  rw [Finset.sum_biUnion hd]
  simpa using Finset.sum_lt_sum_of_nonempty hne (fun b hb => (ht b hb).2)

theorem range_small {S : Set (Fin m → ℝ)}
    (h : ∀ s : Finset (Fin m → ℝ), (↑s : Set (Fin m → ℝ)) ⊆ S → s.Nonempty →
      (s.card : ℝ) * (1 / 100 ^ m) < 1) :
    S.Finite ∧ S.ncard ≤ 100 ^ m := by
  have hcard (s : Finset (Fin m → ℝ)) (hs : (↑s : Set (Fin m → ℝ)) ⊆ S) :
      s.card ≤ 100 ^ m := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have he := h s hs hne
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul] at he
    exact_mod_cast he.le
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨s, hs, hs'⟩ := Set.Infinite.exists_subset_card_eq hi (100 ^ m + 1)
    have := hcard s hs
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hcard _ (by rw [hf.coe_toFinset])

end
end LazyCircle.Unfold

/-!
# Extracting a graph and counting its residue classes
-/

namespace LazyCircle
open Matrix
namespace Unfold

variable {m : ℕ} {v α : Fin m → ℝ} {W : Submodule ℝ (IR m)}
  {M : Matrix (Fin m) (Fin m) ℝ}

theorem det_ne {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (h : 0 < |A.det|) : A.det ≠ 0 := abs_pos.mp h

theorem not_full (hc : covers v ⊤) : False := by
  have hd := fullMatrix_det v
  have h := period_det (fullMatrix v) (det_ne (by rw [hd]; norm_num)) 1 (full_witness hc)
  rw [hd] at h
  norm_num at h

theorem not_axis (hc : covers v W) (hall : ∀ y, (0,y) ∈ W)
    (hz : ∀ a b : Fin m → ℤ, (fun i => (a i : ℝ), fun i => (b i : ℝ)) ∈ W → a = 0) :
    False := by
  have hd := axisMatrix_det m
  have h := period_det (axisMatrix m) (det_ne (by rw [hd]; positivity)) 1 (axis_witness hc hall hz)
  rw [hd, one_mul] at h
  exact (not_lt.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100))) h

theorem det_count (hc : covers v W)
    (hall : ∀ x, point α x ∈ W) (hz : ∀ p, zpair p ∈ W → onGraph α p)
    (hM : form (v - α) M) (hlo : (1 : ℝ) / 100 ^ m ≤ |M.det|)
    (s : Finset (Fin m → ℝ)) (hs : (↑s : Set (Fin m → ℝ)) ⊆ Set.range (negamap α))
    (hne : s.Nonempty) : (s.card : ℝ) * |M.det| < 1 :=
  period_det M (det_ne (lt_of_lt_of_le (by positivity) hlo)) s.card
    (graph_witness hc hall hz hM s hs hne)

theorem graph_bounds (hc : covers v W)
    (hall : ∀ x, point α x ∈ W) (hz : ∀ p, zpair p ∈ W → onGraph α p)
    (hex : ∃ A, form (v - α) A ∧ (1 : ℝ) / 100 ^ m ≤ |A.det|) :
    (Set.range (negamap α)).Finite ∧ (Set.range (negamap α)).ncard ≤ 100 ^ m ∧
    ∀ A, form (v - α) A → (1 : ℝ) / 100 ^ m ≤ |A.det| → |A.det| ≤ 1 := by
  classical
  obtain ⟨A, hA, hlo⟩ := hex
  have hb : (Set.range (negamap α)).Finite ∧ (Set.range (negamap α)).ncard ≤ 100 ^ m := by
    apply range_small
    intro s hs hne
    exact (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg s.card)).trans_lt
      (det_count hc hall hz hA hlo s hs hne)
  refine ⟨hb.1, hb.2, ?_⟩
  intro B hB hlo'
  have h := det_count hc hall hz hB hlo' {negamap α 0}
    (by simp [Set.mem_range]) (Finset.singleton_nonempty _)
  simpa using h.le

end Unfold

theorem extract {m : ℕ} (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k)
    (v : Fin m → ℝ) (W : Submodule ℝ (IR m))
    (hinv : ∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W) (hc : covers v W)
    (hM : ∀ z : Fin m → ℝ, ∃ M : Matrix (Fin m) (Fin m) ℝ,
      (∀ x : Fin m → ℝ, (∑ i, ((M *ᵥ x) i) ^ 2) =
        (∑ i, (x i / 100) ^ 2) + ∑ i, (100 * (∑ j, x j * negamat z i j)) ^ 2) ∧
      (1 : ℝ) / 100 ^ m ≤ |M.det|) :
    ∃ α : Fin m → ℝ, (Set.range (negamap α)).Finite ∧
      (Set.range (negamap α)).ncard ≤ 100 ^ m ∧
      ∀ M : Matrix (Fin m) (Fin m) ℝ,
        (∀ x : Fin m → ℝ, (∑ i, ((M *ᵥ x) i) ^ 2) =
          (∑ i, (x i / 100) ^ 2) + ∑ i, (100 * (∑ j, x j * negamat (v - α) i j)) ^ 2) →
        (1 : ℝ) / 100 ^ m ≤ |M.det| → |M.det| ≤ 1 := by
  rcases classify hm hp W hinv (Unfold.has_point hc) with htop | ⟨hall, hz⟩ | ⟨α, hall, hz⟩
  · subst W
    exact (Unfold.not_full hc).elim
  · exact (Unfold.not_axis hc hall hz).elim
  · exact ⟨α, Unfold.graph_bounds hc hall (fun p => hz p.1 p.2) (hM (v - α))⟩

end LazyCircle

namespace LazyCircle

/-- Covariance optimization gives a real invariant subspace and finite
Gaussian witnesses for every one of its translates. -/
theorem cover_space {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (h : ¬ sparse v) :
    ∃ W : Submodule ℝ (IR m),
      (∀ x y, (x,y) ∈ W → (shift hm x, shift hm y) ∈ W) ∧ covers v W := by
  let : Nonempty (Idx m) := ⟨Sum.inl ⟨0,hm⟩⟩
  obtain ⟨A, hA, hp⟩ := Heat.period_witness (I := Idx m) (F := embed v)
    (R := rot hm) (P := rotZ hm) (n := 2*m) (embed_decay v) (rot_dot hm)
    (embed_rot hm v) (by omega) (rot_order hm) (witness hm v h)
  let W := (LinearMap.range A.mulVecLin).comap (phys v)
  refine ⟨W, ?_, ?_⟩
  · intro x y hxy
    change Heat.held A (phys v (shift hm x, shift hm y))
    have he := phys_rot hm v (x,y)
    change phys v (shift hm x, shift hm y) = _ at he
    rw [he]
    exact (Heat.held_iff (R := rot hm) (rot_dot hm) hA _).mp hxy
  · intro y hy
    obtain ⟨s, hs, hgt⟩ := hp (phys v y) hy
    refine ⟨s, hs, ?_⟩
    simp only [Heat.sq_eq] at hgt
    simp only [map_add]
    exact hgt

/-- All exceptional grid points lie in a single family of orthogonal bins. -/
theorem exceptional {m : ℕ} (hm : 0 < m) (hp : ∃ k : ℕ, m = 2 ^ k) :
    ∃ U : Fin m → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ k x, (∑ i, ((U k x) i)^2) = ∑ i, (x i)^2) ∧
      ∀ v : Fin m → ℝ, ¬ sparse v → inBin U v := by
  obtain ⟨U, hu, hspec⟩ := spectral hm
  refine ⟨U, hu, fun v hv => ?_⟩
  obtain ⟨W, hW, hcov⟩ := cover_space hm v hv
  obtain ⟨α, hfin, hcard, hd⟩ := extract hm hp v W hW hcov
    (fun z => by
      obtain ⟨M,hM,hpos,_⟩ := hspec z
      exact ⟨M,hM,hpos⟩)
  obtain ⟨M, hM, hpos, hb⟩ := hspec (v - α)
  exact ⟨α, hfin, hcard, hb (hd M hM hpos)⟩

theorem conclude :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OMA.S_mo_208020.prob n ≤ (2 : ℝ) ^ (-(n : ℝ) / c) := by
  obtain ⟨C, hC, hbin⟩ := count_bins
  apply complete C hC
  intro m q hm hp hq l s hs
  obtain ⟨U, hu, he⟩ := exceptional hm hp
  exact hbin m q hm hq U hu l s fun u hu => he _ (hs u hu)

end LazyCircle

end OMA.P_mo_208020

theorem OMA.solution : type_of% @OMA.S_mo_208020.main := by
  exact OMA.P_mo_208020.LazyCircle.conclude
