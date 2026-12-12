import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Scaling and the torsion of a one-parameter family

Motivation: Goldin and Precup, arXiv:2501.02639, Conjecture 3.15.
For a stable ideal in a Noetherian complex polynomial algebra, a single dilation
of infinite order suffices to concentrate torsion over the origin.
-/

namespace SheetScaling
open Polynomial

variable {R : Type*} [CommRing R]

/-- The preimage of the kernel of multiplication by p modulo I. -/
def kernelIdeal (φ : ℂ[X] →+* R) (I : Ideal R) (p : ℂ[X]) : Ideal R where
  carrier := {f | φ p * f ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change φ p * (f+g) ∈ I
    rw [mul_add]
    exact I.add_mem hf hg
  smul_mem' := by
    intro a f hf
    change φ p * (a*f) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left a hf

/-- p kills every torsion element in R/I. -/
def Universal (φ : ℂ[X] →+* R) (I : Ideal R) (p : ℂ[X]) : Prop :=
  ∀ q : ℂ[X], q ≠ 0 → ∀ f : R, φ q * f ∈ I → φ p * f ∈ I

/-- The hypotheses for dilation of the base by 2. -/
structure Action (φ : ℂ[X] →+* R) (I : Ideal R) where
  up : R →+* R
  down : R →+* R
  cancel : ∀ f : R, up (down f) = f
  up_base : ∀ q : ℂ[X], up (φ q) = φ (q.comp (C 2 * X))
  down_base : ∀ q : ℂ[X], down (φ q) = φ (q.comp (C (2:ℂ)⁻¹ * X))
  up_mem : ∀ f ∈ I, up f ∈ I
  down_mem : ∀ f ∈ I, down f ∈ I

variable (φ : ℂ[X] →+* R) (I : Ideal R)

/-- The family of ideals (I : p) is directed by taking products of denominators.
Its maximal element contains the whole torsion part. -/
lemma exists_universal [IsNoetherianRing R] :
    ∃ p : ℂ[X], p ≠ 0 ∧ Universal φ I p := by
  let S : Set (Ideal R) := {J | ∃ p : ℂ[X], p ≠ 0 ∧ J = kernelIdeal φ I p}
  have hS : S.Nonempty := ⟨_,1,one_ne_zero,rfl⟩
  obtain ⟨J,⟨p,hp,rfl⟩,hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)) S hS
  refine ⟨p,hp,?_⟩
  intro q hq f hf
  have hle : kernelIdeal φ I p ≤ kernelIdeal φ I (q*p) := by
    intro g hg
    change φ (q*p) * g ∈ I
    rw [map_mul,mul_assoc]
    exact I.mul_mem_left _ hg
  have hle' := le_of_eq (eq_of_le_of_not_lt hle (hmax _ ⟨q*p,mul_ne_zero hq hp,rfl⟩)).symm
  apply hle'
  change φ (q*p) * f ∈ I
  rw [mul_comm q,map_mul,mul_assoc]
  exact I.mul_mem_left _ hf

lemma scale_universal (act : Action φ I) {p : ℂ[X]} (h : Universal φ I p) :
    Universal φ I (p.comp (C 2 * X)) := by
  intro q hq f hf
  have hh := act.down_mem _ hf
  rw [map_mul,act.down_base] at hh
  have hn : q.comp (C (2:ℂ)⁻¹ * X) ≠ 0 := by
    rw [Ne,comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:ℂ)⁻¹ ≠ 0))]
    exact hq
  have ht := act.up_mem _ (h _ hn _ hh)
  rwa [map_mul,act.cancel,act.up_base] at ht

lemma pow_two_injective : Function.Injective (fun i : ℕ => (2:ℂ)^i) := by
  intro i j he
  apply Nat.pow_right_injective (by decide : 1 < 2)
  change (2:ℂ)^i = 2^j at he
  change (2:ℕ)^i = 2^j
  exact_mod_cast he

/-- A minimal support annihilator has only one term, since the dilate
minus a suitable scalar multiple cancels one coefficient. -/
theorem power_annihilator [IsNoetherianRing R] (act : Action φ I) :
    ∃ a : ℕ, Universal φ I (X^a) := by
  classical
  have he : ∃ n : ℕ, ∃ p : ℂ[X], p ≠ 0 ∧ Universal φ I p ∧ p.support.card = n := by
    obtain ⟨p,hp,hu⟩ := exists_universal φ I
    exact ⟨_,p,hp,hu,rfl⟩
  obtain ⟨p,hp,hu,hmin⟩ := Nat.find_spec he
  obtain ⟨a,ha⟩ := support_nonempty.mpr hp
  let g := p.comp (C 2 * X) - C ((2:ℂ)^a) * p
  have hg : Universal φ I g := by
    intro q hq f hf
    unfold g
    rw [map_sub,map_mul,sub_mul,mul_assoc]
    exact I.sub_mem (scale_universal φ I act hu q hq f hf)
      (I.mul_mem_left _ (hu q hq f hf))
  have hc (i : ℕ) : g.coeff i = p.coeff i * ((2:ℂ)^i - 2^a) := by
    unfold g
    rw [coeff_sub,comp_C_mul_X_coeff,coeff_C_mul]
    ring
  have hsub : g.support ⊂ p.support := by
    constructor
    · intro i hi
      rw [mem_support_iff,hc] at hi
      exact mem_support_iff.mpr (left_ne_zero_of_mul hi)
    · intro hx
      have hh := mem_support_iff.mp (hx ha)
      simp [hc] at hh
  have hz : g = 0 := by
    by_contra hne
    have hle := Nat.find_min' he (show ∃ v : ℂ[X], v ≠ 0 ∧ Universal φ I v ∧
      v.support.card = g.support.card from ⟨g,hne,hg,rfl⟩)
    rw [← hmin] at hle
    exact (Finset.card_lt_card hsub).not_ge hle
  have hform : p = C (p.coeff a) * X^a := by
    ext i
    rw [coeff_C_mul_X_pow]
    by_cases hi : i = a
    · subst i; simp
    · rw [if_neg hi]
      have hh := hc i
      rw [hz,coeff_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right
        (sub_ne_zero.mpr (fun h => hi (pow_two_injective h)))
  refine ⟨a,?_⟩
  intro q hq f hf
  have ht := hu q hq f hf
  have hu' : IsUnit (φ (C (p.coeff a))) :=
    ((isUnit_iff_ne_zero.mpr (mem_support_iff.mp ha)).map C).map φ
  have hpp : φ p = φ (C (p.coeff a) * X^a) := congrArg φ hform
  rw [hpp] at ht
  rw [map_mul,mul_assoc] at ht
  exact (I.unit_mul_mem_iff_mem hu').mp ht


/-- To test all nonzero polynomials it suffices to test X alone. -/
theorem cancel_iff [IsNoetherianRing R] (act : Action φ I) :
    (∀ q : ℂ[X], q ≠ 0 → ∀ f : R, φ q * f ∈ I → f ∈ I) ↔
      ∀ f : R, φ X * f ∈ I → f ∈ I := by
  constructor
  · exact fun h => h X X_ne_zero
  · intro h q hq f hf
    obtain ⟨a,ha⟩ := power_annihilator φ I act
    have hx := ha q hq f hf
    clear ha
    induction a with
    | zero => simpa using hx
    | succ a ih =>
      rw [pow_succ',map_mul,mul_assoc] at hx
      exact ih (h _ hx)

end SheetScaling

/-!
# Row weights for the Goldin–Precup sheet line

The input definitions come from the formalization by @myonlinecode1988 of
https://arxiv.org/abs/2501.02639 in statements/arxiv-2501.02639.lean.
-/

namespace OMA.S_arxiv_2501_02639

open Polynomial

/-- `|μ^i|`, the number of boxes of the partition `μ i`. -/
def blockSize (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (i : Fin k) : ℕ :=
  ∑ r ∈ Finset.range n, μ i r

/-- `|μ^1| + ⋯ + |μ^{i-1}|`. -/
def offset (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), blockSize n μ j

/-- The (0-based) entry of `T_i` in row `r` (row `0` on top), column `p`: rows are filled from the
bottom row up, left to right, starting at `offset i`. -/
def label (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (i : Fin k) (r p : ℕ) : ℕ :=
  offset n μ i + (∑ s ∈ Finset.Ioo r n, μ i s) + p

/-- `b` sits in the box directly to the right of `a` in `T_x = T_1 ∘ ⋯ ∘ T_k`: either inside one
`T_i`, or `a` ends row `r` of `T_i` and `b` starts row `r` of the next `T_j` having a row `r`. -/
def Adj (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a b : ℕ) : Prop :=
  (∃ i : Fin k, ∃ r < n, ∃ p < n, p + 1 < μ i r ∧
    a = label n μ i r p ∧ b = label n μ i r (p + 1)) ∨
  (∃ i : Fin k, ∃ j : Fin k, ∃ r < n, i < j ∧ 0 < μ i r ∧ 0 < μ j r ∧
    (∀ l : Fin k, i < l → l < j → μ l r = 0) ∧
    a = label n μ i r (μ i r - 1) ∧ b = label n μ j r 0)

open Classical in
/-- The nilpotent `n_x` of Eq. (3.2). -/
noncomputable def nilMat (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => if Adj n μ a.val b.val then 1 else 0

open Classical in
/-- `x_ss = diag(c_1, …, c_1, …, c_k, …, c_k)` with `c_i` repeated `|μ^i|` times. -/
noncomputable def ssMat (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun a => ∑ i,
    if offset n μ i ≤ a.val ∧ a.val < offset n μ i + blockSize n μ i then c i else 0

/-- The sheet line `x_t = t • x_ss + n_x`, as a matrix over `ℂ[t]`. -/
noncomputable def sheetLine (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ) :
    Matrix (Fin n) (Fin n) ℂ[X] :=
  fun a b => C (ssMat n μ c a b) * X + C (nilMat n μ a b)

/-- `(k, c, μ)` is the Jordan data of some `x ∈ gl_n(ℂ)`, arranged as in Remark 3.6. -/
def IsJordanData (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ) : Prop :=
  Function.Injective c ∧
  (∀ i, Antitone (μ i)) ∧ (∀ i, 0 < μ i 0) ∧ (∀ i, ∀ r, n ≤ r → μ i r = 0) ∧
  ∑ i, blockSize n μ i = n ∧
  ∀ i j : Fin k, i < j →
    blockSize n μ i < blockSize n μ j ∨
    (blockSize n μ i = blockSize n μ j ∧
      (μ i = μ j ∨ ∃ r, (∀ s < r, μ i s = μ j s) ∧ μ i r < μ j r))

/-- Hessenberg function (Def. 2.4), 0-based. -/
def IsHessenberg {n : ℕ} (h : Fin n → Fin n) : Prop :=
  Monotone h ∧ ∀ i, i ≤ h i

/-- The generic matrix `Z = (z_{ij})` over `ℂ[t][z]`. -/
noncomputable def genMat (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
  fun i j => MvPolynomial.X (i, j)

/-- The `n × (i + h(i))` matrix `[x v_1 ⋯ x v_i | v_1 ⋯ v_{h(i)}]` (paper's index `i` = `a + 1`). -/
noncomputable def rankMat {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ[X]) (h : Fin n → Fin n)
    (a : Fin n) :
    Matrix (Fin n) (Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
  fun r col => match col with
    | Sum.inl j => ((x.map MvPolynomial.C : Matrix (Fin n) (Fin n)
        (MvPolynomial (Fin n × Fin n) ℂ[X])) * genMat n) r (Fin.castLE (Nat.succ_le_of_lt a.isLt) j)
    | Sum.inr j => genMat n r (Fin.castLE (Nat.succ_le_of_lt (h a).isLt) j)

/-- `I_{x,h} = ∑ᵢ I_{x,h,i}`, generated by the `(h(i)+1)`-minors of the rank matrices. -/
noncomputable def hessIdeal {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ[X]) (h : Fin n → Fin n) :
    Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
  ⨆ a : Fin n, Ideal.span
    {m | ∃ (f : Fin ((h a).val + 2) → Fin n) (g : Fin ((h a).val + 2) → Fin (a.val + 1) ⊕ Fin ((h a).val + 1)),
      m = ((rankMat x h a).submatrix f g).det}

/-- Saturation `Ĩ = ι⁻¹(ι(I) · R[z, d⁻¹])` with respect to `d = det Z`. -/
noncomputable def saturation {n : ℕ} (I : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X])) :
    Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
  Ideal.comap (algebraMap _ (Localization.Away (genMat n).det))
    (Ideal.map (algebraMap _ (Localization.Away (genMat n).det)) I)

end OMA.S_arxiv_2501_02639

namespace SheetWeights
open Finset OMA.S_arxiv_2501_02639

variable {n k : ℕ} (μ : Fin k → ℕ → ℕ)

/-- Sum over all full blocks strictly before i in the same row. -/
def depth (i : Fin k) (r p : ℕ) : ℕ :=
  (∑ j ∈ univ.filter (· < i), μ j r) + p

private lemma offset_step {i j : Fin k} (h : i < j) (n : ℕ) :
    offset n μ i + blockSize n μ i ≤ offset n μ j := by
  unfold offset
  rw [add_comm,← sum_insert (by simp : i ∉ univ.filter (· < i))]
  refine sum_le_sum_of_subset ?_
  intro a ha
  rcases mem_insert.mp ha with rfl|ha'
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ha').2 h⟩

private lemma within {i : Fin k} {r p : ℕ} (hr : r < n) (hp : p < μ i r) :
    label n μ i r p < offset n μ i + blockSize n μ i := by
  have hsub : insert r (Ioo r n) ⊆ range n := by
    intro s hs
    rcases mem_insert.mp hs with rfl|h
    · exact mem_range.mpr hr
    · exact mem_range.mpr (mem_Ioo.mp h).2
  have hl := sum_le_sum_of_subset (f:=μ i) hsub
  rw [sum_insert (by simp)] at hl
  unfold label blockSize
  omega

private lemma row_order {i : Fin k} {r s a b : ℕ} (hrs : r < s)
    (hs : s < n) (hb : b < μ i s) :
    label n μ i s b < label n μ i r a := by
  have hsub : insert s (Ioo s n) ⊆ Ioo r n := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact mem_Ioo.mpr ⟨hrs,hs⟩
    · obtain ⟨h1,h2⟩ := mem_Ioo.mp h
      exact mem_Ioo.mpr ⟨hrs.trans h1,h2⟩
  have hl := sum_le_sum_of_subset (f:=μ i) hsub
  rw [sum_insert (by simp)] at hl
  unfold label
  omega

lemma label_injective {i j : Fin k} {r s a b : ℕ} (hr : r < n) (ha : a < μ i r)
    (hs : s < n) (hb : b < μ j s) (he : label n μ i r a = label n μ j s b) :
    i = j ∧ r = s ∧ a = b := by
  have ord : i = j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · have hu := (within μ hr ha).trans_le (offset_step μ hij n)
      rw [he] at hu
      unfold label at hu
      omega
    · exact hij
    · have hu := (within μ hs hb).trans_le (offset_step μ hij n)
      rw [← he] at hu
      unfold label at hu
      omega
  subst j
  have eq : r = s := by
    rcases lt_trichotomy r s with h|h|h
    · exact ((row_order μ (a:=a) h hs hb).ne he.symm).elim
    · exact h
    · exact ((row_order μ (a:=b) h hr ha).ne he).elim
  subst s
  exact ⟨rfl,rfl,Nat.add_left_cancel he⟩

/-- Every label admits a weight compatible with all of its representations.
Labels outside the tableau may be given weight zero. -/
private lemma compatible (n a : ℕ) :
    ∃ d : ℕ, ∀ i : Fin k, ∀ r < n, ∀ p < μ i r, a = label n μ i r p → d = depth μ i r p := by
  by_cases h : ∃ i : Fin k, ∃ r < n, ∃ p < μ i r, a = label n μ i r p
  · obtain ⟨i,r,hr,p,hp,rfl⟩ := h
    refine ⟨depth μ i r p,?_⟩
    intro j s hs b hb he
    obtain ⟨rfl,rfl,rfl⟩ := label_injective μ hr hp hs hb he
    rfl
  · exact ⟨0,fun i r hr p hp he => (h ⟨i,r,hr,p,hp,he⟩).elim⟩

private lemma glue {i j : Fin k} {r : ℕ} (hij : i < j)
    (hi : 0 < μ i r) (hmid : ∀ l : Fin k, i < l → l < j → μ l r = 0) :
    depth μ j r 0 = depth μ i r (μ i r - 1) + 1 := by
  have hs : insert i (univ.filter (· < i)) ⊆ univ.filter (· < j) := by
    intro l hl
    rcases mem_insert.mp hl with rfl|h
    · exact mem_filter.mpr ⟨mem_univ _,hij⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp h).2 hij⟩
  have he := sum_subset (f:=fun a => μ a r) hs (by
    intro l hl ht
    exact hmid l (lt_of_not_ge (fun h => ht (by
      rcases h.eq_or_lt with h|h
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h⟩))))) (mem_filter.mp hl).2)
  rw [sum_insert (by simp)] at he
  unfold depth
  omega

theorem weights (n : ℕ) :
    ∃ w : Fin n → ℕ, ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1 := by
  choose d hd using compatible μ n
  refine ⟨fun a => d a.val,?_⟩
  intro a b hab
  change d b.val = d a.val + 1
  rcases hab with ⟨i,r,hr,p,_,hp,ha,hb⟩|⟨i,j,r,hr,hij,hi,hj,hmid,ha,hb⟩
  · rw [hd _ i r hr p (by omega) ha,hd _ i r hr _ hp hb]
    unfold depth
    omega
  · rw [hd _ i r hr (μ i r - 1) (by omega) ha,hd _ j r hr 0 hj hb]
    exact glue μ hij hi hmid

end SheetWeights

namespace SheetAction
open OMA.S_arxiv_2501_02639 Polynomial Finset

abbrev Coord (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ[X]

variable {n k : ℕ}
noncomputable def scalar (n : ℕ) (z : ℂ) : Coord n := MvPolynomial.C (C z)

noncomputable def row (w : Fin n → ℕ) (z : ℂ) (r : Fin n) : Coord n :=
  MvPolynomial.C (C (z ^ w r))

noncomputable def shift (w : Fin n → ℕ) (z : ℂ) : Coord n →+* Coord n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (compRingHom (C z * X)))
    (fun e => row w z e.1 * MvPolynomial.X e)

variable (w : Fin n → ℕ) (z : ℂ)

@[simp] lemma on_base (q : ℂ[X]) :
    shift w z (MvPolynomial.C q) = MvPolynomial.C (q.comp (C z * X)) := by
  rw [shift,MvPolynomial.eval₂Hom_C]
  rfl

@[simp] lemma on_variable (e : Fin n × Fin n) :
    shift w z (MvPolynomial.X e) = row w z e.1 * MvPolynomial.X e := by
  rw [shift,MvPolynomial.eval₂Hom_X']

lemma inverse (hz : z ≠ 0) (f : Coord n) :
    shift w z (shift w z⁻¹ f) = f := by
  have he : (shift w z).comp (shift w z⁻¹) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply,on_base,on_base,comp_assoc,mul_comp,C_comp,X_comp,
        ← mul_assoc,← C_mul,inv_mul_cancel₀ hz,map_one,one_mul,comp_X,RingHom.id_apply]
    · intro e
      rw [RingHom.comp_apply,on_variable,map_mul,on_variable,← mul_assoc,RingHom.id_apply]
      rw [row,row,on_base,C_comp,← map_mul,← map_mul,← mul_pow,inv_mul_cancel₀ hz,
        one_pow,map_one,map_one,one_mul]
  exact DFunLike.congr_fun he f

variable (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)

include hw in
lemma sheet_entry (a b : Fin n) :
    (sheetLine n μ c a b).comp (C z * X) * C (z ^ w b) =
      C (z ^ w a) * (C z * sheetLine n μ c a b) := by
  classical
  by_cases h : a = b
  · subst b
    have hn : ¬ Adj n μ a.val a.val := by
      intro ha
      have := hw a a ha
      omega
    simp only [sheetLine,nilMat,if_neg hn,map_zero,add_zero,mul_comp,C_comp,X_comp]
    ring
  · have hs : ssMat n μ c a b = 0 := Matrix.diagonal_apply_ne _ h
    unfold sheetLine
    rw [hs,map_zero,zero_mul,zero_add,C_comp]
    unfold nilMat
    split_ifs with ha
    · rw [hw a b ha,pow_succ,map_one,map_mul]
      ring
    · simp

noncomputable def col (h : Fin n → Fin n) (a : Fin n)
    (e : Fin (a.val+1) ⊕ Fin ((h a).val+1)) : Coord n :=
  match e with
  | .inl _ => scalar n z
  | .inr _ => 1

include hw in
lemma on_rank (h : Fin n → Fin n) (a r : Fin n)
    (e : Fin (a.val+1) ⊕ Fin ((h a).val+1)) :
    shift w z (rankMat (sheetLine n μ c) h a r e) =
      row w z r * (col z h a e * rankMat (sheetLine n μ c) h a r e) := by
  cases e with
  | inr j =>
    simp only [rankMat,genMat,on_variable,col,one_mul]
  | inl j =>
    simp only [rankMat,col,Matrix.mul_apply,Matrix.map_apply,genMat,
      map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [map_mul,on_base,on_variable,← mul_assoc]
    have ht := congrArg (MvPolynomial.C : ℂ[X] →+* Coord n) (sheet_entry w z μ c hw r b)
    simp only [map_mul] at ht
    change MvPolynomial.C _ * MvPolynomial.C (C (z ^ w b)) * _ = _
    rw [ht]
    unfold row scalar
    ring


include hw in
lemma on_minor (h : Fin n → Fin n) (a : Fin n)
    (f : Fin ((h a).val+2) → Fin n)
    (g : Fin ((h a).val+2) → Fin (a.val+1) ⊕ Fin ((h a).val+1)) :
    shift w z ((rankMat (sheetLine n μ c) h a).submatrix f g).det =
      (∏ i, row w z (f i)) * ((∏ j, col z h a (g j)) *
        ((rankMat (sheetLine n μ c) h a).submatrix f g).det) := by
  let A := (rankMat (sheetLine n μ c) h a).submatrix f g
  let B := Matrix.of (fun i j => col z h a (g j) * A i j)
  have he : (shift w z).mapMatrix A = Matrix.of (fun i j => row w z (f i) * B i j) := by
    apply Matrix.ext
    intro i j
    exact on_rank w z μ c hw h a (f i) (g j)
  rw [RingHom.map_det,he,Matrix.det_mul_column]
  rw [show B.det = _ from Matrix.det_mul_row (fun j => col z h a (g j)) A]

noncomputable def generators (h : Fin n → Fin n) (a : Fin n) : Set (Coord n) :=
  {m | ∃ (f : Fin ((h a).val+2) → Fin n)
    (g : Fin ((h a).val+2) → Fin (a.val+1) ⊕ Fin ((h a).val+1)),
    m = ((rankMat (sheetLine n μ c) h a).submatrix f g).det}

include hw in
lemma on_ideal (h : Fin n → Fin n) :
    hessIdeal (sheetLine n μ c) h ≤
      (hessIdeal (sheetLine n μ c) h).comap (shift w z) := by
  change (⨆ a, Ideal.span (generators μ c h a)) ≤ _
  refine iSup_le fun a => Ideal.span_le.mpr ?_
  rintro _ ⟨f,g,rfl⟩
  change shift w z ((rankMat (sheetLine n μ c) h a).submatrix f g).det ∈
    hessIdeal (sheetLine n μ c) h
  rw [on_minor w z μ c hw h a f g]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_left
  apply le_iSup (fun a => Ideal.span (generators μ c h a)) a
  exact Ideal.subset_span ⟨f,g,rfl⟩

lemma on_det :
    shift w z (genMat n).det = (∏ i, row w z i) * (genMat n).det := by
  have he : (shift w z).mapMatrix (genMat n) =
      Matrix.of (fun i j => row w z i * genMat n i j) := by
    apply Matrix.ext
    intro i j
    exact on_variable w z (i,j)
  rw [RingHom.map_det,he,Matrix.det_mul_column]

lemma weight_unit (hz : z ≠ 0) : IsUnit (∏ i, row w z i) := by
  apply IsUnit.prod_univ_iff.mpr
  intro i
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero (w i) hz)).map C).map MvPolynomial.C

lemma sat_iff (I : Ideal (Coord n)) (f : Coord n) :
    f ∈ saturation I ↔ ∃ m : ℕ, (genMat n).det^m * f ∈ I := by
  rw [saturation,Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (genMat n).det)]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    exact ⟨m,he⟩
  · rintro ⟨m,he⟩
    exact ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨m,rfl⟩,he⟩

include hw in
theorem on_saturation (hz : z ≠ 0) (h : Fin n → Fin n) :
    ∀ f ∈ saturation (hessIdeal (sheetLine n μ c) h),
      shift w z f ∈ saturation (hessIdeal (sheetLine n μ c) h) := by
  intro f hf
  obtain ⟨m,hm⟩ := (sat_iff _ _).mp hf
  have ht := on_ideal w z μ c hw h hm
  rw [Ideal.mem_comap,map_mul,map_pow,on_det,mul_pow,mul_assoc] at ht
  have hu := weight_unit w z hz
  exact (sat_iff _ _).mpr ⟨m,(Ideal.unit_mul_mem_iff_mem _ (hu.pow m)).mp ht⟩

end SheetAction

namespace SheetAction
open OMA.S_arxiv_2501_02639 Polynomial SheetScaling

variable {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n)

noncomputable def dilation (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1) :
    Action (MvPolynomial.C : ℂ[X] →+* Coord n)
      (saturation (hessIdeal (sheetLine n μ c) h)) where
  up := shift w 2
  down := shift w (2:ℂ)⁻¹
  cancel := inverse w 2 (by norm_num)
  up_base := on_base w 2
  down_base := on_base w (2:ℂ)⁻¹
  up_mem := on_saturation w 2 μ c hw (by norm_num) h
  down_mem := on_saturation w (2:ℂ)⁻¹ μ c hw (by norm_num) h

/-- One exponent works for all polynomials and all torsion classes at once. -/
theorem torsion_at_zero :
    ∃ a : ℕ, ∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n,
      MvPolynomial.C q * f ∈ saturation (hessIdeal (sheetLine n μ c) h) →
      MvPolynomial.C (X^a) * f ∈ saturation (hessIdeal (sheetLine n μ c) h) := by
  obtain ⟨w,hw⟩ := SheetWeights.weights μ n
  exact power_annihilator _ _ (dilation μ c h w hw)

theorem single_test :
    (∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n,
      MvPolynomial.C q * f ∈ saturation (hessIdeal (sheetLine n μ c) h) →
      f ∈ saturation (hessIdeal (sheetLine n μ c) h)) ↔
    (∀ f : Coord n, MvPolynomial.C X * f ∈ saturation (hessIdeal (sheetLine n μ c) h) →
      f ∈ saturation (hessIdeal (sheetLine n μ c) h)) := by
  obtain ⟨w,hw⟩ := SheetWeights.weights μ n
  exact cancel_iff _ _ (dilation μ c h w hw)

end SheetAction

/-!
# Isolating one weight in a graded family

The ambient ring need not be a domain. The only required units are
the differences of the weights, which are distinct complex scalars.
-/
namespace Specialization
open Finset

variable {R : Type*} [CommRing R]

def Split (σ : R →+* R) (v : ℕ → R) (f : R) : Prop :=
  ∃ s : Finset ℕ, ∃ y : ℕ → R,
    f = ∑ i ∈ s, y i ∧ ∀ i ∈ s, σ (y i) = v i * y i

variable {σ : R →+* R} {v : ℕ → R}

lemma split_of_eigen {d : ℕ} {f : R} (h : σ f = v d * f) :
    Split σ v f := by
  refine ⟨{d},fun _ => f,by simp,?_⟩
  intro i hi
  obtain rfl := mem_singleton.mp hi
  exact h

private lemma lift_sum (s t : Finset ℕ) (h : s ⊆ t) (y : ℕ → R) :
    ∑ i ∈ t, (if i ∈ s then y i else 0) = ∑ i ∈ s, y i := by
  rw [← sum_filter]
  have he : t.filter (· ∈ s) = s := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  rw [he]

lemma Split.add {f g : R} (h : Split σ v f) (h' : Split σ v g) :
    Split σ v (f+g) := by
  obtain ⟨s,y,rfl,hy⟩ := h
  obtain ⟨t,z,rfl,hz⟩ := h'
  refine ⟨s ∪ t,fun i => (if i ∈ s then y i else 0) + (if i ∈ t then z i else 0),?_,?_⟩
  · rw [sum_add_distrib,lift_sum s _ subset_union_left,lift_sum t _ subset_union_right]
  · intro i hi
    rw [map_add,mul_add]
    congr 1
    · by_cases h : i ∈ s <;> simp [h,hy]
    · by_cases h : i ∈ t <;> simp [h,hz]

lemma Split.mul_eigen {f g : R} (h : Split σ v f)
    (hv : ∀ i d : ℕ, v (i+d) = v i * v d) {d : ℕ} (hg : σ g = v d * g) :
    Split σ v (f*g) := by
  obtain ⟨s,y,rfl,hy⟩ := h
  have hinj : Function.Injective (fun i : ℕ => i + d) := fun _ _ => Nat.add_right_cancel
  refine ⟨s.image (· + d),fun i => y (i-d) * g,?_,?_⟩
  · rw [sum_image hinj.injOn,sum_mul]
    simp
  · intro i hi
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    simp only [Nat.add_sub_cancel]
    rw [map_mul,hy i hi',hg,hv]
    ring

/-- A stable ideal contains a sum of vectors of distinct weights only if
it contains all the terms. -/
theorem isolate {I : Ideal R} (hI : ∀ f ∈ I, σ f ∈ I)
    (hv : ∀ i, σ (v i) = v i) (hsep : ∀ i j : ℕ, i ≠ j → IsUnit (v i - v j))
    {s : Finset ℕ} {y : ℕ → R} (hy : ∀ i ∈ s, σ (y i) = v i * y i)
    (hs : ∑ i ∈ s, y i ∈ I) : ∀ i ∈ s, y i ∈ I := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | @insert a s hnot ih =>
    let z (i : ℕ) := (v i - v a) * y i
    have hy' (i : ℕ) (hi : i ∈ s) := hy i (mem_insert_of_mem hi)
    have hz (i : ℕ) (hi : i ∈ s) : σ (z i) = v i * z i := by
      unfold z
      rw [map_mul,map_sub,hv,hv,hy' i hi]
      ring
    rw [sum_insert hnot] at hs
    have hz' : ∑ i ∈ s, z i ∈ I := by
      have h := I.sub_mem (hI _ hs) (I.mul_mem_left (v a) hs)
      rw [map_add,map_sum,hy a (mem_insert_self _ _),mul_add,add_sub_add_left_eq_sub,
        Finset.mul_sum,← Finset.sum_sub_distrib] at h
      have he : ∑ i ∈ s, z i = ∑ i ∈ s, (σ (y i) - v a * y i) :=
        sum_congr rfl (fun i hi => by unfold z; rw [hy' i hi,sub_mul])
      rwa [he]
    have hrest (i : ℕ) (hi : i ∈ s) : y i ∈ I :=
      (I.unit_mul_mem_iff_mem (hsep i a (by rintro rfl; exact hnot hi))).mp (ih hz hz' i hi)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi'
    · exact (I.add_mem_iff_left (I.sum_mem hrest)).mp hs
    · exact hrest i hi'

/-- The same conclusion holds after multiplication by a common factor
which itself has a unit weight. -/
theorem isolate_mul {I : Ideal R} (hI : ∀ f ∈ I, σ f ∈ I)
    (hv : ∀ i, σ (v i) = v i) (hsep : ∀ i j : ℕ, i ≠ j → IsUnit (v i - v j))
    {s : Finset ℕ} {y : ℕ → R} (hy : ∀ i ∈ s, σ (y i) = v i * y i)
    {t u : R} (ht : σ t = u*t) (hu : IsUnit u) (hu' : σ u = u)
    (hs : t * ∑ i ∈ s, y i ∈ I) : ∀ i ∈ s, t*y i ∈ I := by
  rw [Finset.mul_sum] at hs
  refine isolate (σ:=σ) (v:=fun i => u * v i) hI ?_ ?_ ?_ hs
  · intro i
    rw [map_mul,hu',hv]
  · intro i j hij
    rw [← mul_sub]
    exact hu.mul (hsep i j hij)
  · intro i hi
    rw [map_mul,ht,hy i hi]
    ring


/-- Both entries have the same finite decomposition, with the second
entry reweighted according to the eigenvalues. -/
def Pair (σ : R →+* R) (v C : ℕ → R) (f g : R) : Prop :=
  ∃ s : Finset ℕ, ∃ y : ℕ → R,
    f = ∑ i ∈ s, y i ∧ g = ∑ i ∈ s, C i * y i ∧ ∀ i ∈ s, σ (y i) = v i * y i

variable {C : ℕ → R}

lemma pair_eigen {d : ℕ} {f : R} (h : σ f = v d * f) (C : ℕ → R) :
    Pair σ v C f (C d * f) := by
  refine ⟨{d},fun _ => f,by simp,by simp,?_⟩
  intro i hi
  obtain rfl := mem_singleton.mp hi
  exact h

lemma Pair.add {f g x y : R} (h : Pair σ v C f x) (h' : Pair σ v C g y) :
    Pair σ v C (f+g) (x+y) := by
  obtain ⟨s,a,rfl,rfl,ha⟩ := h
  obtain ⟨t,b,rfl,rfl,hb⟩ := h'
  refine ⟨s ∪ t,fun i => (if i ∈ s then a i else 0) + (if i ∈ t then b i else 0),?_,?_,?_⟩
  · rw [sum_add_distrib,lift_sum s _ subset_union_left,lift_sum t _ subset_union_right]
  · simp only [mul_add,mul_ite,mul_zero]
    rw [sum_add_distrib,lift_sum s _ subset_union_left (fun i => C i * a i),
      lift_sum t _ subset_union_right (fun i => C i * b i)]
  · intro i hi
    rw [map_add,mul_add]
    congr 1
    · by_cases h : i ∈ s <;> simp [h,ha]
    · by_cases h : i ∈ t <;> simp [h,hb]

lemma Pair.preserve {I : Ideal R} (hI : ∀ f ∈ I, σ f ∈ I)
    (hv : ∀ i, σ (v i) = v i) (hsep : ∀ i j : ℕ, i ≠ j → IsUnit (v i - v j))
    {f g : R} (h : Pair σ v C f g) (hf : f ∈ I) : g ∈ I := by
  obtain ⟨s,y,rfl,rfl,hy⟩ := h
  exact I.sum_mem fun i hi => I.mul_mem_left _ (isolate hI hv hsep hy hf i hi)

private lemma pair_cancel {s : Finset ℕ} {y : ℕ → R}
    (hy : ∀ i ∈ s, σ (y i) = v i * y i)
    {t : R} (ht : σ t = v 1 * t) (hstep : ∀ i, v (i+1) = v i * v 1)
    {N : ℕ} (hN : ∀ i ∈ s, i < N) :
    Pair σ v (fun i => t^(N-i)) ((1-t)*∑ i ∈ s, y i) 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,fun _ => 0,by simp,by simp,by simp⟩
  | @insert a s ha ih =>
    have hi := hy a (mem_insert_self _ _)
    have hl := hN a (mem_insert_self _ _)
    have he : σ (-(t*y a)) = v (a+1) * (-(t*y a)) := by
      rw [map_neg,map_mul,ht,hi,hstep a]; ring
    let F := fun i => t^(N-i)
    have hp := (pair_eigen hi F).add (pair_eigen he F)
    have hzero : F a * y a + F (a+1) * (-(t*y a)) = 0 := by
      unfold F
      rw [show N-a = (N-(a+1))+1 by omega,pow_succ]
      ring
    rw [hzero,show y a + -(t*y a) = (1-t)*y a by ring] at hp
    have hrest := ih (fun i h => hy i (mem_insert_of_mem h))
      (fun i h => hN i (mem_insert_of_mem h))
    rw [sum_insert ha,mul_add]
    simpa only [add_zero] using hp.add hrest

/-- A homogeneous element specializes into the fiber ideal at one
exactly when a power of t annihilates its residue class. -/
theorem one_iff_power {I : Ideal R} (hI : ∀ f ∈ I, σ f ∈ I)
    (hv : ∀ i, σ (v i) = v i) (hsep : ∀ i j : ℕ, i ≠ j → IsUnit (v i - v j))
    (hall : ∀ f, Split σ v f)
    {t : R} (ht : σ t = v 1 * t) (hstep : ∀ i, v (i+1) = v i * v 1)
    {d : ℕ} {f : R} (he : σ f = v d * f) :
    (∃ g, f - (t-1) * g ∈ I) ↔ ∃ a : ℕ, t^a * f ∈ I := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨s,y,rfl,hy⟩ := hall g
    let N := s.sup id + 1
    have hn (i : ℕ) (hi : i ∈ s) : i < N := Nat.lt_succ_of_le (le_sup (f:=id) hi)
    have hp := (pair_eigen he (fun i => t^(N-i))).add (pair_cancel hy ht hstep hn)
    rw [add_zero,show f + (1-t)*(∑ i ∈ s, y i) = f - (t-1)*(∑ i ∈ s, y i) by ring] at hp
    exact ⟨N-d,hp.preserve hI hv hsep hg⟩
  · rintro ⟨a,ha⟩
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow t 1 a
    rw [one_pow] at hu
    use -(u*f)
    have heq : f - (t-1) * -(u*f) = t^a * f := by
      rw [show f - (t-1) * -(u*f) = f + ((t-1)*u)*f by ring,← hu]
      ring
    rwa [heq]


/-- Vanishing after specialization is a linear condition, so it can be
checked separately on components of the same degree. -/
lemma descend {I : Ideal R} {t : R} {s : Finset ℕ} {y : ℕ → R}
    (H : ∀ i ∈ s, ∃ g, y i - t * g ∈ I) :
    ∃ g, (∑ i ∈ s, y i) - t * g ∈ I := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu⟩ := H a (mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun i hi => H i (mem_insert_of_mem hi))
    refine ⟨u+w,?_⟩
    rw [sum_insert ha,mul_add,add_sub_add_comm]
    exact I.add_mem hu hw

/-- If every t-power torsion class is divisible by t and some fixed power
annihilates all of them, then all such classes vanish. -/
theorem collapse (I : Ideal R) (t : R) (a : ℕ)
    (ha : ∀ (f : R) (j : ℕ), t^j * f ∈ I → t^a * f ∈ I)
    (ht : ∀ (f : R) (j : ℕ), t^j * f ∈ I → ∃ g, f - t * g ∈ I) :
    ∀ (f : R) (j : ℕ), t^j * f ∈ I → f ∈ I := by
  induction a with
  | zero => intro f j hf; simpa using ha f j hf
  | succ a ih =>
    apply ih
    intro f j hf
    obtain ⟨g,hg⟩ := ht f j hf
    have hpow : t^(j+1)*g ∈ I := by
      have h := I.sub_mem hf (I.mul_mem_left (t^j) hg)
      rw [mul_sub,sub_sub_cancel,← mul_assoc,← pow_succ] at h
      exact h
    have hu := I.add_mem (I.mul_mem_left (t^a) hg) (ha g _ hpow)
    rwa [mul_sub,pow_succ,← mul_assoc,sub_add_cancel] at hu

/-- Thus testing on the two fibers at one and at zero suffices. -/
theorem comparison {I : Ideal R} (hI : ∀ f ∈ I, σ f ∈ I)
    (hv : ∀ i, σ (v i) = v i) (hsep : ∀ i j : ℕ, i ≠ j → IsUnit (v i - v j))
    (hall : ∀ f, Split σ v f) {t : R} (ht : σ t = v 1 * t)
    (hunit : IsUnit (v 1)) (hstep : ∀ i, v (i+1) = v i * v 1)
    (a : ℕ) (ha : ∀ (f : R) (j : ℕ), t^j * f ∈ I → t^a * f ∈ I) :
    (∀ (f : R) (j : ℕ), t^j * f ∈ I → f ∈ I) ↔
    (∀ (d : ℕ) (f : R), σ f = v d * f →
      (∃ g, f - (t-1) * g ∈ I) → ∃ g, f - t * g ∈ I) := by
  constructor
  · intro H d f he he1
    obtain ⟨j,hj⟩ := (one_iff_power hI hv hsep hall ht hstep he).mp he1
    exact ⟨0,by simpa using H f j hj⟩
  · intro H
    apply collapse I t a ha
    intro f j hf
    obtain ⟨s,y,rfl,hy⟩ := hall f
    have hpow : σ (t^j) = v 1 ^ j * t ^ j := by rw [map_pow,ht,mul_pow]
    have hi := isolate_mul hI hv hsep hy hpow (hunit.pow j) (by rw [map_pow,hv]) hf
    apply descend
    exact fun i hh => H i _ (hy i hh)
      ((one_iff_power hI hv hsep hall ht hstep (hy i hh)).mpr ⟨j,hi i hh⟩)

end Specialization

namespace SheetAction
open OMA.S_arxiv_2501_02639 Polynomial SheetScaling Specialization

variable {n k : ℕ} (w : Fin n → ℕ)

noncomputable def eig (n i : ℕ) : Coord n := scalar n ((2:ℂ)^i)
noncomputable def param (n : ℕ) : Coord n := MvPolynomial.C X

lemma eig_add (n i d : ℕ) : eig n (i+d) = eig n i * eig n d := by
  unfold eig scalar
  rw [pow_add,map_mul,map_mul]

lemma eig_fixed (i : ℕ) : shift w 2 (eig n i) = eig n i := by
  unfold eig scalar
  rw [on_base,C_comp]

lemma eig_sep (n i j : ℕ) (hij : i ≠ j) : IsUnit (eig n i - eig n j) := by
  have hn : (2:ℂ)^i - 2^j ≠ 0 := sub_ne_zero.mpr (fun h => hij (pow_two_injective h))
  unfold eig scalar
  rw [← map_sub,← map_sub]
  exact ((isUnit_iff_ne_zero.mpr hn).map C).map MvPolynomial.C

lemma eig_one_unit (n : ℕ) : IsUnit (eig n 1) :=
  ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ)^1 ≠ 0)).map C).map MvPolynomial.C

lemma param_rule : shift w 2 (param n) = eig n 1 * param n := by
  unfold param eig scalar
  rw [on_base,X_comp,map_mul,pow_one]

lemma split_coeff (q : ℂ[X]) :
    Split (shift w 2) (eig n) (MvPolynomial.C q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial i x =>
    apply split_of_eigen (d:=i)
    rw [on_base,← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← C_pow]
    unfold eig scalar
    simp only [map_mul]
    ring

lemma split_all (f : Coord n) : Split (shift w 2) (eig n) f := by
  induction f using MvPolynomial.induction_on with
  | C q => exact split_coeff w q
  | add f g hf hg => exact hf.add hg
  | mul_X p e hp =>
    apply hp.mul_eigen (eig_add n) (d:=w e.1)
    exact on_variable w 2 e

variable (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n)

/-- An exact criterion phrased using only membership after setting the
parameter to one and to zero, respectively. The same compatible weights
are used for every degree and every polynomial. -/
theorem two_fibers (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1) :
    let I := saturation (hessIdeal (sheetLine n μ c) h)
    (∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n, MvPolynomial.C q * f ∈ I → f ∈ I) ↔
    (∀ (d : ℕ) (f : Coord n), shift w 2 f = eig n d * f →
      (∃ g, f - (param n - 1) * g ∈ I) → ∃ g, f - param n * g ∈ I) := by
  let I := saturation (hessIdeal (sheetLine n μ c) h)
  obtain ⟨a,ha⟩ := torsion_at_zero μ c h
  have hp (f : Coord n) (j : ℕ) (hf : param n ^ j * f ∈ I) : param n ^ a * f ∈ I := by
    unfold param at hf ⊢
    rw [← map_pow] at hf ⊢
    exact ha (X^j) (pow_ne_zero _ X_ne_zero) f hf
  have hI : ∀ f ∈ I, shift w 2 f ∈ I := on_saturation w 2 μ c hw (by norm_num) h
  have ht := comparison hI (eig_fixed w) (eig_sep n) (split_all w)
    (param_rule w) (eig_one_unit n) (fun i => eig_add n i 1) a hp
  refine Iff.trans ?_ ht
  constructor
  · intro H f j hf
    apply H (X^j) (pow_ne_zero _ X_ne_zero)
    rwa [map_pow]
  · intro H
    refine (single_test μ c h).mpr ?_
    intro f hf
    exact H f 1 (by rw [pow_one]; exact hf)

end SheetAction

namespace SheetSlices
open SheetAction OMA.S_arxiv_2501_02639 Polynomial Finset Specialization
variable {n k : ℕ}

abbrev Base (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

noncomputable def spec (z : ℂ) : Coord n →+* Base n :=
  MvPolynomial.map (evalRingHom z)

noncomputable def constLift : Base n →+* Coord n := MvPolynomial.map C

noncomputable def weight (d : ℕ) : Base n := MvPolynomial.C ((2:ℂ)^d)

noncomputable def act (w : Fin n → ℕ) : Base n →+* Base n :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun e => weight (w e.1) * MvPolynomial.X e)

variable (w : Fin n → ℕ)

@[simp] lemma spec_param (z : ℂ) :
    spec z (param n) = MvPolynomial.C z := by
  simp [spec,param]

@[simp] lemma spec_eig (z : ℂ) (d : ℕ) :
    spec z (eig n d) = weight d := by
  simp [spec,eig,scalar,weight]

@[simp] lemma spec_lift (z : ℂ) (f : Base n) : spec z (constLift f) = f := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [spec,constLift]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f e hf => rw [map_mul,map_mul,hf]; simp [spec,constLift]

lemma lift_zero_sub (f : Coord n) : param n ∣ f - constLift (spec 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    have h : X ∣ q - C (q.eval 0) := by
      simpa using (X_sub_C_dvd_sub_C_eval (p:=q) (a:=(0:ℂ)))
    simpa [spec,constLift,param] using (map_dvd (MvPolynomial.C : ℂ[X] →+* Coord n) h)
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f e hf =>
    rw [map_mul,map_mul,show constLift (spec 0 (MvPolynomial.X e)) = MvPolynomial.X e
      by simp [constLift,spec],← sub_mul]
    exact dvd_mul_of_dvd_left hf _

lemma spec_zero_shift (f : Coord n) : spec 0 (shift w 2 f) = act w (spec 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    rw [on_base]
    simp [spec,act,eval_comp]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f e hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf,on_variable]
    simp [spec,act,row,weight]

lemma lift_act (f : Base n) : shift w 2 (constLift f) = constLift (act w f) := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [constLift,act]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f e hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf]
    simp [constLift,act,row,weight]

lemma lift_homogeneous {d : ℕ} {f : Base n} (he : act w f = weight d * f) :
    shift w 2 (constLift f) = eig n d * constLift f := by
  rw [lift_act,he,map_mul]
  simp [weight,eig,scalar,constLift]

lemma lowering {d : ℕ} {f g : Coord n} (he : shift w 2 f = eig n d * f)
    (hg : f - constLift (spec 0 f) = param n * g) :
    eig n 1 * shift w 2 g = eig n d * g := by
  have hz : act w (spec 0 f) = weight d * spec 0 f := by
    rw [← spec_zero_shift,he,map_mul,spec_eig]
  have hp : param n ≠ 0 := MvPolynomial.C_ne_zero.mpr X_ne_zero
  apply mul_left_cancel₀ hp
  have hh := congrArg (shift w 2) hg
  rw [map_sub,he,lift_homogeneous w hz,← mul_sub,hg,map_mul,param_rule] at hh
  convert hh.symm using 1 <;> ring

/-- Nonnegative row weights preclude a nonzero component of weight minus one. -/
lemma no_negative (g : Coord n) (hg : eig n 1 * shift w 2 g = eig n 0 * g) :
    g = 0 := by
  obtain ⟨s,y,rfl,hy⟩ := split_all w g
  let z (i : ℕ) := (eig n (i+1) - eig n 0) * y i
  have hz (i : ℕ) (hi : i ∈ s) : shift w 2 (z i) = eig n i * z i := by
    unfold z
    rw [map_mul,map_sub,eig_fixed,eig_fixed,hy i hi]
    ring
  have hu : ∑ i ∈ s, z i ∈ (⊥ : Ideal (Coord n)) := by
    rw [Ideal.mem_bot]
    calc
      _ = ∑ i ∈ s, (eig n 1 * shift w 2 (y i) - eig n 0 * y i) := by
        apply sum_congr rfl
        intro i hi
        unfold z
        rw [hy i hi,eig_add]
        ring
      _ = 0 := by rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← map_sum,hg,sub_self]
  have hb : ∀ f ∈ (⊥ : Ideal (Coord n)), shift w 2 f ∈ (⊥ : Ideal (Coord n)) := by simp
  have hi := isolate hb (eig_fixed w) (eig_sep n) hz hu
  apply sum_eq_zero
  intro i h
  exact Ideal.mem_bot.mp ((Ideal.unit_mul_mem_iff_mem _ (eig_sep n (i+1) 0 (by omega))).mp
    (hi i h))

lemma eval_top {d : ℕ} {f : Coord n} (he : shift w 2 f = eig n d * f) :
    act w (spec 0 f) = weight d * spec 0 f := by
  rw [← spec_zero_shift,he,map_mul,spec_eig]

/-- The two specializations of a homogeneous polynomial differ by a sum
of row eigenvectors of strictly smaller weights. -/
theorem leading {d : ℕ} {f : Coord n} (he : shift w 2 f = eig n d * f) :
    ∃ s : Finset ℕ, ∃ y : ℕ → Base n, spec 1 f = spec 0 f + ∑ i ∈ s, y i ∧
      ∀ i ∈ s, i < d ∧ act w (y i) = weight i * y i := by
  obtain ⟨g,hg⟩ := lift_zero_sub f
  have hl := lowering w he hg
  have hf : spec 1 f = spec 0 f + spec 1 g := by
    have h := congrArg (spec (n:=n) 1) hg
    rw [map_sub,spec_lift,map_mul,spec_param,map_one,one_mul] at h
    exact sub_eq_iff_eq_add'.mp h
  induction d generalizing f g with
  | zero =>
    rw [no_negative w g hl,map_zero,add_zero] at hf
    exact ⟨∅,fun _ => 0,by simpa using hf,by simp⟩
  | succ d ih =>
    have he' : shift w 2 g = eig n d * g := by
      rw [eig_add,mul_comm (eig n d),mul_assoc] at hl
      exact (eig_one_unit n).mul_right_inj.mp hl
    obtain ⟨g',hg'⟩ := lift_zero_sub g
    have hl' := lowering w he' hg'
    have hf' : spec 1 g = spec 0 g + spec 1 g' := by
      have h := congrArg (spec (n:=n) 1) hg'
      rw [map_sub,spec_lift,map_mul,spec_param,map_one,one_mul] at h
      exact sub_eq_iff_eq_add'.mp h
    obtain ⟨s,y,hs,hy⟩ := ih he' g' hg' hl' hf'
    have hn : d ∉ s := fun h => (lt_irrefl d) (hy d h).1
    refine ⟨insert d s,fun i => if i = d then spec 0 g else y i,?_,?_⟩
    · rw [hf,hs,sum_insert hn,if_pos rfl]
      congr 2
      apply sum_congr rfl
      exact fun i hi => (if_neg (ne_of_lt (hy i hi).1)).symm
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa using And.intro (Nat.lt_succ_self i) (eval_top w he')
      · simp [ne_of_lt (hy i hi).1,Nat.lt_succ_of_lt (hy i hi).1,(hy i hi).2]

/-- Membership in the determinant saturation of the specialized raw ideal.
The variable t has disappeared from this polynomial ring. -/
def Fixed (I : Ideal (Coord n)) (z : ℂ) (p : Base n) : Prop :=
  ∃ m : ℕ, spec z (genMat n).det ^ m * p ∈ Ideal.map (spec z) I

lemma fixed_of_mem {I : Ideal (Coord n)} {f : Coord n}
    (hf : f ∈ saturation I) (z : ℂ) : Fixed I z (spec z f) := by
  obtain ⟨m,hm⟩ := (sat_iff _ _).mp hf
  refine ⟨m,?_⟩
  rw [← map_pow,← map_mul]
  exact Ideal.mem_map_of_mem _ hm

lemma fixed_one {I : Ideal (Coord n)} {f : Coord n} {j : ℕ}
    (hf : param n ^ j * f ∈ saturation I) : Fixed I 1 (spec 1 f) := by
  simpa only [map_mul,map_pow,spec_param,map_one,one_pow,one_mul] using fixed_of_mem hf 1

lemma ker_spec (z : ℂ) (f : Coord n) :
    param n - scalar n z ∣ f - constLift (spec z f) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    simpa [spec,constLift,param,scalar] using
      (map_dvd (MvPolynomial.C : ℂ[X] →+* Coord n)
        (X_sub_C_dvd_sub_C_eval (p:=q) (a:=z)))
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f e hf =>
    rw [map_mul,map_mul,show constLift (spec z (MvPolynomial.X e)) = MvPolynomial.X e
      by simp [constLift,spec],← sub_mul]
    exact dvd_mul_of_dvd_left hf _

theorem fixed_iff (I : Ideal (Coord n)) (z : ℂ) (f : Coord n) :
    Fixed I z (spec z f) ↔
      ∃ (m : ℕ) (g : Coord n), (genMat n).det ^ m * f - (param n - scalar n z) * g ∈ I := by
  constructor
  · rintro ⟨m,hm⟩
    rw [← map_pow,← map_mul,Ideal.mem_map_iff_of_surjective _
      (fun p => ⟨constLift p,spec_lift z p⟩)] at hm
    obtain ⟨u,hu,hu'⟩ := hm
    have hh := ker_spec z ((genMat n).det ^ m * f - u)
    rw [map_sub,hu',sub_self,map_zero,sub_zero] at hh
    obtain ⟨g,hg⟩ := hh
    refine ⟨m,g,?_⟩
    rwa [← hg,sub_sub_cancel]
  · rintro ⟨m,g,hg⟩
    have hx := Ideal.mem_map_of_mem (spec z) hg
    have hz : spec z (scalar n z) = MvPolynomial.C z := by simp [scalar,spec]
    rw [map_sub,map_mul,map_pow,map_mul,map_sub,spec_param,hz,sub_self,zero_mul,sub_zero] at hx
    exact ⟨m,hx⟩

lemma det_cancel (I : Ideal (Coord n)) (m : ℕ) (f : Coord n)
    (hf : (genMat n).det ^ m * f ∈ saturation I) : f ∈ saturation I := by
  obtain ⟨j,hj⟩ := (sat_iff _ _).mp hf
  refine (sat_iff _ _).mpr ⟨j+m,?_⟩
  rwa [pow_add,mul_assoc]

theorem collapse_det {R : Type*} [CommRing R] (I : Ideal R) (t D : R) (a : ℕ)
    (hc : ∀ (m : ℕ) (f : R), D^m * f ∈ I → f ∈ I)
    (ha : ∀ (f : R) (j : ℕ), t^j * f ∈ I → t^a * f ∈ I)
    (ht : ∀ (f : R) (j : ℕ), t^j * f ∈ I → ∃ (m : ℕ) (g : R), D^m * f - t * g ∈ I) :
    ∀ (f : R) (j : ℕ), t^j * f ∈ I → f ∈ I := by
  induction a with
  | zero => intro f j hf; simpa using ha f j hf
  | succ a ih =>
    apply ih
    intro f j hf
    obtain ⟨m,g,hg⟩ := ht f j hf
    have hpow : t^(j+1)*g ∈ I := by
      have h := I.sub_mem (I.mul_mem_left (D^m) hf) (I.mul_mem_left (t^j) hg)
      rw [mul_left_comm (D^m),mul_sub,sub_sub_cancel,← mul_assoc,← pow_succ] at h
      exact h
    have hu := I.add_mem (I.mul_mem_left (t^a) hg) (ha g _ hpow)
    apply hc m
    rwa [mul_sub,pow_succ,← mul_assoc (t^a) t,sub_add_cancel,mul_left_comm (t^a)] at hu

/-- A condition on two ideals in the ordinary complex polynomial ring.
The highest weight part of each equation in the fiber at one should be an
equation in the fiber at zero. Saturation is taken separately on each fiber. -/
def Initial (w : Fin n → ℕ) (I : Ideal (Coord n)) : Prop :=
  ∀ (d : ℕ) (p : Base n), act w p = weight d * p →
    ∀ (u : Finset ℕ) (q : ℕ → Base n),
      (∀ i ∈ u, i < d ∧ act w (q i) = weight i * q i) →
      Fixed I 1 (p + ∑ i ∈ u, q i) → Fixed I 0 p

lemma fixed_add {I : Ideal (Coord n)} {p q : Base n} {z : ℂ}
    (hp : Fixed I z p) (hq : Fixed I z q) : Fixed I z (p+q) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  let D := spec z (genMat n).det
  let J := Ideal.map (spec z) I
  refine ⟨a+b,?_⟩
  rw [mul_add,pow_add,mul_assoc,mul_assoc,mul_left_comm _ _ p]
  exact J.add_mem (J.mul_mem_left (D^b) ha) (J.mul_mem_left (D^a) hb)

lemma fixed_sum {I : Ideal (Coord n)} (z : ℂ) {s : Finset ℕ} {p : ℕ → Base n}
    (h : ∀ i ∈ s, Fixed I z (p i)) : Fixed I z (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact fixed_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ) (h : Fin n → Fin n)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)

include hw in
theorem pieces :
    let I := hessIdeal (sheetLine n μ c) h
    ∀ (f : Coord n) (j : ℕ), param n ^ j * f ∈ saturation I →
      ∃ s : Finset ℕ, ∃ p : ℕ → Base n, spec 0 f = ∑ d ∈ s, p d ∧
        ∀ d ∈ s, act w (p d) = weight d * p d ∧
          ∃ u : Finset ℕ, ∃ q : ℕ → Base n,
            (∀ i ∈ u, i < d ∧ act w (q i) = weight i * q i) ∧
            Fixed I 1 (p d + ∑ i ∈ u, q i) := by
  intro I f j hf
  obtain ⟨s,y,rfl,hy⟩ := split_all w f
  have hpow : shift w 2 (param n ^ j) = eig n 1 ^ j * param n ^ j := by
    rw [map_pow,param_rule,mul_pow]
  have hI : ∀ g ∈ saturation I, shift w 2 g ∈ saturation I :=
    on_saturation w 2 μ c hw (by norm_num) h
  have hi := isolate_mul hI (eig_fixed w) (eig_sep n) hy hpow ((eig_one_unit n).pow j)
    (by rw [map_pow,eig_fixed]) hf
  refine ⟨s,fun i => spec 0 (y i),map_sum _ _ _,?_⟩
  intro d hd
  obtain ⟨u,q,he,hq⟩ := leading w (hy d hd)
  refine ⟨eval_top w (hy d hd),u,q,hq,?_⟩
  rw [← he]
  exact fixed_one (hi d hd)

include hw in
theorem cancel_of_initial (hi : Initial w (hessIdeal (sheetLine n μ c) h)) :
    let I := hessIdeal (sheetLine n μ c) h
    ∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n, MvPolynomial.C q * f ∈ saturation I →
      f ∈ saturation I := by
  intro I
  obtain ⟨a,ha⟩ := torsion_at_zero μ c h
  have hb (f : Coord n) (j : ℕ) (hf : param n ^ j * f ∈ saturation I) :
      param n ^ a * f ∈ saturation I := by
    unfold param at hf ⊢
    rw [← map_pow] at hf ⊢
    exact ha (X^j) (pow_ne_zero _ X_ne_zero) f hf
  have ht (f : Coord n) (j : ℕ) (hf : param n ^ j * f ∈ saturation I) :
      ∃ (m : ℕ) (g : Coord n), (genMat n).det ^ m * f - param n * g ∈ saturation I := by
    obtain ⟨s,p,he,hp⟩ := pieces w μ c h hw f j hf
    have hu : Fixed I 0 (spec 0 f) := by
      rw [he]
      apply fixed_sum
      intro d hd
      obtain ⟨he',u,q,hq,h1⟩ := hp d hd
      exact hi d _ he' u q hq h1
    obtain ⟨m,g,hg⟩ := (fixed_iff I 0 f).mp hu
    rw [scalar,map_zero,map_zero,sub_zero] at hg
    exact ⟨m,g,(sat_iff _ _).mpr ⟨0,by simpa using hg⟩⟩
  intro q hq f hf
  apply collapse_det (saturation I) (param n) (genMat n).det a (det_cancel I) hb ht f a
  unfold param
  rw [← map_pow]
  exact ha q hq f hf

lemma homogeneous_det :
    shift w 2 (genMat n).det = eig n (∑ i, w i) * (genMat n).det := by
  rw [on_det]
  unfold row eig scalar
  rw [← map_prod,← map_prod,Finset.prod_pow_eq_pow_sum]

lemma homogenize (d : ℕ) (p : Base n) (hp : act w p = weight d * p)
    (u : Finset ℕ) (q : ℕ → Base n) (hq : ∀ i ∈ u, i < d ∧ act w (q i) = weight i * q i) :
    ∃ f : Coord n, shift w 2 f = eig n d * f ∧ spec 0 f = p ∧
      spec 1 f = p + ∑ i ∈ u, q i := by
  refine ⟨constLift p + ∑ i ∈ u, param n ^ (d-i) * constLift (q i),?_,?_,?_⟩
  · rw [map_add,mul_add,lift_homogeneous w hp,map_sum,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have he : eig n 1 ^ (d-i) * eig n i = eig n d := by
      have hpow : eig n 1 ^ (d-i) = eig n (d-i) := by
        unfold eig scalar
        rw [← map_pow,← map_pow,pow_one]
      rw [hpow,← eig_add,Nat.sub_add_cancel (hq i hi).1.le]
    rw [map_mul,map_pow,param_rule,mul_pow,lift_homogeneous w (hq i hi).2,
      ← he]
    ring
  · rw [map_add,spec_lift,map_sum]
    suffices ∑ i ∈ u, spec 0 (param n ^ (d-i) * constLift (q i)) = 0 by
      rw [this,add_zero]
    apply sum_eq_zero
    intro i hi
    rw [map_mul,map_pow,spec_param,map_zero,zero_pow (Nat.sub_ne_zero_of_lt (hq i hi).1),
      zero_mul]
  · simp only [map_add,map_sum,map_mul,map_pow,spec_param,map_one,one_pow,one_mul,spec_lift]

include hw in
theorem initial_of_cancel
    (hc : ∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n,
      MvPolynomial.C q * f ∈ saturation (hessIdeal (sheetLine n μ c) h) →
      f ∈ saturation (hessIdeal (sheetLine n μ c) h)) :
    Initial w (hessIdeal (sheetLine n μ c) h) := by
  let I := hessIdeal (sheetLine n μ c) h
  intro d p hp u q hq h1
  obtain ⟨f,he,h0,h1'⟩ := homogenize w d p hp u q hq
  rw [← h1'] at h1
  obtain ⟨m,g,hg⟩ := (fixed_iff I 1 f).mp h1
  rw [scalar,map_one,map_one] at hg
  have hm : shift w 2 ((genMat n).det ^ m * f) =
      eig n ((∑ i, w i) * m + d) * ((genMat n).det ^ m * f) := by
    have hpow : eig n (∑ i, w i) ^ m = eig n ((∑ i, w i) * m) := by
      unfold eig scalar
      rw [← map_pow,← map_pow,← pow_mul]
    rw [map_mul,map_pow,homogeneous_det,mul_pow,hpow,he,eig_add]
    ring
  have hI : ∀ r ∈ saturation I, shift w 2 r ∈ saturation I :=
    on_saturation w 2 μ c hw (by norm_num) h
  obtain ⟨a,ha⟩ := (one_iff_power hI (eig_fixed w) (eig_sep n) (split_all w)
    (param_rule w) (fun i => eig_add n i 1) hm).mp
    ⟨g,(sat_iff _ _).mpr ⟨0,by simpa using hg⟩⟩
  rw [← h0]
  apply fixed_of_mem
  apply det_cancel I m
  apply hc (X^a) (pow_ne_zero _ X_ne_zero)
  rwa [map_pow]

include hw in
/-- Each choice of compatible row weights gives an equivalent criterion. -/
theorem initial_iff :
    let I := hessIdeal (sheetLine n μ c) h
    Initial w I ↔ (∀ q : ℂ[X], q ≠ 0 → ∀ f : Coord n,
      MvPolynomial.C q * f ∈ saturation I → f ∈ saturation I) :=
  ⟨cancel_of_initial w μ c h hw,initial_of_cancel w μ c h hw⟩

end SheetSlices

#print axioms SheetScaling.exists_universal
#print axioms SheetScaling.scale_universal
#print axioms SheetScaling.power_annihilator
#print axioms SheetScaling.cancel_iff
#print axioms SheetWeights.label_injective
#print axioms SheetWeights.weights
#print axioms SheetAction.inverse
#print axioms SheetAction.sheet_entry
#print axioms SheetAction.on_rank
#print axioms SheetAction.on_minor
#print axioms SheetAction.on_ideal
#print axioms SheetAction.on_det
#print axioms SheetAction.sat_iff
#print axioms SheetAction.on_saturation
#print axioms SheetAction.torsion_at_zero
#print axioms SheetAction.single_test
#print axioms Specialization.Split.add
#print axioms Specialization.Split.mul_eigen
#print axioms Specialization.isolate
#print axioms Specialization.isolate_mul
#print axioms Specialization.Pair.preserve
#print axioms Specialization.one_iff_power
#print axioms Specialization.descend
#print axioms Specialization.collapse
#print axioms Specialization.comparison
#print axioms SheetAction.eig_sep
#print axioms SheetAction.param_rule
#print axioms SheetAction.split_all
#print axioms SheetAction.two_fibers
#print axioms SheetSlices.spec_lift
#print axioms SheetSlices.lift_zero_sub
#print axioms SheetSlices.spec_zero_shift
#print axioms SheetSlices.lift_act
#print axioms SheetSlices.lift_homogeneous
#print axioms SheetSlices.lowering
#print axioms SheetSlices.no_negative
#print axioms SheetSlices.eval_top
#print axioms SheetSlices.leading
#print axioms SheetSlices.fixed_of_mem
#print axioms SheetSlices.fixed_one
#print axioms SheetSlices.ker_spec
#print axioms SheetSlices.fixed_iff
#print axioms SheetSlices.det_cancel
#print axioms SheetSlices.collapse_det
#print axioms SheetSlices.fixed_add
#print axioms SheetSlices.fixed_sum
#print axioms SheetSlices.pieces
#print axioms SheetSlices.cancel_of_initial
#print axioms SheetSlices.homogeneous_det
#print axioms SheetSlices.homogenize
#print axioms SheetSlices.initial_of_cancel
#print axioms SheetSlices.initial_iff
