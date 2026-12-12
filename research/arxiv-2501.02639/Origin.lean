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
