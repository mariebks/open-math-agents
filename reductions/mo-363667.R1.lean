import OMAStatements.S_mo_363667
import Mathlib

-- Reduction mo-363667.R1 of the Fourier monotonicity question.
-- Credit: @mariebks
namespace OMA.R_mo_363667_R1
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The cosine-transform sign on these ranges suffices for every exponent δ ≥ 1.
Differentiation under the integral and the Gaussian endpoint are proved here. -/
private theorem antitone_of_integral_nonneg
    (hH : ∀ (t a : ℝ), a ∈ Ioo (1 : ℝ) 2 → 0 ≤
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ a)) *
        (1 + a * (x ^ a * Real.log x)) * Real.cos (x * t))
    (δ : ℝ) (hδ : 1 ≤ δ) (t : ℝ) :
    AntitoneOn (fun a => OMA.S_mo_363667.ft δ t a) (Ioo (1 : ℝ) 2) := by
  let kernel (t a x : ℝ) := Real.exp (-(x^a)) * Real.cos (x*t)
  let density (t a : ℝ) := ∫ x in Ioi (0:ℝ), kernel t a x
  let slope (t a x : ℝ) :=
    -(Real.exp (-(x^a)) * (x^a*Real.log x)) * Real.cos (x*t)
  let signIntegral (t a : ℝ) :=
    ∫ x in Ioi (0:ℝ), Real.exp (-(x^a)) * (1+a*(x^a*Real.log x)) * Real.cos (x*t)

  have kernel_integrable (t : ℝ) {a : ℝ} (ha : 0 < a) :
      IntegrableOn (kernel t a) (Ioi (0:ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (s:=0) (by norm_num) ha
    simp only [Real.rpow_zero,one_mul] at h
    apply h.mono' (by dsimp only [kernel]; fun_prop)
    filter_upwards with x
    simpa only [kernel,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one] using
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x*t)) (Real.exp_pos (-(x^a))).le)

  have slope_bound {x a : ℝ} (hx : 0 < x) (ha : a ∈ Ioo (1:ℝ) 3) (t : ℝ) :
      ‖slope t a x‖ ≤ (Real.exp 1+x^4)*Real.exp (-x) := by
    have he : 0 ≤ Real.exp (-(x^a)) := (Real.exp_pos _).le
    have hp : 0 ≤ x^a := Real.rpow_nonneg hx.le _
    have hcos := Real.abs_cos_le_one (x*t)
    have hs : ‖slope t a x‖ ≤ Real.exp (-(x^a))*(x^a*|Real.log x|) := by
      simp only [slope, Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg he,abs_of_nonneg hp]
      exact mul_le_of_le_one_right (by positivity) hcos
    apply hs.trans
    rcases le_or_gt x 1 with h | h
    · have hxpow : x^a ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx h ha.1.le
      have hlog : x*|Real.log x| ≤ 1 := by
        rw [abs_of_nonpos (Real.log_nonpos hx.le h), ← Real.log_inv]
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
        calc
          _ ≤ x*(x⁻¹-1) := mul_le_mul_of_nonneg_left hl hx.le
          _ ≤ 1 := by field_simp; linarith
      have hbase : Real.exp (-(x^a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
      calc
        _ ≤ 1 * 1 := mul_le_mul hbase
          ((mul_le_mul_of_nonneg_right hxpow (abs_nonneg _)).trans hlog) (by positivity) zero_le_one
        _ ≤ Real.exp 1 * Real.exp (-x) := by rw [← Real.exp_add,one_mul]; exact Real.one_le_exp (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ x^4 by positivity]) (Real.exp_pos _).le
    · have h1 : x ≤ x^a := by simpa using Real.rpow_le_rpow_of_exponent_le h.le ha.1.le
      have h2 : x^a ≤ x^3 := by simpa using Real.rpow_le_rpow_of_exponent_le h.le ha.2.le
      have h3 : |Real.log x| ≤ x := by rw [abs_of_nonneg (Real.log_nonneg h.le)]; linarith [Real.log_le_sub_one_of_pos hx]
      calc
        _ ≤ Real.exp (-x) * (x^3*x) := mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg h1))
          (mul_le_mul h2 h3 (abs_nonneg _) (by positivity)) (by positivity) (Real.exp_pos _).le
        _ ≤ _ := by nlinarith [mul_nonneg (Real.exp_pos 1).le (Real.exp_pos (-x)).le]

  have density_derivative (t : ℝ) {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 3) :
      IntegrableOn (slope t a) (Ioi (0:ℝ)) ∧
      HasDerivAt (density t) (∫ x in Ioi (0:ℝ), slope t a x) a := by
    have hb : IntegrableOn (fun x : ℝ => (Real.exp 1+x^4)*Real.exp (-x)) (Ioi 0) := by
      have h₀ := integrableOn_rpow_mul_exp_neg_rpow (s:=0) (p:=1) (by norm_num) (by norm_num)
      have h₄ := integrableOn_rpow_mul_exp_neg_rpow (s:=4) (p:=1) (by norm_num) (by norm_num)
      simp only [Real.rpow_zero,Real.rpow_one,one_mul] at h₀
      simpa [IntegrableOn,Pi.add_def,Real.rpow_one,Real.rpow_ofNat,add_mul] using (h₀.const_mul (Real.exp 1)).add h₄
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ha)
      (Eventually.of_forall fun b => by dsimp only [kernel]; fun_prop)
      (kernel_integrable t (by linarith [ha.1])) (by dsimp only [slope]; fun_prop) ?_ hb ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fun b hb' => slope_bound hx hb' t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro b _
      have hd := (((hasDerivAt_id b).const_rpow (show 0 < x from hx)).neg.exp).mul_const (Real.cos (x*t))
      simpa [kernel,slope,id_eq,mul_comm,mul_left_comm,mul_assoc] using hd

  have normalized_derivative (t : ℝ) {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 3) :
      HasDerivAt (fun a => density t a/a) (-signIntegral t a/a^2) a := by
    have h := density_derivative t ha
    have h₀ : a ≠ 0 := by linarith [ha.1]
    have hsum : signIntegral t a = density t a - a * ∫ x in Ioi (0:ℝ), slope t a x := by
      dsimp only [signIntegral,density]
      rw [← integral_const_mul,← integral_sub (kernel_integrable t (by linarith [ha.1])) (h.1.const_mul a)]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [kernel,slope]
      ring
    convert! h.2.div (hasDerivAt_id a) h₀ using 1 <;> simp only [id_eq,hsum] <;> ring

  have gaussian_endpoint (t : ℝ) : 0 < density t 2 := by
    let P := gaussianReal 0 (1/2)
    let g (x : ℝ) : ℂ := Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)
    have hnorm (x : ℝ) : ‖g x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hg : Integrable g P :=
      (integrable_const (1:ℝ)).mono' (by dsimp [g]; fun_prop)
        (ae_of_all _ fun x => (hnorm x).le)
    have he : (∫ x, g x ∂P) = ((Real.exp (-t^2/4) : ℝ) : ℂ) := by
      calc
        _ = charFun (gaussianReal 0 (1/2)) t := by rw [charFun_apply_real]; simp [g,P]
        _ = _ := by
          rw [charFun_gaussianReal,Complex.ofReal_exp]
          congr 1
          push_cast
          ring
    have hpos : 0 < ∫ x, Real.cos (t*x) ∂P := by
      have hh : (∫ x, Real.cos (t*x) ∂P) = Real.exp (-t^2/4) := calc
        _ = ∫ x, RCLike.re (g x) ∂P := integral_congr_ae (ae_of_all _ fun x =>
          (Complex.exp_ofReal_mul_I_re (t*x)).symm)
        _ = RCLike.re (∫ x, g x ∂P) := integral_re hg
        _ = _ := by rw [he]; rfl
      rw [hh]
      apply Real.exp_pos
    have hweight : (∫ x, Real.cos (t*x) ∂P) =
        (Real.sqrt π)⁻¹ * (2*density t 2) := by
      rw [integral_gaussianReal_eq_integral_smul (show (1/2:ℝ≥0) ≠ 0 by norm_num)]
      simp only [gaussianPDFReal,smul_eq_mul,sub_zero]
      norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      have hden : (2:ℝ)*(1/2)=1 := by norm_num
      have hpi : (2:ℝ)*π*(1/2)=π := by ring
      rw [hpi]
      simp only [hden,div_one,mul_assoc,integral_const_mul]
      congr 1
      dsimp only [density]
      rw [← integral_comp_abs (f:=fun x => kernel t 2 x)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [kernel, Real.rpow_two, sq_abs]
      rcases le_or_gt 0 x with hx|hx
      · rw [abs_of_nonneg hx,mul_comm x t]
      · rw [abs_of_neg hx,neg_mul,Real.cos_neg,mul_comm x t]
    rw [hweight] at hpos
    by_contra! hf
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))) hpos

  have hpos : ∀ (t a : ℝ), a ∈ Ioo (1 : ℝ) 2 → 0 ≤ signIntegral t a := hH
  change AntitoneOn (fun a => a ^ (-δ) * density t a) (Ioo (1 : ℝ) 2)
  let f (a : ℝ) := density t a/a
  have hanti {u : ℝ} (hu : u ∈ Ioo (1:ℝ) 2) : AntitoneOn f (Icc u 2) := by
    have hD (a : ℝ) (ha : a ∈ Icc u 2) := normalized_derivative t
      (show a ∈ Ioo (1:ℝ) 3 from ⟨hu.1.trans_le ha.1,ha.2.trans_lt (by norm_num)⟩)
    apply antitoneOn_of_deriv_nonpos (convex_Icc u 2) (fun a ha => (hD a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hD a (interior_subset ha)).differentiableAt.differentiableWithinAt)
    intro a ha
    rw [interior_Icc] at ha
    change deriv (fun b : ℝ => density t b/b) a ≤ 0
    rw [(hD a (Ioo_subset_Icc_self ha)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos t a ⟨hu.1.trans ha.1,ha.2⟩)) (sq_nonneg _)
  have hform {a : ℝ} (ha : 0 < a) :
      a^(-δ)*density t a = a^(1-δ)*f a := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
    dsimp [f]
    field_simp
  intro x hx y hy hxy
  change y^(-δ)*density t y ≤ x^(-δ)*density t x
  rw [hform (lt_trans zero_lt_one hy.1),hform (lt_trans zero_lt_one hx.1)]
  have hy2 : y ∈ Icc x 2 := ⟨hxy,hy.2.le⟩
  have h2 : 0 ≤ f y := by
    have h := hanti hy (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le) hy.2.le
    exact (show 0 ≤ f 2 from div_nonneg (gaussian_endpoint t).le (by norm_num)).trans h
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one hx.1) hxy (sub_nonpos.mpr hδ))
    (hanti hx (left_mem_Icc.mpr hx.2.le) hy2 hxy) h2 (Real.rpow_nonneg (by linarith [hx.1]) _)

/-- The compact frequency range can be covered by uniform quadrature bounds. -/
def H1 : Prop := ∀ (t a : ℝ), |t| ≤ 128 → a ∈ Ioo (1 : ℝ) 2 → 0 ≤
  ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ a)) *
    (1 + a * (x ^ a * Real.log x)) * Real.cos (x * t)

/-- The high-frequency estimate follows from a contour expansion at the origin. -/
def H2 : Prop := ∀ (t a : ℝ), 128 ≤ |t| → a ∈ Ioo (1 : ℝ) 2 → 0 ≤
  ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ a)) *
    (1 + a * (x ^ a * Real.log x)) * Real.cos (x * t)

theorem main : H1 → H2 → type_of% @OMA.S_mo_363667.main := by
  intro hcompact htail δ hδ t
  apply antitone_of_integral_nonneg _ δ hδ.le t
  intro u a ha
  rcases le_total |u| 128 with h | h
  · exact hcompact u a h ha
  · exact htail u a h ha

end OMA.R_mo_363667_R1
