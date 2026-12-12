import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
## A smoothed quadratic sequence

We only need elementary estimates for finite exponential sums. All phases
are measured in turns. The proofs use no limiting estimate for primes.
-/

namespace Shannon
open Finset
open scoped Real ComplexConjugate

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem phase_nat (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem phase_integer (n : ℕ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem phase_sub_norm (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x-y) - 1‖ := by
  calc
    _ = ‖(phase (x-y) - 1)*phase y‖ := by
      rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
    _ = _ := by rw [norm_mul,phase_norm,mul_one]

theorem phase_gap_upper (x : ℝ) : ‖phase x - 1‖ ≤ 16*|x| := by
  let z : ℂ := (↑(2 * Real.pi * x) : ℂ) * Complex.I
  have hb : ‖z‖ ≤ 8*|x| := by
    have hp := Real.pi_div_two_le_two
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (by linarith)
  · have hu := norm_sub_le (phase x) 1
    rw [phase_norm, norm_one] at hu
    linarith

theorem phase_crude (x : ℝ) (n : ℕ) :
    ‖∑ i ∈ range n, phase x ^ i‖ ≤ n := by
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,phase_norm]

theorem phase_gap_lower {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) :
    x ≤ ‖phase x - 1‖ := by
  let n := ⌈1/(4*x)⌉₊
  have h1 : 1 ≤ (n : ℝ)*(4*x) :=
    (div_le_iff₀ (by positivity : 0 < 4*x)).mp (Nat.le_ceil _)
  have h2 : (n : ℝ)-1 < 1/(4*x) := by
    have h : (n : ℝ) < 1/(4*x) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h3 := (lt_div_iff₀ (by positivity : 0 < 4*x)).mp h2
  have h4 : (n : ℝ)*x ≤ 3/4 := by nlinarith
  have hc : (phase (n*x)).re ≤ 0 := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]
  have h5 : 1 ≤ ‖phase (n*x) - 1‖ := by
    rw [norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.one_re]
    linarith
  rw [phase_nat, ← geom_sum_mul, norm_mul] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_right (phase_crude x n) (norm_nonneg _))
  calc
    _ ≤ x * (n * ‖phase x - 1‖) := le_mul_of_one_le_right hx.le h6
    _ = (n*x) * ‖phase x - 1‖ := by ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem phase_geometric {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1)
    (n : ℕ) (b : ℝ) :
    ‖∑ i ∈ range n, phase (b+i*x)‖ * x ≤ 2 := by
  simp_rw [phase_add,phase_nat]
  rw [← mul_sum,norm_mul,phase_norm,one_mul]
  calc
    _ ≤ ‖∑ i ∈ range n, phase x ^ i‖ * ‖phase x - 1‖ :=
      mul_le_mul_of_nonneg_left (phase_gap_lower hx hx') (norm_nonneg _)
    _ = ‖phase (n*x) - 1‖ := by rw [← norm_mul,geom_sum_mul,phase_nat]
    _ ≤ 2 := by
      have he := norm_sub_le (phase (n*x)) 1
      rw [phase_norm, norm_one] at he
      linarith


def arc (a i : ℕ) : ℕ := 2*a*i + i^2

noncomputable def wave (a : ℕ) (x : ℝ) (i : ℕ) : ℂ :=
  phase (x * (arc a i : ℝ))

theorem wave_norm (a : ℕ) (x : ℝ) (i : ℕ) : ‖wave a x i‖ = 1 := phase_norm _

theorem wave_step {x : ℝ} (a : ℕ) {i L : ℕ} (hx : 0 < x) (hi : i < L) :
    ‖wave a x i * phase (x*(2*a+L)) - wave a x (i+1)‖ ≤ 16*(x*L) := by
  unfold wave
  rw [← phase_add,phase_sub_norm]
  apply le_trans (phase_gap_upper _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (i : ℝ)+1 ≤ L := by exact_mod_cast hi
  have h0 : (0:ℝ) ≤ i := by positivity
  have hl : (0:ℝ) ≤ L := by positivity
  unfold arc
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith

theorem sum_next {f : ℕ → ℂ} {L : ℕ} (h : f L = f 0) :
    ∑ i ∈ range L, f (i+1) = ∑ i ∈ range L, f i := by
  have h1 := sum_range_succ f L
  have h2 := sum_range_succ' f L
  rw [h] at h1
  exact add_right_cancel (h2.symm.trans h1)

/-- Low modes cancel on the full interval. Compare each successive
increment to the mean increment and telescope. -/
theorem wave_low {a L : ℕ} {x : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hs : 2*(x*(2*a+L)) ≤ 1) (he : phase (x*arc a L) = 1) :
    ‖∑ i ∈ range L, wave a x i‖ * (2*a+L) ≤ 16*(L:ℝ)^2 := by
  let t : ℝ := x*(2*a+L)
  let S := ∑ i ∈ range L, wave a x i
  have eq : S*(phase t-1) =
      ∑ i ∈ range L, (wave a x i * phase t - wave a x (i+1)) := by
    have endpt : wave a x L = wave a x 0 := by
      unfold wave
      rw [he]
      simp [arc]
    unfold S
    rw [mul_sub,mul_one,sum_sub_distrib,sum_next endpt,sum_mul]
  have hb : ‖S*(phase t-1)‖ ≤ L*(16*(x*L)) := by
    rw [eq]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _ ∈ range L, 16*(x*L) := sum_le_sum fun i hi => wave_step a hx (mem_range.mp hi)
      _ = _ := by simp
  have ht : 0 < t := by unfold t; positivity
  have hg : t ≤ ‖phase t-1‖ := phase_gap_lower ht hs
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = ‖S‖*t := by unfold S t; ring
    _ ≤ ‖S‖*‖phase t-1‖ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ ≤ _ := by rw [← norm_mul]; convert hb using 1; ring


theorem sum_unit {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ ≤ n := by
  apply le_trans (norm_sum_le _ _)
  simp [unit]

theorem translate_error {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1)
    (n a : ℕ) : ‖(∑ i ∈ range n, f (i+a)) - ∑ i ∈ range n, f i‖ ≤ 2*a := by
  have e : (∑ i ∈ range n, f (i+a)) - ∑ i ∈ range n, f i =
      (∑ i ∈ range a, f (n+i)) - ∑ i ∈ range a, f i := by
    have e1 := sum_range_add f n a
    have e2 := sum_range_add f a n
    rw [add_comm a n] at e2
    simp_rw [add_comm _ a] 
    have h := e1.symm.trans e2
    linear_combination -h
  rw [e]
  apply le_trans (norm_sub_le _ _)
  have h1 := sum_unit (f := fun i => f (n+i)) (fun _ => unit _) a
  have h2 := sum_unit unit a
  linarith

noncomputable def corr (f : ℕ → ℂ) (L j k : ℕ) : ℂ :=
  ∑ i ∈ range L, f (i+j) * conj (f (i+k))

theorem corr_symm (f : ℕ → ℂ) (L j k : ℕ) : ‖corr f L j k‖ = ‖corr f L k j‖ := by
  have he : corr f L j k = conj (corr f L k j) := by
    unfold corr
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,starRingEnd_self_apply,mul_comm]
  rw [he,Complex.norm_conj]

theorem corr_diagonal {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (L j : ℕ) :
    ‖corr f L j j‖ ≤ L := by
  apply sum_unit
  intro i
  rw [norm_mul,Complex.norm_conj,unit,one_mul]

theorem energy_identity (f : ℕ → ℂ) (L T h : ℕ) :
    ∑ i ∈ range L, ‖∑ j ∈ range T, f (i+h*j)‖^2 =
      ∑ j ∈ range T, ∑ k ∈ range T, (corr f L (h*j) (h*k)).re := by
  have aux (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ i ∈ range L, ∑ j ∈ range T, ∑ k ∈ range T,
        (f (i+h*j)*conj (f (i+h*k))).re := by
      apply sum_congr rfl
      intro i _
      rw [aux,map_sum,sum_mul,Complex.re_sum]
      exact sum_congr rfl fun j _ => by rw [mul_sum,Complex.re_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [corr,Complex.re_sum]

theorem energy_bound {f : ℕ → ℂ} {L T h : ℕ} (unit : ∀ i, ‖f i‖ = 1) (ht : 0 < T)
    (off : ∀ j < T, ∀ k < j, ‖corr f L (h*j) (h*k)‖ * T ≤ L) :
    ∑ i ∈ range L, ‖∑ j ∈ range T, f (i+h*j)‖^2 ≤ 2*T*(L:ℝ) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have each (j : ℕ) (hj : j ∈ range T) (k : ℕ) (hk : k ∈ range T) :
      (corr f L (h*j) (h*k)).re ≤ (if k=j then (L:ℝ) else 0) + L/(T:ℝ) := by
    apply le_trans (Complex.re_le_norm _)
    by_cases eq : k=j
    · rw [if_pos eq,eq]
      exact (corr_diagonal unit _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg eq,zero_add,le_div_iff₀ ht']
    rcases lt_or_gt_of_ne eq with l|l
    · exact off j (mem_range.mp hj) k l
    · rw [corr_symm]
      exact off k (mem_range.mp hk) j l
  rw [energy_identity]
  calc
    _ ≤ ∑ j ∈ range T, (L+L:ℝ) := by
      apply sum_le_sum
      intro j hj
      apply le_trans (sum_le_sum (each j hj))
      rw [sum_add_distrib,sum_ite_eq',if_pos hj,sum_const,card_range,nsmul_eq_mul,
        mul_div_cancel₀ _ ht'.ne']
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem complex_cauchy (g : ℕ → ℂ) (L : ℕ) :
    ‖∑ i ∈ range L, g i‖^2 ≤ L * ∑ i ∈ range L, ‖g i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h


theorem average_error {f : ℕ → ℂ} (unit : ∀ i, ‖f i‖ = 1) (L T h : ℕ) :
    T * ‖∑ i ∈ range L, f i‖ ≤
      ‖∑ i ∈ range L, ∑ j ∈ range T, f (i+h*j)‖ + T*(2*((h:ℝ)*T)) := by
  let S := ∑ i ∈ range L, f i
  let G := ∑ i ∈ range L, ∑ j ∈ range T, f (i+h*j)
  have er : ‖G - T*S‖ ≤ T*(2*((h:ℝ)*T)) := by
    have e : G - T*S = ∑ j ∈ range T, ((∑ i ∈ range L, f (i+h*j)) - S) := by
      unfold G
      rw [sum_comm,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [e]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _j ∈ range T, 2*((h:ℝ)*T) := by
        apply sum_le_sum
        intro j hj
        refine (translate_error unit _ _).trans ?_
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (mem_range.mp hj).le)
      _ = _ := by simp
  have hu := norm_sub_le G (G-T*S)
  rw [sub_sub_cancel,norm_mul,Complex.norm_natCast] at hu
  exact hu.trans (add_le_add le_rfl er)

/-- Differencing with equally spaced translates. -/
theorem differencing {f : ℕ → ℂ} {L T h : ℕ} {E : ℝ} (unit : ∀ i, ‖f i‖ = 1)
    (ht : 0 < T) (hp : 0 < E) (hb : 8*E^2 ≤ T) (he : 4*E*h*T ≤ L)
    (off : ∀ j < T, ∀ k < j, ‖corr f L (h*j) (h*k)‖ * T ≤ L) :
    E * ‖∑ i ∈ range L, f i‖ ≤ L := by
  let g := fun i => ∑ j ∈ range T, f (i+h*j)
  have hT : (0:ℝ) < T := by positivity
  have sqb : ‖∑ i ∈ range L, g i‖^2 ≤ L*(2*T*(L:ℝ)) :=
    (complex_cauchy _ _).trans (mul_le_mul_of_nonneg_left
      (energy_bound unit ht off) (by positivity))
  have half : 2*E*‖∑ i ∈ range L, g i‖ ≤ T*(L:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (2*E)^2*(L*(2*T*(L:ℝ))) := mul_le_mul_of_nonneg_left sqb (sq_nonneg _)
      _ = 8*E^2*(T*(L:ℝ)^2) := by ring
      _ ≤ (T:ℝ)*(T*(L:ℝ)^2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hh := average_error unit L T h
  have h1 := mul_le_mul_of_nonneg_left hh hp.le
  have h2 := mul_le_mul_of_nonneg_left he hT.le
  apply le_of_mul_le_mul_left _ hT
  unfold g at half
  linarith

theorem wave_corr {a L T h : ℕ} {x : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hs : 4*x*h*T ≤ 1) (ht : (T:ℝ) ≤ x*h*L)
    (j : ℕ) (hj : j < T) (k : ℕ) (hk : k < j) :
    ‖corr (wave a x) L (h*j) (h*k)‖ * T ≤ L := by
  let y := 2*x*h*((j:ℝ)-k)
  let b := x*((arc a (h*j):ℝ) - arc a (h*k))
  have hy : 2*x*h ≤ y := by
    have he : (1:ℝ) ≤ j-(k:ℝ) := by
      have h1 : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
      linarith
    exact le_mul_of_one_le_right (by positivity) he
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hy' : 2*y ≤ 1 := by
    have hl : (j:ℝ)-k ≤ T :=
      (sub_le_self _ (by positivity)).trans (by exact_mod_cast hj.le)
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*x*h)]
  have eq : corr (wave a x) L (h*j) (h*k) =
      ∑ i ∈ range L, phase (b+i*y) := by
    apply sum_congr rfl
    intro i _
    unfold wave
    rw [← phase_neg,← phase_add]
    congr 1
    unfold b y arc
    push_cast
    ring
  rw [eq]
  have he := phase_geometric yp hy' L b
  apply le_of_mul_le_mul_right _ yp
  calc
    _ = ‖∑ i ∈ range L, phase (b+i*y)‖ * y * T := by ring
    _ ≤ 2*T := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ L)]

theorem wave_middle {a L T h : ℕ} {x E : ℝ} (hx : 0 < x) (hh : 0 < h)
    (ht : 0 < T) (hp : 0 < E) (hb : 8*E^2 ≤ T) (he : 4*E*h*T ≤ L)
    (hs : 4*x*h*T ≤ 1) (hl : (T:ℝ) ≤ x*h*L) :
    E * ‖∑ i ∈ range L, wave a x i‖ ≤ L :=
  differencing (wave_norm _ _) ht hp hb he (wave_corr hx hh hs hl)


/-- The spacing is chosen after seeing the frequency. -/
theorem spacing {x D E L T : ℝ} (hx : 0 < x) (_hd : 0 < D) (he : 0 < E)
    (hl : 0 < L) (ht : 0 < T)
    (hlo : 1 ≤ 2*x*D) (hhi : 8*x*T ≤ 1)
    (hl1 : 8*T^2 ≤ L) (hl2 : 8*E*T ≤ L) (hl3 : 16*E*D*T^2 ≤ L^2) :
    ∃ h : ℕ, 0 < h ∧ 4*E*h*T ≤ L ∧ 4*x*h*T ≤ 1 ∧ T ≤ x*h*L := by
  let h := ⌈T/(x*L)⌉₊
  have a : T ≤ h*(x*L) := (div_le_iff₀ (by positivity : 0 < x*L)).mp (Nat.le_ceil _)
  have b : (h : ℝ)-1 < T/(x*L) := by
    have c : (h : ℝ) < T/(x*L)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have b' := (lt_div_iff₀ (by positivity : 0 < x*L)).mp b
  have hp : 0 < h := by
    by_contra! h0
    rw [show h=0 by omega] at a
    norm_num at a
    linarith
  refine ⟨h,hp,?_,?_,by linarith⟩
  · have hu : h*L ≤ 2*D*T+L := by
      apply le_of_mul_le_mul_left _ hx
      linarith [mul_le_mul_of_nonneg_right hlo ht.le]
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*E*T),
      mul_le_mul_of_nonneg_right hl2 hl.le]
  · apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_right hhi hl.le,
      mul_le_mul_of_nonneg_right b'.le ht.le]

noncomputable def smoothSum (a L H : ℕ) (x : ℝ) : ℂ :=
  (∑ i ∈ range L, wave a x i) * ∑ u ∈ range H, phase (x*u)

/-- All conditions on the lengths are independent of frequency. -/
def Parameters (a L H T : ℕ) (E : ℝ) : Prop :=
  0 < L ∧ 0 < T ∧ 0 < E ∧ 8*E^2 ≤ T ∧
    8*(T:ℝ)^2 ≤ L ∧ 8*E*T ≤ L ∧
    16*E*(2*a+L)*(T:ℝ)^2 ≤ (L:ℝ)^2 ∧
    16*E*L ≤ 2*a+L ∧ 16*E*T ≤ H

theorem smooth_bound {a L H T : ℕ} {x E : ℝ} (params : Parameters a L H T E)
    (hx : 0 < x) (hx' : 2*x ≤ 1) (hfull : phase (x*arc a L) = 1) :
    E * ‖smoothSum a L H x‖ ≤ (L:ℝ)*H := by
  obtain ⟨hl,ht,hp,hb,h1,h2,h3,h4,h5⟩ := params
  have hl' : (0:ℝ) < L := by positivity
  have ht' : (0:ℝ) < T := by positivity
  have hd : (0:ℝ) < 2*a+L := by positivity
  unfold smoothSum
  rw [norm_mul]
  by_cases high : 1 ≤ 8*x*T
  · have es : E*‖∑ u ∈ range H, phase (x*u)‖ ≤ H := by
      have g := phase_geometric hx hx' H 0
      simp_rw [zero_add,mul_comm _ x] at g
      calc
        _ ≤ E*‖∑ u ∈ range H, phase (x*u)‖ * (8*x*T) :=
          le_mul_of_one_le_right (by positivity) high
        _ ≤ 16*E*T := by
          linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 8*E*T)]
        _ ≤ _ := h5
    rw [mul_left_comm]
    exact mul_le_mul (sum_unit (wave_norm a x) L) es (by positivity) hl'.le
  have small : E * ‖∑ i ∈ range L, wave a x i‖ ≤ L := by
    by_cases low : 2*(x*(2*a+L)) ≤ 1
    · have hh := wave_low hx hl low hfull
      apply le_of_mul_le_mul_right _ hd
      linarith [mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_right h4 hl'.le]
    · obtain ⟨h,hp',ha,hs,he⟩ := spacing hx hd hp hl' ht' (by linarith)
        (by linarith) h1 h2 h3
      exact wave_middle hx hp' ht hp hb ha hs he
  rw [← mul_assoc]
  exact mul_le_mul small (sum_unit (f := fun u => phase (x*u)) (fun _ => phase_norm _) H)
    (by positivity) hl'.le


/-- Character of an integer modulo N indexed by k. -/
noncomputable def chi (N k m : ℕ) : ℂ := phase ((k:ℝ)/N*m)

theorem chi_norm (N k m : ℕ) : ‖chi N k m‖ = 1 := phase_norm _

theorem chi_symm (N k m : ℕ) : chi N k m = chi N m k := by
  unfold chi
  congr 1
  ring

theorem chi_add (N k m l : ℕ) : chi N k (m+l) = chi N k m * chi N k l := by
  unfold chi
  rw [Nat.cast_add,mul_add,phase_add]

theorem chi_period {N : ℕ} (hN : 0 < N) (k : ℕ) : chi N k N = 1 := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  unfold chi
  rw [div_mul_cancel₀ _ hp,phase_integer]

theorem chi_reflect {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (m : ℕ) :
    chi N (N-k) m = conj (chi N k m) := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  unfold chi
  rw [Nat.cast_sub hk,sub_div,div_self hp,sub_mul,one_mul,sub_eq_add_neg,
    phase_add,phase_neg,phase_integer,one_mul]

theorem chi_nontrivial {N k : ℕ} (hk : 0 < k) (hl : k < N) :
    phase ((k:ℝ)/N) ≠ 1 := by
  have hn : 0 < N := by omega
  have hp : (N:ℝ) ≠ 0 := by positivity
  have small (m : ℕ) (hm : 0 < m) (hle : 2*m ≤ N) :
      phase ((m:ℝ)/N) ≠ 1 := by
    have h : (0:ℝ) < m/(N:ℝ) := by positivity
    have hs : 2*((m:ℝ)/N) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < N), one_mul]
      exact_mod_cast hle
    intro h1
    have h2 := phase_gap_lower h hs
    rw [h1,sub_self,norm_zero] at h2
    exact h.not_ge h2
  by_cases h : 2*k ≤ N
  · exact small k hk h
  intro e
  apply small (N-k) (by omega) (by omega)
  rw [Nat.cast_sub hl.le,sub_div,div_self hp,sub_eq_add_neg,phase_add,phase_neg,e]
  simpa using phase_integer 1

theorem chi_sum_zero {N m : ℕ} (hm : 0 < m) (hl : m < N) :
    ∑ k ∈ range N, chi N k m = 0 := by
  let z := phase ((m:ℝ)/N)
  have hz : z ≠ 1 := chi_nontrivial hm hl
  have hn : z^N = 1 := by
    have hp : 0 < N := hm.trans hl
    unfold z
    rw [← phase_nat,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),phase_integer]
  have eq : ∀ k : ℕ, chi N k m = z^k := by
    intro k
    rw [chi_symm]
    unfold chi z
    rw [mul_comm,phase_nat]
  simp_rw [eq]
  exact (mul_eq_zero.mp (show (∑ i ∈ range N, z^i)*(z-1)=0 by
    rw [geom_sum_mul,hn,sub_self])).resolve_right (sub_ne_zero.mpr hz)

theorem chi_cancel (N k m : ℕ) : chi N k m * conj (chi N k m) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chi_norm]
  norm_num

/-- Orthogonality in a range small enough for no wraparound. -/
theorem orthogonal {N y z : ℕ} (hy : y < z+N) (hz : z < y+N) :
    ∑ k ∈ range N, chi N k y * conj (chi N k z) = if y=z then (N:ℂ) else 0 := by
  have step (p q : ℕ) (h : p < q) (h' : q < p+N) :
      ∑ k ∈ range N, chi N k q * conj (chi N k p) = 0 := by
    rw [← chi_sum_zero (show 0 < q-p by omega) (show q-p < N by omega)]
    apply sum_congr rfl
    intro k _
    calc
      _ = chi N k (q-p+p) * conj (chi N k p) := by rw [Nat.sub_add_cancel h.le]
      _ = _ := by rw [chi_add,mul_assoc,chi_cancel,mul_one]
  by_cases e : y=z
  · rw [if_pos e,e]
    simp [chi_cancel]
  rw [if_neg e]
  rcases lt_or_gt_of_ne e with l|l
  · have hh := congrArg (starRingEnd ℂ) (step y z l hz)
    rw [map_sum,map_zero] at hh
    simp_rw [map_mul,starRingEnd_self_apply,mul_comm _ (chi N _ y)] at hh
    exact hh
  · exact step z y l hy


noncomputable def modeSum (N k : ℕ) (S : Finset ℕ) : ℂ :=
  ∑ i ∈ S, chi N k i

noncomputable def arcSum (N a L H k : ℕ) : ℂ :=
  (∑ i ∈ range L, chi N k (arc a i)) * modeSum N k (range H)

theorem arc_reflect {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (a L H : ℕ) :
    arcSum N a L H (N-k) = conj (arcSum N a L H k) := by
  unfold arcSum modeSum
  rw [map_mul,map_sum,map_sum]
  simp only [chi_reflect hN hk]

theorem arc_bound {N k a L H T : ℕ} {E : ℝ} (hN : N = arc a L)
    (params : Parameters a L H T E) (hk : 0 < k) (hl : k < N) :
    E*‖arcSum N a L H k‖ ≤ (L:ℝ)*H := by
  have hn : 0 < N := by omega
  have small (j : ℕ) (hj : 0 < j) (h : 2*j ≤ N) :
      E*‖arcSum N a L H j‖ ≤ (L:ℝ)*H := by
    have hh : 2*((j:ℝ)/N) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
      exact_mod_cast h
    have he : phase ((j:ℝ)/N*arc a L) = 1 := by
      change chi N j (arc a L) = 1
      rw [← hN,chi_period hn]
    exact smooth_bound params (by positivity) hh he
  by_cases h : 2*k ≤ N
  · exact small k hk h
  have sh := small (N-k) (by omega) (by omega)
  rwa [arc_reflect hn hl.le,Complex.norm_conj] at sh

theorem mode_energy {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p < N) :
    ∑ k ∈ range N, ‖modeSum N k P‖^2 = N*(P.card:ℝ) := by
  have aux (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  calc
    _ = ∑ k ∈ range N, ∑ p ∈ P, ∑ q ∈ P,
        (chi N k p * conj (chi N k q)).re := by
      apply sum_congr rfl
      intro k _
      unfold modeSum
      rw [aux,map_sum,sum_mul,Complex.re_sum]
      exact sum_congr rfl fun p _ => by rw [mul_sum,Complex.re_sum]
    _ = ∑ _p ∈ P, (N:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p h
      rw [sum_comm]
      calc
        _ = ∑ q ∈ P, if p=q then (N:ℝ) else 0 := by
          apply sum_congr rfl
          intro q hq
          have hp' := hp p h
          have hq' := hp q hq
          rw [← Complex.re_sum,orthogonal (by omega) (by omega)]
          split <;> simp
        _ = N := by simp [h]
    _ = _ := by simp [mul_comm]


/-- Coordinates of a representation are the shift index, smoothing
parameter and two primes. At this point P and Q are arbitrary sets. -/
def choices (L H : ℕ) (P Q : Finset ℕ) :=
  (range L ×ˢ range H) ×ˢ (P ×ˢ Q)

def value (a : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  (arc a z.1.1 + z.1.2) + (z.2.1 + z.2.2)

def reps (a L H y : ℕ) (P Q : Finset ℕ) :=
  (choices L H P Q).filter (fun z => value a z = y)

noncomputable def contribution (N a L H y : ℕ) (P Q : Finset ℕ) (k : ℕ) : ℂ :=
  arcSum N a L H k * (modeSum N k P * modeSum N k Q) * conj (chi N k y)

theorem chi_product {α β : Type} (N k : ℕ) (S : Finset α) (T : Finset β)
    (f : α → ℕ) (g : β → ℕ) :
    ∑ z ∈ S ×ˢ T, chi N k (f z.1 + g z.2) =
      (∑ x ∈ S, chi N k (f x)) * ∑ y ∈ T, chi N k (g y) := by
  rw [sum_product,sum_mul]
  exact sum_congr rfl fun x _ => by rw [mul_sum];simp only [chi_add]

theorem expand_contribution (N a L H y : ℕ) (P Q : Finset ℕ) (k : ℕ) :
    contribution N a L H y P Q k =
      ∑ z ∈ choices L H P Q, chi N k (value a z) * conj (chi N k y) := by
  unfold contribution choices value arcSum modeSum
  rw [← sum_mul,chi_product N k _ _
    (fun z : ℕ × ℕ => arc a z.1 + z.2) (fun z : ℕ × ℕ => z.1 + z.2),
    chi_product N k _ _ (arc a) (fun u : ℕ => u),
    chi_product N k _ _ (fun p : ℕ => p) (fun q : ℕ => q)]

theorem total_contribution {N a L H y : ℕ} {P Q : Finset ℕ}
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N) :
    ∑ k ∈ range N, contribution N a L H y P Q k =
      (reps a L H y P Q).card * (N:ℂ) := by
  simp_rw [expand_contribution]
  rw [sum_comm]
  calc
    _ = ∑ z ∈ choices L H P Q, if value a z = y then (N:ℂ) else 0 := by
      exact sum_congr rfl fun z hz => orthogonal (safe z hz).1 (safe z hz).2
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem zero_contribution (N a L H y : ℕ) (P Q : Finset ℕ) :
    (contribution N a L H y P Q 0).re = L*H*((P.card:ℝ)*Q.card) := by
  simp [contribution,arcSum,modeSum,chi]

theorem other_contribution {N a L H y T k : ℕ} {P Q : Finset ℕ} {E : ℝ}
    (params : Parameters a L H T E) (he : N = arc a L) (hk : 0 < k) (hl : k < N) :
    -(E * (contribution N a L H y P Q k).re) ≤
      L*(H:ℝ)*(‖modeSum N k P‖^2 + ‖modeSum N k Q‖^2) := by
  have hp : 0 < E := params.2.2.1
  calc
    _ ≤ E * ‖contribution N a L H y P Q k‖ := by
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ = E*‖arcSum N a L H k‖ * (‖modeSum N k P‖*‖modeSum N k Q‖) := by
      unfold contribution
      rw [norm_mul,Complex.norm_conj,chi_norm,mul_one,norm_mul,norm_mul,mul_assoc E]
    _ ≤ _ := by
      apply mul_le_mul (arc_bound he params hk hl) _ (by positivity) (by positivity)
      nlinarith [sq_nonneg (‖modeSum N k P‖ - ‖modeSum N k Q‖)]


/-- Incorporate the main term and use the exact energies on both prime sets. -/
theorem count_estimate {N a L H y T : ℕ} {P Q : Finset ℕ} {E : ℝ}
    (params : Parameters a L H T E) (he : N = arc a L) (hN : 0 < N)
    (hp : ∀ p ∈ P, p < N) (hq : ∀ q ∈ Q, q < N)
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N) :
    E * (L*H*((P.card:ℝ)*Q.card)) ≤
      E * ((reps a L H y P Q).card * (N:ℝ)) +
        L*(H:ℝ)*(N*(P.card:ℝ)+N*(Q.card:ℝ)) := by
  let C := contribution N a L H y P Q
  have single (k : ℕ) (hk : k ∈ range N) :
      (if k=0 then E * (L*H*((P.card:ℝ)*Q.card)) else 0) ≤
        E * (C k).re + L*(H:ℝ)*(‖modeSum N k P‖^2 + ‖modeSum N k Q‖^2) := by
    split
    · next eq =>
      rw [eq]
      unfold C
      rw [zero_contribution]
      exact le_add_of_nonneg_right (by positivity)
    · next ne =>
      have h := other_contribution (P := P) (Q := Q) (y := y)
        params he (Nat.pos_of_ne_zero ne) (mem_range.mp hk)
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp h
  have tot : ∑ k ∈ range N, (C k).re = (reps a L H y P Q).card * (N:ℝ) := by
    unfold C
    rw [← Complex.re_sum,total_contribution safe]
    simp
  have h := sum_le_sum single
  rw [sum_ite_eq',if_pos (mem_range.mpr hN),sum_add_distrib,← mul_sum,tot,← mul_sum,
      sum_add_distrib,mode_energy hp,mode_energy hq] at h
  exact h

theorem enough_reps {N a L H y T K E : ℕ} {P Q : Finset ℕ}
    (params : Parameters a L H T E) (he : N = arc a L) (hN : 0 < N)
    (hp : ∀ p ∈ P, p < N) (hq : ∀ q ∈ Q, q < N)
    (safe : ∀ z ∈ choices L H P Q, value a z < y+N ∧ y < value a z+N)
    (dense : 2*N*(P.card+Q.card) ≤ E*(P.card*Q.card))
    (main : 2*N*K ≤ H*(P.card*Q.card)) :
    L*K ≤ (reps a L H y P Q).card := by
  have ht := count_estimate params he hN hp hq safe
  have e : 0 < E := by exact_mod_cast params.2.2.1
  have h : E * (L*H*(P.card*Q.card)) ≤ E * ((reps a L H y P Q).card*N) +
      L*H*(N*P.card+N*Q.card) := by exact_mod_cast ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*E*N by positivity)
  have h1 := Nat.mul_le_mul_left (L*H) dense
  have h2 := Nat.mul_le_mul_left (E*L) main
  linarith


theorem power_room {x c i j : ℕ} (hx : 0 < x) (hc : c ≤ x) (h : i < j) :
    c*x^i ≤ x^j := by
  calc
    _ ≤ x*x^i := Nat.mul_le_mul_right _ hc
    _ = x^(i+1) := (pow_succ' x i).symm
    _ ≤ x^j := Nat.pow_le_pow_right hx h

theorem arc_limits {x a : ℕ} (hx : 100 ≤ x) (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251) :
    4*x^149 ≤ x^251 ∧ 8*x^400 ≤ arc a (4*x^149) ∧ arc a (4*x^149) ≤ 20*x^400 := by
  have hl : 4*x^149 ≤ x^251 := power_room (by omega) (by omega) (by decide)
  have eq : arc a (4*x^149) = (2*a+4*x^149)*(4*x^149) := by unfold arc; ring
  refine ⟨hl,?_,?_⟩
  · calc
      8*x^400 = 2*x^251*(4*x^149) := by ring
      _ ≤ _ := by rw [eq];exact Nat.mul_le_mul_right _ (by omega)
  · calc
      _ ≤ 5*x^251*(4*x^149) := by rw [eq];exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem admissible {x n a : ℕ} (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251) :
    Parameters a (4*x^149) (n^60) (n^16) (↑(n^6:ℕ)) := by
  have pos : 0 < n := by omega
  have power {k : ℕ} (hk : k ≤ 100) : n^k ≤ x := (Nat.pow_le_pow_right pos hk).trans hx
  have nx : n ≤ x := by simpa using power (by decide : 1 ≤ 100)
  have px : 0 < x := by omega
  have hl := (arc_limits (by omega : 100 ≤ x) ha ha').1
  have h6 := power (by decide : 6 ≤ 100)
  have h16 := power (by decide : 16 ≤ 100)
  have h1 : 8*(n^6)^2 ≤ n^16 := by
    rw [← pow_mul]
    exact power_room pos (by omega) (by decide)
  have h2 : 8*(n^16)^2 ≤ 4*x^149 := by
    calc
      _ = 8*n^(16*2) := by rw [pow_mul]
      _ ≤ n^100 := power_room pos (by omega) (by decide)
      _ ≤ x^149 := hx.trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 149))
      _ ≤ _ := by omega
  have h3 : 8*n^6*n^16 ≤ 4*x^149 := by
    calc
      _ = 8*n^(6+16) := by rw [pow_add,mul_assoc]
      _ ≤ n^100 := power_room pos (by omega) (by decide)
      _ ≤ x^149 := hx.trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 149))
      _ ≤ _ := by omega
  have h4 : 16*n^6*(2*a+4*x^149)*(n^16)^2 ≤ (4*x^149)^2 := by
    calc
      _ ≤ 16*x*(5*x^251)*x^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) (by omega)) (Nat.pow_le_pow_left h16 _)
      _ = 80*x^254 := by ring
      _ ≤ x^298 := power_room px (by omega) (by decide)
      _ ≤ _ := by rw [mul_pow,← pow_mul]; norm_num; omega
  have h5 : 16*n^6*(4*x^149) ≤ 2*a+4*x^149 := by
    calc
      _ ≤ 16*x*(4*x^149) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
      _ = 64*x^150 := by ring
      _ ≤ x^251 := power_room px (by omega) (by decide)
      _ ≤ _ := by omega
  have h7 : 16*n^6*n^16 ≤ n^60 := by
    rw [mul_assoc,← pow_add]
    exact power_room pos (by omega) (by decide)
  exact ⟨by positivity,by positivity,by positivity,by exact_mod_cast h1,
    by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4,
    by exact_mod_cast h5,by exact_mod_cast h7⟩


theorem arc_increasing {i L : ℕ} (a : ℕ) (h : i < L) : arc a i < arc a L := by
  unfold arc
  have hi := Nat.mul_le_mul_left (2*a) h.le
  have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  omega

theorem no_wrap {N a L H y Y : ℕ} {P Q : Finset ℕ}
    (he : N = arc a L) (hN : 8*Y ≤ N) (hH : H ≤ Y)
    (hu : 3*Y ≤ y) (hv : y ≤ 5*Y)
    (hp : ∀ p ∈ P, p ≤ Y) (hq : ∀ q ∈ Q, q ≤ Y) (z : (ℕ × ℕ) × (ℕ × ℕ))
    (hz : z ∈ choices L H P Q) : value a z < y+N ∧ y < value a z+N := by
  obtain ⟨hiu,hpq⟩ := mem_product.mp hz
  obtain ⟨hi,hu'⟩ := mem_product.mp hiu
  obtain ⟨hp',hq'⟩ := mem_product.mp hpq
  have hl := arc_increasing a (mem_range.mp hi)
  have ho := mem_range.mp hu'
  have h1 := hp _ hp'
  have h2 := hq _ hq'
  unfold value
  omega

theorem pool_sizes {n N x p q : ℕ} (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (hN : N ≤ 20*x^400)
    (hp : x^400 ≤ n^2*p) (hq : x^400 ≤ n^2*q) :
    2*N*(p+q) ≤ n^6*(p*q) ∧ 2*N*x^395 ≤ n^60*(p*q) := by
  have pos : 0 < n := by omega
  have h2 : n^2 ≤ x := (Nat.pow_le_pow_right pos (by decide : 2 ≤ 100)).trans hx
  have px : 0 < x := by have := Nat.one_le_pow 2 n (by omega);omega
  have h1 : 2*N ≤ 40*n^2*p := by rw [mul_assoc];omega
  have h2' : 2*N ≤ 40*n^2*q := by rw [mul_assoc];omega
  have e : 80*n^2 ≤ n^6 := power_room pos (by omega) (by decide)
  have eq : 40*n^2 ≤ n^60 := power_room pos (by omega) (by decide)
  have lb : x^395 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ ≤ x*x^395 := Nat.mul_le_mul_right _ h2
      _ = x^396 := (pow_succ' _ _).symm
      _ ≤ x^400 := Nat.pow_le_pow_right px (by decide)
      _ ≤ _ := hq
  constructor
  · apply le_trans _ (Nat.mul_le_mul_right (p*q) e)
    linarith [Nat.mul_le_mul_right q h1,Nat.mul_le_mul_right p h2']
  · calc
      _ ≤ n^60*p*q := Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_right p eq)) lb
      _ = _ := mul_assoc _ _ _

/-- For each prescribed y the two large primes, the adjustment and the
quadratic index together admit enough solutions for the next block. -/
theorem many_reps {n a x y : ℕ} {P Q : Finset ℕ} (hn : 100 ≤ n)
    (hx : n^100 ≤ x) (ha : x^251 ≤ a) (ha' : a ≤ 2*x^251)
    (hy : 3*x^400 ≤ y) (hy' : y ≤ 5*x^400)
    (hp : ∀ p ∈ P, p ≤ x^400) (hq : ∀ q ∈ Q, q ≤ x^400)
    (cp : x^400 ≤ n^2*P.card) (cq : x^400 ≤ n^2*Q.card) :
    4*x^149*x^395 ≤ (reps a (4*x^149) (n^60) y P Q).card := by
  have pos : 0 < n := by omega
  have nx : n ≤ x := by
    simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 100)).trans hx
  have px : 0 < x := by omega
  have py : 0 < x^400 := by positivity
  have hH : n^60 ≤ x^400 := by
    apply le_trans ((Nat.pow_le_pow_right pos (by decide : 60 ≤ 100)).trans hx)
    simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 400)
  obtain ⟨_,l,u⟩ := arc_limits (by omega : 100 ≤ x) ha ha'
  obtain ⟨dense,main⟩ := pool_sizes hn hx u cp cq
  exact enough_reps (admissible hn hx ha ha') rfl (by omega)
    (fun p h => by have := hp p h; omega) (fun q h => by have := hq q h; omega)
    (no_wrap rfl l hH hy hy' hp hq) dense main

end Shannon

#print axioms Shannon.phase_zero
#print axioms Shannon.phase_norm
#print axioms Shannon.phase_add
#print axioms Shannon.phase_neg
#print axioms Shannon.phase_nat
#print axioms Shannon.phase_integer
#print axioms Shannon.phase_sub_norm
#print axioms Shannon.phase_gap_upper
#print axioms Shannon.phase_crude
#print axioms Shannon.phase_gap_lower
#print axioms Shannon.phase_geometric
#print axioms Shannon.wave_norm
#print axioms Shannon.wave_step
#print axioms Shannon.sum_next
#print axioms Shannon.wave_low
#print axioms Shannon.sum_unit
#print axioms Shannon.translate_error
#print axioms Shannon.corr_symm
#print axioms Shannon.corr_diagonal
#print axioms Shannon.energy_identity
#print axioms Shannon.energy_bound
#print axioms Shannon.complex_cauchy
#print axioms Shannon.average_error
#print axioms Shannon.differencing
#print axioms Shannon.wave_corr
#print axioms Shannon.wave_middle
#print axioms Shannon.spacing
#print axioms Shannon.smooth_bound
#print axioms Shannon.chi_norm
#print axioms Shannon.chi_symm
#print axioms Shannon.chi_add
#print axioms Shannon.chi_period
#print axioms Shannon.chi_reflect
#print axioms Shannon.chi_nontrivial
#print axioms Shannon.chi_sum_zero
#print axioms Shannon.chi_cancel
#print axioms Shannon.orthogonal
#print axioms Shannon.arc_reflect
#print axioms Shannon.arc_bound
#print axioms Shannon.mode_energy
#print axioms Shannon.chi_product
#print axioms Shannon.expand_contribution
#print axioms Shannon.total_contribution
#print axioms Shannon.zero_contribution
#print axioms Shannon.other_contribution
#print axioms Shannon.count_estimate
#print axioms Shannon.enough_reps
#print axioms Shannon.power_room
#print axioms Shannon.arc_limits
#print axioms Shannon.admissible
#print axioms Shannon.arc_increasing
#print axioms Shannon.no_wrap
#print axioms Shannon.pool_sizes
#print axioms Shannon.many_reps
