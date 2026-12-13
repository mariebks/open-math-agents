import OMAStatements.S_mo_242171

/-!
# A finite obstruction to inverting the cross distances of two cliques

We disprove the assertion for the Euclidean plane. The proof is by contradiction,
so it gives existence of a finite counterexample without a bound on its size.

* A chart about the unit vertical vector makes every distance test the sign of
  a sum of two heights, a product of two horizontal coordinates, and a remainder.
  Rationalization gives a uniform expansion even for unequal horizontal scales.
* A rational Pappus configuration carries a stress on 27 incidences. An explicit
  perturbation makes the source signs agree with the signs of the stress.
* Many separated copies and two universal labels force inverted realizations
  in arbitrarily small charts. Extra strict tests calibrate the leading
  coordinates up to a relative reflection. The ultrafilter is taken over finite
  tests, and the inversion hypothesis is applied only to finite sets.
* A Pappus identity annihilates normalized variations of the linear incidences.
  The next term in the distance test pairs strictly positively with the stress
  at every limiting aspect ratio, contradicting the required inverse signs.

The geometric and algebraic parts meet in CrossArcs.impossible.
-/

-- Template
noncomputable section
namespace CrossArcs

def p₀ : Fin 9 → ℝ :=
  ![-4/5, 12/13, 4/15, 8/3, -12/13, -4/11, 8, -4/3, -4/7]

def a₀ : Fin 9 → ℝ :=
  ![0, 0, 0, 8/3, 16/13, 16/11, -8, -16/9, -16/7]

def q₀ : Fin 9 → ℝ :=
  ![0, -2/5, 2/3, -10/3, 10, 26/23, -26/17, 30/29, -10/9]

def b₀ : Fin 9 → ℝ :=
  ![0, -8/5, 8/3, -8/3, 8, -24/23, 24/17, -8/29, 8/27]

def er : Fin 27 → Fin 9 :=
  ![2, 1, 0, 3, 4, 5, 6, 7, 8, 7, 0, 5, 4, 0, 8, 1, 6, 5, 1, 3, 8, 2, 6, 4, 2, 3, 7]

def ec : Fin 27 → Fin 9 :=
  ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8]

def wt : Fin 27 → ℝ :=
  ![840, -520, -320, -60, -325, 385, -12, -135, 147, -108, 240, -132, -52, 80, -28, 299, -46, -253, 221, -102, -119, -435, 58, 377, -405, 162, 243]

theorem wt_start : wt 0 = 840 := by norm_num [wt]

end CrossArcs

end

-- TemplateFacts
noncomputable section
namespace CrossArcs

theorem all27 (P : Fin 27 → Prop) (h :
    P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧
    P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15 ∧ P 16 ∧ P 17 ∧
    P 18 ∧ P 19 ∧ P 20 ∧ P 21 ∧ P 22 ∧ P 23 ∧ P 24 ∧ P 25 ∧ P 26) :
    ∀ e, P e := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  exact h

theorem all9 (P : Fin 9 → Prop) (h :
    P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8) : ∀ e, P e := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  exact h

theorem template_zero (e : Fin 27) :
    a₀ (er e) + b₀ (ec e) + p₀ (er e) * q₀ (ec e) = 0 := by
  revert e
  apply all27
  simp only [a₀, b₀, p₀, q₀, er, ec, Matrix.cons_val]
  norm_num

theorem wt_ne (e : Fin 27) : wt e ≠ 0 := by
  revert e
  apply all27
  simp only [wt, Matrix.cons_val]
  norm_num

end CrossArcs

end

-- Jets
noncomputable section
open Filter Topology
namespace CrossArcs

variable {ι : Type} {l : Filter ι} {t f g : ι → ℝ} {a b da db : ℝ}

/-- Value and normalized first difference along the chosen filter. -/
structure Jet (l : Filter ι) (t f : ι → ℝ) (a da : ℝ) : Prop where
  lim : Tendsto f l (𝓝 a)
  coeff : Tendsto (fun x => (f x - a) / t x) l (𝓝 da)

namespace Jet

theorem const (l : Filter ι) (t : ι → ℝ) (a : ℝ) : Jet l t (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds, by simp only [sub_self, zero_div]; exact tendsto_const_nhds⟩

theorem add (u : Jet l t f a da) (v : Jet l t g b db) :
    Jet l t (fun x => f x + g x) (a + b) (da + db) := by
  refine ⟨u.lim.add v.lim, (u.coeff.add v.coeff).congr' ?_⟩
  exact Eventually.of_forall fun x => by dsimp; ring

theorem sub (u : Jet l t f a da) (v : Jet l t g b db) :
    Jet l t (fun x => f x - g x) (a - b) (da - db) := by
  refine ⟨u.lim.sub v.lim, (u.coeff.sub v.coeff).congr' ?_⟩
  exact Eventually.of_forall fun x => by dsimp; ring

theorem mul (u : Jet l t f a da) (v : Jet l t g b db) :
    Jet l t (fun x => f x * g x) (a * b) (da * b + a * db) := by
  refine ⟨u.lim.mul v.lim, ((u.coeff.mul v.lim).add (v.coeff.const_mul a)).congr' ?_⟩
  exact Eventually.of_forall fun x => by dsimp; ring

theorem div (u : Jet l t f a da) (v : Jet l t g b db) (hb : b ≠ 0) :
    Jet l t (fun x => f x / g x) (a / b) ((da * b - a * db) / (b * b)) := by
  refine ⟨u.lim.div v.lim hb, (((u.coeff.mul_const b).sub
    (v.coeff.const_mul a)).div (v.lim.mul_const b) (mul_ne_zero hb hb)).congr' ?_⟩
  filter_upwards [v.lim.eventually_ne hb] with x hx
  dsimp
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
  field_simp

theorem sqrt (u : Jet l t f 1 da) :
    Jet l t (fun x => Real.sqrt (f x)) 1 (da / 2) := by
  have h : Tendsto (fun x => Real.sqrt (f x)) l (𝓝 1) := by
    simpa only [Real.sqrt_one] using u.lim.sqrt
  have h2 : Tendsto (fun x => Real.sqrt (f x) + 1) l (𝓝 2) := by
    convert h.add_const 1 using 2
    norm_num
  refine ⟨h, (u.coeff.div h2 (by norm_num)).congr' ?_⟩
  filter_upwards [u.lim.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
  change (f x - 1) / t x / (Real.sqrt (f x) + 1) = (Real.sqrt (f x) - 1) / t x
  rw [show f x - 1 = (Real.sqrt (f x) - 1) * (Real.sqrt (f x) + 1) by
    nlinarith [Real.sq_sqrt (le_of_lt hx)]]
  rw [div_right_comm, mul_div_cancel_right₀ _ (by positivity : Real.sqrt (f x) + 1 ≠ 0)]

end Jet
end CrossArcs

end

-- JetExp
noncomputable section
open Filter Topology
namespace CrossArcs

def bump (z : ℝ) := (Real.exp (3 / 2 * z) - 1) / (3 / 2)

def bumpR (z : ℝ) :=
  if z = 0 then 3 / 8 else (bump z - z - (3 / 4) * z ^ 2) / z ^ 3

theorem bump_eq (z : ℝ) : bump z = z + z ^ 2 * (3 / 4 + z * bumpR z) := by
  by_cases h : z = 0
  · simp [h, bump]
  · rw [bumpR, if_neg h]
    field_simp
    ring

theorem bumpR_bound {z : ℝ} (h : |3 / 2 * z| ≤ 1) :
    |bumpR z - 3 / 8| ≤ |z| := by
  by_cases hz : z = 0
  · simp [hz, bumpR]
  have hb := Real.exp_bound h (show 0 < 4 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_mul] at hb
  have hi : Real.exp (3 / 2 * z) - (1 + 3 / 2 * z +
      (3 / 2 * z) ^ 2 / 2 + (3 / 2 * z) ^ 3 / 6) =
      3 / 2 * (bumpR z - 3 / 8) * z ^ 3 := by
    unfold bumpR
    rw [if_neg hz]
    unfold bump
    field_simp
    ring
  rw [hi, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < |z| ^ 3)
  linarith only [hb, show (0 : ℝ) ≤ |z| ^ 4 by positivity]

theorem bumpR_lim : Tendsto bumpR (𝓝 0) (𝓝 (3 / 8)) := by
  refine Metric.tendsto_nhds_nhds.2 ?_
  intro ε he
  refine ⟨min (1/2) ε, by positivity, ?_⟩
  intro z hz
  rw [Real.dist_eq, sub_zero] at hz
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (bumpR_bound ?_) (lt_of_lt_of_le hz (min_le_right _ _))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  linarith [lt_of_lt_of_le hz (min_le_left _ _)]

variable {ι : Type} {l : Filter ι} {t f : ι → ℝ} {d : ℝ}

theorem Jet.bumpCoeff (h : Jet l t f 0 d) :
    Jet l t (fun x => 3 / 4 + f x * bumpR (f x)) (3 / 4) (d * (3 / 8)) := by
  have hc := bumpR_lim.comp h.lim
  constructor
  · simpa only [Function.comp_def, zero_mul, add_zero] using
      (h.lim.mul hc).const_add (3 / 4)
  · refine (h.coeff.mul hc).congr' (Eventually.of_forall fun x => ?_)
    dsimp
    ring

end CrossArcs

end

-- Kernel
noncomputable section
open Filter Topology
namespace CrossArcs

def rad (z : ℝ) := Real.sqrt (1 + z ^ 2)
def hRoot (r s w : ℝ) := Real.sqrt (1 + 2 * w * (r * s) - w * w)
def defect (r s w : ℝ) :=
  (1 / ((r + 1) * (s + 1)) -
    (1 + (r * s) * (r * s)) / (hRoot r s w + 1 + w * (r * s))) / (r * s)

def Kd (u v : ℝ) := defect (rad u) (rad v) (u * v)
def Kr (u v : ℝ) := 1 + (u * v) * Kd u v
def K (u v : ℝ) := (u * v) * Kr u v
def errorCoeff (u v : ℝ) :=
  Kd u v + (Kr u v * Kr u v) * (3 / 4 + K u v * bumpR (K u v))

theorem bump_K (u v : ℝ) :
    bump (K u v) = u * v + (u * v)^2 * errorCoeff u v := by
  rw [bump_eq]
  unfold errorCoeff K Kr
  ring

variable {ι : Type} {l : Filter ι} {t u v w r s : ι → ℝ} {A B D : ℝ}

theorem Jet.align {a da b db : ℝ} (hf : Jet l t u a da) (h : a = b) (h' : da = db) :
    Jet l t u b db := h ▸ h' ▸ hf

theorem Jet.rad (hu : Jet l t (fun i => u i ^ 2) 0 A) :
    Jet l t (fun i => CrossArcs.rad (u i)) 1 (A / 2) := by
  exact (((Jet.const l t 1).add hu).align (by norm_num) (by simp : 0 + A = A)).sqrt

theorem Jet.hRoot (hr : Jet l t r 1 A) (hs : Jet l t s 1 B) (hw : Jet l t w 0 D) :
    Jet l t (fun i => CrossArcs.hRoot (r i) (s i) (w i)) 1 D := by
  have hx := ((Jet.const l t 1).add (((Jet.const l t 2).mul hw).mul
    (hr.mul hs))).sub (hw.mul hw)
  have hy := hx.align (by norm_num : (1:ℝ) + 2 * 0 * (1 * 1) - 0 * 0 = 1) (db := 2 * D)
    (by ring)
  exact hy.sqrt.align rfl (by ring)

theorem Jet.defect (hr : Jet l t r 1 A) (hs : Jet l t s 1 B) (hw : Jet l t w 0 D) :
    Jet l t (fun i => CrossArcs.defect (r i) (s i) (w i)) (-3 / 4)
      (-3 / 8 * (A + B) + D) := by
  have h₁ := Jet.const l t 1
  have m := hr.mul hs
  have left := h₁.div ((hr.add h₁).mul (hs.add h₁)) (by norm_num)
  have right := (h₁.add (m.mul m)).div
    (((hr.hRoot hs hw).add h₁).add (hw.mul m)) (by norm_num)
  exact ((left.sub right).div m (by norm_num)).align (by norm_num) (by ring)

theorem jet_error (hu : Jet l t (fun i => u i ^ 2) 0 A)
    (hv : Jet l t (fun i => v i ^ 2) 0 B) (hw : Jet l t (fun i => u i * v i) 0 D) :
    Jet l t (fun i => errorCoeff (u i) (v i)) 0 (-3 / 16 * (A + B) + D / 4) := by
  have hd := hu.rad.defect hv.rad hw
  have hr : Jet l t (fun i => Kr (u i) (v i)) 1 (-3 / 4 * D) :=
    ((Jet.const l t 1).add (hw.mul hd)).align (by norm_num) (by ring)
  have hk : Jet l t (fun i => K (u i) (v i)) 0 D :=
    (hw.mul hr).align (by norm_num) (by ring)
  exact (hd.add ((hr.mul hr).mul hk.bumpCoeff)).align (by norm_num) (by ring)

end CrossArcs

end

-- LocalizeDefs
noncomputable section
open Filter Topology
namespace CrossArcs

abbrev Pt := ℝ × ℝ

def dsq (x y : Pt) := (x.1 - y.1)^2 + (x.2 - y.2)^2

def Inverts : Prop :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (x : R → Pt) (y : C → Pt),
    (∀ i j, x i ≠ y j) →
    (∀ i k, dsq (x i) (x k) ≤ 1) → (∀ j l, dsq (y j) (y l) ≤ 1) →
    ∃ X : R → Pt, ∃ Y : C → Pt,
      (∀ i k, dsq (X i) (X k) ≤ 1) ∧ (∀ j l, dsq (Y j) (Y l) ≤ 1) ∧
      (∀ i j, dsq (x i) (y j) ≤ 1 ↔ 1 < dsq (X i) (Y j))

variable {R C : Type}

def withUniversal (test : R → C → ℝ) : Option R → Option C → ℝ
  | some i, some j => test i j
  | _, _ => 1

def NearSource (test : R → C → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : Option R → Pt, ∃ y : Option C → Pt,
    (∀ i, |(x i).1| < ε ∧ |(x i).2| < ε) ∧
    (∀ j, |(y j).1| < ε ∧ |(y j).2 - 1| < ε) ∧
    (∀ i j, 0 < withUniversal test i j → dsq (x i) (y j) < 1) ∧
    (∀ i j, withUniversal test i j < 0 → 1 < dsq (x i) (y j))

def NearInverse (test : R → C → ℝ) (r : R) (c : C) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : R → Pt, ∃ y : C → Pt,
    x r = (0,0) ∧ (y c).1 = 0 ∧
    (∀ i, |(x i).1| < ε ∧ |(x i).2| < ε) ∧
    (∀ j, |(y j).1| < ε ∧ |(y j).2 - 1| < ε) ∧
    (∀ i j, 0 < test i j → 1 < dsq (x i) (y j)) ∧
    (∀ i j, test i j < 0 → dsq (x i) (y j) ≤ 1)

end CrossArcs

end

-- CapGeom
noncomputable section
open Filter Topology
namespace CrossArcs

def horizontal (u : ℝ) := u / rad u
def capRow (u a : ℝ) : Pt := (horizontal u, a + 1 - 1 / rad u)
def capCol (v b : ℝ) : Pt := (horizontal v, 1 / rad v - b)
def stretch (a : ℝ) := Real.exp (3 / 2 * a)

def E (u v a b : ℝ) :=
  bump a - bump (-b) + stretch a * u * v +
    stretch a * (u * v)^2 * errorCoeff u v

def Regular (u v a b : ℝ) : Prop :=
  0 < 1 + 2 * (u * v) * (rad u * rad v) - (u * v) * (u * v) ∧
  0 < 1 + (u * v) * (rad u * rad v) ∧
  0 < (1 / rad v - b) - (a + 1 - 1 / rad u)

theorem rad_pos (u : ℝ) : 0 < rad u := by unfold rad; positivity
theorem rad_sq (u : ℝ) : rad u ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
theorem rad_zero : rad 0 = 1 := by simp [rad]

theorem rad_shift (u : ℝ) : u ^ 2 / (rad u + 1) = rad u - 1 := by
  have hr := rad_pos u
  exact (div_eq_iff (by positivity : rad u + 1 ≠ 0)).2 (by nlinarith [rad_sq u])

theorem cap_alg (r s w : ℝ) (h : 0 < 1 + 2 * w * (r * s) - w * w)
    (h' : 0 < 1 + w * (r * s)) :
    w ^ 2 * ((1 + (r * s) * (r * s)) / (hRoot r s w + 1 + w * (r * s))) =
      1 + w * (r * s) - hRoot r s w := by
  have hh : hRoot r s w ^ 2 = 1 + 2 * w * (r * s) - w * w :=
    Real.sq_sqrt h.le
  have hd : 0 < hRoot r s w + 1 + w * (r * s) := by
    have : 0 ≤ hRoot r s w := Real.sqrt_nonneg _
    linarith
  rw [← mul_div_assoc, div_eq_iff hd.ne']
  linear_combination hh

theorem cap_ident {u v a b : ℝ} (h : Regular u v a b) :
    K u v = hRoot (rad u) (rad v) (u*v) / (rad u * rad v)
      - 1 / rad u - 1 / rad v + 1 := by
  have hu := rad_pos u
  have hv := rad_pos v
  have hi : (u * v) ^ 2 * (1 / ((rad u + 1) * (rad v + 1))) =
      (rad u - 1) * (rad v - 1) := by
    rw [← rad_shift u, ← rad_shift v, div_mul_div_comm, mul_pow]
    ring
  have hh := cap_alg (rad u) (rad v) (u*v) h.1 h.2.1
  let r := rad u
  let s := rad v
  calc
    K u v = u*v + ((r - 1)*(s - 1) - (1 + (u*v)*(r*s) - hRoot r s (u*v))) / (r*s) := by
      dsimp only [r,s]
      rw [← hi, ← hh]
      unfold K Kr Kd defect
      ring
    _ = _ := by dsimp only [r,s]; field_simp; ring

theorem cap_circle {u v a b : ℝ} (h : Regular u v a b) :
    (horizontal u - horizontal v) ^ 2 +
      (hRoot (rad u) (rad v) (u*v) / (rad u * rad v)) ^ 2 = 1 := by
  have hu := rad_pos u
  have hv := rad_pos v
  have hh : hRoot (rad u) (rad v) (u*v) ^ 2 =
      1 + 2 * (u*v) * (rad u * rad v) - (u*v) * (u*v) :=
    Real.sq_sqrt h.1.le
  unfold horizontal
  field_simp
  rw [hh]
  ring_nf
  rw [rad_sq, rad_sq]
  ring

theorem E_ident (u v a b : ℝ) : E u v a b = bump (a + K u v) - bump (-b) := by
  have hh : bump (a + K u v) = bump a + stretch a * bump (K u v) := by
    unfold bump stretch
    rw [mul_add, Real.exp_add]
    ring
  rw [hh, bump_K]
  unfold E
  ring

theorem bump_strict : StrictMono bump := by
  intro x y h
  unfold bump
  exact div_lt_div_of_pos_right (sub_lt_sub_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (by norm_num))) _) (by norm_num)

theorem cap_sign {u v a b : ℝ} (h : Regular u v a b) :
    (dsq (capRow u a) (capCol v b) < 1 ↔ 0 < E u v a b) ∧
    (1 < dsq (capRow u a) (capCol v b) ↔ E u v a b < 0) := by
  have hc := cap_circle h
  have hk := cap_ident h
  have hs : 0 ≤ hRoot (rad u) (rad v) (u*v) / (rad u * rad v) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_pos (rad_pos u) (rad_pos v)).le
  have hd := h.2.2
  rw [E_ident, sub_pos, sub_neg, bump_strict.lt_iff_lt, bump_strict.lt_iff_lt]
  rw [← hc]
  have hs' (a b : ℝ) : (a - b)^2 = (b - a)^2 := by ring
  simp only [dsq, capRow, capCol, hs' (a + 1 - 1 / rad u)]
  constructor
  · rw [add_lt_add_iff_left, sq_lt_sq₀ hd.le hs]
    constructor <;> intro hh <;> linarith
  · rw [add_lt_add_iff_left, sq_lt_sq₀ hs hd.le]
    constructor <;> intro hh <;> linarith

end CrossArcs

end

-- Scale
noncomputable section
open Filter Topology
namespace CrossArcs

def size (x y : ℝ) := x ^ 2 + y ^ 2
def amp (x y : ℝ) := x * y * size x y

def profile (h k d p q : ℝ) :=
  -(3/16) * (h * p^4 * q^2 + k * p^2 * q^4) + d/4 * p^3 * q^3

def correction (x y u v a : ℝ) :=
  stretch a * (u / x * (v / y))^2 * (errorCoeff u v / size x y)

theorem size_pos {x y : ℝ} (h : 0 < x*y) : 0 < size x y := by
  have hx := left_ne_zero_of_mul h.ne'
  unfold size
  positivity

theorem amp_pos {x y : ℝ} (h : 0 < x*y) : 0 < amp x y := mul_pos h (size_pos h)

theorem E_scaled {x y : ℝ} (hxy : 0 < x*y) (u v a b : ℝ) :
    E u v a b / (x*y) =
      bump a / (x*y) + (-bump (-b)) / (x*y) +
      (stretch a * u / x) * (v / y) + amp x y * correction x y u v a := by
  have hx := left_ne_zero_of_mul hxy.ne'
  have hy := right_ne_zero_of_mul hxy.ne'
  have hs := (size_pos hxy).ne'
  unfold E amp correction
  field_simp
  ring

variable {ι : Type} {l : Filter ι} {x y u v a b : ι → ℝ}
  {h k d p q : ℝ}

theorem rad_lim (hu : Tendsto u l (𝓝 0)) : Tendsto (fun i => rad (u i)) l (𝓝 1) := by
  simpa [rad] using ((hu.pow 2).const_add 1).sqrt

theorem stretch_lim (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => stretch (a i)) l (𝓝 1) := by
  simpa [stretch] using (ha.const_mul (3 / 2)).rexp

theorem suff_regular (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    ∀ᶠ i in l, Regular (u i) (v i) (a i) (b i) := by
  have m := (rad_lim hu).mul (rad_lim hv)
  have w := hu.mul hv
  have h₁ := ((((w.const_mul 2).mul m).const_add 1).sub (w.mul w)).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 2 * (0 * 0) * (1 * 1) - 0 * 0 * (0 * 0)))
  have h₂ := ((w.mul m).const_add 1).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 0 * 0 * (1 * 1)))
  have f := fun (u : ι → ℝ) (hu : Tendsto u l (𝓝 0)) =>
    (tendsto_const_nhds (x := (1:ℝ))).div (rad_lim hu) (by norm_num)
  have h₃ := (((f v hv).sub hb).sub ((ha.add_const 1).sub (f u hu))).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1 / 1 - 0 - (0 + 1 - 1 / 1)))
  exact h₁.and (h₂.and h₃)

structure Scales (l : Filter ι) (x y : ι → ℝ) (h k d : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < x i * y i
  xl : Tendsto x l (𝓝 0)
  yl : Tendsto y l (𝓝 0)
  xx : Tendsto (fun i => x i ^ 2 / size (x i) (y i)) l (𝓝 h)
  yy : Tendsto (fun i => y i ^ 2 / size (x i) (y i)) l (𝓝 k)
  xy : Tendsto (fun i => x i * y i / size (x i) (y i)) l (𝓝 d)

theorem Scales.amp_lim (H : Scales l x y h k d) :
    Tendsto (fun i => amp (x i) (y i)) l (𝓝 0) := by
  simpa [amp, size] using (H.xl.mul H.yl).mul ((H.xl.pow 2).add (H.yl.pow 2))

theorem correction_lim (H : Scales l x y h k d)
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hp : Tendsto (fun i => u i / x i) l (𝓝 p))
    (hq : Tendsto (fun i => v i / y i) l (𝓝 q)) :
    Tendsto (fun i => correction (x i) (y i) (u i) (v i) (a i)) l (𝓝 (profile h k d p q)) := by
  let S := fun i => size (x i) (y i)
  have ju : Jet l S (fun i => u i ^ 2) 0 (h * p^2) := by
    refine ⟨by simpa using hu.pow 2, (H.xx.mul (hp.pow 2)).congr' ?_⟩
    filter_upwards [H.pos] with i hi
    have hx := left_ne_zero_of_mul hi.ne'
    simp only [S, sub_zero]
    field_simp
  have jv : Jet l S (fun i => v i ^ 2) 0 (k * q^2) := by
    refine ⟨by simpa using hv.pow 2, (H.yy.mul (hq.pow 2)).congr' ?_⟩
    filter_upwards [H.pos] with i hi
    have hy := right_ne_zero_of_mul hi.ne'
    simp only [S, sub_zero]
    field_simp
  have jw : Jet l S (fun i => u i * v i) 0 (d * (p*q)) := by
    refine ⟨by simpa using hu.mul hv, (H.xy.mul (hp.mul hq)).congr' ?_⟩
    filter_upwards [H.pos] with i hi
    have hx := left_ne_zero_of_mul hi.ne'
    have hy := right_ne_zero_of_mul hi.ne'
    simp only [S, sub_zero]
    field_simp
  have je := (jet_error ju jv jw).coeff
  simp only [sub_zero] at je
  unfold correction profile
  convert ((stretch_lim ha).mul ((hp.mul hq).pow 2)).mul je using 2
  ring

end CrossArcs

end

-- Certificate
noncomputable section
namespace CrossArcs

def markR (i : Fin 9) : Pt := (p₀ i, a₀ i)
def markC (j : Fin 9) : Pt := (q₀ j, b₀ j)

private def pRat : Fin 9 → ℚ :=
  ![-4/5, 12/13, 4/15, 8/3, -12/13, -4/11, 8, -4/3, -4/7]

private def qRat : Fin 9 → ℚ :=
  ![0, -2/5, 2/3, -10/3, 10, 26/23, -26/17, 30/29, -10/9]

theorem marks_rat (i : Fin 9) : (∃ x : ℚ, (x:ℝ) = p₀ i) ∧ (∃ y : ℚ, (y:ℝ) = q₀ i) := by
  refine ⟨⟨pRat i, ?_⟩, ⟨qRat i, ?_⟩⟩ <;> revert i <;> apply all9 <;>
    simp only [pRat, qRat, p₀, q₀, Matrix.cons_val] <;> norm_num

private theorem injR : Function.Injective markR := by
  have hf : ∀ i j : Fin 9, p₀ i = p₀ j → i = j := by
    apply all9
    repeat' first | apply And.intro | apply all9
    all_goals simp only [p₀, Matrix.cons_val]; norm_num
  exact fun _ _ h => hf _ _ (congrArg Prod.fst h)

private theorem injC : Function.Injective markC := by
  have hf : ∀ i j : Fin 9, q₀ i = q₀ j → i = j := by
    apply all9
    repeat' first | apply And.intro | apply all9
    all_goals simp only [q₀, Matrix.cons_val]; norm_num
  exact fun _ _ h => hf _ _ (congrArg Prod.fst h)

/-- An explicit tangent perturbation for the 27 strict inequalities. -/
def da₀ : Fin 9 → ℝ :=
  ![15961/200, 12933/40, 117017/500, -12701/500, 438917/1000, 207771/500, -509341/500, 463/1000, 91/125]

def db₀ : Fin 9 → ℝ :=
  ![-96559/500, -318819/1000, -461/1000, 12181/1000, 329467/1000, -560449/1000, -871/1000, -452391/1000, 0]

def dp₀ : Fin 9 → ℝ :=
  ![12941/500, 52513/250, 210843/1000, -6439/200, 1353/100, 63997/500, 1757673/1000, 0, 0]

def dq₀ : Fin 9 → ℝ :=
  ![-17666/125, 124507/1000, 0, 0, 0, 0, 0, 0, 0]

def perturbR : Pt → Pt := Function.extend markR (fun i => (dp₀ i, da₀ i)) (fun _ => (0,0))
def perturbC : Pt → Pt := Function.extend markC (fun j => (dq₀ j, db₀ j)) (fun _ => (0,0))

def lead (p q : Pt) := p.2 + q.2 + p.1 * q.1

def variation (p q : Pt) :=
  (perturbR p).2 + (perturbC q).2 +
  (perturbR p).1 * q.1 + p.1 * (perturbC q).1 + profile (1/2) (1/2) (1/2) p.1 q.1

def tests (p q : Pt) : ℝ := if lead p q = 0 then variation p q else lead p q

set_option maxHeartbeats 1200000 in
private theorem variation_sign : ∀ e : Fin 27, 0 < wt e *
    (da₀ (er e) + db₀ (ec e) + dp₀ (er e) * q₀ (ec e) + p₀ (er e) * dq₀ (ec e) +
      profile (1/2) (1/2) (1/2) (p₀ (er e)) (q₀ (ec e))) := by
  apply all27
  simp only [er, ec, p₀, q₀, da₀, db₀, dp₀, dq₀, wt, Matrix.cons_val]
  norm_num [profile]

theorem tests_sign (e : Fin 27) : 0 < wt e * tests (markR (er e)) (markC (ec e)) := by
  have h0 : lead (markR (er e)) (markC (ec e)) = 0 := template_zero e
  rw [tests, if_pos h0]
  unfold variation perturbR perturbC
  rw [injR.extend_apply, injC.extend_apply]
  exact variation_sign e

end CrossArcs

end

-- SourceScale
noncomputable section
open Filter Topology
namespace CrossArcs.Source

abbrev small := 𝓝[>] (0 : ℝ)
theorem small_pos : ∀ᶠ r in small, 0 < r := self_mem_nhdsWithin
theorem small_lim : Tendsto (fun r => r) small (𝓝 (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem small_scales :
    Scales small (fun r => r) (fun r => r) (1/2) (1/2) (1/2) := by
  have hp : ∀ᶠ r in small, 0 < r*r := small_pos.mono fun _ h => mul_pos h h
  have hl : Tendsto (fun r => r^2 / size r r) small (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [small_pos] with r hr
    unfold size
    field_simp
    ring
  exact ⟨hp, small_lim, small_lim, hl, hl, by simpa only [sq] using hl⟩

def invBump (x : ℝ) := Real.log (1 + 3 / 2 * x) / (3 / 2)

theorem invBump_lim {f : ℝ → ℝ} (hf : Tendsto f small (𝓝 0)) :
    Tendsto (fun r => invBump (f r)) small (𝓝 0) := by
  simpa [invBump] using
    ((((hf.const_mul (3/2)).const_add 1).log (by norm_num)).div_const (3/2))

theorem bump_inv {f : ℝ → ℝ} (hf : Tendsto f small (𝓝 0)) :
    ∀ᶠ r in small, bump (invBump (f r)) = f r := by
  filter_upwards [((hf.const_mul (3/2)).const_add 1).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 3/2 * 0))] with r hr
  unfold bump invBump
  rw [mul_div_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0), Real.exp_log hr]
  ring

def drift (x dx r : ℝ) := x + amp r r * dx
def liftHeight (x dx r : ℝ) := r * r * drift x dx r

theorem drift_lim (x dx : ℝ) : Tendsto (drift x dx) small (𝓝 x) := by
  simpa only [zero_mul, add_zero] using! (small_scales.amp_lim.mul_const dx).const_add x

theorem height_lim (x dx : ℝ) : Tendsto (liftHeight x dx) small (𝓝 0) := by
  simpa only [zero_mul] using! (small_lim.mul small_lim).mul (drift_lim x dx)

def ra (p : Pt) (r : ℝ) := invBump (liftHeight p.2 (perturbR p).2 r)
def cb (q : Pt) (r : ℝ) := -invBump (-liftHeight q.2 (perturbC q).2 r)
def ru (p : Pt) (r : ℝ) := r * drift p.1 (perturbR p).1 r / stretch (ra p r)
def cv (q : Pt) (r : ℝ) := r * drift q.1 (perturbC q).1 r

theorem ra_lim (p : Pt) : Tendsto (ra p) small (𝓝 0) := invBump_lim (height_lim _ _)

theorem cb_lim (q : Pt) : Tendsto (cb q) small (𝓝 0) := by
  have h : Tendsto (fun r => -liftHeight q.2 (perturbC q).2 r) small (𝓝 0) := by
    simpa using (height_lim q.2 (perturbC q).2).neg
  simpa using! (invBump_lim h).neg

theorem ru_lim (p : Pt) : Tendsto (ru p) small (𝓝 0) := by
  simpa only [zero_mul, zero_div] using!
    (small_lim.mul (drift_lim p.1 (perturbR p).1)).div (stretch_lim (ra_lim p)) one_ne_zero

theorem cv_lim (q : Pt) : Tendsto (cv q) small (𝓝 0) := by
  simpa only [zero_mul] using! small_lim.mul (drift_lim q.1 (perturbC q).1)

theorem ru_scaled (p : Pt) : Tendsto (fun r => ru p r / r) small (𝓝 p.1) := by
  have h := (drift_lim p.1 (perturbR p).1).div (stretch_lim (ra_lim p)) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with r hr
  unfold ru
  rw [div_right_comm, mul_div_cancel_left₀ _ hr.ne']
  rfl

theorem cv_scaled (q : Pt) : Tendsto (fun r => cv q r / r) small (𝓝 q.1) := by
  refine (drift_lim q.1 (perturbC q).1).congr' ?_
  filter_upwards [small_pos] with r hr
  exact (mul_div_cancel_left₀ _ hr.ne').symm

def srcR (p : Pt) (r : ℝ) := capRow (ru p r) (ra p r)
def srcC (q : Pt) (r : ℝ) := capCol (cv q r) (cb q r)
def slope (p q : Pt) (r : ℝ) :=
  (perturbR p).2 + (perturbC q).2 + (perturbR p).1 * q.1 + p.1 * (perturbC q).1 +
  amp r r * ((perturbR p).1 * (perturbC q).1) + correction r r (ru p r) (cv q r) (ra p r)

theorem slope_lim (p q : Pt) : Tendsto (slope p q) small (𝓝 (variation p q)) := by
  have h := correction_lim small_scales (ru_lim p) (cv_lim q) (ra_lim p)
    (ru_scaled p) (cv_scaled q)
  simpa only [zero_mul, add_zero, variation] using!
    (((small_scales.amp_lim.mul_const ((perturbR p).1 * (perturbC q).1)).const_add
      ((perturbR p).2 + (perturbC q).2 + (perturbR p).1 * q.1 + p.1 * (perturbC q).1)).add h)

theorem expand (p q : Pt) :
    ∀ᶠ r in small, E (ru p r) (cv q r) (ra p r) (cb q r) / (r*r) =
      lead p q + amp r r * slope p q r := by
  have hb : Tendsto (fun r => -liftHeight q.2 (perturbC q).2 r) small (𝓝 0) := by
    simpa using (height_lim q.2 (perturbC q).2).neg
  filter_upwards [small_pos, bump_inv (height_lim p.2 (perturbR p).2), bump_inv hb]
    with r hr ha hb'
  have h₁ : bump (ra p r) = liftHeight p.2 (perturbR p).2 r := ha
  have h₂ : bump (-(cb q r)) = -liftHeight q.2 (perturbC q).2 r := by
    rw [cb, neg_neg]; exact hb'
  have h₃ : stretch (ra p r) * ru p r = r * drift p.1 (perturbR p).1 r := by
    unfold ru
    apply mul_div_cancel₀
    exact (Real.exp_pos _).ne'
  rw [E_scaled (mul_pos hr hr), h₁, h₂, h₃, neg_neg]
  unfold liftHeight cv
  rw [mul_div_cancel_left₀ _ (mul_pos hr hr).ne', mul_div_cancel_left₀ _ (mul_pos hr hr).ne',
    mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']
  unfold lead slope cv drift
  ring

end CrossArcs.Source

end

-- FamiliesDefs
noncomputable section
namespace CrossArcs

/-- The leading score controls strict signs. Each finite restriction has source charts. -/
structure TestSystem (test : Pt → Pt → ℝ) : Prop where
  pos : ∀ p q : Pt, 0 < p.2 + q.2 + p.1*q.1 → 0 < test p q
  neg : ∀ p q : Pt, p.2 + q.2 + p.1*q.1 < 0 → test p q < 0
  src : ∀ (R C : Type) [Fintype R] [Fintype C] (p : R → Pt) (q : C → Pt),
    NearSource (fun r c => test (p r) (q c))

end CrossArcs

end

-- Source
noncomputable section
open Filter Topology
namespace CrossArcs.Source

theorem R_lim (p : Pt) : Tendsto (srcR p) small (𝓝 (0,0)) := by
  have h := rad_lim (ru_lim p)
  have h₁ := (ru_lim p).div h one_ne_zero
  have h₂ := ((ra_lim p).add_const 1).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div h one_ne_zero)
  simpa only [zero_div, zero_add, div_one, sub_self, sub_zero] using! h₁.prodMk_nhds h₂

theorem C_lim (q : Pt) : Tendsto (srcC q) small (𝓝 (0,1)) := by
  have h := rad_lim (cv_lim q)
  have h₁ := (cv_lim q).div h one_ne_zero
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).div h one_ne_zero).sub (cb_lim q)
  simpa only [zero_div, zero_add, div_one, sub_self, sub_zero] using! h₁.prodMk_nhds h₂

def direction (x y : ℝ) : Prop := (0 < x → 0 < y) ∧ (x < 0 → y < 0)

theorem sign_lim {f : ℝ → ℝ} {x : ℝ} (h : Tendsto f small (𝓝 x)) :
    ∀ᶠ r in small, direction x (f r) := by
  rcases lt_trichotomy 0 x with hp | hz | hn
  · exact (h.eventually (lt_mem_nhds hp)).mono fun _ hh =>
      ⟨fun _ => hh, fun h' => (hp.not_gt h').elim⟩
  · exact Eventually.of_forall fun _ =>
      ⟨fun h' => (hz.not_lt h').elim, fun h' => (hz.not_gt h').elim⟩
  · exact (h.eventually (gt_mem_nhds hn)).mono fun _ hh =>
      ⟨fun h' => (hn.not_gt h').elim, fun _ => hh⟩

theorem tests_dir (p q : Pt) :
    ∀ᶠ r in small, direction (tests p q) (lead p q + amp r r * slope p q r) := by
  by_cases h : lead p q = 0
  · rw [tests, if_pos h, h]
    filter_upwards [small_pos, sign_lim (slope_lim p q)] with r hr hs
    rw [zero_add]
    have ht := amp_pos (mul_pos hr hr)
    exact ⟨fun hp => mul_pos ht (hs.1 hp), fun hn => mul_neg_of_pos_of_neg ht (hs.2 hn)⟩
  · rw [tests, if_neg h]
    apply sign_lim
    simpa using ((small_scales.amp_lim.mul (slope_lim p q)).const_add (lead p q))

theorem source_sign (p q : Pt) :
    ∀ᶠ r in small, (0 < tests p q → dsq (srcR p r) (srcC q r) < 1) ∧
      (tests p q < 0 → 1 < dsq (srcR p r) (srcC q r)) := by
  filter_upwards [small_pos, suff_regular (ru_lim p) (cv_lim q) (ra_lim p) (cb_lim q),
    tests_dir p q, expand p q] with r hr hr' hs he
  rw [← he] at hs
  have hm := mul_pos hr hr
  obtain ⟨hp, hn⟩ := cap_sign hr'
  exact ⟨fun h => hp.mpr ((div_pos_iff_of_pos_right hm).mp (hs.1 h)),
    fun h => hn.mpr (by simpa only [zero_mul] using (div_lt_iff₀ hm).mp (hs.2 h))⟩

theorem tests_pos (p q : Pt) (h : 0 < p.2 + q.2 + p.1*q.1) : 0 < tests p q := by
  have hh : 0 < lead p q := h
  rw [tests, if_neg hh.ne']
  exact hh

theorem tests_neg (p q : Pt) (h : p.2 + q.2 + p.1*q.1 < 0) : tests p q < 0 := by
  have hh : lead p q < 0 := h
  rw [tests, if_neg hh.ne]
  exact hh

theorem src_realize (R C : Type) [Fintype R] [Fintype C] (p : R → Pt) (q : C → Pt) :
    NearSource (fun i j => tests (p i) (q j)) := by
  intro ε hε
  obtain ⟨a, ha⟩ := (Set.finite_range (fun i => (p i).2)).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range (fun j => (q j).2)).bddBelow
  let u : Pt := (0, |a| + |b| + 1)
  let P : Option R → Pt := fun i => i.elim u p
  let Q : Option C → Pt := fun j => j.elim u q
  have hdir : ∀ i j, direction (withUniversal (fun i j => tests (p i) (q j)) i j)
      (tests (P i) (Q j)) := by
    rintro (_ | i) (_ | j)
    · change direction 1 (tests u u)
      exact ⟨fun _ => tests_pos _ _ (by simp only [u]; positivity),
        fun h => (one_pos.not_gt h).elim⟩
    · change direction 1 (tests u (q j))
      refine ⟨fun _ => tests_pos _ _ ?_, fun h => (one_pos.not_gt h).elim⟩
      simp only [u, zero_mul, add_zero]
      have hh : b ≤ (q j).2 := hb ⟨j, rfl⟩
      linarith [abs_nonneg a, neg_le_abs b]
    · change direction 1 (tests (p i) u)
      refine ⟨fun _ => tests_pos _ _ ?_, fun h => (one_pos.not_gt h).elim⟩
      simp only [u, mul_zero, add_zero]
      have hh : a ≤ (p i).2 := ha ⟨i, rfl⟩
      linarith [abs_nonneg b, neg_le_abs a]
    · exact ⟨id, id⟩
  have hx : ∀ᶠ r in small, ∀ i, |(srcR (P i) r).1| < ε ∧ |(srcR (P i) r).2| < ε := by
    apply eventually_all.mpr
    intro i
    have hh := (R_lim (P i)).eventually (Metric.ball_mem_nhds _ hε)
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hh
  have hy : ∀ᶠ r in small, ∀ j, |(srcC (Q j) r).1| < ε ∧ |(srcC (Q j) r).2 - 1| < ε := by
    apply eventually_all.mpr
    intro j
    have hh := (C_lim (Q j)).eventually (Metric.ball_mem_nhds _ hε)
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hh
  have hs : ∀ᶠ r in small, ∀ i j,
      (0 < tests (P i) (Q j) → dsq (srcR (P i) r) (srcC (Q j) r) < 1) ∧
      (tests (P i) (Q j) < 0 → 1 < dsq (srcR (P i) r) (srcC (Q j) r)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => source_sign (P i) (Q j)
  obtain ⟨r, h₁, h₂, h₃⟩ := (hx.and (hy.and hs)).exists
  exact ⟨fun i => srcR (P i) r, fun j => srcC (Q j) r, h₁, h₂,
    fun i j h => (h₃ i j).1 ((hdir i j).1 h), fun i j h => (h₃ i j).2 ((hdir i j).2 h)⟩

theorem system : TestSystem tests := ⟨tests_pos, tests_neg, src_realize⟩

end CrossArcs.Source

end

-- RawDefs
noncomputable section
open Filter Topology
namespace CrossArcs

/-- An inverse chart on all probes, with zero horizontal reference labels. -/
structure RawChart {ι : Type} (l : Filter ι) (R C : ι → Pt → Pt) : Prop where
  row : ∀ p, Tendsto (fun i => R i p) l (𝓝 (0,0))
  col : ∀ q, Tendsto (fun i => C i q) l (𝓝 (0,1))
  row0 : ∀ᶠ i in l, (R i (0,0)).1 = 0
  col0 : ∀ᶠ i in l, (C i (0,0)).1 = 0
  pos : ∀ p q : Pt, 0 < p.2 + q.2 + p.1*q.1 → ∀ᶠ i in l, 1 < dsq (R i p) (C i q)
  neg : ∀ p q : Pt, p.2 + q.2 + p.1*q.1 < 0 → ∀ᶠ i in l, dsq (R i p) (C i q) ≤ 1

end CrossArcs

end

-- Localize
noncomputable section
open Filter Topology
namespace CrossArcs

private lemma loc_symm (a b : Pt) : dsq a b = dsq b a := by
  unfold dsq
  ring

private lemma loc_axes (x y : ℝ) :
    ∃ u v t : ℝ, 0 ≤ t ∧ u^2 + v^2 = 1 ∧ x = u * t ∧ y = v * t := by
  by_cases h : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0, 1, 0, by norm_num [hx, hy]⟩
  have hp : 0 < x^2 + y^2 := lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg y)) (Ne.symm h)
  let t := Real.sqrt (x^2 + y^2)
  have ht : 0 < t := Real.sqrt_pos.2 hp
  have hsq : t^2 = x^2 + y^2 := Real.sq_sqrt hp.le
  refine ⟨x / t, y / t, t, ht.le, ?_, (div_mul_cancel₀ _ ht.ne').symm,
    (div_mul_cancel₀ _ ht.ne').symm⟩
  rw [div_pow, div_pow, ← add_div, hsq, div_self h]

/-- Align the two distinguished labels by a translation and an orthogonal map. -/
private lemma loc_align (a b : Pt) :
    ∃ (f : Pt → Pt) (t : ℝ), 0 ≤ t ∧ f a = (0,0) ∧ f b = (0,t) ∧
    ∀ x y, dsq (f x) (f y) = dsq x y := by
  obtain ⟨u, v, t, ht, huv, hx, hy⟩ := loc_axes (b.1 - a.1) (b.2 - a.2)
  let f : Pt → Pt := fun z =>
    (v * (z.1 - a.1) - u * (z.2 - a.2), u * (z.1 - a.1) + v * (z.2 - a.2))
  refine ⟨f, t, ht, by simp [f], ?_, ?_⟩
  · dsimp [f]
    rw [hx, hy]
    apply Prod.ext
    · dsimp
      ring
    · change u * (u * t) + v * (v * t) = t
      calc
        _ = (u^2 + v^2) * t := by ring
        _ = t := by rw [huv, one_mul]
  · intro x y
    calc
      _ = (u^2 + v^2) * dsq x y := by dsimp [f, dsq]; ring
      _ = _ := by rw [huv, one_mul]

private lemma loc_abs {a b : Pt} (h : dsq a b ≤ 1) :
    |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1 := by
  unfold dsq at h
  constructor
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (a.2 - b.2)]) zero_le_one
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (a.1 - b.1)]) zero_le_one

private lemma loc_close {a b : Pt} {δ : ℝ} (hp : 0 < δ) (h : dsq a b < δ^2) :
    |a.1 - b.1| < δ ∧ |a.2 - b.2| < δ := by
  unfold dsq at h
  constructor
  · exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (a.2 - b.2)]) hp.le
  · exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (a.1 - b.1)]) hp.le

private lemma loc_large {x y δ : ℝ} (hp : 0 < δ) (hs : δ < 1/2)
    (h : 1 < x^2 + y^2) (hy : |y| < δ) :
    1 - δ < x ∨ x < -(1 - δ) := by
  have hys := sq_lt_sq.mpr (hy.trans_le (le_abs_self δ))
  by_contra! hn
  have hxs := sq_le_sq' hn.2 hn.1
  nlinarith [mul_lt_mul_of_pos_left hs hp]

/-- Two corresponding labels across the bisector have small vertical coordinate. -/
private lemma loc_strip {p q : Pt} {δ t : ℝ} (hp : 0 < δ) (hs : δ < 1/2)
    (ht : 0 ≤ t) (htδ : t < δ) (hd : dsq p q < (δ/2)^2)
    (h₁ : 1 < dsq p (0,0)) (h₂ : dsq p (0,t) ≤ 1)
    (h₃ : 1 < dsq q (0,t)) (h₄ : dsq q (0,0) ≤ 1) :
    |p.1| ≤ 1 ∧ |p.2| < δ ∧ (1 - δ < p.1 ∨ p.1 < -(1 - δ)) := by
  have hy := abs_lt.mp (loc_close (half_pos hp) hd).2
  have hx : |p.1| ≤ 1 := by simpa using (loc_abs h₂).1
  simp only [dsq, sub_zero] at h₁ h₂ h₃ h₄
  have hq : q.2 < t/2 := by
    by_contra! hn
    nlinarith only [h₃, h₄, mul_le_mul_of_nonneg_left hn ht]
  have hp' : t/2 < p.2 := by
    by_contra! hn
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hn ht]
  have hb : |p.2| < δ := by
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hx, hb, loc_large hp hs h₁ hb⟩

private lemma loc_collapse {I : Type} (x y : Pt) (p q : I → Pt)
    {δ : ℝ} (hp : 0 < δ) (hs : δ < 1/2)
    (hxy : dsq y x < (δ/2)^2) (hd : ∀ i, dsq (p i) (q i) < (δ/2)^2)
    (h₁ : ∀ i, 1 < dsq (p i) x) (h₂ : ∀ i, dsq (p i) y ≤ 1)
    (h₃ : ∀ i, 1 < dsq (q i) y) (h₄ : ∀ i, dsq (q i) x ≤ 1)
    (hdiam : ∀ i j, dsq (p i) (p j) ≤ 1) (i j : I) :
    dsq (p i) (p j) < (3*δ)^2 := by
  obtain ⟨f, t, ht, hfx, hfy, hf⟩ := loc_align x y
  rw [← hf, hfx, hfy] at hxy
  have htδ : t < δ := by
    have := (loc_close (half_pos hp) hxy).2
    simp only [sub_zero, abs_of_nonneg ht] at this
    linarith
  have hstrip (k : I) := loc_strip hp hs ht htδ
    (p := f (p k)) (q := f (q k)) (by rw [hf]; exact hd k)
    (by rw [← hfx, hf]; exact h₁ k) (by rw [← hfy, hf]; exact h₂ k)
    (by rw [← hfy, hf]; exact h₃ k) (by rw [← hfx, hf]; exact h₄ k)
  obtain ⟨ix, iy, ix'⟩ := hstrip i
  obtain ⟨jx, jy, jx'⟩ := hstrip j
  have hdist : dsq (f (p i)) (f (p j)) ≤ 1 := by rw [hf]; exact hdiam i j
  have hbound := abs_le.mp (loc_abs hdist).1
  rw [abs_le] at ix jx
  rw [abs_lt] at iy jy
  have hxx : ((f (p i)).1 - (f (p j)).1)^2 < δ^2 := by
    apply sq_lt_sq' <;> rcases ix' with h|h <;> rcases jx' with g|g <;> linarith
  have hyy : ((f (p i)).2 - (f (p j)).2)^2 < (2*δ)^2 :=
    sq_lt_sq' (by linarith) (by linarith)
  rw [← hf]
  unfold dsq
  linarith [sq_nonneg δ]

/-- Subtract the reference copy label by label before applying the finite covering. -/
private lemma loc_pack (I : Type) [Fintype I] {δ : ℝ} (hp : 0 < δ) :
    ∃ N : ℕ, ∀ f : Fin (N+1) → I → Pt, (∀ i j k, dsq (f i k) (f j k) ≤ 1) →
      ∃ i j, i ≠ j ∧ ∀ k, dsq (f i k) (f j k) < (δ/2)^2 := by
  classical
  let lo : I → Pt := fun _ => (-1,-1)
  let hi : I → Pt := fun _ => (1,1)
  have he : 0 < δ/8 := by linarith
  obtain ⟨s, _, hs, hs'⟩ := (isCompact_Icc (a := lo) (b := hi)).finite_cover_balls he
  let _ := hs.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro f hd
  let g := fun i k => f i k - f 0 k
  have hg (i) : g i ∈ Set.Icc lo hi := by
    have hb (k : I) := loc_abs (hd i 0 k)
    exact ⟨fun k => ⟨(abs_le.mp (hb k).1).1, (abs_le.mp (hb k).2).1⟩,
      fun k => ⟨(abs_le.mp (hb k).1).2, (abs_le.mp (hb k).2).2⟩⟩
  have cover (i) : ∃ u : s, dist (g i) u.val < δ/8 := by
    obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.mp (hs' (hg i))
    exact ⟨⟨u, hu⟩, h⟩
  choose center hc using cover
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt center (by simp)
  have hci := hc i
  rw [heq] at hci
  have hij : dist (g i) (g j) < δ/4 := by
    linarith [dist_triangle_right (g i) (g j) (center j).val, hc j]
  refine ⟨i, j, hne, ?_⟩
  intro k
  have h := (dist_le_pi_dist (g i) (g j) k).trans_lt hij
  simp only [g, dist_sub_right, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] at h
  unfold dsq
  linarith [sq_lt_sq' h.1.1 h.1.2, sq_lt_sq' h.2.1 h.2.2, sq_nonneg δ]

private def loc_shift (s : ℝ) (x : Pt) : Pt := (x.1 + s, x.2)

private lemma loc_same (s : ℝ) (x y : Pt) :
    dsq (loc_shift s x) (loc_shift s y) = dsq x y := by
  simp [dsq, loc_shift]

private lemma loc_diam {a b : Pt} {s t h e : ℝ} (he : e < 1/8)
    (hs : 0 ≤ s ∧ s ≤ 1/4) (ht : 0 ≤ t ∧ t ≤ 1/4)
    (ha : |a.1| < e ∧ |a.2 - h| < e) (hb : |b.1| < e ∧ |b.2 - h| < e) :
    dsq (loc_shift s a) (loc_shift t b) ≤ 1 := by
  simp only [abs_lt] at ha hb
  have hx : (a.1 + s - (b.1 + t))^2 < (1/2 : ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
  have hy : (a.2 - b.2)^2 < (1/2 : ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
  dsimp [dsq, loc_shift]
  linarith

private lemma loc_sep {a b : Pt} {s t d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/4)
    (hst : s + d ≤ t ∨ t + d ≤ s)
    (ha : |a.1| < d^2/32 ∧ |a.2| < d^2/32)
    (hb : |b.1| < d^2/32 ∧ |b.2 - 1| < d^2/32) :
    1 < dsq (loc_shift s a) (loc_shift t b) := by
  simp only [abs_lt] at ha hb
  have hl := mul_le_mul_of_nonneg_left hd' hd.le
  have hx : (d/2)^2 < (a.1 + s - (b.1 + t))^2 := by
    rw [sq_lt_sq, abs_of_pos (half_pos hd)]
    rcases hst with h|h
    · linarith [neg_le_abs (a.1 + s - (b.1 + t))]
    · linarith [le_abs_self (a.1 + s - (b.1 + t))]
  dsimp [dsq, loc_shift]
  linarith [sq_nonneg (a.2 - b.2 + 1), sq_nonneg d]

private lemma loc_offsets (N : ℕ) :
    ∃ (d : ℝ) (s : Fin (N+1) → ℝ), 0 < d ∧ d ≤ 1/4 ∧
    (∀ i, 0 ≤ s i ∧ s i ≤ 1/4) ∧ (∀ i j, i ≠ j → s i + d ≤ s j ∨ s j + d ≤ s i) := by
  let d : ℝ := 1 / (4 * ((N : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have h : ((N : ℝ) + 1) * d = 1/4 := by
    unfold d
    field_simp
  let s := fun i : Fin (N+1) => (i.val : ℝ) * d
  have hstep (i j : Fin (N+1)) (hij : i < j) : s i + d ≤ s j := by
    have hn : i.val + 1 ≤ j.val := hij
    have hr : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hn
    dsimp [s]
    linarith [mul_le_mul_of_nonneg_right hr hd.le]
  refine ⟨d, s, hd, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hd.le]
  · intro i
    have hi : (i.val : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast i.isLt.le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hd.le, (mul_le_mul_of_nonneg_right hi hd.le).trans_eq h⟩
  · intro i j hij
    exact (lt_or_gt_of_ne hij).imp (hstep i j) (hstep j i)

variable {R C : Type} [Fintype R] [Fintype C]

/-- Invert many horizontally shifted copies simultaneously. -/
private lemma loc_copies (inv : Inverts) (test : R → C → ℝ) (src : NearSource test) (N : ℕ) :
    ∃ X : Fin (N+1) → Option R → Pt, ∃ Y : Fin (N+1) → Option C → Pt,
      (∀ i j a b, dsq (X i a) (X j b) ≤ 1) ∧
      (∀ i j a b, dsq (Y i a) (Y j b) ≤ 1) ∧
      (∀ i a b, 0 < withUniversal test a b → 1 < dsq (X i a) (Y i b)) ∧
      (∀ i a b, withUniversal test a b < 0 → dsq (X i a) (Y i b) ≤ 1) ∧
      (∀ i j, i ≠ j → ∀ a b, dsq (X i a) (Y j b) ≤ 1) := by
  obtain ⟨d, s, hd, hd', hs, hsep⟩ := loc_offsets N
  have he : d^2/32 < 1/8 := by nlinarith
  obtain ⟨x, y, hx, hy, hpos, hneg⟩ := src (d^2/32) (by positivity)
  let u := fun z : Fin (N+1) × Option R => loc_shift (s z.1) (x z.2)
  let v := fun z : Fin (N+1) × Option C => loc_shift (s z.1) (y z.2)
  have hdj (i j) : u i ≠ v j := by
    have ha := abs_lt.mp (hx i.2).2
    have hb := abs_lt.mp (hy j.2).2
    intro h
    have h' := congrArg Prod.snd h
    change (x i.2).2 = (y j.2).2 at h'
    linarith
  have hdu (i j) : dsq (u i) (u j) ≤ 1 :=
    loc_diam (h := 0) he (hs i.1) (hs j.1) (by simpa using hx i.2) (by simpa using hx j.2)
  have hdv (i j) : dsq (v i) (v j) ≤ 1 :=
    loc_diam he (hs i.1) (hs j.1) (hy i.2) (hy j.2)
  obtain ⟨X, Y, hX, hY, hxy⟩ := inv _ _ u v hdj hdu hdv
  refine ⟨fun i a => X (i,a), fun i b => Y (i,b),
          fun i j a b => hX (i,a) (j,b), fun i j a b => hY (i,a) (j,b), ?_, ?_, ?_⟩
  · intro i a b h
    apply (hxy (i,a) (i,b)).mp
    dsimp [u, v]
    rw [loc_same]
    exact (hpos a b h).le
  · intro i a b h
    apply le_of_not_gt
    rw [← hxy (i,a) (i,b)]
    dsimp [u, v]
    rw [loc_same]
    exact (hneg a b h).not_ge
  · intro i j hij a b
    apply le_of_not_gt
    rw [← hxy (i,a) (j,b)]
    exact (loc_sep hd hd' (hsep i j hij) (hx a) (hy b)).not_ge

/-- The two close copies have small internal diameters in both parts. -/
private lemma loc_small (inv : Inverts) (test : R → C → ℝ) (src : NearSource test)
    {δ : ℝ} (hp : 0 < δ) (hs : δ < 1/2) :
    ∃ x : Option R → Pt, ∃ y z : Option C → Pt,
      (∀ a b, dsq (x a) (x b) < (3*δ)^2) ∧
      (∀ a b, dsq (y a) (y b) < (3*δ)^2) ∧
      (∀ a b, 0 < withUniversal test a b → 1 < dsq (x a) (y b)) ∧
      (∀ a b, withUniversal test a b < 0 → dsq (x a) (y b) ≤ 1) ∧
      (∀ b, dsq (y b) (z b) < (δ/2)^2) ∧
      (∀ a b, dsq (x a) (z b) ≤ 1) := by
  obtain ⟨N, pack⟩ := loc_pack (Option R ⊕ Option C) hp
  obtain ⟨X, Y, hX, hY, hpos, hneg, hoff⟩ := loc_copies inv test src N
  let F := fun i => Sum.elim (X i) (Y i)
  have hF (i j k) : dsq (F i k) (F j k) ≤ 1 := by
    cases k with
    | inl a => exact hX i j a a
    | inr b => exact hY i j b b
  obtain ⟨i, j, hij, h⟩ := pack F hF
  have hx (a) : dsq (X i a) (X j a) < (δ/2)^2 := h (Sum.inl a)
  have hy (b) : dsq (Y i b) (Y j b) < (δ/2)^2 := h (Sum.inr b)
  have hrow (k a) : 1 < dsq (X k a) (Y k none) :=
    hpos k a none (by cases a <;> simp [withUniversal])
  have hcol (k b) : 1 < dsq (Y k b) (X k none) := by
    rw [loc_symm]
    exact hpos k none b (by cases b <;> simp [withUniversal])
  refine ⟨X i, Y i, Y j, ?_, ?_, hpos i, hneg i, hy, hoff i j hij⟩
  · exact loc_collapse (Y i none) (Y j none) (X i) (X j) hp hs
      (by rw [loc_symm]; exact hy none) hx (hrow i) (fun a => hoff i j hij a none)
      (hrow j) (fun a => hoff j i hij.symm a none) (hX i i)
  · exact loc_collapse (X i none) (X j none) (Y i) (Y j) hp hs
      (by rw [loc_symm]; exact hx none) hy (hcol i)
      (fun b => by rw [loc_symm]; exact hoff j i hij.symm none b) (hcol j)
      (fun b => by rw [loc_symm]; exact hoff i j hij none b) (hY i i)

private lemma loc_column {t δ ε : ℝ} {p q z : Pt}
    (ht : 0 ≤ t) (hp : 0 < δ) (hs : 3*δ < 1/2) (he : 6*δ < ε)
    (h₁ : dsq p (0,t) < (3*δ)^2) (h₂ : dsq q (0,t) < (3*δ)^2)
    (h₃ : dsq p q < (3*δ)^2) (h₄ : 1 < dsq (0,0) q)
    (h₅ : dsq p z < (δ/2)^2) (h₆ : dsq (0,0) z ≤ 1) :
    |p.1| < ε ∧ |p.2 - 1| < ε := by
  have h3 : 0 < 3*δ := by positivity
  have hx := (loc_close h3 h₁).1
  obtain ⟨hq, hqt⟩ := loc_close h3 h₂
  have hpq := abs_lt.mp (loc_close h3 h₃).2
  have hpz := abs_lt.mp (loc_close (half_pos hp) h₅).2
  have hz := (loc_abs h₆).2
  simp only [sub_zero, zero_sub, abs_neg, dsq, neg_sq, abs_lt, abs_le] at hx hqt hz h₄
  simp only [sub_zero] at hq
  have hq' : 1 - 3*δ < q.2 := by
    rcases loc_large h3 hs (x := q.2) (by linarith only [h₄]) hq with h|h <;> linarith
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

/-- Finite inversion forces inverted signs in arbitrarily small anchored charts. -/
theorem localize (inv : Inverts) (test : R → C → ℝ) (r : R) (c : C)
    (src : NearSource test) : NearInverse test r c := by
  intro ε hε
  let δ := min (ε/8) (1/10)
  have hp : 0 < δ := lt_min (by linarith) (by norm_num)
  have hu : δ ≤ 1/10 := min_le_right _ _
  have he : 6*δ < ε := by linarith [show δ ≤ ε/8 from min_le_left _ _]
  obtain ⟨x, y, z, hx, hy, hpos, hneg, hz, hxz⟩ := loc_small inv test src hp (by linarith)
  obtain ⟨f, t, ht, hr, hc, hf⟩ := loc_align (x (some r)) (y (some c))
  refine ⟨fun a => f (x (some a)), fun b => f (y (some b)), hr, congrArg Prod.fst hc, ?_, ?_, ?_, ?_⟩
  · intro a
    have hd : dsq (f (x (some a))) (0,0) < (3*δ)^2 := by
      rw [← hr, hf]
      exact hx _ _
    have ha := loc_close (by positivity : 0 < 3*δ) hd
    simp only [sub_zero] at ha
    exact ⟨ha.1.trans (by linarith), ha.2.trans (by linarith)⟩
  · intro b
    apply loc_column (q := f (y none)) (z := f (z (some b))) ht hp (by linarith) he
    · rw [← hc, hf]; exact hy _ _
    · rw [← hc, hf]; exact hy _ _
    · rw [hf]; exact hy _ _
    · rw [← hr, hf]; exact hpos _ _ (by simp [withUniversal])
    · rw [hf]; exact hz _
    · rw [← hr, hf]; exact hxz _ _
  · intro a b ha
    rw [hf]
    exact hpos _ _ ha
  · intro a b ha
    rw [hf]
    exact hneg _ _ ha

end CrossArcs

end

-- Families
noncomputable section
open Filter Topology
namespace CrossArcs

/-- Extend one finite chart to all labels by retracting to its distinguished point. -/
private theorem family_chart (inv : Inverts) {test : Pt → Pt → ℝ} (ht : TestSystem test)
    (s : Finset Pt) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : Pt → Pt, (x (0,0)).1 = 0 ∧ (y (0,0)).1 = 0 ∧
      (∀ p, dist (x p) (0,0) < ε) ∧ (∀ q, dist (y q) (0,1) < ε) ∧
      ∀ p ∈ s, ∀ q ∈ s, (0 < test p q → 1 < dsq (x p) (y q)) ∧
                           (test p q < 0 → dsq (x p) (y q) ≤ 1) := by
  classical
  let S := insert ((0,0) : Pt) s
  let a : S := ⟨(0,0), Finset.mem_insert_self _ _⟩
  let π : Pt → S := fun p => if h : p ∈ S then ⟨p,h⟩ else a
  have hzero : π (0,0) = a := by simp [π, a, S]
  have hmem (p : Pt) (hp : p ∈ s) : (π p).val = p := by simp [π, S, hp]
  obtain ⟨x, y, hx, hy, hdx, hdy, hpos, hneg⟩ :=
    localize inv _ a a (ht.src S S Subtype.val Subtype.val) ε he
  refine ⟨fun p => x (π p), fun q => y (π q), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hzero, hx]
  · simp only [hzero, hy]
  · intro p
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdx (π p)
  · intro q
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdy (π q)
  · intro p hp q hq
    constructor
    · intro h
      apply hpos
      simpa only [hmem p hp, hmem q hq] using h
    · intro h
      apply hneg
      simpa only [hmem p hp, hmem q hq] using h

private theorem family_tendsto {l : Filter (Finset Pt × ℕ)} (hl : l ≤ atTop)
    {f : Finset Pt × ℕ → Pt} {a : Pt}
    (h : ∀ i, dist (f i) a < 1 / ((i.2 : ℝ) + 1)) : Tendsto f l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [(eventually_ge_atTop ((∅, n) : Finset Pt × ℕ)).filter_mono hl] with i hi
  have hni : (n : ℝ) ≤ (i.2 : ℝ) := Nat.cast_le.mpr hi.2
  exact (h i).trans_le ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left hni 1)).trans hn.le)

/-- One ultrafilter realizes all finite sign constraints and arbitrarily small charts. -/
theorem globalize (inv : Inverts) {test : Pt → Pt → ℝ} (ht : TestSystem test) :
    ∃ (ι : Type) (l : Ultrafilter ι) (R C : ι → Pt → Pt),
      RawChart (l : Filter ι) R C ∧
      ∀ p q, ∀ᶠ i in (l : Filter ι), test p q * (1 - dsq (R i p) (C i q)) ≤ 0 := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset Pt × ℕ))
  have hl : (l : Filter (Finset Pt × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have charts (i : Finset Pt × ℕ) := family_chart inv ht i.1
    (by positivity : 0 < 1 / ((i.2 : ℝ) + 1))
  choose R C hR hC hrow hcol hsign using charts
  have pair (p q : Pt) : ∀ᶠ i in (l : Filter (Finset Pt × ℕ)),
      (0 < test p q → 1 < dsq (R i p) (C i q)) ∧
      (test p q < 0 → dsq (R i p) (C i q) ≤ 1) := by
    filter_upwards [(eventually_ge_atTop (({p,q}, 0) : Finset Pt × ℕ)).filter_mono hl] with i hi
    have hs : ({p,q} : Finset Pt) ⊆ i.1 := hi.1
    exact hsign i p (hs (by simp)) q (hs (by simp))
  refine ⟨Finset Pt × ℕ, l, R, C, ?_, ?_⟩
  · exact ⟨fun p => family_tendsto hl (fun i => hrow i p),
           fun q => family_tendsto hl (fun i => hcol i q),
           Eventually.of_forall hR, Eventually.of_forall hC,
           fun p q h => (pair p q).mono fun _ hi => hi.1 (ht.pos p q h),
           fun p q h => (pair p q).mono fun _ hi => hi.2 (ht.neg p q h)⟩
  · intro p q
    filter_upwards [pair p q] with i hi
    rcases lt_trichotomy (test p q) 0 with h|h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr (hi.2 h))
    · rw [h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (hi.1 h).le)

end CrossArcs

end

-- Calibrate
noncomputable section

open Filter Topology

namespace CrossArcs

variable {ι : Type}

/-- Strict order of horizontal coordinates is eventually preserved. -/
def CalOrder (l : Filter ι) (u : ι → ℝ × ℝ → ℝ) : Prop :=
  ∀ a b : ℝ × ℝ, a.1 < b.1 → ∀ᶠ i in l, u i a < u i b

/-- Strict comparisons of spacing ratios survive up to an arbitrary relative error. -/
def CalCompare (l : Filter ι) (u v : ι → ℝ × ℝ → ℝ) : Prop :=
  ∀ a b c d e f : ℝ × ℝ, a.1 < b.1 → b.1 < c.1 → d.1 < e.1 → e.1 < f.1 →
    (b.1 - a.1) * (f.1 - e.1) > (c.1 - b.1) * (e.1 - d.1) →
    ∀ k : ℝ, 0 < k → k < 1 →
    ∀ᶠ i in l, (u i b - u i a) * (v i f - v i e) ≥
      k * ((u i c - u i b) * (v i e - v i d))

variable {l : Filter ι} {u v : ι → ℝ × ℝ → ℝ}

/-- First telescope adjacent spacings into blocks, then shift each block by its length. -/
private lemma calGrow (n : ℕ) (z : ℕ → ℝ) {q : ℝ} (hq : 1 ≤ q)
    (h : ∀ j : ℕ, j + 2 ≤ 3 * n →
      q * (z (j+2) - z (j+1)) ≤ z (j+1) - z j)
    (hz : z (2*n) < z (3*n)) :
    q ^ n * (z (3*n) - z n) ≤ 2 * (z n - z 0) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have step : ∀ m j : ℕ, j + m + 1 ≤ 3 * n →
      q * (z (j+m+1) - z (j+1)) ≤ z (j+m) - z j := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      rw [← Nat.add_assoc j m 1]
      linarith only [ih j (by omega), h (j+m) (by omega)]
  have shift : ∀ r j : ℕ, j + n + r ≤ 3 * n →
      q ^ r * (z (j+r+n) - z (j+r)) ≤ z (j+n) - z j := by
    intro r
    induction r with
    | zero => intro j _; simp
    | succ r ih =>
      intro j hj
      rw [show j + r.succ + n = j + r + n + 1 by omega,
        show j + r.succ = j + r + 1 by omega, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step n (j+r) (by omega))
        (pow_nonneg hq₀ r)).trans (ih j (by omega))
  have h₁ := shift n 0 (by omega)
  have h₂ := shift n n (by omega)
  rw [zero_add, show n + n = 2*n by omega] at h₁
  rw [show n + n + n = 3*n by omega, show n + n = 2*n by omega] at h₂
  have h₃ : z (3*n) - z (2*n) ≤ z (2*n) - z n :=
    (le_mul_of_one_le_left (sub_nonneg.mpr hz.le) (one_le_pow₀ hq)).trans h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (pow_nonneg hq₀ n)]

/-- The source spacings decrease, but the first third is shorter than the remainder. -/
private def calArc (n j : ℕ) : ℝ × ℝ := ((12 * n - (j : ℝ)) * j, 0)

private lemma calArcStep {n j : ℕ} (hj : j + 2 ≤ 3 * n) :
    (calArc n j).1 < (calArc n (j+1)).1 ∧
    (calArc n (j+1)).1 < (calArc n (j+2)).1 ∧
    (calArc n (j+2)).1 - (calArc n (j+1)).1 <
      (calArc n (j+1)).1 - (calArc n j).1 := by
  have hj' : (j : ℝ) + 2 ≤ 3 * n := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp only [calArc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  constructor
  · linarith
  constructor <;> linarith

private lemma calArcWide {n : ℕ} (hn : 0 < n) :
    (calArc n 0).1 < (calArc n n).1 ∧ (calArc n n).1 < (calArc n (3*n)).1 ∧
    (calArc n (2*n)).1 < (calArc n (3*n)).1 ∧
    (calArc n n).1 - (calArc n 0).1 <
      (calArc n (3*n)).1 - (calArc n n).1 := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ := mul_pos h h
  simp only [calArc, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₂]

private lemma calImpossible {m : ℕ} {r k T : ℝ} (hk : 0 < k) (hkr : 1 < k*r)
    (hm : 2 / k^2 < (k*r)^m) (hT : r ≤ T) (z : ℕ → ℝ)
    (hz₁ : z (m+1) < z (3*(m+1))) (hz₂ : z (2*(m+1)) < z (3*(m+1)))
    (h : ∀ j : ℕ, j + 2 ≤ 3 * (m+1) →
      k*T * (z (j+2) - z (j+1)) ≤ z (j+1) - z j)
    (hs : k * (z (m+1) - z 0) ≤ T * (z (3*(m+1)) - z (m+1))) : False := by
  have hq := hkr.trans_le (mul_le_mul_of_nonneg_left hT hk.le)
  have hT₀ : 0 < T := pos_of_mul_pos_right (zero_lt_one.trans hq) hk.le
  have h₁ := calGrow (m+1) z hq.le h hz₂
  have h₂ : k * (k*T)^(m+1) ≤ 2 * T := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hz₁)
    linarith only [mul_le_mul_of_nonneg_left h₁ hk.le, hs]
  have h₃ : 2 / k^2 < (k*T)^m :=
    hm.trans_le (pow_le_pow_left₀ (zero_lt_one.trans hkr).le
      (mul_le_mul_of_nonneg_left hT hk.le) m)
  rw [pow_succ] at h₂
  linarith only [h₂, mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hk 2)).mp h₃) hT₀]

private lemma calUpper (hu : CalOrder l u) (hv : CalOrder l v)
    (huv : CalCompare l u v) (hvu : CalCompare l v u) (a b c : ℝ × ℝ)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (heq : b.1 - a.1 = c.1 - b.1)
    (r : ℝ) (hr : 1 < r) :
    ∀ᶠ i in l, (u i b - u i a) / (u i c - u i b) < r := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨k, hk₁, hk₂⟩ := exists_between ((div_lt_iff₀ hr₀).mpr (by simpa using hr) :
    (1 : ℝ) / r < 1)
  have hk := (div_pos zero_lt_one hr₀).trans hk₁
  have hkr := (div_lt_iff₀ hr₀).mp hk₁
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / k^2) hkr
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  obtain ⟨hd, he, hf, hw⟩ := calArcWide hn
  have hwide := huv a b c (calArc n 0) (calArc n n) (calArc n (3*n)) hab hbc hd he
    (by rw [heq]; exact mul_lt_mul_of_pos_left hw (sub_pos.mpr hbc)) k hk hk₂
  have hlocal : ∀ᶠ i in l, ∀ j ∈ Finset.range (3*n), j + 2 ≤ 3*n →
      (v i (calArc n (j+1)) - v i (calArc n j)) * (u i c - u i b) ≥
      k * ((v i (calArc n (j+2)) - v i (calArc n (j+1))) * (u i b - u i a)) := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases hj : j + 2 ≤ 3*n
    · obtain ⟨hj₁, hj₂, hj₃⟩ := calArcStep hj
      exact (hvu (calArc n j) (calArc n (j+1)) (calArc n (j+2)) a b c hj₁ hj₂ hab hbc
        (by rw [heq]; exact mul_lt_mul_of_pos_right hj₃ (sub_pos.mpr hbc)) k hk hk₂).mono
        fun _ hi _ => hi
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hu b c hbc, hv _ _ he, hv _ _ hf, hlocal, hwide] with i hi hi₁ hi₂ h hs
  have hi₀ := sub_pos.mpr hi
  by_contra! hT
  apply calImpossible hk hkr hm hT (fun j => v i (calArc n j)) hi₁ hi₂
  · intro j hj
    apply le_of_mul_le_mul_right _ hi₀
    rw [mul_right_comm, mul_assoc k _ (u i c - u i b), div_mul_cancel₀ _ hi₀.ne']
    simpa only [mul_comm (u i b - u i a), mul_assoc] using
      h j (Finset.mem_range.mpr (by omega)) hj
  · apply le_of_mul_le_mul_right _ hi₀
    rw [mul_right_comm _ (v i (calArc n (3*n)) - v i (calArc n n)), div_mul_cancel₀ _ hi₀.ne']
    linarith only [hs]

private def calReverse (u : ι → ℝ × ℝ → ℝ) (i : ι) (a : ℝ × ℝ) : ℝ :=
  -u i (-a.1, a.2)

private lemma calReverseOrder (hu : CalOrder l u) : CalOrder l (calReverse u) := by
  intro a b hab
  exact (hu (-b.1,b.2) (-a.1,a.2) (neg_lt_neg hab)).mono fun _ hi => neg_lt_neg hi

private lemma calReverseCompare (hvu : CalCompare l v u) :
    CalCompare l (calReverse u) (calReverse v) := by
  intro a b c d e f hab hbc hde hef h k hk hk'
  have h' := hvu (-f.1,f.2) (-e.1,e.2) (-d.1,d.2) (-c.1,c.2) (-b.1,b.2) (-a.1,a.2)
    (neg_lt_neg hef) (neg_lt_neg hde) (neg_lt_neg hbc) (neg_lt_neg hab)
    (by simpa only [neg_sub_neg, mul_comm] using h) k hk hk'
  simpa only [calReverse, neg_sub_neg, mul_comm] using h'

/-- Adjacent equal source spacings have target ratio tending to one. -/
private lemma calStep (hu : CalOrder l u) (hv : CalOrder l v)
    (huv : CalCompare l u v) (hvu : CalCompare l v u) (a b c : ℝ × ℝ)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (heq : b.1 - a.1 = c.1 - b.1) :
    Tendsto (fun i => (u i b - u i a) / (u i c - u i b)) l (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, calUpper hu hv huv hvu a b c hab hbc heq⟩
  intro r hr
  by_cases hr₀ : 0 < r
  · have hr' : 1 < 1 / r := (lt_div_iff₀ hr₀).mpr (by simpa using hr)
    have h := calUpper (calReverseOrder hu) (calReverseOrder hv)
      (calReverseCompare hvu) (calReverseCompare huv) (-c.1,c.2) (-b.1,b.2) (-a.1,a.2)
      (neg_lt_neg hbc) (neg_lt_neg hab) (by simpa only [neg_sub_neg] using heq.symm) _ hr'
    simp only [calReverse, neg_neg, Prod.mk.eta, neg_sub_neg] at h
    filter_upwards [hu a b hab, hu b c hbc, h] with i hi hj h'
    rw [div_lt_div_iff₀ (sub_pos.mpr hi) hr₀] at h'
    exact (lt_div_iff₀ (sub_pos.mpr hj)).mpr (by linarith only [h'])
  · filter_upwards [hu a b hab, hu b c hbc] with i hi hj
    exact (le_of_not_gt hr₀).trans_lt (div_pos (sub_pos.mpr hi) (sub_pos.mpr hj))

private def calScaled (u : ι → ℝ × ℝ → ℝ) (d : ℝ) (a : ℝ × ℝ) (i : ι) : ℝ :=
  (u i a - u i (0,0)) / (u i (d,0) - u i (0,0))

/-- Extrapolation along the rational grid, in either direction. -/
private lemma calForward (hu : CalOrder l u) (hv : CalOrder l v)
    (huv : CalCompare l u v) (hvu : CalCompare l v u) (a b c : ℝ × ℝ)
    (hab : a.1 ≠ b.1) (heq : b.1 - a.1 = c.1 - b.1) {d s t : ℝ}
    (ha : Tendsto (calScaled u d a) l (𝓝 s)) (hb : Tendsto (calScaled u d b) l (𝓝 t)) :
    Tendsto (calScaled u d c) l (𝓝 (t - s + t)) := by
  have hs : Tendsto (fun i => (u i c - u i b) / (u i b - u i a)) l (𝓝 1) := by
    rcases lt_or_gt_of_ne hab with h | h
    · simpa only [inv_div, inv_one] using
        (calStep hu hv huv hvu a b c h (by linarith) heq).inv₀ one_ne_zero
    · have h' := calStep hu hv huv hvu c b a (by linarith) h (by linarith)
      exact h'.congr' (Eventually.of_forall fun i => by
        rw [← neg_sub (u i c) (u i b), ← neg_sub (u i b) (u i a), neg_div_neg_eq])
  have hn : ∀ᶠ i in l, u i b - u i a ≠ 0 := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact (hu a b h).mono fun _ hi => (sub_pos.mpr hi).ne'
    · exact (hu b a h).mono fun _ hi => (sub_neg.mpr hi).ne
  have hl := ((hb.sub ha).mul hs).add hb
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [hn] with i hi
  simp only [calScaled]
  rw [← sub_div, sub_sub_sub_cancel_right]
  rw [div_mul_div_comm, mul_comm (u i b - u i a),
    mul_div_mul_right _ _ hi, ← add_div, sub_add_sub_cancel]

private lemma calGrid (hu : CalOrder l u) (hv : CalOrder l v)
    (huv : CalCompare l u v) (hvu : CalCompare l v u) (d : ℝ) (hd : 0 < d)
    (z : ℤ) (h : ℝ) :
    Tendsto (calScaled u d ((z : ℝ) * d, h)) l (𝓝 (z : ℝ)) := by
  let G : ℤ → ℝ → Prop := fun p t =>
    Tendsto (calScaled u d ((p : ℝ) * d, t)) l (𝓝 (p : ℝ))
  have move (p q s : ℤ) (hpq : p ≠ q) (hs : s = q - p + q)
      (hp : G p 0) (hq : G q 0) (t : ℝ) : G s t := by
    have hpq' : (p : ℝ) ≠ (q : ℝ) := by exact_mod_cast hpq
    subst s
    simp only [G, Int.cast_add, Int.cast_sub]
    apply calForward hu hv huv hvu ((p : ℝ)*d,0) ((q : ℝ)*d,0) _ _ _ hp hq
    · exact fun he => hpq' (mul_right_cancel₀ hd.ne' he)
    · dsimp; ring
  have grid : ∀ p : ℤ, G p 0 ∧ G (p + 1) 0 := by
    intro p
    induction p with
    | zero =>
      simp only [G, zero_add, Int.cast_zero, Int.cast_one, zero_mul, one_mul]
      constructor
      · apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun i => by simp [calScaled]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hu (0,0) (d,0) hd] with i hi
        exact (div_self (sub_pos.mpr hi).ne').symm
    | succ p ih =>
      exact ⟨ih.2, move p (p+1) _ (by omega) (by omega) ih.1 ih.2 0⟩
    | pred p ih =>
      rw [sub_add_cancel]
      exact ⟨move (-(p : ℤ)+1) (-p) _ (by omega) (by omega) ih.2 ih.1 0, ih.1⟩
  obtain ⟨h₁, h₂⟩ := grid (z + 1)
  exact move (z+1+1) (z+1) z (by omega) (by omega) h₂ h₁ h

/-- Strict comparisons pin down all rational coordinates after normalization,
even for labels sharing a horizontal coordinate with a reference label. -/
theorem calibrate [l.NeBot] (hu : CalOrder l u) (hv : CalOrder l v)
    (huv : CalCompare l u v) (hvu : CalCompare l v u) (x : ℚ) (h : ℝ) :
    Tendsto (fun i => (u i (x,h) - u i (0,0)) / (u i (1,0) - u i (0,0))) l (𝓝 (x : ℝ)) := by
  have hden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  let d : ℝ := (x.den : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hden
  have hx := calGrid hu hv huv hvu d hd x.num h
  have h₁ := calGrid hu hv huv hvu d hd x.den 0
  have hnum : (x.num : ℝ) * d = x := by rw [Rat.cast_def, div_eq_mul_inv]
  rw [hnum] at hx
  rw [Int.cast_natCast, show (x.den : ℝ) * d = 1 from mul_inv_cancel₀ hden.ne'] at h₁
  have hr := hx.div h₁ hden.ne'
  rw [← Rat.cast_def] at hr
  apply hr.congr'
  filter_upwards [hu (0,0) (d,0) hd] with i hi
  exact div_div_div_cancel_right₀ (sub_pos.mpr hi).ne' _ _

end CrossArcs

end

-- OrdersCore
noncomputable section
open Filter Topology
namespace CrossArcs.RawChart

variable {ι : Type} {l : Filter ι} {R C : ι → Pt → Pt}

def turn (R : ι → Pt → Pt) (i : ι) (p : Pt) : Pt :=
  ((R i p).1, 1 - (R i p).2)

def orient (R : ι → Pt → Pt) (i : ι) (p : Pt) : ℝ :=
  (R i p).1 * (R i (1,0)).1

private lemma turn_dsq (i : ι) (p q : Pt) :
    dsq (turn C i p) (turn R i q) = dsq (R i q) (C i p) := by
  dsimp [dsq, turn]
  ring

lemma swap (H : RawChart l R C) : RawChart l (turn C) (turn R) := by
  refine ⟨?_, ?_, H.col0, H.row0, ?_, ?_⟩
  · intro p
    simpa only [turn, sub_self] using (H.col p).fst_nhds.prodMk_nhds
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (H.col p).snd_nhds)
  · intro q
    simpa only [turn, sub_zero] using (H.row q).fst_nhds.prodMk_nhds
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (H.row q).snd_nhds)
  · intro p q hp
    simpa only [turn_dsq] using H.pos q p (by linarith)
  · intro p q hp
    simpa only [turn_dsq] using H.neg q p (by linarith)

private def cut (z t : ℝ) : Pt := (t,-z*t)

private def checkSigns (a b c d : Pt) : Prop :=
  0 < a.2 + c.2 + a.1*c.1 ∧ b.2 + c.2 + b.1*c.1 < 0 ∧
  0 < b.2 + d.2 + b.1*d.1 ∧ a.2 + d.2 + a.1*d.1 < 0

/-- One common pair of probes works across any finite list straddling the cut. -/
private lemma cutSigns {a b : Pt} {z : ℝ} (ha : a.1 < z) (hb : z < b.1) :
    ∀ᶠ t : ℝ in atTop, checkSigns a b (cut z (-t)) (cut z t) := by
  filter_upwards [eventually_gt_atTop (|a.2| / (z - a.1)),
    eventually_gt_atTop (|b.2| / (b.1 - z))] with t hat hbt
  have h₁ := (div_lt_iff₀ (sub_pos.mpr ha)).mp hat
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hb)).mp hbt
  dsimp [checkSigns, cut]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, le_abs_self a.2, neg_le_abs a.2,
    le_abs_self b.2, neg_le_abs b.2]

private lemma tiltLower (a b c : Pt) {ε : ℝ}
    (h : dsq b c < dsq a c) (hx : |b.1 + a.1 - 2*c.1| < ε)
    (hy : b.2 + a.2 - 2*c.2 < -1) :
    -(ε * |b.1 - a.1|) < b.2 - a.2 := by
  by_contra! hn
  have hn₀ : b.2 - a.2 ≤ 0 :=
    hn.trans (neg_nonpos.mpr (mul_nonneg ((abs_nonneg _).trans hx.le) (abs_nonneg _)))
  have hb := neg_abs_le ((b.1 + a.1 - 2*c.1) * (b.1 - a.1))
  rw [abs_mul] at hb
  unfold dsq at h
  linarith only [h, hn, hb, mul_le_mul_of_nonpos_left hy.le hn₀,
    mul_le_mul_of_nonneg_right hx.le (abs_nonneg (b.1 - a.1))]

private lemma tiltOne (H : RawChart l R C) (a b c : Pt)
    (ha : 0 < a.2 + c.2 + a.1*c.1) (hb : b.2 + c.2 + b.1*c.1 < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, -(ε * |(R i b).1 - (R i a).1|) < (R i b).2 - (R i a).2 := by
  have hx := ((H.row b).fst_nhds.add (H.row a).fst_nhds).sub
    ((H.col c).fst_nhds.const_mul 2)
  have hy := ((H.row b).snd_nhds.add (H.row a).snd_nhds).sub
    ((H.col c).snd_nhds.const_mul 2)
  filter_upwards [H.pos a c ha, H.neg b c hb,
    hx.abs.eventually_lt_const (show |(0:ℝ) + 0 - 2*0| < ε by simpa),
    hy.eventually_lt_const (show (0:ℝ) + 0 - 2*1 < -1 by norm_num)] with i hi hj hx' hy'
  exact tiltLower _ _ _ (hj.trans_lt hi) hx' hy'

lemma tilt (H : RawChart l R C) (a b : Pt) (hab : a.1 < b.1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |(R i b).2 - (R i a).2| < ε * |(R i b).1 - (R i a).1| := by
  obtain ⟨z, ha, hb⟩ := exists_between hab
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (cutSigns ha hb).exists
  filter_upwards [H.tiltOne a b _ h₁ h₂ hε, H.tiltOne b a _ h₃ h₄ hε] with i h h'
  rw [abs_sub_comm] at h'
  exact abs_lt.mpr ⟨h, by linarith only [h']⟩

lemma colTilt (H : RawChart l R C) (a b : Pt) (hab : a.1 < b.1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |(C i b).2 - (C i a).2| < ε * |(C i b).1 - (C i a).1| := by
  filter_upwards [H.swap.tilt a b hab hε] with i hi
  dsimp [turn] at hi
  rwa [sub_sub_sub_cancel_left, abs_sub_comm (C i a).2] at hi

private lemma checkProd (H : RawChart l R C) {a b c d : Pt}
    (hab : a.1 < b.1) (hcd : c.1 < d.1) (hs : checkSigns a b c d) :
    ∀ᶠ i in l, ((R i b).1 - (R i a).1) * ((C i d).1 - (C i c).1) < 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := hs
  filter_upwards [H.pos a c ha, H.neg b c hb, H.pos b d hc, H.neg a d hd,
    H.tilt a b hab zero_lt_one, H.colTilt c d hcd zero_lt_one] with i h₁ h₂ h₃ h₄ hu hv
  rw [one_mul] at hu hv
  have hm := mul_lt_mul' hu.le hv (abs_nonneg _) ((abs_nonneg _).trans_lt hu)
  rw [← abs_mul, ← abs_mul] at hm
  by_contra! hn
  rw [abs_of_nonneg hn] at hm
  unfold dsq at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄, neg_le_abs
    (((R i b).2 - (R i a).2) * ((C i d).2 - (C i c).2)), hm]

private lemma commonSign {x y t : ℝ} (hx : x*t < 0) (hy : y*t < 0) : 0 < x*y := by
  rcases mul_neg_iff.mp hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases mul_neg_iff.mp hy with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact mul_pos h₁ h₃
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg h₁ h₃

private lemma sameCut (H : RawChart l R C) {a b p q : Pt} {z : ℝ}
    (ha : a.1 < z) (hb : z < b.1) (hp : p.1 < z) (hq : z < q.1) :
    ∀ᶠ i in l, 0 < ((R i b).1 - (R i a).1) * ((R i q).1 - (R i p).1) := by
  obtain ⟨t, ht, hs, hs'⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((cutSigns ha hb).and (cutSigns hp hq))).exists
  have hcd : (cut z (-t)).1 < (cut z t).1 := neg_lt_self ht
  filter_upwards [H.checkProd (ha.trans hb) hcd hs, H.checkProd (hp.trans hq) hcd hs']
    with i hi hj
  exact commonSign hi hj

lemma order (H : RawChart l R C) : CalOrder l (orient R) := by
  intro a b hab
  obtain ⟨z, ha, hb⟩ := exists_between hab
  let p : Pt := (min z 0 - 1, 0)
  let q : Pt := (max z 1 + 1, 0)
  have hp : p.1 < z := by dsimp [p]; linarith [min_le_left z (0:ℝ)]
  have hq : z < q.1 := by dsimp [q]; linarith [le_max_left z (1:ℝ)]
  have hp' : p.1 < 1/2 := by dsimp [p]; linarith [min_le_right z (0:ℝ)]
  have hq' : 1/2 < q.1 := by dsimp [q]; linarith [le_max_right z (1:ℝ)]
  filter_upwards [H.row0, H.sameCut ha hb hp hq,
    H.sameCut (a := (0,0)) (b := (1,0)) (by norm_num) (by norm_num) hp' hq']
    with i hz h₁ h₂
  rw [hz, sub_zero] at h₂
  have h := commonSign (t := -((R i q).1 - (R i p).1))
    (x := (R i b).1 - (R i a).1) (y := (R i (1,0)).1)
    (by rw [mul_neg]; exact neg_lt_zero.mpr h₁)
    (by rw [mul_neg]; exact neg_lt_zero.mpr h₂)
  unfold orient
  rwa [← sub_pos, ← sub_mul]

lemma sign (H : RawChart l R C) :
    ∀ᶠ i in l, (R i (1,0)).1 * (C i (1,0)).1 < 0 := by
  let c : Pt := (-1,1/2)
  let d : Pt := (1,-1/2)
  have hcd : c.1 < d.1 := by norm_num [c,d]
  have hs : checkSigns (0,0) (1,0) c d := by norm_num [checkSigns,c,d]
  filter_upwards [H.row0, H.checkProd (by norm_num) hcd hs, H.swap.order c d hcd]
    with i hz hi hj
  rw [hz, sub_zero] at hi
  dsimp [orient, turn] at hj
  rw [← sub_pos, ← sub_mul, mul_comm] at hj
  have h := commonSign hi (y := -(C i (1,0)).1) (by rw [neg_mul]; exact neg_lt_zero.mpr hj)
  rwa [mul_neg, neg_pos] at h

end CrossArcs.RawChart

end

-- OrdersProbes
noncomputable section
open Filter Topology
namespace CrossArcs.RawChart

def CycleSigns (a b c d e f : Pt) : Prop :=
  0 < a.2 + e.2 + a.1*e.1 ∧ 0 < b.2 + f.2 + b.1*f.1 ∧
  0 < c.2 + d.2 + c.1*d.1 ∧ a.2 + f.2 + a.1*f.1 < 0 ∧
  b.2 + d.2 + b.1*d.1 < 0 ∧ c.2 + e.2 + c.1*e.1 < 0

private lemma cycleHeights (x y z p q r : ℝ)
    (h : (y-x)*(r-q) > (z-y)*(q-p)) :
    ∃ a b c d e f : ℝ, CycleSigns (x,a) (y,b) (z,c) (p,d) (q,e) (r,f) := by
  let δ := ((y-x)*(r-q) - (z-y)*(q-p))/6
  let e := δ - x*q
  let f := -δ - x*r
  let b := δ - f - y*r
  let d := -δ - b - y*p
  let c := δ - d - z*p
  refine ⟨0,b,c,d,e,f,?_⟩
  dsimp [CycleSigns, c, d, b, f, e, δ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h]

/-- Shifting the probes inward for the longer ratio and outward for the shorter
one changes the determinant linearly. Choose a displacement preserving its sign. -/
lemma cycleProbes (a b c d e f : Pt)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hde : d.1 < e.1) (hef : e.1 < f.1)
    (h : (b.1-a.1)*(f.1-e.1) > (c.1-b.1)*(e.1-d.1)) :
    ∃ A B C D E F : Pt,
      a.1 < A.1 ∧ A.1 < B.1 ∧ B.1 < b.1 ∧ c.1 < C.1 ∧ D.1 < d.1 ∧
      e.1 < E.1 ∧ E.1 < F.1 ∧ F.1 < f.1 ∧ CycleSigns A B C D E F := by
  let gap := (b.1-a.1)*(f.1-e.1) - (c.1-b.1)*(e.1-d.1)
  let span := 2 * (c.1 - a.1 + (f.1 - d.1))
  have hp : 0 < span := by unfold span; linarith
  have hg : 0 < gap := sub_pos.mpr h
  obtain ⟨t, ht, hmin⟩ := exists_between
    (lt_min (half_pos (sub_pos.mpr hab))
      (lt_min (half_pos (sub_pos.mpr hef)) (div_pos hg hp)))
  simp only [lt_min_iff] at hmin
  obtain ⟨ht₁, ht₂, ht₃⟩ := hmin
  have hg' := (lt_div_iff₀ hp).mp ht₃
  dsimp [span,gap] at hg'
  obtain ⟨u,v,w,x,y,z,hs⟩ := cycleHeights (a.1+t) (b.1-t) (c.1+t)
    (d.1-t) (e.1+t) (f.1-t) (by linarith only [hg'])
  refine ⟨(_,u), (_,v), (_,w), (_,x), (_,y), (_,z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
    <;> dsimp <;> linarith only [ht, ht₁, ht₂]

lemma cycleRectangle (a b c d e f : Pt)
    (ha : 1 < dsq a e) (hb : 1 < dsq b f) (hc : 1 < dsq c d)
    (hd : dsq a f ≤ 1) (he : dsq b d ≤ 1) (hf : dsq c e ≤ 1) :
    (b.1-a.1)*(f.1-e.1) + (b.2-a.2)*(f.2-e.2) <
      (c.1-b.1)*(e.1-d.1) + (c.2-b.2)*(e.2-d.2) := by
  unfold dsq at *
  linarith only [ha,hb,hc,hd,he,hf]

private lemma cycleError {x X y Y δ : ℝ} (hx : |X| < δ*|x|) (hy : |Y| < 1*|y|) :
    |X*Y| ≤ δ*|x*y| := by
  rw [one_mul] at hy
  rw [abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) ((abs_nonneg _).trans hx.le)

private lemma cycleNeg {x y s t : ℝ} (hx : 0 < x*s) (hy : 0 < y*t) (hst : s*t < 0) :
    x*y < 0 := by
  have hh : 0 < (x*y)*(s*t) := by linarith only [mul_pos hx hy]
  exact neg_of_mul_pos_left hh hst.le

private lemma cycleEstimate {X Y x y k δ : ℝ} (hk : k < 1) (hδ : δ = (1-k)/2)
    (hX : X < 0) (hY : Y < 0) (hx : |x| ≤ δ * |X|) (hy : |y| ≤ δ * |Y|)
    (h : X + x < Y + y) : X ≤ k * Y := by
  rw [abs_of_neg hX] at hx
  rw [abs_of_neg hY] at hy
  have h₁ : (1+δ) * X < (1-δ) * Y := by
    linarith only [h, (abs_le.mp hx).1, (abs_le.mp hy).2]
  have h₂ : (1+δ)*k ≤ 1-δ := by rw [hδ]; linarith only [sq_nonneg (1-k)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+δ by linarith)
  rw [← mul_assoc]
  exact h₁.le.trans (mul_le_mul_of_nonpos_right h₂ hY.le)

/-- From the two rectangle differences to a relative comparison, including
the reversal of orientation between the two parts. -/
lemma cycleOriented {x y z w X Y Z W s t k δ : ℝ} (hk : k < 1) (hδ : δ = (1-k)/2)
    (hst : s*t < 0) (hx : 0 < x*s) (hy : 0 < y*s) (hz : 0 < z*t) (hw : 0 < w*t)
    (hX : |X| < δ*|x|) (hY : |Y| < δ*|y|) (hZ : |Z| < 1*|z|) (hW : |W| < 1*|w|)
    (h : x*w + X*W < y*z + Y*Z) :
    k * ((y*s)*(z*t)) ≤ (x*s)*(w*t) := by
  have hh := cycleEstimate hk hδ (cycleNeg hx hw hst) (cycleNeg hy hz hst)
    (cycleError hX hW) (cycleError hY hZ) h
  linarith only [mul_le_mul_of_nonpos_right hh hst.le]

end CrossArcs.RawChart

end

-- Orders
noncomputable section
open Filter Topology
namespace CrossArcs.RawChart

variable {ι : Type} {l : Filter ι} {R C : ι → Pt → Pt}

private lemma orientGap (H : RawChart l R C) {a b : Pt} (hab : a.1 < b.1) :
    ∀ᶠ i in l, 0 < ((R i b).1 - (R i a).1) * (R i (1,0)).1 := by
  filter_upwards [H.order a b hab] with i hi
  rw [sub_mul, sub_pos]
  exact hi

private lemma cycleCompare (H : RawChart l R C) (a b c d e f : Pt)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hde : d.1 < e.1) (hef : e.1 < f.1)
    (h : CycleSigns a b c d e f) (k : ℝ) (hk : k < 1) :
    ∀ᶠ i in l, k * ((orient R i c - orient R i b) * (orient C i e - orient C i d)) ≤
      (orient R i b - orient R i a) * (orient C i f - orient C i e) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hδ := half_pos (sub_pos.mpr hk)
  filter_upwards [H.pos a e h₁, H.pos b f h₂, H.pos c d h₃,
    H.neg a f h₄, H.neg b d h₅, H.neg c e h₆, H.sign,
    H.orientGap hab, H.orientGap hbc, H.swap.orientGap hde, H.swap.orientGap hef,
    H.tilt a b hab hδ, H.tilt b c hbc hδ, H.colTilt d e hde zero_lt_one,
    H.colTilt e f hef zero_lt_one] with i ha hb hc hd he hf hs hx hy hz hw hX hY hZ hW
  dsimp [orient]
  rw [← sub_mul, ← sub_mul, ← sub_mul, ← sub_mul]
  exact cycleOriented hk rfl hs hx hy hz hw hX hY hZ hW
    (cycleRectangle _ _ _ _ _ _ ha hb hc hd he hf)

/-- Nested probe intervals transfer the six-cycle inequality to the original labels. -/
lemma compare (H : RawChart l R C) : CalCompare l (orient R) (orient C) := by
  intro a b c d e f hab hbc hde hef h k hk hk'
  obtain ⟨A,B,P,D,E,F,ha,hAB,hb,hc,hd,he,hEF,hf,hs⟩ :=
    cycleProbes a b c d e f hab hbc hde hef h
  have hBP := hb.trans (hbc.trans hc)
  have hDE := hd.trans (hde.trans he)
  have ho : CalOrder l (orient C) := H.swap.order
  filter_upwards [H.cycleCompare A B P D E F hAB hBP hDE hEF hs k hk',
    H.order a A ha, H.order A B hAB, H.order B b hb, H.order b c hbc, H.order c P hc,
    ho D d hd, ho d e hde, ho e E he, ho E F hEF, ho F f hf]
    with i hi ia iAB ib ibc ic id' ide ie iEF iF
  refine (mul_le_mul_of_nonneg_left ?_ hk.le).trans (hi.trans ?_)
  · exact mul_le_mul (sub_le_sub ic.le ib.le) (sub_le_sub ie.le id'.le)
      (sub_nonneg.mpr ide.le) (sub_nonneg.mpr (ib.trans (ibc.trans ic)).le)
  · exact mul_le_mul (sub_le_sub ib.le ia.le) (sub_le_sub iF.le ie.le)
      (sub_nonneg.mpr iEF.le) (sub_nonneg.mpr (ia.trans (iAB.trans ib)).le)

private lemma rational [l.NeBot] (H : RawChart l R C) (x : ℚ) (h : ℝ) :
    Tendsto (fun i => (R i (x,h)).1 / (R i (1,0)).1) l (𝓝 (x:ℝ)) := by
  have ho : CalOrder l (orient C) := H.swap.order
  have hc : CalCompare l (orient C) (orient R) := H.swap.compare
  apply (calibrate H.order ho H.compare hc x h).congr'
  filter_upwards [H.row0, H.sign] with i hz hi
  have hn : (R i (1,0)).1 ≠ 0 := left_ne_zero_of_mul hi.ne
  dsimp [orient]
  rw [hz, zero_mul, sub_zero, sub_zero, mul_div_mul_right _ _ hn]

/-- The two calibrations reverse their relative orientation. -/
theorem calibration [l.NeBot] (H : RawChart l R C) :
    (∀ᶠ i in l, (R i (1,0)).1 * (C i (1,0)).1 < 0) ∧
    (∀ (x : ℚ) (h : ℝ), Tendsto (fun i => (R i (x,h)).1 / (R i (1,0)).1) l (𝓝 (x:ℝ))) ∧
    (∀ (x : ℚ) (h : ℝ), Tendsto (fun i => (C i (x,h)).1 / (C i (1,0)).1) l (𝓝 (x:ℝ))) :=
  ⟨H.sign, H.rational, H.swap.rational⟩

end CrossArcs.RawChart

end

-- Inverse
noncomputable section
open Filter Topology
namespace CrossArcs

variable {ι : Type}

private lemma invUnitRatio (l : Ultrafilter ι) (s f : ι → ℝ)
    (hs : ∀ᶠ i in (l : Filter ι), 0 < s i)
    (hf : ∀ᶠ i in (l : Filter ι), 0 ≤ f i ∧ f i ≤ s i) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun i => f i / s i) (l : Filter ι) (𝓝 r) := by
  have he : Set.Icc (0:ℝ) 1 ∈ l.map (fun i => f i / s i) := by
    change ∀ᶠ i in (l : Filter ι), f i / s i ∈ Set.Icc (0:ℝ) 1
    filter_upwards [hs, hf] with i hi hi'
    exact ⟨div_nonneg hi'.1 hi.le, (div_le_iff₀ hi).mpr (by simpa only [one_mul] using hi'.2)⟩
  obtain ⟨r, hr, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  exact ⟨r, hr.1, ht⟩

private lemma invScales (l : Ultrafilter ι) (x y : ι → ℝ)
    (hm : ∀ᶠ i in (l : Filter ι), 0 < x i * y i)
    (hx : Tendsto x (l : Filter ι) (𝓝 0)) (hy : Tendsto y (l : Filter ι) (𝓝 0)) :
    ∃ h k d : ℝ, 0 ≤ h ∧ 0 ≤ k ∧ h+k = 1 ∧ Scales (l : Filter ι) x y h k d := by
  let s := fun i => size (x i) (y i)
  have hs : ∀ᶠ i in (l : Filter ι), 0 < s i := hm.mono fun _ hi => size_pos hi
  obtain ⟨h, hh, hxx⟩ := invUnitRatio l s (fun i => x i ^ 2) hs
    (Eventually.of_forall fun i => ⟨sq_nonneg _, le_add_of_nonneg_right (sq_nonneg _)⟩)
  obtain ⟨k, hk, hyy⟩ := invUnitRatio l s (fun i => y i ^ 2) hs
    (Eventually.of_forall fun i => ⟨sq_nonneg _, le_add_of_nonneg_left (sq_nonneg _)⟩)
  obtain ⟨d, _, hxy⟩ := invUnitRatio l s (fun i => x i * y i) hs (by
    filter_upwards [hm] with i hi
    refine ⟨hi.le, ?_⟩
    dsimp [s, size]
    linarith only [sq_nonneg (x i - y i), hi])
  refine ⟨h,k,d,hh,hk,?_,⟨hm,hx,hy,hxx,hyy,hxy⟩⟩
  apply tendsto_nhds_unique (hxx.add hyy)
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with i hi
  rw [← add_div]
  exact (div_self hi.ne').symm

private def invRoot (x : ℝ) := Real.sqrt (1 - x^2)
private def invH (x : ℝ) := x / invRoot x
private def invA (r : Pt) := r.2 - 1 + 1 / rad (invH r.1)
private def invB (c : Pt) := 1 / rad (invH c.1) - c.2

/-- Local inversion of the horizontal chart. -/
private lemma invHorizontal {x : ℝ} (hx : x^2 < 1) : horizontal (invH x) = x := by
  have hz : 0 < invRoot x := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have hz₂ : invRoot x ^ 2 = 1 - x^2 := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  have hr : (rad (invH x) * invRoot x)^2 = 1 := by
    rw [mul_pow, rad_sq, add_mul, one_mul]
    unfold invH
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hz 2).ne', hz₂, sub_add_cancel]
  have he : rad (invH x) * invRoot x = 1 := by
    nlinarith only [hr, mul_pos (rad_pos (invH x)) hz]
  change x / invRoot x / rad (invH x) = x
  rw [div_div, mul_comm, he, div_one]

private lemma invWeighted {r c : Pt} {w : ℝ} (hr : r.1^2 < 1) (hc : c.1^2 < 1)
    (hreg : Regular (invH r.1) (invH c.1) (invA r) (invB c))
    (h : w * (1 - dsq r c) ≤ 0) :
    w * E (invH r.1) (invH c.1) (invA r) (invB c) ≤ 0 := by
  have he : capRow (invH r.1) (invA r) = r := by
    refine Prod.ext (invHorizontal hr) ?_
    dsimp [capRow, invA]
    ring
  have hf : capCol (invH c.1) (invB c) = c := by
    refine Prod.ext (invHorizontal hc) ?_
    dsimp [capCol, invB]
    ring
  have hs := cap_sign hreg
  rw [he,hf] at hs
  by_contra! hn
  rcases mul_pos_iff.mp hn with ⟨hw, hu⟩ | ⟨hw, hu⟩
  · exact h.not_gt (mul_pos hw (sub_pos.mpr (hs.1.mpr hu)))
  · exact h.not_gt (mul_pos_of_neg_of_neg hw (sub_neg.mpr (hs.2.mpr hu)))

variable {L : Filter ι} {x s : ι → ℝ} {p : ℝ}

private lemma invRootLim (hx : Tendsto x L (𝓝 0)) :
    Tendsto (fun i => invRoot (x i)) L (𝓝 1) := by
  simpa [invRoot] using ((tendsto_const_nhds (x := (1:ℝ))).sub (hx.pow 2)).sqrt

private lemma invHLim (hx : Tendsto x L (𝓝 0)) :
    Tendsto (fun i => invH (x i)) L (𝓝 0) := by
  simpa only [zero_div] using! hx.div (invRootLim hx) one_ne_zero

private lemma invRatioLim (hx : Tendsto x L (𝓝 0))
    (hp : Tendsto (fun i => x i / s i) L (𝓝 p)) :
    Tendsto (fun i => invH (x i) / s i) L (𝓝 p) := by
  have h := hp.div (invRootLim hx) one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun i => div_right_comm (x i) (s i) (invRoot (x i)))

private lemma invRecipLim (hx : Tendsto x L (𝓝 0)) :
    Tendsto (fun i => 1 / rad (invH (x i))) L (𝓝 1) := by
  simpa only [div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div
    (rad_lim (invHLim hx)) one_ne_zero

/-- Convert a calibrated inverse chart to normalized affine residuals plus the
curvature profile. The signed scales have positive product. -/
theorem inverse_data (l : Ultrafilter ι) (R C : ι → Pt → Pt)
    (H : RawChart (l : Filter ι) R C)
    (hneg : ∀ᶠ i in (l : Filter ι), (R i (1,0)).1 * (C i (1,0)).1 < 0)
    (hR : ∀ j, Tendsto (fun i => (R i (p₀ j,a₀ j)).1 / (R i (1,0)).1)
      (l : Filter ι) (𝓝 (p₀ j)))
    (hC : ∀ j, Tendsto (fun i => (C i (q₀ j,b₀ j)).1 / (C i (1,0)).1)
      (l : Filter ι) (𝓝 (q₀ j)))
    (hinv : ∀ e, ∀ᶠ i in (l : Filter ι), wt e *
      (1 - dsq (R i (p₀ (er e),a₀ (er e))) (C i (q₀ (ec e),b₀ (ec e)))) ≤ 0) :
    ∃ (p a q b : ι → Fin 9 → ℝ) (t : ι → ℝ) (g : ι → Fin 27 → ℝ) (h k d : ℝ),
      0 ≤ h ∧ 0 ≤ k ∧ h+k=1 ∧
      (∀ j, Tendsto (fun i => p i j) (l : Filter ι) (𝓝 (p₀ j))) ∧
      (∀ j, Tendsto (fun i => q i j) (l : Filter ι) (𝓝 (-q₀ j))) ∧
      (∀ᶠ i in (l : Filter ι), 0 < t i) ∧ Tendsto t (l : Filter ι) (𝓝 0) ∧
      (∀ e, Tendsto (fun i => g i e) (l : Filter ι)
        (𝓝 (profile h k d (p₀ (er e)) (-q₀ (ec e))))) ∧
      ∀ e, ∀ᶠ i in (l : Filter ι), wt e *
        (a i (er e) + b i (ec e) + p i (er e)*q i (ec e) + t i * g i e) ≤ 0 := by
  let x := fun i => (R i (1,0)).1
  let y := fun i => -(C i (1,0)).1
  have hxy : ∀ᶠ i in (l : Filter ι), 0 < x i * y i := by
    filter_upwards [hneg] with i hi
    dsimp [x,y]
    rwa [mul_neg, neg_pos]
  have hy : Tendsto y (l : Filter ι) (𝓝 0) := by
    simpa only [neg_zero] using (H.col (1,0)).fst_nhds.neg
  obtain ⟨h,k,d,hh,hk,h₁,hs⟩ := invScales l x y hxy (H.row (1,0)).fst_nhds hy
  let r := fun i j => R i (p₀ j,a₀ j)
  let c := fun i j => C i (q₀ j,b₀ j)
  let u := fun i j => invH (r i j).1
  let v := fun i j => invH (c i j).1
  let A := fun i j => invA (r i j)
  let B := fun i j => invB (c i j)
  have hr (j) := (H.row (p₀ j,a₀ j)).fst_nhds
  have hc (j) := (H.col (q₀ j,b₀ j)).fst_nhds
  have hu (j) : Tendsto (fun i => u i j) (l : Filter ι) (𝓝 0) := invHLim (hr j)
  have hv (j) : Tendsto (fun i => v i j) (l : Filter ι) (𝓝 0) := invHLim (hc j)
  have ha (j) : Tendsto (fun i => A i j) (l : Filter ι) (𝓝 0) := by
    simpa only [sub_add_cancel] using!
      (((H.row (p₀ j,a₀ j)).snd_nhds.sub_const 1).add (invRecipLim (hr j)))
  have hb (j) : Tendsto (fun i => B i j) (l : Filter ι) (𝓝 0) := by
    simpa only [sub_self] using! ((invRecipLim (hc j)).sub (H.col (q₀ j,b₀ j)).snd_nhds)
  have hp (j) : Tendsto (fun i => u i j / x i) (l : Filter ι) (𝓝 (p₀ j)) :=
    invRatioLim (hr j) (hR j)
  have hq (j) : Tendsto (fun i => v i j / y i) (l : Filter ι) (𝓝 (-q₀ j)) := by
    apply invRatioLim (hc j)
    simpa only [y, div_neg] using (hC j).neg
  refine ⟨fun i j => stretch (A i j) * u i j / x i, fun i j => bump (A i j) / (x i*y i),
    fun i j => v i j / y i, fun i j => -bump (-B i j) / (x i*y i),
    fun i => amp (x i) (y i),
    fun i e => correction (x i) (y i) (u i (er e)) (v i (ec e)) (A i (er e)),
    h,k,d,hh,hk,h₁,?_,hq,hxy.mono (fun _ hi => amp_pos hi),hs.amp_lim,?_,?_⟩
  · intro j
    have ht := (stretch_lim (ha j)).mul (hp j)
    rw [one_mul] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (mul_div_assoc _ _ _).symm)
  · intro e
    exact correction_lim hs (hu (er e)) (hv (ec e)) (ha (er e)) (hp (er e)) (hq (ec e))
  · intro e
    have hreg := suff_regular (hu (er e)) (hv (ec e)) (ha (er e)) (hb (ec e))
    filter_upwards [hxy, hreg, hinv e,
      ((hr (er e)).pow 2).eventually_lt_const (show (0:ℝ)^2 < 1 by norm_num),
      ((hc (ec e)).pow 2).eventually_lt_const (show (0:ℝ)^2 < 1 by norm_num)]
      with i hi hj he hri hci
    rw [← E_scaled hi, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (invWeighted hri hci hj he) hi.le

end CrossArcs

end

-- ObstructionNorm
noncomputable section
open Filter Topology
namespace CrossArcs.Obstruction

variable {ι : Type}

/-- An ultrafilter limit exists for any eventually bounded normalized real quantity. -/
private theorem ratio_limit (l : Ultrafilter ι) (f s : ι → ℝ)
    (hs : ∀ᶠ i in (l : Filter ι), 0 < s i) (hf : ∀ᶠ i in (l : Filter ι), |f i| ≤ s i) :
    ∃ y : ℝ, Tendsto (fun i => f i / s i) (l : Filter ι) (𝓝 y) := by
  have hb : Set.Icc (-1 : ℝ) 1 ∈ l.map (fun i => f i / s i) := by
    change ∀ᶠ i in (l : Filter ι), f i / s i ∈ Set.Icc (-1 : ℝ) 1
    filter_upwards [hs, hf] with i hi hfi
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hi, div_le_iff₀ hi, one_mul]
    exact hfi
  obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
  exact ⟨y, hy⟩

private theorem all_zero (w z G : Fin 27 → ℝ) (τ : ℝ)
    (hw : ∀ e, w e ≠ 0) (hz : ∑ e, w e * z e = 0)
    (hG : 0 < ∑ e, w e * G e) (hτ : 0 ≤ τ)
    (hi : ∀ e, w e * (z e + τ * G e) ≤ 0) :
    τ = 0 ∧ ∀ e, z e = 0 := by
  have hsum : 0 + τ * (∑ e, w e * G e) ≤ 0 := by
    conv_lhs => lhs; rw [← hz]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro e _
    rw [mul_left_comm τ, ← mul_add]
    exact hi e
  have ht : τ = 0 := by
    rw [zero_add] at hsum
    exact hτ.eq_or_lt.elim Eq.symm fun h => (hsum.not_gt (mul_pos h hG)).elim
  have hu : ∀ e, w e * z e ≤ 0 := by
    simpa [ht] using hi
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => hu e)).mp hz
  exact ⟨ht, fun e => (mul_eq_zero.mp (he e (Finset.mem_univ e))).resolve_left (hw e)⟩

/-- The sum of the absolute values is used so that vanishing of *all* normalized
errors is incompatible with the normalization itself. -/
theorem normalized (l : Ultrafilter ι) (w : Fin 27 → ℝ)
    (L : ι → Fin 27 → ℝ) (t : ι → ℝ) (g : ι → Fin 27 → ℝ) (G : Fin 27 → ℝ)
    (hw : ∀ e, w e ≠ 0)
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i) (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (hL : ∀ e, Tendsto (fun i => L i e) (l : Filter ι) (𝓝 0))
    (hg : ∀ e, Tendsto (fun i => g i e) (l : Filter ι) (𝓝 (G e)))
    (hG : 0 < ∑ e, w e * G e)
    (hineq : ∀ e, ∀ᶠ i in (l : Filter ι), w e * (L i e + t i * g i e) ≤ 0)
    (hP : ∀ (s : ι → ℝ) (z : Fin 27 → ℝ),
      (∀ᶠ i in (l : Filter ι), 0 < s i) → Tendsto s (l : Filter ι) (𝓝 0) →
      (∀ e, Tendsto (fun i => L i e / s i) (l : Filter ι) (𝓝 (z e))) →
      ∑ e, w e * z e = 0) : False := by
  let s := fun i => t i + ∑ e, |L i e|
  have hsum : ∀ i, 0 ≤ ∑ e, |L i e| := fun i => Finset.sum_nonneg fun e _ => abs_nonneg _
  have hs : ∀ᶠ i in (l : Filter ι), 0 < s i :=
    ht.mono fun i h => add_pos_of_pos_of_nonneg h (hsum i)
  have hs0 : Tendsto s (l : Filter ι) (𝓝 0) := by
    have ha := tendsto_finsetSum Finset.univ (fun e _ => (hL e).abs)
    simpa [s] using ht0.add ha
  obtain ⟨τ, hτ⟩ := ratio_limit l t s hs (by
    filter_upwards [ht] with i hi
    rw [abs_of_pos hi]
    exact le_add_of_nonneg_right (hsum i))
  have hnτ : 0 ≤ τ :=
    ge_of_tendsto hτ (by
      filter_upwards [ht, hs] with i h₁ h₂
      exact (div_pos h₁ h₂).le)
  have hex (e : Fin 27) : ∃ x, Tendsto (fun i => L i e / s i) (l : Filter ι) (𝓝 x) := by
    apply ratio_limit l _ _ hs
    filter_upwards [ht] with i hi
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (L i j))
      (Finset.mem_univ e)).trans (le_add_of_nonneg_left hi.le)
  choose z hz using hex
  have hwz := hP s z hs hs0 hz
  have hi (e : Fin 27) : w e * (z e + τ * G e) ≤ 0 := by
    apply le_of_tendsto ((hz e).add (hτ.mul (hg e)) |>.const_mul (w e))
    filter_upwards [hs, hineq e] with i hsi he
    change w e * (L i e / s i + t i / s i * g i e) ≤ 0
    rw [div_mul_eq_mul_div, ← add_div, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg he hsi.le
  obtain ⟨htz, hzz⟩ := all_zero w z G τ hw hwz hG hnτ hi
  have hu : τ + (∑ e, |z e|) = 1 := by
    have ha := tendsto_finsetSum Finset.univ (fun e _ => (hz e).abs)
    apply tendsto_nhds_unique (hτ.add ha)
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [hs] with i hi
    change 1 = t i / s i + ∑ e, |L i e / s i|
    simp only [abs_div, abs_of_pos hi]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← add_mul, ← div_eq_mul_inv]
    exact (div_self hi.ne').symm
  simp [htz, hzz] at hu

end CrossArcs.Obstruction

end

-- Moments
noncomputable section
namespace CrossArcs

theorem sum27 (f : Fin 27 → ℝ) : (∑ e, f e) =
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (
    f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (
    f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (
    f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26)))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem weight_heights (a b : Fin 9 → ℝ) :
    ∑ e, wt e * (a (er e) + b (ec e)) = 0 := by
  rw [sum27]
  simp only [wt, er, ec, Matrix.cons_val]
  ring

namespace Moments

def moment (r s : ℕ) : ℝ :=
  ∑ e, wt e * (p₀ (er e) ^ r * (-q₀ (ec e)) ^ s)

theorem m42 : moment 4 2 < 0 := by
  rw [moment, sum27]
  simp only [wt, er, ec, p₀, q₀, Matrix.cons_val]
  norm_num

theorem m24 : moment 2 4 < 0 := by
  rw [moment, sum27]
  simp only [wt, er, ec, p₀, q₀, Matrix.cons_val]
  norm_num

theorem m33 : moment 3 3 = 0 := by
  rw [moment, sum27]
  simp only [wt, er, ec, p₀, q₀, Matrix.cons_val]
  norm_num

theorem decompose (h k d : ℝ) :
    (∑ e, wt e * (-(3/16) * (h * p₀ (er e)^4 * (-q₀ (ec e))^2 +
      k * p₀ (er e)^2 * (-q₀ (ec e))^4) + d/4 * p₀ (er e)^3 * (-q₀ (ec e))^3)) =
    -(3/16) * (h * moment 4 2 + k * moment 2 4) + d/4 * moment 3 3 := by
  unfold moment
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

end Moments

theorem weight_moments (h k d : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) (hs : h + k = 1) :
    0 < ∑ e, wt e * (-(3/16) * (h * p₀ (er e)^4 * (-q₀ (ec e))^2 +
      k * p₀ (er e)^2 * (-q₀ (ec e))^4) + d/4 * p₀ (er e)^3 * (-q₀ (ec e))^3) := by
  rw [Moments.decompose, Moments.m33, mul_zero, add_zero]
  apply mul_pos_of_neg_of_neg (by norm_num)
  rcases hh.eq_or_lt with he | ht
  · rw [← he, zero_add] at hs
    rw [← he, hs, zero_mul, zero_add, one_mul]
    exact Moments.m24
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht Moments.m42)
      (mul_nonpos_of_nonneg_of_nonpos hk Moments.m24.le)

end CrossArcs

end

-- ObstructionEdges
noncomputable section
open Filter Topology
namespace CrossArcs.Obstruction

variable {ι : Type} {l : Filter ι}

def score (p a q b : Fin 9 → ℝ) (e : Fin 27) :=
  a (er e) + b (ec e) + p (er e) * q (ec e)

private theorem height_identity (e : Fin 27) :
    p₀ (er e) * (-q₀ (ec e)) = a₀ (er e) + b₀ (ec e) := by
  calc
    _ = a₀ (er e) + b₀ (ec e) -
        (a₀ (er e) + b₀ (ec e) + p₀ (er e) * q₀ (ec e)) := by ring
    _ = _ := by rw [template_zero, sub_zero]

private theorem signed_limit (f : ι → Fin 27 → ℝ)
    (h : Tendsto (fun i => ∑ e, f i e) l (𝓝 0)) (hn : ∀ e, ∀ᶠ i in l, f i e ≤ 0)
    (e : Fin 27) : Tendsto (fun i => f i e) l (𝓝 0) := by
  refine h.squeeze' tendsto_const_nhds ?_ (hn e)
  filter_upwards [eventually_all.mpr hn] with i hi
  have hneg := Finset.single_le_sum (f := fun j => -f i j)
    (fun j _ => neg_nonneg.mpr (hi j)) (Finset.mem_univ e)
  rwa [Finset.sum_neg_distrib, neg_le_neg_iff] at hneg

theorem edge_limits (p a q b : ι → Fin 9 → ℝ) (t : ι → ℝ)
    (g : ι → Fin 27 → ℝ) (G : Fin 27 → ℝ)
    (hp : ∀ j, Tendsto (fun i => p i j) l (𝓝 (p₀ j)))
    (hq : ∀ j, Tendsto (fun i => q i j) l (𝓝 (-q₀ j)))
    (ht0 : Tendsto t l (𝓝 0))
    (hg : ∀ e, Tendsto (fun i => g i e) l (𝓝 (G e)))
    (hineq : ∀ e, ∀ᶠ i in l, wt e * (score (p i) (a i) (q i) (b i) e + t i * g i e) ≤ 0) :
    ∀ e, Tendsto (fun i => score (p i) (a i) (q i) (b i) e) l (𝓝 0) := by
  let f := fun i e => wt e * (score (p i) (a i) (q i) (b i) e + t i * g i e)
  have hraw (e : Fin 27) : Tendsto
      (fun i => wt e * (p i (er e) * q i (ec e) + t i * g i e)) l
      (𝓝 (wt e * (a₀ (er e) + b₀ (ec e)))) := by
    have h := (((hp (er e)).mul (hq (ec e))).add (ht0.mul (hg e))).const_mul (wt e)
    rw [zero_mul, add_zero, height_identity] at h
    exact h
  have hsum : Tendsto (fun i => ∑ e, f i e) l (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun e _ => hraw e)
    rw [weight_heights] at h
    refine Tendsto.congr' ?_ h
    refine Eventually.of_forall fun i => ?_
    calc
      _ = (∑ e, wt e * (a i (er e) + b i (ec e))) +
          (∑ e, wt e * (p i (er e) * q i (ec e) + t i * g i e)) := by
        rw [weight_heights, zero_add]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        unfold f score
        ring
  intro e
  have hl := ((signed_limit f hsum hineq e).div_const (wt e)).sub (ht0.mul (hg e))
  rw [zero_div, zero_mul, sub_zero] at hl
  refine Tendsto.congr' ?_ hl
  refine Eventually.of_forall fun i => ?_
  change wt e * (score (p i) (a i) (q i) (b i) e + t i * g i e) / wt e - t i * g i e = _
  rw [mul_div_cancel_left₀ _ (wt_ne e), add_sub_cancel_right]

/-- A spanning tree of the incidence graph propagates convergence from column zero. -/
private theorem connected (R C : Fin 9 → Prop) (hc : C 0)
    (h : ∀ e, R (er e) ↔ C (ec e)) : (∀ j, R j) ∧ (∀ j, C j) := by
  have r₀ : R 0 := (h 2).mpr hc
  have r₁ : R 1 := (h 1).mpr hc
  have r₂ : R 2 := (h 0).mpr hc
  have c₃ : C 3 := (h 10).mp r₀
  have c₄ : C 4 := (h 13).mp r₀
  have c₅ : C 5 := (h 15).mp r₁
  have c₆ : C 6 := (h 18).mp r₁
  have c₇ : C 7 := (h 21).mp r₂
  have c₈ : C 8 := (h 24).mp r₂
  have r₃ : R 3 := (h 19).mpr c₆
  have r₄ : R 4 := (h 12).mpr c₄
  have r₅ : R 5 := (h 11).mpr c₃
  have r₆ : R 6 := (h 16).mpr c₅
  have r₇ : R 7 := (h 9).mpr c₃
  have r₈ : R 8 := (h 14).mpr c₄
  have c₁ : C 1 := (h 3).mp r₃
  have c₂ : C 2 := (h 6).mp r₆
  exact ⟨all9 R ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈⟩, all9 C ⟨hc,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈⟩⟩

theorem height_limits (p a q b : ι → Fin 9 → ℝ)
    (hp : ∀ j, Tendsto (fun i => p i j) l (𝓝 (p₀ j)))
    (hq : ∀ j, Tendsto (fun i => q i j) l (𝓝 (-q₀ j)))
    (hL : ∀ e, Tendsto (fun i => score (p i) (a i) (q i) (b i) e) l (𝓝 0)) :
    (∀ j, Tendsto (fun i => a i j + b i 0) l (𝓝 (-a₀ j))) ∧
    (∀ j, Tendsto (fun i => b i j - b i 0) l (𝓝 (-b₀ j))) := by
  apply connected
  · simp only [sub_self, b₀, Matrix.cons_val, neg_zero]
    exact tendsto_const_nhds
  intro e
  have h : Tendsto (fun i => a i (er e) + b i 0 + (b i (ec e) - b i 0)) l
      (𝓝 (-a₀ (er e) + -b₀ (ec e))) := by
    have h' := (hL e).sub ((hp (er e)).mul (hq (ec e)))
    rw [height_identity, zero_sub, neg_add] at h'
    refine Tendsto.congr' ?_ h'
    refine Eventually.of_forall fun i => ?_
    change score (p i) (a i) (q i) (b i) e - p i (er e) * q i (ec e) = _
    unfold score
    ring
  constructor
  · intro hr
    have ht := h.sub hr
    rw [add_sub_cancel_left] at ht
    refine Tendsto.congr' ?_ ht
    exact Eventually.of_forall fun _ => add_sub_cancel_left _ _
  · intro hc
    have ht := h.sub hc
    rw [add_sub_cancel_right] at ht
    refine Tendsto.congr' ?_ ht
    exact Eventually.of_forall fun _ => add_sub_cancel_right _ _

end CrossArcs.Obstruction

end

-- PappusCore
noncomputable section
open Filter Topology
namespace CrossArcs.Pappus

/-- Point coordinates and coefficients of the corresponding incidence tests. -/
structure Board where
  p : Fin 9 → ℝ
  a : Fin 9 → ℝ
  q : Fin 9 → ℝ
  b : Fin 9 → ℝ

namespace Board
variable (d : Board)

def L (r j : Fin 9) := d.a r + d.b j + d.p r * d.q j

-- Base lines 0, 1 serve as coordinate axes.
def X (r : Fin 9) := d.L r 1
def Y (r : Fin 9) := d.L r 0
def U (r : Fin 9) := (d.X r)⁻¹
def V (r : Fin 9) := (d.Y r)⁻¹

def α (j : Fin 9) := (d.q j - d.q 0) / (d.q 1 - d.q 0)
def β (j : Fin 9) := 1 - d.α j
def γ (j : Fin 9) := d.b j - d.α j * d.b 1 - d.β j * d.b 0

theorem chart (r j : Fin 9) (hq : d.q 1 - d.q 0 ≠ 0) :
    d.L r j = d.α j * d.X r + d.β j * d.Y r + d.γ j := by
  unfold γ β α X Y L
  field_simp
  ring

/-- The line through the projections of i and k onto the two base lines. -/
def H (i k r : Fin 9) := 1 - d.X r * d.U i - d.Y r * d.V k

def joinValue (i k r j : Fin 9) (zr zi zi₀ zk zk₁ : ℝ) :=
  (zr - d.X r * d.U i * (zi - d.β j * zi₀) -
    d.Y r * d.V k * (zk - d.α j * zk₁)) / d.γ j

private theorem scaled_aux (x y u v α β γ s : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hg : γ ≠ 0) :
    (1 - x * u⁻¹ - y * v⁻¹) / s =
      ((α * x + β * y + γ) / s - x * u⁻¹ * ((α * u + γ) / s) -
        y * v⁻¹ * ((β * v + γ) / s)) / γ := by
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem scaled (i k r j : Fin 9) (s : ℝ) (hq : d.q 1 - d.q 0 ≠ 0)
    (hu : d.X i ≠ 0) (hv : d.Y k ≠ 0) (hg : d.γ j ≠ 0) :
    d.H i k r / s = d.joinValue i k r j (d.L r j / s) (d.L i j / s)
      (d.L i 0 / s) (d.L k j / s) (d.L k 1 / s) := by
  have hi : d.L i j / s - d.β j * (d.L i 0 / s) = (d.α j * d.X i + d.γ j) / s := by
    rw [d.chart i j hq]
    change (_ + d.β j * d.Y i + _) / s - _ * (d.Y i / s) = _
    ring
  have hk : d.L k j / s - d.α j * (d.L k 1 / s) = (d.β j * d.Y k + d.γ j) / s := by
    rw [d.chart k j hq]
    change (d.α j * d.X k + _ + _) / s - _ * (d.X k / s) = _
    ring
  unfold joinValue
  rw [hi, hk, d.chart r j hq]
  exact scaled_aux _ _ _ _ _ _ _ _ hu hv hg

end Board

variable {ι : Type} {l : Filter ι} {D : ι → Board} {d : Board}

structure Converges (D : ι → Board) (l : Filter ι) (d : Board) : Prop where
  hp : ∀ i, Tendsto (fun t => (D t).p i) l (𝓝 (d.p i))
  ha : ∀ i, Tendsto (fun t => (D t).a i) l (𝓝 (d.a i))
  hq : ∀ j, Tendsto (fun t => (D t).q j) l (𝓝 (d.q j))
  hb : ∀ j, Tendsto (fun t => (D t).b j) l (𝓝 (d.b j))

namespace Converges
variable (h : Converges D l d)
include h

theorem test (r j : Fin 9) : Tendsto (fun t => (D t).L r j) l (𝓝 (d.L r j)) :=
  ((h.ha r).add (h.hb j)).add ((h.hp r).mul (h.hq j))

theorem hu (r : Fin 9) (hr : d.X r ≠ 0) :
    Tendsto (fun t => (D t).U r) l (𝓝 (d.U r)) :=
  (h.test r 1).inv₀ hr

theorem hv (r : Fin 9) (hr : d.Y r ≠ 0) :
    Tendsto (fun t => (D t).V r) l (𝓝 (d.V r)) :=
  (h.test r 0).inv₀ hr

theorem join (i k r j : Fin 9) (s : ι → ℝ) {zr zi zi₀ zk zk₁ : ℝ}
    (hq : d.q 1 - d.q 0 ≠ 0) (hi : d.X i ≠ 0) (hk : d.Y k ≠ 0) (hg : d.γ j ≠ 0)
    (hrj : Tendsto (fun t => (D t).L r j / s t) l (𝓝 zr))
    (hij : Tendsto (fun t => (D t).L i j / s t) l (𝓝 zi))
    (hi₀ : Tendsto (fun t => (D t).L i 0 / s t) l (𝓝 zi₀))
    (hkj : Tendsto (fun t => (D t).L k j / s t) l (𝓝 zk))
    (hk₁ : Tendsto (fun t => (D t).L k 1 / s t) l (𝓝 zk₁)) :
    Tendsto (fun t => (D t).H i k r / s t) l (𝓝 (d.joinValue i k r j zr zi zi₀ zk zk₁)) := by
  have hδ : Tendsto (fun t => (D t).q 1 - (D t).q 0) l (𝓝 (d.q 1 - d.q 0)) :=
    (h.hq 1).sub (h.hq 0)
  have hα : Tendsto (fun t => (D t).α j) l (𝓝 (d.α j)) :=
    ((h.hq j).sub (h.hq 0)).div hδ hq
  have hβ : Tendsto (fun t => (D t).β j) l (𝓝 (d.β j)) :=
    tendsto_const_nhds.sub hα
  have hγ : Tendsto (fun t => (D t).γ j) l (𝓝 (d.γ j)) :=
    ((h.hb j).sub (hα.mul (h.hb 1))).sub (hβ.mul (h.hb 0))
  have h₁ := ((h.test r 1).mul (h.hu i hi)).mul (hij.sub (hβ.mul hi₀))
  have h₂ := ((h.test r 0).mul (h.hv k hk)).mul (hkj.sub (hα.mul hk₁))
  refine Tendsto.congr' ?_ (((hrj.sub h₁).sub h₂).div hγ hg)
  filter_upwards [hδ.eventually_ne hq, (h.test i 1).eventually_ne hi,
    (h.test k 0).eventually_ne hk, hγ.eventually_ne hg] with t ht hu hv hw
  exact ((D t).scaled i k r j (s t) ht hu hv hw).symm

end Converges

/-- Alternating determinant with third row (1,1,1). -/
def minor (a b c u v w : ℝ) := (a - b) * (v - w) - (b - c) * (u - v)

namespace Board
variable (d : Board)

/- The three cross intersections in homogeneous coordinates are the differences
of the vectors (V (i+3), U i, W i), for i=0,1,2. The coefficients F,G,K of
their common line are given by the cross product of two differences. -/
def W (i k : Fin 9) := d.U i * d.V k
def F := minor (d.U 0) (d.U 1) (d.U 2) (d.W 0 3) (d.W 1 4) (d.W 2 5)
def G := minor (d.W 0 3) (d.W 1 4) (d.W 2 5) (d.V 3) (d.V 4) (d.V 5)
def K := minor (d.V 3) (d.V 4) (d.V 5) (d.U 0) (d.U 1) (d.U 2)
def J (r : Fin 9) := d.F * d.X r + d.G * d.Y r + d.K

def orth (i k j m : Fin 9) : Prop :=
  d.F * (d.V k - d.V m) + d.G * (d.U i - d.U j) + d.K * (d.W i k - d.W j m) = 0

theorem orth01 : d.orth 0 3 1 4 := by
  unfold orth F G K minor
  ring

theorem orth12 : d.orth 1 4 2 5 := by
  unfold orth F G K minor
  ring

theorem orth02 : d.orth 0 3 2 5 := by
  unfold orth F G K minor
  ring

def pairValue (i j : Fin 9) (u v : ℝ) :=
  ((d.F + d.K * d.U i) * v - (d.F + d.K * d.U j) * u) / (d.U i - d.U j)

theorem pair (i k j m r : Fin 9) (s : ℝ) (ho : d.orth i k j m) (hne : d.U i - d.U j ≠ 0) :
    d.J r / s = d.pairValue i j (d.H i m r / s) (d.H j k r / s) := by
  unfold pairValue
  apply (eq_div_iff hne).mpr
  unfold orth W at ho
  calc
    _ = (d.F + d.K * d.U i) * (d.H j k r / s) -
        (d.F + d.K * d.U j) * (d.H i m r / s) +
        d.Y r / s * (d.F * (d.V k - d.V m) + d.G * (d.U i - d.U j) +
          d.K * (d.U i * d.V k - d.U j * d.V m)) := by
      unfold J H
      ring
    _ = _ := by rw [ho, mul_zero, add_zero]

/-- Taking the difference from the third line cancels the vertical coordinates. -/
def Δ (u v : ℝ) := u - (d.F + d.G) * v

def cyclicValue (x y z : ℝ) :=
  (d.p 7 - d.p 8) * x + (d.p 8 - d.p 6) * y + (d.p 6 - d.p 7) * z

theorem cyclic (s : ℝ) :
    d.cyclicValue (d.Δ (d.J 6 / s) (d.L 6 2 / s))
      (d.Δ (d.J 7 / s) (d.L 7 2 / s)) (d.Δ (d.J 8 / s) (d.L 8 2 / s)) = 0 := by
  unfold cyclicValue Δ J X Y L
  ring

end Board

structure Regular (d : Board) : Prop where
  hi₀ : d.X 0 ≠ 0
  hi₁ : d.X 1 ≠ 0
  hi₂ : d.X 2 ≠ 0
  hk₃ : d.Y 3 ≠ 0
  hk₄ : d.Y 4 ≠ 0
  hk₅ : d.Y 5 ≠ 0

private theorem tendsto_minor {a b c u v w : ι → ℝ} {A B C U V W : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) (hw : Tendsto w l (𝓝 W)) :
    Tendsto (fun t => minor (a t) (b t) (c t) (u t) (v t) (w t)) l (𝓝 (minor A B C U V W)) :=
  ((ha.sub hb).mul (hv.sub hw)).sub ((hb.sub hc).mul (hu.sub hv))

namespace Converges
variable (h : Converges D l d) (g : Regular d)
include h g

theorem hF : Tendsto (fun t => (D t).F) l (𝓝 d.F) :=
  tendsto_minor (h.hu 0 g.hi₀) (h.hu 1 g.hi₁) (h.hu 2 g.hi₂)
    ((h.hu 0 g.hi₀).mul (h.hv 3 g.hk₃)) ((h.hu 1 g.hi₁).mul (h.hv 4 g.hk₄))
    ((h.hu 2 g.hi₂).mul (h.hv 5 g.hk₅))

theorem hG : Tendsto (fun t => (D t).G) l (𝓝 d.G) :=
  tendsto_minor ((h.hu 0 g.hi₀).mul (h.hv 3 g.hk₃)) ((h.hu 1 g.hi₁).mul (h.hv 4 g.hk₄))
    ((h.hu 2 g.hi₂).mul (h.hv 5 g.hk₅)) (h.hv 3 g.hk₃) (h.hv 4 g.hk₄) (h.hv 5 g.hk₅)

theorem hK : Tendsto (fun t => (D t).K) l (𝓝 d.K) :=
  tendsto_minor (h.hv 3 g.hk₃) (h.hv 4 g.hk₄) (h.hv 5 g.hk₅)
    (h.hu 0 g.hi₀) (h.hu 1 g.hi₁) (h.hu 2 g.hi₂)

theorem pair (i k j m r : Fin 9) (s : ι → ℝ) {u v : ℝ}
    (ho : ∀ d' : Board, d'.orth i k j m)
    (hi : d.X i ≠ 0) (hj : d.X j ≠ 0) (hne : d.U i - d.U j ≠ 0)
    (hr : Tendsto (fun t => (D t).H i m r / s t) l (𝓝 u))
    (hs : Tendsto (fun t => (D t).H j k r / s t) l (𝓝 v)) :
    Tendsto (fun t => (D t).J r / s t) l (𝓝 (d.pairValue i j u v)) := by
  have h₁ := ((h.hF g).add ((h.hK g).mul (h.hu i hi))).mul hs
  have h₂ := ((h.hF g).add ((h.hK g).mul (h.hu j hj))).mul hr
  have h₃ := (h.hu i hi).sub (h.hu j hj)
  refine Tendsto.congr' ?_ ((h₁.sub h₂).div h₃ hne)
  filter_upwards [h₃.eventually_ne hne] with t ht
  exact ((D t).pair i k j m r (s t) (ho (D t)) ht).symm

theorem cyclic [l.NeBot] (s : ι → ℝ) {u v w x y z : ℝ}
    (hu : Tendsto (fun t => (D t).J 6 / s t) l (𝓝 u))
    (hv : Tendsto (fun t => (D t).J 7 / s t) l (𝓝 v))
    (hw : Tendsto (fun t => (D t).J 8 / s t) l (𝓝 w))
    (hx : Tendsto (fun t => (D t).L 6 2 / s t) l (𝓝 x))
    (hy : Tendsto (fun t => (D t).L 7 2 / s t) l (𝓝 y))
    (hz : Tendsto (fun t => (D t).L 8 2 / s t) l (𝓝 z)) :
    d.cyclicValue (d.Δ u x) (d.Δ v y) (d.Δ w z) = 0 := by
  have hfg := (h.hF g).add (h.hG g)
  have h₁ := ((h.hp 7).sub (h.hp 8)).mul (hu.sub (hfg.mul hx))
  have h₂ := ((h.hp 8).sub (h.hp 6)).mul (hv.sub (hfg.mul hy))
  have h₃ := ((h.hp 6).sub (h.hp 7)).mul (hw.sub (hfg.mul hz))
  apply tendsto_nhds_unique ((h₁.add h₂).add h₃)
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
  exact Eventually.of_forall fun t => ((D t).cyclic (s t)).symm

end Converges
end CrossArcs.Pappus

end

-- Pappus
noncomputable section
open Filter Topology
namespace CrossArcs
namespace Pappus

def model : Board := ⟨p₀, fun i => -a₀ i, fun j => -q₀ j, fun j => -b₀ j⟩

theorem regular : Regular model := by
  constructor <;> simp only [Matrix.cons_val, Board.X, Board.Y, Board.L, model, p₀, a₀, q₀, b₀] <;> norm_num

private theorem f0 : model.F = 875 / 131072 := by
  simp only [Matrix.cons_val, Board.F, minor, Board.W, Board.U, Board.V, Board.X, Board.Y, Board.L, model,
    p₀, a₀, q₀, b₀]
  norm_num

private theorem g0 : model.G = -1400 / 131072 := by
  simp only [Matrix.cons_val, Board.G, minor, Board.W, Board.U, Board.V, Board.X, Board.Y, Board.L, model,
    p₀, a₀, q₀, b₀]
  norm_num

private theorem k0 : model.K = 0 := by
  simp only [Matrix.cons_val, Board.K, minor, Board.U, Board.V, Board.X, Board.Y, Board.L, model,
    p₀, a₀, q₀, b₀]
  norm_num

variable (z : Fin 27 → ℝ)

def row6 := model.pairValue 1 2
  (model.joinValue 1 5 6 5 (z 16) (z 15) (z 1) (z 17) (z 5))
  (model.joinValue 2 4 6 7 (z 22) (z 21) (z 0) (z 23) (z 4))

def row7 := model.pairValue 0 2
  (model.joinValue 0 5 7 3 (z 9) (z 10) (z 2) (z 11) (z 5))
  (model.joinValue 2 3 7 8 (z 26) (z 24) (z 0) (z 25) (z 3))

def row8 := model.pairValue 0 1
  (model.joinValue 0 4 8 4 (z 14) (z 13) (z 2) (z 12) (z 4))
  (model.joinValue 1 3 8 6 (z 20) (z 18) (z 1) (z 19) (z 3))

def relation := model.cyclicValue (model.Δ (row6 z) (z 6))
  (model.Δ (row7 z) (z 7)) (model.Δ (row8 z) (z 8))

private theorem q_ne : model.q 1 - model.q 0 ≠ 0 := by norm_num [model, q₀]

section Limits
variable {ι : Type} {l : Filter ι} {D : ι → Board} (h : Converges D l model)
  (s : ι → ℝ) (hz : ∀ e, Tendsto (fun t => (D t).L (er e) (ec e) / s t) l (𝓝 (z e)))
include h hz


theorem lim6 : Tendsto (fun t => (D t).J 6 / s t) l (𝓝 (row6 z)) := by
  refine h.pair regular 1 4 2 5 6 s Board.orth12 regular.hi₁ regular.hi₂ ?_ ?_ ?_
  · simp only [Matrix.cons_val, Board.U, Board.X, Board.L, model, p₀, a₀, q₀, b₀]
    norm_num
  · exact h.join 1 5 6 5 s q_ne regular.hi₁ regular.hk₅
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 16) (hz 15) (hz 1) (hz 17) (hz 5)
  · exact h.join 2 4 6 7 s q_ne regular.hi₂ regular.hk₄
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 22) (hz 21) (hz 0) (hz 23) (hz 4)

theorem lim7 : Tendsto (fun t => (D t).J 7 / s t) l (𝓝 (row7 z)) := by
  refine h.pair regular 0 3 2 5 7 s Board.orth02 regular.hi₀ regular.hi₂ ?_ ?_ ?_
  · simp only [Matrix.cons_val, Board.U, Board.X, Board.L, model, p₀, a₀, q₀, b₀]
    norm_num
  · exact h.join 0 5 7 3 s q_ne regular.hi₀ regular.hk₅
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 9) (hz 10) (hz 2) (hz 11) (hz 5)
  · exact h.join 2 3 7 8 s q_ne regular.hi₂ regular.hk₃
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 26) (hz 24) (hz 0) (hz 25) (hz 3)

theorem lim8 : Tendsto (fun t => (D t).J 8 / s t) l (𝓝 (row8 z)) := by
  refine h.pair regular 0 3 1 4 8 s Board.orth01 regular.hi₀ regular.hi₁ ?_ ?_ ?_
  · simp only [Matrix.cons_val, Board.U, Board.X, Board.L, model, p₀, a₀, q₀, b₀]
    norm_num
  · exact h.join 0 4 8 4 s q_ne regular.hi₀ regular.hk₄
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 14) (hz 13) (hz 2) (hz 12) (hz 4)
  · exact h.join 1 3 8 6 s q_ne regular.hi₁ regular.hk₃
      (by simp only [Matrix.cons_val, Board.γ, Board.β, Board.α, model, q₀, b₀]
          norm_num)
      (hz 20) (hz 18) (hz 1) (hz 19) (hz 3)

theorem relation_zero [l.NeBot] : relation z = 0 :=
  h.cyclic regular s (lim6 z h s hz) (lim7 z h s hz) (lim8 z h s hz) (hz 6) (hz 7) (hz 8)
end Limits

private theorem expand_sum : (∑ e, wt e * z e) =
  840 * z 0 + (-520 * z 1 + (-320 * z 2 + (-60 * z 3 + (
  -325 * z 4 + (385 * z 5 + (-12 * z 6 + (-135 * z 7 + (
  147 * z 8 + (-108 * z 9 + (240 * z 10 + (-132 * z 11 + (
  -52 * z 12 + (80 * z 13 + (-28 * z 14 + (299 * z 15 + (
  -46 * z 16 + (-253 * z 17 + (221 * z 18 + (-102 * z 19 + (
  -119 * z 20 + (-435 * z 21 + (58 * z 22 + (377 * z 23 + (
  -405 * z 24 + (162 * z 25 + (243 * z 26)))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem sum_relation : (∑ e, wt e * z e) = (98304 / 25) * relation z := by
  rw [expand_sum]
  simp only [relation, row6, row7, row8, Board.cyclicValue, Board.Δ, Board.pairValue, f0, g0, k0]
  simp only [Matrix.cons_val, Board.joinValue, Board.γ, Board.β, Board.α, Board.U, Board.V, Board.X, Board.Y,
    Board.L, model, p₀, a₀, q₀, b₀]
  ring

end Pappus

/-- The Pappus incidence relation annihilates all limiting normalized edge errors. -/
theorem pappus_limit {ι : Type} {l : Filter ι} [l.NeBot]
    (p a q b : ι → Fin 9 → ℝ) (s : ι → ℝ) (z : Fin 27 → ℝ)
    (hp : ∀ i, Tendsto (fun t => p t i) l (𝓝 (p₀ i)))
    (ha : ∀ i, Tendsto (fun t => a t i) l (𝓝 (-a₀ i)))
    (hq : ∀ j, Tendsto (fun t => q t j) l (𝓝 (-q₀ j)))
    (hb : ∀ j, Tendsto (fun t => b t j) l (𝓝 (-b₀ j)))
    (_hs : ∀ᶠ t in l, 0 < s t) (_hs0 : Tendsto s l (𝓝 0))
    (hz : ∀ e, Tendsto (fun t =>
      (a t (er e) + b t (ec e) + p t (er e) * q t (ec e)) / s t) l (𝓝 (z e))) :
    ∑ e, wt e * z e = 0 := by
  let D : ι → Pappus.Board := fun t => ⟨p t, a t, q t, b t⟩
  have h : Pappus.Converges D l Pappus.model := ⟨hp, ha, hq, hb⟩
  rw [Pappus.sum_relation, Pappus.relation_zero z h s hz, mul_zero]

end CrossArcs

end

-- Obstruction
noncomputable section
open Filter Topology
namespace CrossArcs

/-- The reflected template cannot occur as a horizontal limit with the
prescribed stress signs, regardless of the unnormalized vertical coordinates. -/
theorem obstruction {ι : Type} (l : Ultrafilter ι) (p a q b : ι → Fin 9 → ℝ)
    (t : ι → ℝ) (g : ι → Fin 27 → ℝ) (G : Fin 27 → ℝ)
    (hp : ∀ j, Tendsto (fun i => p i j) (l : Filter ι) (𝓝 (p₀ j)))
    (hq : ∀ j, Tendsto (fun i => q i j) (l : Filter ι) (𝓝 (-q₀ j)))
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i) (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (hg : ∀ e, Tendsto (fun i => g i e) (l : Filter ι) (𝓝 (G e)))
    (hG : 0 < ∑ e, wt e * G e)
    (hineq : ∀ e, ∀ᶠ i in (l : Filter ι), wt e *
      (a i (er e) + b i (ec e) + p i (er e) * q i (ec e) + t i * g i e) ≤ 0) : False := by
  let L := fun i => Obstruction.score (p i) (a i) (q i) (b i)
  have hL := Obstruction.edge_limits p a q b t g G hp hq ht0 hg hineq
  obtain ⟨ha, hb⟩ := Obstruction.height_limits p a q b hp hq hL
  refine Obstruction.normalized l wt L t g G wt_ne ht ht0 hL hg hG hineq ?_
  intro s z hs hs0 hz
  refine pappus_limit p (fun i j => a i j + b i 0) q (fun i j => b i j - b i 0)
    s z hp ha hq hb hs hs0 ?_
  intro e
  refine Tendsto.congr' ?_ (hz e)
  refine Eventually.of_forall fun i => ?_
  unfold L Obstruction.score
  ring

end CrossArcs

end

-- Disproof
noncomputable section
open Filter Topology
namespace CrossArcs

theorem transfer_sign {w s z : ℝ} (h : 0 < w * s) (hz : s * z ≤ 0) : w * z ≤ 0 := by
  have hs := right_ne_zero_of_mul h.ne'
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hs)
  convert mul_nonpos_of_nonneg_of_nonpos h.le hz using 1
  ring

/-- Finite configurations already obstruct reversing unit-distance comparisons.
    Exhaustion over finite charts is used only inside the proof by contradiction. -/
theorem impossible : ¬ Inverts := by
  intro inv
  obtain ⟨ι, l, R, C, H, htests⟩ := globalize inv Source.system
  obtain ⟨hneg, hr, hc⟩ := H.calibration
  have hR (j : Fin 9) : Tendsto (fun i => (R i (p₀ j,a₀ j)).1 / (R i (1,0)).1)
      (l : Filter ι) (𝓝 (p₀ j)) := by
    obtain ⟨x, hx⟩ := (marks_rat j).1
    rw [← hx]
    exact hr x (a₀ j)
  have hC (j : Fin 9) : Tendsto (fun i => (C i (q₀ j,b₀ j)).1 / (C i (1,0)).1)
      (l : Filter ι) (𝓝 (q₀ j)) := by
    obtain ⟨x, hx⟩ := (marks_rat j).2
    rw [← hx]
    exact hc x (b₀ j)
  have hi (e : Fin 27) : ∀ᶠ i in (l : Filter ι), wt e *
      (1 - dsq (R i (markR (er e))) (C i (markC (ec e)))) ≤ 0 :=
    (htests (markR (er e)) (markC (ec e))).mono fun _ he => transfer_sign (tests_sign e) he
  obtain ⟨p,a,q,b,t,g,h,k,d,hh,hk,h₁,hp,hq,ht,ht₀,hg,hine⟩ :=
    inverse_data l R C H hneg hR hC hi
  exact obstruction l p a q b t g (fun e => profile h k d (p₀ (er e)) (-q₀ (ec e)))
    hp hq ht ht₀ hg (weight_moments h k d hh hk h₁) hine

end CrossArcs

end

-- Euclidean
noncomputable section
open Filter Topology
namespace CrossArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def planeOfPt (p : Pt) : Plane := !₂[p.1, p.2]
private def ptOfPlane (x : Plane) : Pt := (x 0, x 1)

private theorem plane_near (x y : Plane) :
    dsq (ptOfPlane x) (ptOfPlane y) ≤ 1 ↔ dist x y ≤ 1 := by
  have h : dist x y ^ 2 = dsq (ptOfPlane x) (ptOfPlane y) := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, dsq, ptOfPlane]
  rw [← h, sq_le_one_iff_abs_le_one, abs_of_nonneg dist_nonneg]

private theorem plane_input (p q : Pt) :
    dsq p q ≤ 1 ↔ dist (planeOfPt p) (planeOfPt q) ≤ 1 :=
  plane_near (planeOfPt p) (planeOfPt q)

private theorem plane_far (x y : Plane) :
    1 < dist x y ↔ 1 < dsq (ptOfPlane x) (ptOfPlane y) := by
  rw [← not_le, ← not_le, plane_near]

/-- Pass to the finite image sets and pull the resulting map back to the labels.
    Distinct labels in the same family may represent the same point. -/
theorem euclidean_inverts
    (h : ∀ S₁ S₂ : Finset Plane, Disjoint S₁ S₂ →
      (∀ x ∈ S₁, ∀ y ∈ S₁, dist x y ≤ 1) →
      (∀ x ∈ S₂, ∀ y ∈ S₂, dist x y ≤ 1) →
      ∃ f : Plane → Plane,
        (∀ x ∈ f '' (S₁ : Set Plane), ∀ y ∈ f '' (S₁ : Set Plane), dist x y ≤ 1) ∧
        (∀ x ∈ f '' (S₂ : Set Plane), ∀ y ∈ f '' (S₂ : Set Plane), dist x y ≤ 1) ∧
        ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (dist s₁ s₂ ≤ 1 ↔ 1 < dist (f s₁) (f s₂))) :
    Inverts := by
  classical
  intro R C _ _ x y hd hx hy
  let X := fun i => planeOfPt (x i)
  let Y := fun j => planeOfPt (y j)
  let S₁ := Finset.univ.image X
  let S₂ := Finset.univ.image Y
  have hx' (i : R) : X i ∈ S₁ := Finset.mem_image_of_mem X (Finset.mem_univ i)
  have hy' (j : C) : Y j ∈ S₂ := Finset.mem_image_of_mem Y (Finset.mem_univ j)
  have hdis : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    exact hd i j (congrArg ptOfPlane (hi.trans hj.symm))
  have hX : ∀ u ∈ S₁, ∀ v ∈ S₁, dist u v ≤ 1 := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact (plane_input _ _).mp (hx i k)
  have hY : ∀ u ∈ S₂, ∀ v ∈ S₂, dist u v ≤ 1 := by
    intro u hu v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact (plane_input _ _).mp (hy j k)
  obtain ⟨f, hfX, hfY, hf⟩ := h S₁ S₂ hdis hX hY
  have hfx (i : R) : f (X i) ∈ f '' (S₁ : Set Plane) := ⟨_, hx' i, rfl⟩
  have hfy (j : C) : f (Y j) ∈ f '' (S₂ : Set Plane) := ⟨_, hy' j, rfl⟩
  refine ⟨fun i => ptOfPlane (f (X i)), fun j => ptOfPlane (f (Y j)), ?_, ?_, ?_⟩
  · exact fun i k => (plane_near _ _).mpr (hfX _ (hfx i) _ (hfx k))
  · exact fun j k => (plane_near _ _).mpr (hfY _ (hfy j) _ (hfy k))
  · intro i j
    exact (plane_input (x i) (y j)).trans ((hf _ (hx' i) _ (hy' j)).trans (plane_far _ _))

end CrossArcs

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242171.main) := by
  intro h
  exact CrossArcs.impossible (CrossArcs.euclidean_inverts h)
