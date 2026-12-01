import Mathlib

set_option maxHeartbeats 1400000

namespace PellWindowTrace

private lemma trace_estimate {A C D S z t : ℝ}
    (hA : 3 ≤ A) (hC : 1 ≤ C) (hS : 0 < S) (hsq : S^2 = C)
    (hlo : S*(A-1) ≤ z*(A+1)) (hup : z*(A-1) ≤ S*A)
    (hn : 16*D^2*z^2*t^2=1)
    (hgap : 1 ≤ |2*D^2*(z^2+t^2-C)|) : A-1 ≤ 24*C*D^2 := by
  have ha : 0 < A-1 := by linarith
  have hzlo : S/2 ≤ z := by
    by_contra! h
    have := mul_lt_mul_of_pos_right h (by linarith : 0 < A+1)
    nlinarith [mul_nonneg hS.le (sub_nonneg.mpr hA)]
  have hzhi : z ≤ 2*S := by
    by_contra! h
    have := mul_lt_mul_of_pos_right h ha
    nlinarith [mul_nonneg hS.le (by linarith : 0 ≤ A-2)]
  have hz : 0 < z := by linarith
  have hd : |z-S| *(A-1) ≤ 2*S := by
    by_cases h : S ≤ z
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      linarith
  have hsmall : |z^2-C| *(A-1) ≤ 6*C := calc
    |z^2-C| *(A-1) = (|z-S| *(A-1))*(z+S) := by
      rw [← hsq, sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < z+S)]
      ring
    _ ≤ (2*S)*(3*S) := mul_le_mul hd (by linarith) (by linarith) (by positivity)
    _ = 6*C := by rw [← hsq]; ring
  have hz2 : 1 ≤ 4*z^2 := by
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ S/2) hzlo]
  have hcj : 2*D^2*t^2 ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hz2 (by positivity : 0 ≤ 2*D^2*t^2)]
  by_contra! hbig
  have hnear : 2*D^2* |z^2-C| < 1/2 := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2*D^2)]
  have htri : |z^2+t^2-C| ≤ |z^2-C| + t^2 := by
    convert abs_add_le (z^2-C) (t^2) using 1 <;> (first | rw [abs_of_nonneg (sq_nonneg t)] | congr 1 <;> ring)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*D^2)] at hgap
  nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2*D^2)]


/-- A fixed quadratic norm cannot supply a witness with multiplier arbitrarily
small compared with the centre of the square window. -/
private lemma real_window {A b C u v : ℝ} (hA : 3 ≤ A) (hb : 0 ≤ b)
    (hC : 1 ≤ C) (hu : 0 < u) (hv : 0 < v) (hpell : b^2 - 2*A^2 = -1)
    (hx : (A-1)^2 < 2*C*u^2 ∧ 2*C*u^2 < (A+1)^2)
    (hy : (A-1)^2 < 4*C*v^2 ∧ 4*C*v^2 < (A+1)^2)
    (hD : u^2-2*v^2 ≠ 0)
    (hgap : 1 ≤ |(b*u-2*A*v)^2+2*(A*u-b*v)^2-2*C*(u^2-2*v^2)^2|) :
    A-1 ≤ 24*C*(u^2-2*v^2)^2 := by
  let D := u^2-2*v^2
  let r := Real.sqrt 2
  let S := Real.sqrt C
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hrp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hs : S^2=C := Real.sq_sqrt (by linarith)
  have hsp : 0<S := Real.sqrt_pos.mpr (by linarith)
  let W := u+r*v
  let R := b*u-2*A*v
  let T := A*u-b*v
  let z := (R+r*T)/(2*D)
  let t := (R-r*T)/(2*D)
  have hDz : D ≠ 0 := hD
  have ez : 2*D*z=R+r*T := by dsimp [z]; field_simp
  have et : 2*D*t=R-r*T := by dsimp [t]; field_simp
  have hzw : 2*z*W=b+r*A := by
    apply mul_left_cancel₀ hDz
    calc
      D*(2*z*W) = (2*D*z)*W := by ring
      _ = D*(b+r*A) := by
        rw [ez]
        dsimp [R,T,D,W]
        linear_combination (A*u*v-b*v^2) * hr
  have hw : 0<W := by dsimp [W]; positivity
  have hAp : 0 < A := by linarith
  have hzp : 0 < z := by
    have h : 0 < 2*z*W := by rw [hzw]; positivity
    exact (mul_pos_iff_of_pos_right hw).mp h |> (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2)).mp
  have hprod : 4*D*z*t = -1 := by
    apply mul_left_cancel₀ hDz
    calc
      D*(4*D*z*t) = (2*D*z)*(2*D*t) := by ring
      _ = D*(-1) := by
        rw [ez,et]
        calc
          (R+r*T)*(R-r*T) = R^2-2*T^2 := by linear_combination -T^2 * hr
          _ = (b^2-2*A^2)*D := by dsimp [R,T,D]; ring
          _ = D*(-1) := by rw [hpell]; ring
  have hn : 16*D^2*z^2*t^2=1 := by
    calc
      _ = (4*D*z*t)^2 := by ring
      _ = 1 := by rw [hprod]; norm_num
  have htrace : 2*D^2*(z^2+t^2)=R^2+2*T^2 := by
    have h : (2*D*z)^2+(2*D*t)^2=2*(R^2+2*T^2) := by
      rw [ez,et]
      linear_combination 2*T^2 * hr
    linear_combination h / 2
  have hgap' : 1 ≤ |2*D^2*(z^2+t^2-C)| := by
    have he : 2*D^2*(z^2+t^2-C) = R^2+2*T^2-2*C*D^2 := by linear_combination htrace
    rw [he]
    exact hgap
  have hs1 : (r*S*u)^2=2*C*u^2 := by rw [mul_pow,mul_pow,hr,hs]
  have hs2 : (2*S*v)^2=4*C*v^2 := by rw [mul_pow,mul_pow,hs]; ring
  have hroot (x : ℝ) (h : 0 ≤ x) (h₂ : (A-1)^2 < x^2 ∧ x^2 < (A+1)^2) :
      A-1 < x ∧ x < A+1 := ⟨(sq_lt_sq₀ (by linarith) h).mp h₂.1,
                              (sq_lt_sq₀ h (by linarith)).mp h₂.2⟩
  have hu' := hroot (r*S*u) (by positivity) (hs1.symm ▸ hx)
  have hv' := hroot (2*S*v) (by positivity) (hs2.symm ▸ hy)
  let Y := r*S*u+2*S*v
  have Ylo : 2*(A-1) ≤ Y := by dsimp [Y]; linarith
  have Yhi : Y ≤ 2*(A+1) := by dsimp [Y]; linarith
  have hid : 2*z*Y=S*(r*b+2*A) := by
    calc
      _ = r*S*(2*z*W) := by dsimp [Y,W]; linear_combination -2*S*z*v * hr
      _ = _ := by rw [hzw]; linear_combination S*A * hr
  have hb2 : (r*b)^2=4*A^2-2 := by rw [mul_pow,hr]; linarith
  have hb0 : 2*A-2 ≤ r*b := (sq_le_sq₀ (by linarith) (by positivity)).mp (by rw [hb2]; nlinarith)
  have hb1 : r*b ≤ 2*A := (sq_le_sq₀ (by positivity) (by linarith)).mp (by rw [hb2]; nlinarith)
  apply trace_estimate hA hC hsp hs _ _ hn hgap'
  · nlinarith [mul_le_mul_of_nonneg_left Yhi hzp.le, mul_le_mul_of_nonneg_left hb0 hsp.le]
  · nlinarith [mul_le_mul_of_nonneg_left Ylo hzp.le, mul_le_mul_of_nonneg_left hb1 hsp.le]


private theorem trace_gap {A b C u v : ℤ} (hpell : b^2 - 2*A^2 = -1)
    (hpar : Odd u ∨ Odd v) :
    1 ≤ |(b*u-2*A*v)^2+2*(A*u-b*v)^2-2*C*(u^2-2*v^2)^2| := by
  have hob : Odd b := by
    rcases Int.even_or_odd b with ⟨k,h⟩|h
    · rw [h] at hpell
      ring_nf at hpell
      omega
    · exact h
  rcases hob with ⟨k,rfl⟩
  apply Int.one_le_abs
  intro hzero
  rcases Int.even_or_odd u with ⟨j,hj⟩ | ⟨j,hj⟩
  · have hvo : Odd v := hpar.resolve_left (by rw [hj]; simp)
    rcases hvo with ⟨l,hl⟩
    rw [hj,hl] at hzero
    ring_nf at hzero
    omega
  · rw [hj] at hzero
    ring_nf at hzero
    omega

/-- A normalized square-product witness at a negative-Pell centre obeys both a
lower scale bound and the ordinary interval upper bound, for either ordering. -/
theorem window_norm_bounds {A b C u v : ℤ} (hA : 3 ≤ A) (hb : 0 ≤ b) (hC : 1 ≤ C)
    (hu : 0 < u) (hv : 0 < v) (hpar : Odd u ∨ Odd v) (hpell : b^2-2*A^2 = -1)
    (hx : (A-1)^2 < 2*C*u^2 ∧ 2*C*u^2 < (A+1)^2)
    (hy : (A-1)^2 < 4*C*v^2 ∧ 4*C*v^2 < (A+1)^2) :
    A-1 ≤ 24*C*(u^2-2*v^2)^2 ∧ C*|u^2-2*v^2| < 2*A := by
  have hD : u^2-2*v^2 ≠ 0 := by
    intro hzero
    rcases Int.even_or_odd u with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hvo : Odd v := hpar.resolve_left (by rw [hj]; simp)
      rcases hvo with ⟨l,hl⟩
      rw [hj,hl] at hzero
      ring_nf at hzero
      omega
    · rw [hj] at hzero
      ring_nf at hzero
      omega
  constructor
  · exact_mod_cast real_window (A:=(A:ℝ)) (b:=(b:ℝ)) (C:=(C:ℝ)) (u:=(u:ℝ)) (v:=(v:ℝ))
      (by exact_mod_cast hA) (by exact_mod_cast hb) (by exact_mod_cast hC)
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hpell)
      (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hD)
      (by exact_mod_cast trace_gap (C:=C) hpell hpar)
  · rw [← abs_of_pos (by omega : 0 < C), ← abs_mul, abs_lt]
    constructor <;> nlinarith only [hx.1,hx.2,hy.1,hy.2]

#print axioms window_norm_bounds
end PellWindowTrace
