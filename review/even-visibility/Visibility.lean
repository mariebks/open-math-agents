import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Convex.Hull

namespace EvenVisibility

abbrev Vec := ℤ × ℤ
def wedge (u v : Vec) : ℤ := u.1 * v.2 - u.2 * v.1
def multiple (a : ℤ) (v : Vec) : Vec := (a*v.1, a*v.2)

/-- A unimodular tangent yields a Bézout witness for the two radial factors. -/
theorem adjacent_coprime {a b : ℤ} {u v : Vec}
    (ht : ∃ t, wedge (multiple b v - multiple a u) t = 1) :
    IsCoprime a b := by
  obtain ⟨t,h⟩ := ht
  refine ⟨-wedge u t, wedge v t, ?_⟩
  rw [← h]
  simp only [wedge, multiple, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem big_not_dvd {a k : ℤ} (ha : 3 ≤ a) (hk : 0 < k) (hs : k < a) :
    ¬ a ∣ k := fun hd => hs.not_ge (Int.le_of_dvd hk hd)

theorem adjacent_ne {a b : ℤ} (ha : 3 ≤ a) (hc : IsCoprime a b) : a ≠ b := by
  rintro rfl
  obtain ⟨r,s,h⟩ := hc
  exact big_not_dvd ha (by decide : (0 : ℤ) < 1) (by omega) ⟨r+s,by rw [← h]; ring⟩

/-- Three invisible consecutive boundary points cannot be collinear
if both intervening radial cones are unimodular. -/
theorem flat_impossible {a x y A : ℤ} (ha : 3 ≤ a) (hy : 3 ≤ y)
    (hc : IsCoprime a x) (hd : IsCoprime x y)
    (h : A*a*y = x*(a+y)) : False := by
  have hay : a ∣ y := by
    apply hc.dvd_of_dvd_mul_left
    have h₁ : a ∣ x*(a+y) := ⟨A*y,by rw [← h]; ring⟩
    rw [mul_add] at h₁
    exact (dvd_add_right (dvd_mul_left a x)).mp h₁
  have hya : y ∣ a := by
    apply hd.symm.dvd_of_dvd_mul_left
    have h₁ : y ∣ x*(a+y) := ⟨A*a,by rw [← h]; ring⟩
    rw [mul_add] at h₁
    exact (dvd_add_left (dvd_mul_left y x)).mp h₁
  have hay' := Int.le_of_dvd (show 0 < y by omega) hay
  have hya' := Int.le_of_dvd (show 0 < a by omega) hya
  have : y=a := le_antisymm hya' hay'
  subst y
  have he : x*2=A*a := by
    apply mul_right_cancel₀ (show a ≠ 0 by omega)
    rw [h]
    ring
  exact big_not_dvd ha (by decide : (0 : ℤ) < 2) (by omega)
    (hc.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left a A : a ∣ x*2))

/-- In the smooth radial case, the moduli at three consecutive boundary
points obey an exact equation relating the two changes of direction. -/
theorem three_radii {a x y : ℤ} {u v w : Vec}
    (ha : 3 ≤ a) (hy : 3 ≤ y) (hc : IsCoprime a x) (hd : IsCoprime x y)
    (hUV : wedge u v = 1) (hVW : wedge v w = 1)
    (ht : wedge (multiple x v - multiple a u) (multiple y w - multiple x v) = 0 ∨
      wedge (multiple x v - multiple a u) (multiple y w - multiple x v) = 1) :
    wedge u w * a * y = x*(a+y) - 1 := by
  have he : wedge (multiple x v - multiple a u) (multiple y w - multiple x v) =
      x*(a+y) - wedge u w*a*y := by
    calc
      _ = x*(a*wedge u v+y*wedge v w) - wedge u w*a*y := by
        simp only [multiple,wedge,Prod.fst_sub,Prod.snd_sub]
        ring
      _ = _ := by rw [hUV,hVW,mul_one,mul_one]
  rw [he] at ht
  rcases ht with h|h
  · exact (flat_impossible ha hy hc hd (A := wedge u w) (by linarith only [h])).elim
  · linarith only [h]

end EvenVisibility

namespace EvenVisibility

/-- Four consecutive odd radial multiplicities cannot satisfy both
unimodular corner equations at a minimum and its smaller neighbor. -/
theorem radial_obstruction {x a y b A B : ℤ}
    (hx : 3 ≤ x) (hy : x < y) (ha : y ≤ a) (hb : x ≤ b)
    (ox : Odd x) (oy : Odd y) (oa : Odd a) (ob : Odd b)
    (hA : A*a*y = x*(a+y)-1) (hB : B*x*b = y*(x+b)-1) : False := by
  have px : 0 ≤ x := by omega
  have py : 0 ≤ y := by omega
  have pa : 0 ≤ a := by omega
  have pb : 0 ≤ b := by omega
  have ay := mul_nonneg pa py
  have xb := mul_nonneg px pb
  have hA1 : A = 1 := by
    have lo : 0 < A := by
      by_contra! h
      linarith only [hx, hA, mul_nonpos_of_nonpos_of_nonneg h ay,
        mul_le_mul_of_nonneg_left (show 2 ≤ a+y by omega) px]
    have hi : A < 2 := by
      by_contra! h
      linarith only [hA, mul_le_mul_of_nonneg_right h ay,
        mul_le_mul_of_nonneg_right hy.le pa,
        mul_le_mul_of_nonneg_right (hy.le.trans ha) py]
    omega
  subst A
  -- (a - x)(y - x) = x² - 1 and a ≥ y force y < 2x.
  have hy2 : y < 2*x := by
    by_contra! h
    linarith only [hA,
      mul_le_mul_of_nonneg_right (show x ≤ a-x by omega) (show 0 ≤ y-x by omega),
      mul_le_mul_of_nonneg_left (show x ≤ y-x by omega) px]
  have lo : 1 < B := by
    by_contra! h
    linarith only [hB, hx, mul_le_mul_of_nonneg_right h xb,
      mul_le_mul_of_nonneg_right hy.le pb,
      mul_le_mul_of_nonneg_right (show 2 ≤ y by omega) px]
  have hi : B < 4 := by
    by_contra! h
    linarith only [hB, mul_le_mul_of_nonneg_right h xb,
      mul_le_mul_of_nonneg_right hy2.le px,
      mul_le_mul_of_nonneg_right hy2.le pb,
      mul_le_mul_of_nonneg_left hb px]
  -- The right side is a multiple of four. The left side cannot be.
  have eq : (B-1)*x*b = (a+b)*(y-x) := by linarith only [hA, hB]
  obtain ⟨p, rfl⟩ := ox
  obtain ⟨q, rfl⟩ := oy
  obtain ⟨r, rfl⟩ := oa
  obtain ⟨s, rfl⟩ := ob
  have hcases : B = 2 ∨ B = 3 := by omega
  rcases hcases with rfl | rfl <;> ring_nf at eq <;> omega

end EvenVisibility

namespace EvenVisibility

/-- In a hypothetical invisible boundary with odd point multiplicities,
a singular radial cone occurs among three particular unit steps. The
bi-infinite indexing simply permits a periodic walk in either direction. -/
theorem singular_near_min (g : ℤ → ℤ) (v : ℤ → Vec)
    (hpos : ∀ i, 3 ≤ g i) (hodd : ∀ i, Odd (g i))
    (hstep : ∀ i, ∃ t, wedge (multiple (g (i+1)) (v (i+1)) - multiple (g i) (v i)) t = 1)
    (hturn : ∀ i, let u := multiple (g (i-1)) (v (i-1))
                  let p := multiple (g i) (v i)
                  let w := multiple (g (i+1)) (v (i+1))
                  wedge (p-u) (w-p) = 0 ∨ wedge (p-u) (w-p) = 1)
    (j : ℤ) (hmin : ∀ i, g j ≤ g i) :
    (wedge (v (j-1)) (v j) ≠ 1 ∨ wedge (v j) (v (j+1)) ≠ 1) ∨
      (g (j+1) ≤ g (j-1) ∧ wedge (v (j+1)) (v (j+2)) ≠ 1) ∨
      (g (j-1) ≤ g (j+1) ∧ wedge (v (j-2)) (v (j-1)) ≠ 1) := by
  have hc (i : ℤ) : IsCoprime (g i) (g (i+1)) := adjacent_coprime (hstep i)
  have hp (i : ℤ) : IsCoprime (g (i-1)) (g i) := by
    simpa only [sub_add_cancel] using hc (i-1)
  have eq (i : ℤ) (hl : wedge (v (i-1)) (v i) = 1) (hr : wedge (v i) (v (i+1)) = 1) :
      wedge (v (i-1)) (v (i+1)) * g (i-1) * g (i+1) =
        g i * (g (i-1) + g (i+1)) - 1 :=
    three_radii (hpos _) (hpos _) (hp i) (hc i) hl hr (hturn i)
  by_cases hl : wedge (v (j-1)) (v j) = 1
  swap
  · exact .inl (.inl hl)
  by_cases hr : wedge (v j) (v (j+1)) = 1
  swap
  · exact .inl (.inr hr)
  have hA := eq j hl hr
  right
  rcases le_total (g (j+1)) (g (j-1)) with h|h
  · refine .inl ⟨h,fun hh => ?_⟩
    have hB := eq (j+1) (by simpa using hr) (by simpa [add_assoc] using hh)
    rw [add_sub_cancel_right, show j+1+1 = j+2 by omega] at hB
    exact radial_obstruction (hpos _) (lt_of_le_of_ne (hmin _) (adjacent_ne (hpos _) (hc j)))
      h (hmin _) (hodd _) (hodd _) (hodd _) (hodd _) hA hB
  · refine .inr ⟨h,fun hh => ?_⟩
    have hB := eq (j-1) (by rw [show j-1-1=j-2 by omega]; exact hh) (by simpa using hl)
    rw [sub_add_cancel,show j-1-1=j-2 by omega] at hB
    apply radial_obstruction (A := wedge (v (j-1)) (v (j+1))) (B := wedge (v (j-2)) (v j))
      (hpos j) (lt_of_le_of_ne (hmin _) (adjacent_ne (hpos _) (hp j).symm)) h
      (hmin (j-2)) (hodd _) (hodd _) (hodd _) (hodd _)
    · linarith only [hA]
    · linarith only [hB]

theorem singular_exists (g : ℤ → ℤ) (v : ℤ → Vec)
    (hpos : ∀ i, 3 ≤ g i) (hodd : ∀ i, Odd (g i))
    (hstep : ∀ i, ∃ t, wedge (multiple (g (i+1)) (v (i+1)) - multiple (g i) (v i)) t = 1)
    (hturn : ∀ i, let u := multiple (g (i-1)) (v (i-1))
                  let p := multiple (g i) (v i)
                  let w := multiple (g (i+1)) (v (i+1))
                  wedge (p-u) (w-p) = 0 ∨ wedge (p-u) (w-p) = 1) :
    ∃ i, wedge (v i) (v (i+1)) ≠ 1 := by
  classical
  let P (n : ℕ) := ∃ i, (g i).toNat = n
  have hs : ∃ n, P n := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec hs
  have hm (i : ℤ) : g j ≤ g i := by
    have hn := Nat.find_min' hs (show P (g i).toNat from ⟨i,rfl⟩)
    have hi := hpos i
    omega
  rcases singular_near_min g v hpos hodd hstep hturn j hm with (h|h)|⟨_,h⟩|⟨_,h⟩
  · exact ⟨j-1, by simpa using h⟩
  · exact ⟨j,h⟩
  · exact ⟨j+1, by rw [show j+1+1=j+2 by omega]; exact h⟩
  · exact ⟨j-2, by rw [show j-2+1=j-1 by omega]; exact h⟩

end EvenVisibility

namespace EvenVisibility.Gap

def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

variable {u v w : ℤ × ℤ} {a b : ℕ}

/-- The two positive transverse distances add, and each is a multiple
of the corresponding endpoint's common coordinate divisor. -/
theorem gap_sum (hu : (a : ℤ) ∣ u.1) (hu' : (a : ℤ) ∣ u.2)
    (hv : (b : ℤ) ∣ v.1) (hv' : (b : ℤ) ∣ v.2)
    (hl : 0 < det u w) (hr : 0 < det w v) :
    (a : ℤ) + b ≤ det w (v - u) := by
  have h₁ : (a : ℤ) ≤ det u w :=
    Int.le_of_dvd hl (Int.dvd_sub (Int.dvd_mul_of_dvd_left hu)
      (Int.dvd_mul_of_dvd_left hu'))
  have h₂ : (b : ℤ) ≤ det w v :=
    Int.le_of_dvd hr (Int.dvd_sub (Int.dvd_mul_of_dvd_right hv')
      (Int.dvd_mul_of_dvd_right hv))
  have he : det w (v - u) = det u w + det w v := by
    change w.1 * (v.2 - u.2) - w.2 * (v.1 - u.1) =
      (u.1 * w.2 - u.2 * w.1) + (w.1 * v.2 - w.2 * v.1)
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm u.1 w.2, Int.mul_comm u.2 w.1]
    omega
  rw [he]
  exact Int.add_le_add h₁ h₂

/-- Distinct odd divisors greater than one force a gap of at least eight. -/
theorem gap_eight (hu : (a : ℤ) ∣ u.1) (hu' : (a : ℤ) ∣ u.2)
    (hv : (b : ℤ) ∣ v.1) (hv' : (b : ℤ) ∣ v.2)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hoa : Odd a) (hob : Odd b) (hne : a ≠ b)
    (hl : 0 < det u w) (hr : 0 < det w v) :
    8 ≤ det w (v - u) := by
  have hs := gap_sum hu hu' hv hv' hl hr
  obtain ⟨i, hi⟩ := hoa
  obtain ⟨j, hj⟩ := hob
  omega

/-- The coprime version needs no assumption on the step vector. -/
theorem coprime_gap (hu : (a : ℤ) ∣ u.1) (hu' : (a : ℤ) ∣ u.2)
    (hv : (b : ℤ) ∣ v.1) (hv' : (b : ℤ) ∣ v.2)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hoa : Odd a) (hob : Odd b) (hc : a.Coprime b)
    (hl : 0 < det u w) (hr : 0 < det w v) :
    8 ≤ det w (v - u) := by
  apply gap_eight hu hu' hv hv' ha hb hoa hob _ hl hr
  intro he
  change Nat.gcd a b = 1 at hc
  rw [← he, Nat.gcd_self] at hc
  omega

private theorem odd_factor {z : ℤ} (hz : Odd z) (h : (a : ℤ) ∣ z) : Odd a := by
  rw [Nat.odd_iff]
  by_contra hn
  obtain ⟨d, hd⟩ : 2 ∣ a := by omega
  obtain ⟨k, hk⟩ := hz
  have hx : (2 : ℤ) ∣ (a : ℤ) := ⟨(d : ℤ), by omega⟩
  have he : (2 : ℤ) ∣ z := Int.dvd_trans hx h
  omega

/-- A primitive boundary step of odd height with two invisible endpoints
cannot be crossed in its relative interior by a ray of determinant below eight. -/
theorem unit_gap (ht : Int.gcd (v - u).1 (v - u).2 = 1)
    (ho : Odd (det u v)) (hu : Int.gcd u.1 u.2 ≠ 1) (hv : Int.gcd v.1 v.2 ≠ 1)
    (hl : 0 < det u w) (hr : 0 < det w v) :
    8 ≤ det w (v - u) := by
  have hu₁ := Int.gcd_dvd_left u.1 u.2
  have hu₂ := Int.gcd_dvd_right u.1 u.2
  have hv₁ := Int.gcd_dvd_left v.1 v.2
  have hv₂ := Int.gcd_dvd_right v.1 v.2
  have hoa : Odd (Int.gcd u.1 u.2) := odd_factor ho
    (Int.dvd_sub (Int.dvd_mul_of_dvd_left hu₁) (Int.dvd_mul_of_dvd_left hu₂))
  have hob : Odd (Int.gcd v.1 v.2) := odd_factor ho
    (Int.dvd_sub (Int.dvd_mul_of_dvd_right hv₂) (Int.dvd_mul_of_dvd_right hv₁))
  have ha : 3 ≤ Int.gcd u.1 u.2 := by have := Nat.odd_iff.mp hoa; omega
  have hb : 3 ≤ Int.gcd v.1 v.2 := by have := Nat.odd_iff.mp hob; omega
  apply gap_eight hu₁ hu₂ hv₁ hv₂ ha hb hoa hob _ hl hr
  intro he
  rw [← he] at hv₁ hv₂
  have hd : Int.gcd u.1 u.2 ∣ Int.gcd (v - u).1 (v - u).2 :=
    Int.dvd_gcd (Int.dvd_sub hv₁ hu₁) (Int.dvd_sub hv₂ hu₂)
  rw [ht] at hd
  exact hu (Nat.eq_one_of_dvd_one hd)

end EvenVisibility.Gap

namespace EvenVisibility

private theorem weighted_interior {P : Set (ℝ × ℝ)} {M A B N : ℝ × ℝ}
    (hc : Convex ℝ P) (hm : M ∈ interior P) (ha : A ∈ P) (hb : B ∈ P)
    {d r : ℝ} (hr : 0 ≤ r) (hd : r+1 ≤ d)
    (he : d • N = M + r • B + (d-1-r) • A) : N ∈ interior P := by
  have h1 : 0 < r+1 := by linarith only [hr]
  have h2 : 0 < d := h1.trans_le hd
  have h3 := hc.combo_interior_self_mem_interior hm hb (one_div_pos.mpr h1)
    (div_nonneg hr h1.le) (by rw [← add_div,add_comm]; exact div_self h1.ne')
  have h4 := hc.combo_interior_self_mem_interior h3 ha (div_pos h1 h2)
    (div_nonneg (show 0 ≤ d-1-r by linarith only [hd]) h2.le)
    (by rw [← add_div,show r+1+(d-1-r) = d by ring,div_self h2.ne'])
  rw [smul_add,smul_smul,smul_smul,
    show (r+1)/d * (1/(r+1)) = 1/d by field_simp,
    show (r+1)/d * (r/(r+1)) = 1/d*r by field_simp,
    show (d-1-r)/d = 1/d*(d-1-r) by ring,← smul_smul,← smul_smul,← smul_add,← smul_add,
    ← he,smul_smul,one_div,inv_mul_cancel₀ h2.ne',one_smul] at h4
  exact h4

/-- The triangle spanned by a single primitive boundary step and any
interior lattice point reaches the first inward lattice layer. -/
theorem first_layer {P : Set (ℝ × ℝ)} {M A e t : Vec}
    (hc : Convex ℝ P) (hm : ((M.1 : ℝ),(M.2 : ℝ)) ∈ interior P)
    (ha : ((A.1 : ℝ),(A.2 : ℝ)) ∈ P)
    (hb : (((A+e).1 : ℝ),((A+e).2 : ℝ)) ∈ P)
    (ht : wedge e t = 1) (hd : 0 < wedge e (M-A)) :
    ∃ N : Vec, ((N.1 : ℝ),(N.2 : ℝ)) ∈ interior P ∧ wedge e N = wedge e A + 1 := by
  let d := wedge e (M-A)
  let k := wedge (M-A) t
  let r := (-k) % d
  let q := -((-k) / d)
  have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hr' : r < d := Int.emod_lt_of_pos _ hd
  have hq : q*d = k+r := by
    have h := Int.emod_add_ediv_mul (-k) d
    dsimp only [r,q]
    linarith only [h]
  let N := A + multiple q e + t
  have he₁ : d*N.1 = M.1 + r*(A+e).1 + (d-1-r)*A.1 := by
    have hz : d*t.1 + k*e.1 = M.1-A.1 := by
      dsimp only [d,k,wedge,Prod.fst_sub,Prod.snd_sub]
      have h := congrArg (fun z : ℤ => z*(M.1-A.1)) ht
      dsimp only [wedge] at h
      linarith only [h]
    dsimp only [N,multiple,Prod.fst_add]
    linarith only [hz, congrArg (fun z : ℤ => z*e.1) hq]
  have he₂ : d*N.2 = M.2 + r*(A+e).2 + (d-1-r)*A.2 := by
    have hz : d*t.2 + k*e.2 = M.2-A.2 := by
      dsimp only [d,k,wedge,Prod.fst_sub,Prod.snd_sub]
      have h := congrArg (fun z : ℤ => z*(M.2-A.2)) ht
      dsimp only [wedge] at h
      linarith only [h]
    dsimp only [N,multiple,Prod.snd_add]
    linarith only [hz, congrArg (fun z : ℤ => z*e.2) hq]
  refine ⟨N,weighted_interior hc hm ha hb (r := (r:ℝ)) (d := (d:ℝ))
    (by exact_mod_cast hr) (by exact_mod_cast (show r+1 ≤ d by omega)) ?_,?_⟩
  · apply Prod.ext
    · change (d:ℝ)*N.1 = (M.1:ℝ) + (r:ℝ)*(A+e).1 + ((d:ℝ)-1-r)*A.1
      exact_mod_cast he₁
    · change (d:ℝ)*N.2 = (M.2:ℝ) + (r:ℝ)*(A+e).2 + ((d:ℝ)-1-r)*A.2
      exact_mod_cast he₂
  · rw [← ht]
    simp only [N,multiple,wedge,Prod.fst_add,Prod.snd_add]
    ring

end EvenVisibility

namespace EvenVisibility

abbrev Lattice := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def embed (u : Lattice) : Plane := ((u.1 : ℝ), (u.2 : ℝ))

/-- An attained linear minimum is preserved on changing the generating set
of a convex hull. Both the closed and the strict half-spaces are convex. -/
theorem linear_min_transfer {S T : Set Plane} {c : ℝ} (L : Plane →ₗ[ℝ] ℝ)
    (heq : convexHull ℝ S = convexHull ℝ T)
    (hmin : ∀ x ∈ S, c ≤ L x) (hhit : ∃ x ∈ S, L x = c) :
    ∃ y ∈ T, L y = c := by
  have hclosed : convexHull ℝ S ⊆ {x | c ≤ L x} :=
    convexHull_min (fun x hx => hmin x hx) (convex_halfSpace_ge L.isLinear c)
  rw [heq] at hclosed
  by_contra hn
  have hopen : convexHull ℝ T ⊆ {x | c < L x} := by
    refine convexHull_min ?_ (convex_halfSpace_gt L.isLinear c)
    intro y hy
    have hle : c ≤ L y := hclosed (subset_convexHull ℝ T hy)
    exact lt_of_le_of_ne hle (fun h => hn ⟨y, hy, h.symm⟩)
  rw [← heq] at hopen
  obtain ⟨x, hx, he⟩ := hhit
  have hlt : c < L x := hopen (subset_convexHull ℝ S hx)
  exact hlt.ne he.symm

/-- A doubled interior polygon forces every attained integral linear minimum
on the interior lattice points to be even. -/
theorem even_linear_min {P : Set Plane} {W : Finset Lattice} {c : ℤ}
    (L : Plane →ₗ[ℝ] ℝ) (ν : Lattice → ℤ)
    (hcast : ∀ z, L (embed z) = (ν z : ℝ))
    (heq : convexHull ℝ (embed '' (embed ⁻¹' interior P)) =
      convexHull ℝ ((fun w => (2 : ℝ) • embed w) '' (W : Set Lattice)))
    (hmin : ∀ z, embed z ∈ interior P → c ≤ ν z)
    (hhit : ∃ z, embed z ∈ interior P ∧ ν z = c) :
    Even c := by
  have hlo : ∀ x ∈ embed '' (embed ⁻¹' interior P), (c : ℝ) ≤ L x := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hcast]
    exact_mod_cast hmin z hz
  obtain ⟨z, hz, he⟩ := hhit
  have hatt : ∃ x ∈ embed '' (embed ⁻¹' interior P), L x = (c : ℝ) :=
    ⟨embed z, ⟨z, hz, rfl⟩, by rw [hcast, he]⟩
  obtain ⟨_, ⟨w, _, rfl⟩, hw⟩ := linear_min_transfer L heq hlo hatt
  change L ((2 : ℝ) • embed w) = (c : ℝ) at hw
  rw [map_smul, hcast, smul_eq_mul, two_mul] at hw
  refine ⟨ν w, ?_⟩
  exact_mod_cast hw.symm

end EvenVisibility

namespace EvenVisibility

noncomputable def supportMap (e : Vec) : Plane →ₗ[ℝ] ℝ :=
  (e.1 : ℝ) • LinearMap.snd ℝ ℝ ℝ - (e.2 : ℝ) • LinearMap.fst ℝ ℝ ℝ

theorem support_cast (e z : Vec) : supportMap e (embed z) = (wedge e z : ℝ) := by
  change (e.1 : ℝ) * (z.2 : ℝ) - (e.2 : ℝ) * (z.1 : ℝ) = (wedge e z : ℝ)
  simp only [wedge,Int.cast_sub,Int.cast_mul]

private theorem strict_support {P : Set Plane} {A e t : Vec}
    (ht : wedge e t = 1) (hb : ∀ p ∈ P, supportMap e (embed A) ≤ supportMap e p)
    (z : Vec) (hz : embed z ∈ interior P) : wedge e A + 1 ≤ wedge e z := by
  have ho : IsOpen {r : ℝ | embed z - r • embed t ∈ interior P} :=
    isOpen_interior.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨δ,hδ,hbδ⟩ := Metric.isOpen_iff.mp ho 0 (by simp [hz])
  have hsmall : δ/2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith only [hδ])]
    linarith only [hδ]
  have hs := hb _ (interior_subset (show embed z - (δ/2) • embed t ∈ interior P from hbδ hsmall))
  rw [map_sub,map_smul,support_cast,support_cast,support_cast,ht,Int.cast_one,smul_eq_mul] at hs
  have hlt : (wedge e A : ℝ) < (wedge e z : ℝ) := by linarith only [hs,hδ]
  have : wedge e A < wedge e z := by exact_mod_cast hlt
  omega

/-- Every primitive supporting segment has odd lattice distance from any
even interior point when the interior lattice hull is doubled. Smoothness
of the corners is unnecessary for this conclusion. -/
theorem odd_height {P : Set Plane} {W : Finset Lattice} {A M e t : Vec}
    (hc : Convex ℝ P) (hm : embed M ∈ interior P)
    (mx : Even M.1) (my : Even M.2)
    (ha : embed A ∈ P) (hb : embed (A+e) ∈ P)
    (ht : wedge e t = 1) (hs : ∀ p ∈ P, supportMap e (embed A) ≤ supportMap e p)
    (heq : convexHull ℝ (embed '' (embed ⁻¹' interior P)) =
      convexHull ℝ ((fun w => (2 : ℝ) • embed w) '' (W : Set Lattice))) :
    Odd (wedge e (M-A)) := by
  have hlin : wedge e (M-A) = wedge e M - wedge e A := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub]
    ring
  have hd : 0 < wedge e (M-A) := by
    rw [hlin]
    have := strict_support ht hs M hm
    omega
  have hit := first_layer (M := M) (A := A) hc hm ha hb ht hd
  have hmin := even_linear_min (supportMap e) (wedge e) (support_cast e) heq
    (strict_support ht hs) hit
  obtain ⟨u,hu⟩ := mx
  obtain ⟨v,hv⟩ := my
  obtain ⟨k,hk⟩ := hmin
  refine ⟨e.1*v-e.2*u-k,?_⟩
  rw [hlin,show wedge e M = e.1*(v+v)-e.2*(u+u) by unfold wedge; rw [hu,hv]]
  linarith only [hk]

end EvenVisibility

#print axioms EvenVisibility.adjacent_coprime
#print axioms EvenVisibility.adjacent_ne
#print axioms EvenVisibility.flat_impossible
#print axioms EvenVisibility.three_radii
#print axioms EvenVisibility.radial_obstruction
#print axioms EvenVisibility.singular_near_min
#print axioms EvenVisibility.singular_exists
#print axioms EvenVisibility.Gap.gap_sum
#print axioms EvenVisibility.Gap.gap_eight
#print axioms EvenVisibility.Gap.coprime_gap
#print axioms EvenVisibility.Gap.unit_gap
#print axioms EvenVisibility.first_layer
#print axioms EvenVisibility.linear_min_transfer
#print axioms EvenVisibility.even_linear_min
#print axioms EvenVisibility.support_cast
#print axioms EvenVisibility.odd_height
