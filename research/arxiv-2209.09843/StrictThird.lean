import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# A quantitative obstruction for the unfair-dice conjecture

The problem is Letac's conjecture in arXiv:2209.09843, Conjecture 1.2.
For the predecessor map and the bound m < 1/(2+a), see twinheterodox,
https://hexagonmath.org/pdf/2612.00755, Proposition 6. Restricting the
map to the interval from its first iterate to its second gives a different
bound, 2m ≤ 1-a+a², and consequently m² - 3m + 1 ≥ 0.

The main result here is Dice.one_defect_strict_third at the end:
there is always a positive coefficient below 1/3 on the other factor.
The counting argument leaves a five-label configuration. A boundary
recurrence and the first forward step between proper labels exclude it.
-/

namespace OMA.S_arxiv_2209_09843

open Polynomial

/-- All coefficients of `f` are `0` or `1`. -/
def ZeroOne (f : ℝ[X]) : Prop := ∀ i, f.coeff i = 0 ∨ f.coeff i = 1

end OMA.S_arxiv_2209_09843

namespace Dice
open Finset Polynomial OMA.S_arxiv_2209_09843

/-- On the interval between the first two iterates of 1, the decreasing
affine map is a self-map whose image misses the left endpoint. -/
theorem escape (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (V : Finset ℝ) (hV : 1 - a ∈ V) :
    ∃ w ∈ V, 1 - a ≤ w ∧ w ≤ 1 - a + a^2 ∧ 1 - a*w ∉ V := by
  classical
  let W := V.filter (fun w => 1 - a ≤ w ∧ w ≤ 1 - a + a^2)
  let f := fun w : ℝ => 1 - a*w
  have start : 1 - a ∈ W := mem_filter.mpr ⟨hV, le_rfl, by linarith [sq_nonneg a]⟩
  have lower : ∀ w ∈ W, 1 - a < f w := by
    intro w hw
    have hw₁ := (mem_filter.mp hw).2.2
    have strict : w < 1 := by nlinarith
    dsimp [f]
    nlinarith
  by_contra! h
  have closed : Set.MapsTo f (W : Set ℝ) W := by
    intro w hw
    obtain ⟨hw₀,hw₁,hw₂⟩ := mem_filter.mp (show w ∈ W from hw)
    refine mem_filter.mpr ⟨h w hw₀ hw₁ hw₂, (lower w hw).le, ?_⟩
    dsimp [f]
    nlinarith
  have inj : Set.InjOn f (W : Set ℝ) := by
    intro w _ z _ hz
    dsimp [f] at hz
    exact mul_left_cancel₀ ha.ne' (show a*w = a*z by linarith)
  obtain ⟨w,hw,eq⟩ := Finset.surjOn_of_injOn_of_card_le f closed inj le_rfl start
  exact (lower w hw).ne eq.symm

theorem weight_bound (a m : ℝ) (ha : 0 < a) (ha' : a < 1)
    (V : Finset ℝ) (hV : 1 - a ∈ V) (hm : ∀ v ∈ V, m ≤ v)
    (hma : m ≤ a) (step : ∀ w ∈ V, 1 - a*w ∈ V ∨ 2*m ≤ 1 - a*w) :
    2*m ≤ 1 - a + a^2 ∧ 0 ≤ m^2 - 3*m + 1 := by
  obtain ⟨w, hw, lo, _, missing⟩ := escape a ha ha' V hV
  have bound := (step w hw).resolve_left missing
  have main : 2*m ≤ 1 - a + a^2 := by nlinarith
  refine ⟨main, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr (hm _ hV))]


-- Coefficient facts from the proved helpers in the accepted R2 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/arxiv-2209.09843.R2.lean#L27-L68 (via LTS Wiki)
private theorem sum_on_fiber (p q : ℝ[X]) (n : ℕ) :
    (p * q).coeff n = ∑ a ∈ (antidiagonal n).filter (fun z => z.1 ∈ p.support ∧ z.2 ∈ q.support),
      p.coeff a.1 * q.coeff a.2 := by
  rw [coeff_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.1 ∈ p.support ∧ a.2 ∈ q.support
  · simp [h]
  · rw [if_neg h]
    by_cases hp : a.1 ∈ p.support
    · have hq : q.coeff a.2 = 0 := by simpa using (fun hq => h ⟨hp, hq⟩ : a.2 ∉ q.support)
      simp [hq]
    · have hz : p.coeff a.1 = 0 := by simpa using hp
      simp [hz]

private theorem term_le {p q : ℝ[X]} (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j)
    (i j : ℕ) : p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun pair : ℕ × ℕ => p.coeff pair.1 * q.coeff pair.2)
    (fun pair _ => mul_nonneg (pp _) (qp _)) (by simp : (i,j) ∈ antidiagonal (i+j))

private theorem coeff_bound {p q : ℝ[X]} (mq : q.Monic) (pp : ∀ i, 0 ≤ p.coeff i)
    (qp : ∀ j, 0 ≤ q.coeff j) (binary : ZeroOne (p * q)) (i : ℕ) : p.coeff i ≤ 1 := by
  have bound := term_le pp qp i q.natDegree
  have lead : q.coeff q.natDegree = 1 := mq
  rw [lead, mul_one] at bound
  rcases binary (i + q.natDegree) with zero | one <;> linarith

private theorem coeff_pos_of_mem {p : ℝ[X]} (pos : ∀ n, 0 ≤ p.coeff n)
    {i : ℕ} (hi : i ∈ p.support) : 0 < p.coeff i :=
  lt_of_le_of_ne (pos _) (Polynomial.mem_support_iff.mp hi).symm

private theorem one_at_sum {p q : ℝ[X]} (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j)
    (binary : ZeroOne (p * q)) {i j : ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support) :
    (p * q).coeff (i + j) = 1 := by
  rcases binary (i + j) with zero | one
  · have positive := (mul_pos (coeff_pos_of_mem pp hi) (coeff_pos_of_mem qp hj)).trans_le (term_le pp qp i j)
    linarith
  · exact one

variable {p q : ℝ[X]} {i j u v : ℕ}

/-- All representations of i+j on the support except the specified one. -/
noncomputable def mates (p q : ℝ[X]) (i j : ℕ) : Finset (ℕ × ℕ) :=
  ((antidiagonal (i+j)).filter (fun z => z.1 ∈ p.support ∧ z.2 ∈ q.support)).erase (i,j)

lemma mem_mates : (u,v) ∈ mates p q i j ↔
    u ∈ p.support ∧ v ∈ q.support ∧ u + v = i + j ∧ u ≠ i := by
  simp only [mates, mem_erase, mem_filter, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hd,hs,hu,hv⟩
    exact ⟨hu,hv,hs,fun h => hd ⟨h, by omega⟩⟩
  · rintro ⟨hu,hv,hs,hd⟩
    exact ⟨fun h => hd h.1,hs,hu,hv⟩

/-- The polynomial assumptions of the conjecture. -/
structure Uniform (p q : ℝ[X]) : Prop where
  mp : p.Monic
  mq : q.Monic
  pp : ∀ n, 0 ≤ p.coeff n
  qp : ∀ n, 0 ≤ q.coeff n
  binary : ZeroOne (p*q)

variable (h : Uniform p q)
include h

theorem sum_mates (hi : i ∈ p.support) (hj : j ∈ q.support) :
    ∑ z ∈ mates p q i j, p.coeff z.1 * q.coeff z.2 = 1 - p.coeff i * q.coeff j := by
  rw [eq_sub_iff_add_eq]
  have total := one_at_sum h.pp h.qp h.binary hi hj
  rw [sum_on_fiber] at total
  exact (sum_erase_add _ (fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2)
    (mem_filter.mpr ⟨by simp, hi, hj⟩)).trans total

theorem mate_le (hi : i ∈ p.support) (hj : j ∈ q.support) (hz : (u,v) ∈ mates p q i j) :
    p.coeff u * q.coeff v ≤ 1 - p.coeff i * q.coeff j := by
  rw [← sum_mates h hi hj]
  exact single_le_sum (f := fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2)
    (fun z _ => mul_nonneg (h.pp _) (h.qp _)) hz

theorem exists_mate (hi : i ∈ p.support) (hj : j ∈ q.support)
    (small : p.coeff i * q.coeff j < 1) : ∃ u v, (u,v) ∈ mates p q i j := by
  have total := sum_mates h hi hj
  by_cases he : mates p q i j = ∅
  · rw [he, sum_empty] at total
    linarith
  · obtain ⟨⟨u,v⟩,huv⟩ := nonempty_iff_ne_empty.mpr he
    exact ⟨u,v,huv⟩

omit h in
lemma leading_mem {f : ℝ[X]} (hf : f.Monic) : f.natDegree ∈ f.support := by
  exact Polynomial.mem_support_iff.mpr (by rw [hf.coeff_natDegree]; exact one_ne_zero)

omit h in
lemma weight_mem {f : ℝ[X]} {k : ℕ} (hk : 0 < f.coeff k) : k ∈ f.support :=
  Polynomial.mem_support_iff.mpr hk.ne'

/-- Exactly one positive coefficient is below 1 on the first die. -/
structure Single (p : ℝ[X]) (i : ℕ) : Prop where
  pos : 0 < p.coeff i
  lt : p.coeff i < 1
  full : ∀ u ∈ p.support, u ≠ i → p.coeff u = 1

theorem step (s : Single p i) (m : ℝ) (hm : ∀ j ∈ q.support, m ≤ q.coeff j)
    (hj : j ∈ q.support) :
    1 - p.coeff i * q.coeff j ∈ q.support.image q.coeff ∨ 2*m ≤ 1 - p.coeff i * q.coeff j := by
  have hi := weight_mem s.pos
  have bq := coeff_bound h.mp h.qp h.pp (by simpa [mul_comm] using h.binary) j
  have small : p.coeff i * q.coeff j < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left bq s.pos.le) s.lt
  obtain ⟨u,v,hz⟩ := exists_mate h hi hj small
  have hz' := mem_mates.mp hz
  have total := sum_mates h hi hj
  by_cases hs : (mates p q i j).card = 1
  · obtain ⟨z,he⟩ := card_eq_one.mp hs
    rw [he, mem_singleton] at hz
    subst z
    rw [he, sum_singleton] at total
    change p.coeff u * q.coeff v = _ at total
    rw [s.full u hz'.1 hz'.2.2.2, one_mul] at total
    exact Or.inl (mem_image.mpr ⟨v,hz'.2.1,total⟩)
  · have two : 2 ≤ (mates p q i j).card := by
      have pos := card_pos.mpr ⟨_,hz⟩
      omega
    right
    by_cases nonneg : 0 ≤ m
    case neg => linarith
    rw [← total]
    calc
      2*m ≤ ((mates p q i j).card : ℝ)*m := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast two) nonneg
      _ = ∑ _z ∈ mates p q i j, m := by simp
      _ ≤ _ := by
        apply sum_le_sum
        rintro ⟨x,y⟩ hxy
        obtain ⟨hx,hy,_,hxi⟩ := mem_mates.mp hxy
        change m ≤ p.coeff x * q.coeff y
        rw [s.full x hx hxi, one_mul]
        exact hm y hy


/-- The greatest proper weight index on the right adds to the top index
on the left to give precisely the exceptional index plus the top right index. -/
theorem upper_complement (s : Single p i) :
    ∃ j ∈ q.support, p.natDegree + j = i + q.natDegree ∧ q.coeff j = 1 - p.coeff i ∧
      ∀ v ∈ q.support, q.coeff v < 1 → v ≤ j := by
  classical
  have hi := weight_mem s.pos
  have hp := leading_mem h.mp
  have hq := leading_mem h.mq
  have small : p.coeff i * q.coeff q.natDegree < 1 := by
    rw [h.mq.coeff_natDegree, mul_one]
    exact s.lt
  let B := q.support.filter (fun z => q.coeff z < 1)
  have into : ∀ x y, (x,y) ∈ mates p q i q.natDegree → y ∈ B := by
    intro x y hz
    obtain ⟨hx,hy,_,hne⟩ := mem_mates.mp hz
    have bound := mate_le h hi hq hz
    rw [s.full x hx hne, one_mul, h.mq.coeff_natDegree, mul_one] at bound
    exact mem_filter.mpr ⟨hy,by linarith [s.pos]⟩
  obtain ⟨u,v,hz⟩ := exists_mate h hi hq small
  have hB : B.Nonempty := ⟨v, into u v hz⟩
  let j := B.max' hB
  have hjB : j ∈ B := B.max'_mem hB
  obtain ⟨hj,smallj⟩ := mem_filter.mp hjB
  have hmax : ∀ x ∈ B, x ≤ j := fun x hx => B.le_max' x hx
  have le : p.natDegree + j ≤ i + q.natDegree := by
    obtain ⟨x,y,hxy⟩ := exists_mate h hp hj (by rwa [h.mp.coeff_natDegree, one_mul])
    obtain ⟨hx,hy,eq,ne⟩ := mem_mates.mp hxy
    have hx' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hx)
    by_cases xi : x = i
    · have hy' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hy)
      omega
    · have b := mate_le h hp hj hxy
      rw [s.full x hx xi, one_mul, h.mp.coeff_natDegree, one_mul] at b
      have yj := hmax y (mem_filter.mpr ⟨hy,by linarith [coeff_pos_of_mem h.qp hj]⟩)
      omega
  have uniq : ∀ x y, (x,y) ∈ mates p q i q.natDegree → x = p.natDegree ∧ y = j := by
    intro x y hxy
    obtain ⟨hx,_,eq,_⟩ := mem_mates.mp hxy
    have hx' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hx)
    have hy' := hmax y (into x y hxy)
    omega
  obtain ⟨rfl,rfl⟩ := uniq u v hz
  have single : mates p q i q.natDegree = {(p.natDegree,j)} := by
    ext ⟨x,y⟩
    rw [mem_singleton]
    exact ⟨fun hxy => Prod.ext (uniq x y hxy).1 (uniq x y hxy).2, fun e => e.symm ▸ hz⟩
  have tot := sum_mates h hi hq
  rw [single, sum_singleton] at tot
  change p.coeff p.natDegree * q.coeff j = _ at tot
  rw [h.mp.coeff_natDegree, one_mul, h.mq.coeff_natDegree, mul_one] at tot
  exact ⟨j,hj,(mem_mates.mp hz).2.2.1,tot, fun v hv lt => hmax v (mem_filter.mpr ⟨hv,lt⟩)⟩

/-- A second full coefficient on the left gives a weight at most the
exceptional coefficient on the right. -/
theorem small_companion (s : Single p i) :
    ∃ v ∈ q.support, q.coeff v ≤ p.coeff i := by
  have hi := weight_mem s.pos
  have hq := leading_mem h.mq
  have hr : q.support.Nonempty := ⟨_,hq⟩
  let r := q.support.min' hr
  have hr' : r ∈ q.support := q.support.min'_mem hr
  have bq := coeff_bound h.mp h.qp h.pp (by simpa [mul_comm] using h.binary) r
  have small : p.coeff i * q.coeff r < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left bq s.pos.le) s.lt
  obtain ⟨l,y,hly⟩ := exists_mate h hi hr' small
  obtain ⟨hl,hy,ly,ne⟩ := mem_mates.mp hly
  have ry : r ≤ y := q.support.min'_le y hy
  have hi' := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  have lk : p.natDegree ≠ l := by omega
  have full := s.full l hl ne
  obtain ⟨j,hj,eq,w,_⟩ := upper_complement h s
  obtain ⟨u,v,hz⟩ := exists_mate h hl hj (by rw [full,one_mul,w]; linarith [s.pos])
  obtain ⟨hu,hv,uv,_⟩ := mem_mates.mp hz
  have ne' : u ≠ i := by
    intro hui
    have bad : (p.natDegree,v) ∈ mates p q l q.natDegree :=
      mem_mates.mpr ⟨leading_mem h.mp,hv,by omega,lk⟩
    have b := mate_le h hl hq bad
    rw [h.mp.coeff_natDegree, one_mul, full, h.mq.coeff_natDegree] at b
    linarith [coeff_pos_of_mem h.qp hv]
  have b := mate_le h hl hj hz
  rw [s.full u hu ne', one_mul, full, one_mul, w] at b
  exact ⟨v,hv,by linarith⟩


/-- Any common lower bound for the positive weights must satisfy both
the affine-orbit inequality and the sharper universal quadratic bound. -/
theorem bound_of_single (s : Single p i) (m : ℝ) (hm : ∀ j ∈ q.support, m ≤ q.coeff j) :
    2*m ≤ 1 - p.coeff i + (p.coeff i)^2 ∧ m ≤ (3 - Real.sqrt 5)/2 := by
  obtain ⟨j,hj,_,w,_⟩ := upper_complement h s
  obtain ⟨v,hv,small⟩ := small_companion h s
  have hma := (hm v hv).trans small
  have hw : 1 - p.coeff i ∈ q.support.image q.coeff := mem_image.mpr ⟨j,hj,w⟩
  obtain ⟨strong,quad⟩ := weight_bound (p.coeff i) m s.pos s.lt
      (q.support.image q.coeff) hw (by
        intro y hy
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
        exact hm k hk) hma (by
        intro y hy
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
        exact step h s m hm hk)
  refine ⟨strong,?_⟩
  have sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : m ≤ 1 := hma.trans s.lt.le
  by_contra! bad
  have h1 : 0 < Real.sqrt 5 - (3 - 2*m) := by linarith
  have h2 : 0 < Real.sqrt 5 + (3 - 2*m) := by linarith [Real.sqrt_nonneg (5 : ℝ)]
  nlinarith [mul_pos h1 h2]

omit h in
/-- Letac's polynomial setting with exactly one exceptional coefficient
on the first factor. There is a positive coefficient at most (3-√5)/2
on the second factor and at most (1-a+a²)/2 for that exceptional a. -/
theorem one_exceptional_weight (P Q : ℝ[X]) (mp : P.Monic) (mq : Q.Monic)
    (pp : ∀ n, 0 ≤ P.coeff n) (qp : ∀ n, 0 ≤ Q.coeff n) (binary : ZeroOne (P*Q))
    (k : ℕ) (pos : 0 < P.coeff k) (lt : P.coeff k < 1)
    (full : ∀ u ∈ P.support, u ≠ k → P.coeff u = 1) :
    ∃ j, 0 < Q.coeff j ∧ Q.coeff j ≤ (1 - P.coeff k + (P.coeff k)^2)/2 ∧
      Q.coeff j ≤ (3 - Real.sqrt 5)/2 := by
  have nonempty : Q.support.Nonempty := ⟨_,leading_mem mq⟩
  obtain ⟨j,hj,minimal⟩ := exists_min_image Q.support Q.coeff nonempty
  have hu : Uniform P Q := ⟨mp,mq,pp,qp,binary⟩
  have hs : Single P k := ⟨pos,lt,full⟩
  obtain ⟨first,second⟩ := bound_of_single hu hs (Q.coeff j) minimal
  exact ⟨j, coeff_pos_of_mem qp hj, by linarith, second⟩

def parents (D V : Finset ℤ) (z : ℤ) : Finset ℤ := V.filter (fun x => z - x ∈ D)
def children (D V : Finset ℤ) (x : ℤ) : Finset ℤ := V.filter (fun z => z - x ∈ D)

noncomputable def low (V : Finset ℤ) (w : ℤ → ℝ) :=
  V.filter (fun x => w x < 1/2)
noncomputable def high (V : Finset ℤ) (w : ℤ → ℝ) :=
  V.filter (fun x => 1/2 < w x ∧ w x < 1)

structure Frame (D V : Finset ℤ) (w : ℤ → ℝ) (a m : ℝ) : Prop where
  oneThird : 1/3 < m
  ma : m ≤ a
  mb : m ≤ 1-a
  nh : a ≠ 1/2
  supp : ∀ z, z ∈ V ↔ w z ≠ 0
  bounds : ∀ z ∈ V, m ≤ w z ∧ w z ≤ 1 ∧ w z ≠ 1/2
  row : ∀ z, z ∈ V ∨ (parents D V z).Nonempty →
    a*w z + ∑ x ∈ parents D V z, w x = 1
  neg : ∃ d ∈ D, d < 0
  top : ∃ b g, w b = 1-a ∧ w g = 1 ∧ g-b ∈ D ∧
    ∀ z ∈ V, w z < 1 → z ≤ b



namespace Shift

noncomputable def support (q : ℝ[X]) : Finset ℤ := q.support.image (fun j : ℕ => (j:ℤ))
noncomputable def shifts (p : ℝ[X]) (i : ℕ) : Finset ℤ :=
  (p.support.erase i).image (fun u : ℕ => (u:ℤ) - i)
noncomputable def extend (q : ℝ[X]) (z : ℤ) : ℝ :=
  if 0 ≤ z then q.coeff z.toNat else 0
noncomputable def others (p q : ℝ[X]) (i n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun t => t.1 ∈ p.support ∧ t.2 ∈ q.support ∧ t.1 ≠ i)

variable {z : ℤ} {n : ℕ}

omit h in
@[simp] lemma on_nat (q : ℝ[X]) (j : ℕ) : extend q j = q.coeff j := by simp [extend]

omit h in
lemma supp (q : ℝ[X]) (z : ℤ) : z ∈ support q ↔ extend q z ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [on_nat]
    exact Polynomial.mem_support_iff.mp hv
  · intro hz
    by_cases h0 : 0 ≤ z
    · rw [extend,if_pos h0] at hz
      exact mem_image.mpr ⟨z.toNat,Polynomial.mem_support_iff.mpr hz,by omega⟩
    · simp [extend,h0] at hz

omit h in
lemma other_iff : (u,v) ∈ others p q i n ↔
    u+v = n ∧ u ∈ p.support ∧ v ∈ q.support ∧ u ≠ i := by
  simp [others]

omit h in
lemma translated (s : Single p i) (e : z + i = (n:ℤ)) :
    (∑ t ∈ others p q i n, p.coeff t.1 * q.coeff t.2) =
    ∑ x ∈ parents (shifts p i) (support q) z, extend q x := by
  refine sum_bij (fun t _ => (t.2:ℤ)) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ ht
    obtain ⟨eq,hu,hv,ne⟩ := other_iff.mp ht
    refine mem_filter.mpr ⟨mem_image.mpr ⟨v,hv,rfl⟩,mem_image.mpr ⟨u,mem_erase.mpr ⟨ne,hu⟩,?_⟩⟩
    dsimp
    omega
  · rintro ⟨u,v⟩ ht ⟨u',v'⟩ ht' eq
    have one := (other_iff.mp ht).1
    have two := (other_iff.mp ht').1
    dsimp at eq
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro x hx
    obtain ⟨hv,hu⟩ := mem_filter.mp hx
    obtain ⟨v,hqv,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,eq⟩ := mem_image.mp hu
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    exact ⟨(u,v),other_iff.mpr ⟨by omega,hu,hqv,ne⟩,rfl⟩
  · rintro ⟨u,v⟩ ht
    obtain ⟨_,hu,_,ne⟩ := other_iff.mp ht
    change p.coeff u * q.coeff v = extend q v
    rw [s.full u hu ne,one_mul,on_nat]

lemma row (s : Single p i) (hz : z ∈ support q ∨
    (parents (shifts p i) (support q) z).Nonempty) :
    p.coeff i * extend q z + ∑ x ∈ parents (shifts p i) (support q) z, extend q x = 1 := by
  by_cases hv : z ∈ support q
  · obtain ⟨v,hqv,rfl⟩ := mem_image.mp hv
    have eq : others p q i (i+v) = mates p q i v := by
      ext ⟨r,t⟩
      rw [other_iff,mem_mates]
      tauto
    rw [on_nat,← translated (n := i+v) s (by omega),eq,sum_mates h (weight_mem s.pos) hqv]
    ring
  · obtain ⟨x,hx⟩ := hz.resolve_left hv
    obtain ⟨vx,dx⟩ := mem_filter.mp hx
    obtain ⟨v,hq,rfl⟩ := mem_image.mp vx
    obtain ⟨u,hu,eq⟩ := mem_image.mp dx
    have hp := (mem_erase.mp hu).2
    have ez : z + i = ((u+v:ℕ):ℤ) := by omega
    have all : others p q i (u+v) = (antidiagonal (u+v)).filter
        (fun t : ℕ × ℕ => t.1 ∈ p.support ∧ t.2 ∈ q.support) := by
      ext ⟨r,t⟩
      rw [other_iff,mem_filter]
      simp only [Finset.mem_antidiagonal]
      refine ⟨fun e => ⟨e.1,e.2.1,e.2.2.1⟩,?_⟩
      rintro ⟨he,hr,ht⟩
      refine ⟨he,hr,ht,?_⟩
      intro ri
      exact hv (mem_image.mpr ⟨t,ht,by omega⟩)
    have zero : extend q z = 0 := not_ne_iff.mp (mt (supp q z).mpr hv)
    rw [zero,mul_zero,zero_add,← translated s ez,all,← sum_on_fiber]
    exact one_at_sum h.pp h.qp h.binary hp hq

lemma negative (s : Single p i) : ∃ d ∈ shifts p i, d < 0 := by
  have hr : q.support.Nonempty := ⟨_,leading_mem h.mq⟩
  let r := q.support.min' hr
  have hr' : r ∈ q.support := q.support.min'_mem hr
  have bq := coeff_bound h.mp h.qp h.pp (by simpa [mul_comm] using h.binary) r
  have small : p.coeff i * q.coeff r < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left bq s.pos.le) s.lt
  obtain ⟨l,y,hly⟩ := exists_mate h (weight_mem s.pos) hr' small
  obtain ⟨hl,hy,ly,ne⟩ := mem_mates.mp hly
  have ry : r ≤ y := q.support.min'_le y hy
  exact ⟨(l:ℤ)-i,mem_image.mpr ⟨l,mem_erase.mpr ⟨ne,hl⟩,rfl⟩,by omega⟩

end Shift

end Dice

namespace Dice
open Finset Polynomial OMA.S_arxiv_2209_09843



-- Used for the narrow-import research build. From Mathlib/RingTheory/Polynomial/IsIntegral.lean
-- in mathlib4 0df444a360eaa60ab8c11dca51a86af692955474, lines 33–72.
-- Copyright (c) 2025 Andrew Yang. All rights reserved. Apache 2.0.
section Auxiliary
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]


private lemma isIntegral_coeff_prod
    (s : Finset ι) (p : ι → S[X]) (H : ∀ i ∈ s, ∀ j, IsIntegral R ((p i).coeff j)) (j : ℕ) :
    IsIntegral R ((s.prod p).coeff j) := by
  classical
  induction s using Finset.induction generalizing j with
  | empty => simp [coeff_one, apply_ite, isIntegral_zero, isIntegral_one]
  | insert a s has IH =>
    rw [Finset.prod_insert has, coeff_mul]
    exact IsIntegral.sum _ fun i hi ↦ .mul (H _ (by simp) _) (IH (fun _ _ ↦ H _ (by aesop)) _)

private lemma isIntegral_coeff_of_factors (p : S[X])
    (hpmon : IsIntegral R p.leadingCoeff) (hp : p.Splits)
    (hpr : ∀ x, p.IsRoot x → IsIntegral R x) (i : ℕ) :
    IsIntegral R (p.coeff i) := by
  classical
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp hp
  rw [hm, Multiset.prod_eq_prod_coe, coeff_C_mul]
  refine .mul hpmon (isIntegral_coeff_prod _ _ ?_ _)
  have H {x} (hx : x ∈ m) : p.IsRoot x := by
    rw [IsRoot, hm, eval_mul, eval_multiset_prod, Multiset.prod_eq_zero, mul_zero]
    simpa [sub_eq_zero]
  rintro ⟨a, ⟨i, hi⟩⟩ -
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (i.zero_le.trans_lt hi))
  simp [coeff_X, coeff_C, IsIntegral.sub, apply_ite (IsIntegral R),
    isIntegral_one, isIntegral_zero, hpr x (H hx)]

open scoped TensorProduct in
@[stacks 00H6 "(1)"]
private lemma isIntegral_coeff_of_dvd (p : R[X]) (q : S[X]) (hp : p.Monic) (hq : q.Monic)
    (H : q ∣ p.map (algebraMap R S)) (i : ℕ) : IsIntegral R (q.coeff i) := by
  nontriviality S
  obtain ⟨T, _, _, _, _, _, hqT⟩ := hq.exists_splits_map
  algebraize [(algebraMap S T).comp (algebraMap R S)]
  refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom R S T)
    (FaithfulSMul.algebraMap_injective S _)).mp ?_
  rw [IsScalarTower.coe_toAlgHom', ← coeff_map]
  refine isIntegral_coeff_of_factors _ (by simp [hq.map, isIntegral_one]) hqT ?_ i
  intro x hx
  exact ⟨p, hp, by simpa using! aeval_eq_zero_of_dvd_aeval_eq_zero (x := x) H (by simp_all)⟩


end Auxiliary

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/arxiv-2209.09843.R1.lean#L28-L39 (via LTS Wiki)
lemma coeff_integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ZeroOne (P*Q)) (i : ℕ) : IsIntegral ℤ (P.coeff i) := by
  have liftable : P*Q ∈ lifts (algebraMap ℤ ℝ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    rcases binary j with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨f,hf⟩ := (mem_lifts _).mp liftable
  have monic : f.Monic := monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)
    (hf.symm ▸ hp.mul hq)
  exact isIntegral_coeff_of_dvd f P monic hp (hf.symm ▸ dvd_mul_right P Q) i


lemma no_half {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ZeroOne (P*Q)) (i : ℕ) : P.coeff i ≠ 1 / 2 := by
  intro eq
  have hint := coeff_integral hp hq binary i
  rw [eq] at hint
  have hrat : IsIntegral ℤ (1 / 2 : ℚ) := by
    apply (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp
    simpa using hint
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have he : (2:ℚ) * z = 1 := by
    change (z:ℚ) = 1 / 2 at hz
    linarith
  have ha : 2 * z = 1 := by exact_mod_cast he
  omega

end Dice

/-!
# A counting obstruction for one submaximal label

Translate that label on the first die to zero. Its weight is a. The
remaining labels form D, all with weight one. V is the support of the
second die, with weights w. At z the total mass is a w(z) plus the
weights of the parents of z. We count parents and children separately.
-/

namespace Dice
open Finset

variable {D V : Finset ℤ} {w : ℤ → ℝ} {a m : ℝ} {x y z b g : ℤ}

@[simp] lemma par : x ∈ parents D V z ↔ x ∈ V ∧ z-x ∈ D := mem_filter
@[simp] lemma ch : z ∈ children D V x ↔ z ∈ V ∧ z-x ∈ D := mem_filter
@[simp] lemma lo : x ∈ low V w ↔ x ∈ V ∧ w x < 1/2 := mem_filter
@[simp] lemma hi : x ∈ high V w ↔ x ∈ V ∧ 1/2 < w x ∧ w x < 1 := mem_filter

variable (h : Frame D V w a m)
include h

lemma apos : 0 < a := by linarith [h.oneThird,h.ma]
lemma altone : a < 1 := by linarith [h.oneThird,h.mb]
lemma wpos (hx : x ∈ V) : 0 < w x := by linarith [h.oneThird,(h.bounds x hx).1]
lemma wzero (hx : x ∉ V) : w x = 0 := not_ne_iff.mp (mt (h.supp x).mpr hx)
lemma wnonneg (z : ℤ) : 0 ≤ w z := by
  by_cases hz : z ∈ V
  · exact (wpos h hz).le
  · exact (wzero h hz).ge

lemma has_mass (hx : x ∈ parents D V z) :
    a*w z + ∑ u ∈ parents D V z, w u = 1 := h.row z (Or.inr ⟨x,hx⟩)

lemma weight_le (hx : x ∈ parents D V z) : a*w z + w x ≤ 1 := by
  rw [← has_mass h hx]
  exact add_le_add_right (single_le_sum (f := w) (fun u _ => wnonneg h u) hx) _

lemma card_mass (z : ℤ) :
    ((parents D V z).card : ℝ) * m ≤ 1 - a*w z := by
  by_cases hn : (parents D V z).Nonempty
  · have total := h.row z (Or.inr hn)
    calc
      _ = ∑ _x ∈ parents D V z, m := by simp
      _ ≤ ∑ u ∈ parents D V z, w u := by
        exact sum_le_sum (fun u hu => (h.bounds u (par.mp hu).1).1)
      _ = _ := by linarith
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul]
    by_cases hz : z ∈ V
    · nlinarith [h.oneThird, h.mb, (h.bounds z hz).2.1, apos h]
    · rw [wzero h hz]
      norm_num

lemma two_parents_max (z : ℤ) : (parents D V z).card ≤ 2 := by
  by_contra! bad
  have three : (3:ℝ) ≤ (parents D V z).card := by
    exact_mod_cast (show 3 ≤ (parents D V z).card by omega)
  have hm : 0 < m := by linarith [h.oneThird]
  linarith [card_mass h z, mul_le_mul_of_nonneg_right three hm.le,
    h.oneThird, mul_nonneg (apos h).le (wnonneg h z)]

lemma pair_row (hx : x ∈ parents D V z) (hy : y ∈ parents D V z) (ne : x ≠ y) :
    a*w z + (w x + w y) = 1 := by
  have sub : ({x,y} : Finset ℤ) ⊆ parents D V z := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have eq : ({x,y} : Finset ℤ) = parents D V z :=
    eq_of_subset_of_card_le sub (by simpa [ne] using two_parents_max h z)
  have hr := has_mass h hx
  rwa [← eq, sum_pair ne] at hr

lemma pair_join (hx : x ∈ parents D V z) (hy : y ∈ parents D V z) (ne : x ≠ y)
    (lt : w x + w y < 1) : z ∈ V := by
  by_contra absent
  have hr := pair_row h hx hy ne
  rw [wzero h absent] at hr
  linarith

/-- Three small successors force three distinct parents two steps later. -/
theorem few_low (u : ℤ) : (children D (low V w) u).card ≤ 2 := by
  by_contra! bad
  obtain ⟨i,j,k,hi',hj',hk',ij,ik,jk⟩ := two_lt_card_iff.mp bad
  have combine : ∀ l ∈ children D (low V w) u, ∀ r ∈ children D (low V w) u, l ≠ r →
      l+r-u ∈ V := by
    intro l hl r hr ne
    obtain ⟨⟨hlv,hlo⟩,hld⟩ := ch.mp hl |>.imp lo.mp id
    obtain ⟨⟨hrv,hro⟩,hrd⟩ := ch.mp hr |>.imp lo.mp id
    exact pair_join h (z := l+r-u) (par.mpr ⟨hlv, by rw [show l+r-u-l = r-u by omega]; exact hrd⟩)
      (par.mpr ⟨hrv, by rw [show l+r-u-r = l-u by omega]; exact hld⟩) ne (by linarith)
  let t := i+j+k-u-u
  have too : 2 < (parents D V t).card := by
    apply two_lt_card_iff.mpr
    refine ⟨i+j-u, i+k-u, j+k-u, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · exact par.mpr ⟨combine i hi' j hj' ij, by rw [show t - (i+j-u) = k-u by dsimp [t]; omega]; exact (ch.mp hk').2⟩
    · exact par.mpr ⟨combine i hi' k hk' ik, by rw [show t - (i+k-u) = j-u by dsimp [t]; omega]; exact (ch.mp hj').2⟩
    · exact par.mpr ⟨combine j hj' k hk' jk, by rw [show t - (j+k-u) = i-u by dsimp [t]; omega]; exact (ch.mp hi').2⟩
  exact (two_parents_max h t).not_gt too

theorem few_heavy (u : ℤ) : (children D (high V w) u).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi' j hj'
  by_contra ne
  obtain ⟨⟨hiv,hio,_⟩,hid⟩ := ch.mp hi' |>.imp hi.mp id
  obtain ⟨⟨hjv,hjo,_⟩,hjd⟩ := ch.mp hj' |>.imp hi.mp id
  have hr := pair_row h (z := i+j-u)
    (par.mpr ⟨hiv, by rw [show i+j-u-i = j-u by omega]; exact hjd⟩)
    (par.mpr ⟨hjv, by rw [show i+j-u-j = i-u by omega]; exact hid⟩) ne
  linarith [mul_nonneg (apos h).le (wnonneg h (i+j-u))]


lemma is_top (hb : w b = 1-a) : b ∈ V := (h.supp b).mpr (by linarith [altone h])
lemma is_unit (hg : w g = 1) : g ∈ V := (h.supp g).mpr (by linarith)

lemma unit_child (hg : w g = 1) (d : g-b ∈ D)
    (hz : z ∈ children D V b) : z = g := by
  by_contra ne
  obtain ⟨hzv,hzd⟩ := ch.mp hz
  have eq := pair_row h (z := z+g-b)
    (par.mpr ⟨hzv,by rw [show z+g-b-z = g-b by omega]; exact d⟩)
    (par.mpr ⟨is_unit h hg,by rw [show z+g-b-g = z-b by omega]; exact hzd⟩) ne
  linarith [wpos h hzv, mul_nonneg (apos h).le (wnonneg h (z+g-b))]

lemma sibling (hb : w b = 1-a) (hg : w g = 1) (d : g-b ∈ D)
    (hx : x ∈ parents D V b) (hy : y ∈ children D V x) (ne : y ≠ b) :
    w y = a := by
  obtain ⟨hyv,hyd⟩ := ch.mp hy
  have eq := pair_row h (z := y+b-x)
    (par.mpr ⟨hyv,by rw [show y+b-x-y = b-x by omega]; exact (par.mp hx).2⟩)
    (par.mpr ⟨is_top h hb,by rw [show y+b-x-b = y-x by omega]; exact hyd⟩) ne
  by_cases hm : y+b-x ∈ V
  · have eg := unit_child h hg d (z := y+b-x) (ch.mpr ⟨hm,
      by rw [show y+b-x-b = y-x by omega]; exact hyd⟩)
    rw [eg,hg] at eq
    linarith [wpos h hyv]
  · rw [wzero h hm] at eq
    linarith

lemma big_parent (hx : x ∈ parents D V z) (big : 1-m < w x) :
    parents D V z = {x} ∧ a*w z + w x = 1 := by
  have eq : parents D V z = {x} := by
    ext y
    simp only [mem_singleton]
    refine ⟨fun hy => ?_, fun e => e.symm ▸ hx⟩
    by_contra ne
    have total := pair_row h hy hx ne
    linarith [(h.bounds y (par.mp hy).1).1, mul_nonneg (apos h).le (wnonneg h z)]
  have sum := has_mass h hx
  rw [eq, sum_singleton] at sum
  exact ⟨eq,sum⟩

lemma all_siblings (hx : x ∈ parents D V z) (big : 1-m < w x)
    (hz : z ∈ V) {d : ℤ} (hd : d ∈ D) : x+d ∈ V ∧ w (x+d) = w z := by
  have h1 := (big_parent h hx big).2
  have h2 := (big_parent h (z := x+d)
    (par.mpr ⟨(par.mp hx).1, by simpa using hd⟩) big).2
  have hw : w (x+d) = w z := mul_left_cancel₀ (apos h).ne' (by linarith : a*w (x+d) = a*w z)
  exact ⟨(h.supp _).mpr (hw.symm ▸ (wpos h hz).ne'),hw⟩

lemma parent_count (hz : z ∈ V) (hn : ∀ x ∈ parents D V z, w x ≤ 1-m)
    (lt : a*w z < m) : (parents D V z).card = 2 := by
  have upper := two_parents_max h z
  have total := h.row z (Or.inl hz)
  by_contra bad
  have cases : (parents D V z).card = 0 ∨ (parents D V z).card = 1 := by omega
  rcases cases with e | e
  · rw [card_eq_zero.mp e, sum_empty] at total
    linarith [h.mb,apos h]
  · obtain ⟨x,he⟩ := card_eq_one.mp e
    have hh := hn x (by rw [he]; simp)
    rw [he,sum_singleton] at total
    linarith

theorem many_steps : 2 < D.card := by
  obtain ⟨b,g,hb,hg,d,top⟩ := h.top
  obtain ⟨n,hn,neg⟩ := h.neg
  have bv := is_top h hb
  have upper : ∀ x ∈ parents D V b, 0 ≤ b-x := by
    intro x hx
    have lt : w x < 1 := by linarith [weight_le h hx, mul_pos (apos h) (wpos h bv)]
    exact sub_nonneg.mpr (top x (par.mp hx).1 lt)
  have ordinary : ∀ x ∈ parents D V b, w x ≤ 1-m := by
    intro x hx
    by_contra! big
    obtain ⟨mem,eq⟩ := all_siblings h hx big bv hn
    have hch : x+n ∈ children D V x := ch.mpr ⟨mem,by simpa using hn⟩
    have ne : x+n ≠ b := by have := upper x hx; omega
    have result := sibling h hb hg d hx hch ne
    exact h.nh (by linarith)
  have lt : a*w b < m := by rw [hb]; nlinarith [sq_nonneg (a-1/2), h.oneThird]
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (parent_count h bv ordinary lt)
  have hx : x ∈ parents D V b := by simp [eq]
  have hy : y ∈ parents D V b := by simp [eq]
  have xx := upper x hx
  have yy := upper y hy
  exact two_lt_card_iff.mpr ⟨b-x,b-y,n,(par.mp hx).2,(par.mp hy).2,hn,
    by omega,by omega,by omega⟩

theorem ordinary_parent (hz : z ∈ V) (hx : x ∈ parents D V z) : w x ≤ 1-m := by
  by_contra! big
  have force : ∀ d ∈ D, x+d ∈ V ∧ w (x+d) = w z :=
    fun _ hd => all_siblings h hx big hz hd
  obtain ⟨r,s,t,hr,hs,ht,rs,rt,st⟩ := two_lt_card_iff.mp (many_steps h)
  have lt : w z < 1/2 := by
    have eq := pair_row h (z := x+r+s)
      (par.mpr ⟨(force r hr).1,by rw [show x+r+s-(x+r) = s by omega]; exact hs⟩)
      (par.mpr ⟨(force s hs).1,by rw [show x+r+s-(x+s) = r by omega]; exact hr⟩)
      (by omega : x+r ≠ x+s)
    rw [(force r hr).2,(force s hs).2] at eq
    exact lt_of_le_of_ne (by linarith [mul_nonneg (apos h).le (wnonneg h (x+r+s))])
      (h.bounds z hz).2.2
  have small : ∀ d ∈ D, x+d ∈ children D (low V w) x := by
    intro d hd
    exact ch.mpr ⟨lo.mpr ⟨(force d hd).1, by rwa [(force d hd).2]⟩, by simpa using hd⟩
  exact (few_low h x).not_gt (two_lt_card_iff.mpr
    ⟨x+r,x+s,x+t,small r hr, small s hs, small t ht,by omega,by omega,by omega⟩)


omit h in
lemma exchange (D U T : Finset ℤ) (r : ℤ → ℝ) :
    ∑ z ∈ T, ∑ x ∈ parents D U z, r x =
    ∑ x ∈ U, ((children D T x).card : ℝ) * r x := by
  simp only [parents, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [← sum_filter]
  simp [children]

omit h in
lemma exchange_card (D U T : Finset ℤ) :
    ∑ z ∈ T, ((parents D U z).card : ℝ) =
    ∑ x ∈ U, ((children D T x).card : ℝ) := by
  simpa using exchange D U T (fun _ => 1)

section StrictGap
variable (gap : 1/2 < m + a*m)
include gap

lemma two_small_inputs (hz : z ∈ V) (small : a*w z < m) :
    parents D (low V w) z = parents D V z ∧ (parents D V z).card = 2 := by
  have two := parent_count h hz (fun _ hx => ordinary_parent h hz hx) small
  have claim : ∀ x ∈ parents D V z, w x < 1/2 := by
    intro x hx
    obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
    have hu : u ∈ parents D V z := by simp [eq]
    have hv : v ∈ parents D V z := by simp [eq]
    have hr := pair_row h hu hv ne
    have hu' := (h.bounds u (par.mp hu).1).1
    have hv' := (h.bounds v (par.mp hv).1).1
    have bd := mul_le_mul_of_nonneg_left (h.bounds z hz).1 (apos h).le
    rw [eq, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith [gap]
  refine ⟨?_,two⟩
  ext x
  exact ⟨fun hx => par.mpr ⟨(lo.mp (par.mp hx).1).1,(par.mp hx).2⟩,
    fun hx => par.mpr ⟨lo.mpr ⟨(par.mp hx).1,claim x hx⟩,(par.mp hx).2⟩⟩

lemma low_inputs (hz : z ∈ low V w) :
    parents D (low V w) z = parents D V z ∧ (parents D V z).card = 2 := by
  obtain ⟨hv,hw⟩ := lo.mp hz
  exact two_small_inputs h gap hv (by nlinarith [h.oneThird,h.mb,apos h])

lemma low_count (hz : z ∈ low V w) : (parents D (low V w) z).card = 2 := by
  rw [(low_inputs h gap hz).1,(low_inputs h gap hz).2]

/-- Double counting forces every small label to have two small successors. -/
theorem two_low_outputs (hx : x ∈ low V w) :
    (children D (low V w) x).card = 2 := by
  let L := low V w
  have equal : (∑ u ∈ L, ((children D L u).card : ℝ)) = ∑ _u ∈ L, (2:ℝ) := by
    rw [← exchange_card]
    exact sum_congr rfl fun z hz => by rw [show (parents D L z).card = 2 from low_count h gap hz]; norm_num
  by_contra bad
  have strict : (children D L x).card < 2 := lt_of_le_of_ne (few_low h x) bad
  have absurdity : (∑ u ∈ L, ((children D L u).card : ℝ)) < ∑ _u ∈ L, (2:ℝ) :=
    sum_lt_sum (fun u _ => by exact_mod_cast few_low h u)
      ⟨x,hx,by exact_mod_cast strict⟩
  exact absurdity.ne equal

theorem exceptional_small : a < 1/2 := by
  obtain ⟨b,g,hb,hg,d,_⟩ := h.top
  by_contra! bad
  have lt : 1/2 < a := lt_of_le_of_ne bad h.nh.symm
  have bl : b ∈ low V w := lo.mpr ⟨is_top h hb,by linarith⟩
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (two_low_outputs h gap bl)
  have uniq : ∀ z ∈ children D (low V w) b, z = g := by
    intro z hz
    obtain ⟨hzv,hzd⟩ := ch.mp hz
    exact unit_child h hg d (ch.mpr ⟨(lo.mp hzv).1,hzd⟩)
  exact ne ((uniq x (by simp [eq])).trans (uniq y (by simp [eq])).symm)

omit gap in
lemma proper_bound (hx : x ∈ V) (lt : w x < 1) : w x ≤ 1-m := by
  by_contra! big
  obtain ⟨d,hd,_⟩ := h.neg
  have hp : x ∈ parents D V (x+d) := par.mpr ⟨hx, by simpa using hd⟩
  have hz : x+d ∈ V := (h.supp _).mpr (by
    have h1 := (big_parent h hp big).2
    intro e
    rw [e] at h1
    linarith)
  exact big.not_ge (ordinary_parent h hz hp)

theorem proper_inputs (hz : z ∈ V) (lt : w z < 1) :
    parents D (low V w) z = parents D V z ∧ (parents D V z).card = 2 := by
  apply two_small_inputs h gap hz
  have up := proper_bound h hz lt
  nlinarith [mul_lt_mul_of_pos_right (exceptional_small h gap) (wpos h hz), h.oneThird]

theorem high_count (hz : z ∈ high V w) : (parents D (low V w) z).card = 2 := by
  obtain ⟨hv,_,lt⟩ := hi.mp hz
  rw [(proper_inputs h gap hv lt).1, (proper_inputs h gap hv lt).2]


noncomputable def steps (D V : Finset ℤ) (w : ℤ → ℝ) (x : ℤ) : Finset ℤ :=
  (children D (low V w) x).image (fun z => z-x)

lemma step_card (hx : x ∈ low V w) : (steps D V w x).card = 2 := by
  have inj : Function.Injective (fun z : ℤ => z-x) := by
    intro u v e
    dsimp at e
    omega
  rw [steps, card_image_of_injective _ inj, two_low_outputs h gap hx]

lemma step_info (hb : w b = 1-a) (hg : w g = 1) (d : g-b ∈ D)
    (hx : x ∈ parents D (low V w) b) {e : ℤ} (he : e ∈ steps D V w x) :
    e ∈ D ∧ e ≠ g-b ∧ x+e ∈ parents D V (b+e) ∧ w (x+e) = a := by
  obtain ⟨z,hz,ze⟩ := mem_image.mp he
  have hv := (lo.mp (ch.mp hz).1).1
  have ne : z ≠ b := by
    intro eq
    have l := (lo.mp (ch.mp hz).1).2
    rw [eq,hb] at l
    linarith [exceptional_small h gap]
  have px : x ∈ parents D V b := par.mpr ⟨(lo.mp (par.mp hx).1).1,(par.mp hx).2⟩
  have wt := sibling h hb hg d px (ch.mpr ⟨hv,(ch.mp hz).2⟩) ne
  have de : e ∈ D := ze ▸ (ch.mp hz).2
  have hparent : x+e ∈ parents D V (b+e) := by
    apply par.mpr
    exact ⟨by rwa [show x+e = z by omega],by rw [show b+e-(x+e) = b-x by omega]; exact (par.mp hx).2⟩
  refine ⟨de,?_,hparent,by rwa [show x+e = z by omega]⟩
  intro eq
  have q := pair_row h hparent (y := b)
    (par.mpr ⟨is_top h hb, by simpa using de⟩) (by omega)
  rw [show b+e = g by omega, hg, show x+e = z by omega] at q
  linarith [wpos h hv]

/-- The two parents at the top complement use disjoint pairs of steps
to reach their low children. The step reaching the unit is a fifth. -/
theorem five_steps : 5 ≤ D.card := by
  obtain ⟨b,g,hb,hg,d,_⟩ := h.top
  have bh : b ∈ high V w :=
    hi.mpr ⟨is_top h hb, by linarith [exceptional_small h gap], by linarith [apos h]⟩
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (high_count h gap bh)
  have hx : x ∈ parents D (low V w) b := by simp [eq]
  have hy : y ∈ parents D (low V w) b := by simp [eq]
  let A := steps D V w x
  let B := steps D V w y
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨de,diff,hp,wx⟩ := step_info h gap hb hg d hx he
    obtain ⟨_,_,hq,wy⟩ := step_info h gap hb hg d hy hf
    have hv := pair_join h hp hq (by omega) (by linarith [exceptional_small h gap])
    have eg := unit_child h hg d (ch.mpr ⟨hv, by simpa using de⟩)
    exact diff (by omega)
  have sub : A ∪ B ⊆ D.erase (g-b) := by
    intro e he
    rcases mem_union.mp he with l | r
    · obtain ⟨one,two,_⟩ := step_info h gap hb hg d hx l
      exact mem_erase.mpr ⟨two,one⟩
    · obtain ⟨one,two,_⟩ := step_info h gap hb hg d hy r
      exact mem_erase.mpr ⟨two,one⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,card_erase_of_mem d] at bound
  have ca : A.card = 2 := step_card h gap (par.mp hx).1
  have cb : B.card = 2 := step_card h gap (par.mp hy).1
  omega

theorem low_mass :
    (2+a) * (∑ x ∈ low V w, w x) = ((low V w).card : ℝ) := by
  let L := low V w
  have eq : (∑ z ∈ L, (1-a*w z)) = ∑ x ∈ L, 2*w x := by
    calc
      _ = ∑ z ∈ L, ∑ x ∈ parents D L z, w x := by
        refine sum_congr rfl ?_
        intro z hz
        have row := h.row z (Or.inl (lo.mp hz).1)
        dsimp only [L]
        rw [(low_inputs h gap hz).1]
        linarith
      _ = _ := by
        rw [exchange]
        refine sum_congr rfl ?_
        intro x hx
        rw [show (children D L x).card = 2 from two_low_outputs h gap hx]
        norm_num
  rw [sum_sub_distrib, sum_const, ← mul_sum, ← mul_sum] at eq
  simp only [nsmul_eq_mul,mul_one] at eq
  change (2+a) * (∑ x ∈ L, w x) = (L.card : ℝ)
  linarith

/-- Every high label uses two low parents and each low parent can be
used at most once. Charge the deficit 1−2w to the corresponding high label. -/
theorem high_mass :
    2 * (∑ x ∈ high V w, w x) ≤ ∑ x ∈ low V w, w x := by
  let L := low V w
  let H := high V w
  have charge : (∑ z ∈ H, 2*a*w z) ≤ ∑ x ∈ L, (1-2*w x) := by
    calc
      _ = ∑ z ∈ H, ∑ x ∈ parents D L z, (1-2*w x) := by
        refine sum_congr rfl ?_
        intro z hz
        obtain ⟨hv,_,lt⟩ := hi.mp hz
        have row := h.row z (Or.inl hv)
        obtain ⟨same,two⟩ := proper_inputs h gap hv lt
        change 2*a*w z = ∑ x ∈ parents D (low V w) z, (1-2*w x)
        rw [same, sum_sub_distrib, sum_const, two, ← mul_sum]
        norm_num
        linarith
      _ ≤ _ := by
        rw [exchange D L H (fun x => 1-2*w x)]
        apply sum_le_sum
        intro x hx
        have nn : 0 ≤ 1 - 2*w x := by linarith [(lo.mp hx).2]
        have one : ((children D H x).card : ℝ) ≤ 1 := by exact_mod_cast few_heavy h x
        exact mul_le_of_le_one_left nn one
  rw [← mul_sum, sum_sub_distrib, sum_const, ← mul_sum] at charge
  simp only [nsmul_eq_mul,mul_one] at charge
  have eq : (2+a)*(∑ x ∈ L, w x) = (L.card : ℝ) := low_mass h gap
  apply le_of_mul_le_mul_left _ (apos h)
  change a*(2*(∑ x ∈ H, w x)) ≤ a*(∑ x ∈ L, w x)
  linarith

theorem many_low : 7 * ((high V w).card : ℝ) < 3 * ((low V w).card : ℝ) := by
  obtain ⟨b,g,hb,hg,d,_⟩ := h.top
  have bh : b ∈ high V w :=
    hi.mpr ⟨is_top h hb, by linarith [exceptional_small h gap], by linarith [apos h]⟩
  have positive : (0 : ℝ) < (high V w).card := by
    exact_mod_cast card_pos.mpr ⟨b,bh⟩
  have bound : ((high V w).card : ℝ) ≤ 2 * (∑ x ∈ high V w, w x) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := high V w) (f := fun _ => (1:ℝ))
      (g := fun x => 2*w x) (fun x hx => by linarith [(hi.mp hx).2.1])
  have smaller := bound.trans (high_mass h gap)
  have a3 : 1/3 < a := h.oneThird.trans_le h.ma
  have strict := mul_lt_mul_of_pos_right a3 (positive.trans_le smaller)
  linarith [low_mass h gap]


lemma exterior_bound (outside : z ∉ low V w) (outside' : z ∉ high V w) :
    (parents D (low V w) z).card ≤ (parents D (high V w) z).card := by
  by_cases hn : (parents D (low V w) z).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn, card_empty]; exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxl,hxd⟩ := par.mp hx
  obtain ⟨hxv,hxw⟩ := lo.mp hxl
  have px : x ∈ parents D V z := par.mpr ⟨hxv,hxd⟩
  have rem : a*w z + w x < 1 := by
    by_cases hz : z ∈ V
    · have q := (h.bounds z hz).2.1
      nlinarith [apos h,exceptional_small h gap]
    · rw [wzero h hz]; linarith
  have other : ∃ y ∈ parents D V z, y ≠ x := by
    by_contra! none
    have eq : parents D V z = {x} := by
      ext y
      rw [mem_singleton]
      exact ⟨none y, fun e => e.symm ▸ px⟩
    have sum := has_mass h px
    rw [eq,sum_singleton] at sum
    linarith
  obtain ⟨y,py,ne⟩ := other
  have row := pair_row h py px ne
  have hv := (par.mp py).1
  have hz : z ∉ V := by
    intro hz
    have lt : w z < 1 := by
      by_contra! ge
      have big : a*w z ≥ m := by nlinarith [h.ma,apos h]
      linarith [h.oneThird,(h.bounds x hxv).1,(h.bounds y hv).1]
    rcases lt_or_gt_of_ne (h.bounds z hz).2.2 with l | r
    · exact outside (lo.mpr ⟨hz,l⟩)
    · exact outside' (hi.mpr ⟨hz,r,lt⟩)
  rw [wzero h hz] at row
  have highy : y ∈ high V w := hi.mpr ⟨hv,by linarith,by linarith [wpos h hxv]⟩
  have many : 1 ≤ (parents D (high V w) z).card :=
    card_pos.mpr ⟨y,par.mpr ⟨highy,(par.mp py).2⟩⟩
  apply le_trans _ many
  apply card_le_one.mpr
  intro u hu v hv'
  by_contra diff
  obtain ⟨hul,hud⟩ := par.mp hu
  obtain ⟨hvl,hvd⟩ := par.mp hv'
  exact hz (pair_join h (par.mpr ⟨(lo.mp hul).1,hud⟩)
    (par.mpr ⟨(lo.mp hvl).1,hvd⟩) diff (by linarith [(lo.mp hul).2,(lo.mp hvl).2]))

omit h gap in
lemma count_all (U T : Finset ℤ) (hd : ∀ x ∈ U, ∀ d ∈ D, x+d ∈ T) :
    ∑ z ∈ T, ((parents D U z).card : ℝ) = (D.card : ℝ)*U.card := by
  rw [exchange_card]
  have size : ∀ x ∈ U, (children D T x).card = D.card := by
    intro x hx
    have eq : children D T x = D.image (fun d => x+d) := by
      ext z
      rw [ch, mem_image]
      constructor
      · exact fun ⟨_,hz⟩ => ⟨z-x,hz,by omega⟩
      · rintro ⟨d,hd',rfl⟩
        exact ⟨hd x hx d hd',by simpa using hd'⟩
    rw [eq,card_image_of_injective _ (by intro i j h'; dsimp at h'; omega)]
  calc
    _ = ∑ _x ∈ U, (D.card : ℝ) := sum_congr rfl fun x hx => by rw [size x hx]
    _ = _ := by simp [mul_comm]

omit h gap in
lemma twice (U T : Finset ℤ) (sub : U ⊆ T) :
    ∑ z ∈ T, (if z ∈ U then (2:ℝ) else 0) = 2*(U.card : ℝ) := by
  rw [← sum_filter]
  have eq : T.filter (fun z => z ∈ U) = U := by
    ext z
    exact mem_filter.trans ⟨And.right,fun hz => ⟨sub hz,hz⟩⟩
  simp [eq,mul_comm]

/-- Outside the proper labels, every contribution from a low weight
needs a high partner. At each proper label there are two low parents. -/
theorem capacity :
    (D.card : ℝ) * (low V w).card ≤
    (D.card : ℝ) * (high V w).card + 2 * ((low V w).card : ℝ) + 2 * ((high V w).card : ℝ) := by
  let T := V ∪ (V ×ˢ D).image (fun t => t.1+t.2)
  let L := low V w
  let H := high V w
  have sub : V ⊆ T := subset_union_left
  have ls : L ⊆ V := fun _ hx => (lo.mp hx).1
  have hs : H ⊆ V := fun _ hx => (hi.mp hx).1
  have room : ∀ x ∈ V, ∀ d ∈ D, x+d ∈ T := by
    intro x hx d hd
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,d),mem_product.mpr ⟨hx,hd⟩,rfl⟩))
  have row : ∀ z ∈ T, ((parents D L z).card : ℝ) ≤ ((parents D H z).card : ℝ) +
      (if z ∈ L then 2 else 0) + (if z ∈ H then 2 else 0) := by
    intro z _
    by_cases zl : z ∈ L
    · rw [if_pos zl,show (parents D L z).card = 2 from low_count h gap zl]
      split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (parents D H z).card]
    rw [if_neg zl]
    by_cases zh : z ∈ H
    · have tup := (proper_inputs h gap (hi.mp zh).1 (hi.mp zh).2.2)
      have recnt : (parents D L z).card = 2 := by rw [show parents D L z = _ from tup.1,tup.2]
      rw [if_pos zh,recnt]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (parents D H z).card]
    rw [if_neg zh,add_zero,add_zero]
    exact_mod_cast exterior_bound h gap zl zh
  have bound := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,count_all L T (fun x hx => room x (ls hx)),
      count_all H T (fun x hx => room x (hs hx)),twice L T (ls.trans sub),twice H T (hs.trans sub)] at bound
  exact bound

theorem impossible : False := by
  have five : (5:ℝ) ≤ D.card := by exact_mod_cast five_steps h gap
  have more := many_low h gap
  have nonnegative := Nat.cast_nonneg (α := ℝ) (high V w).card
  have delta : 0 ≤ ((low V w).card : ℝ) - (high V w).card := by linarith
  linarith [capacity h gap, mul_le_mul_of_nonneg_right five delta]


end StrictGap

/-! A second count keeps track of edges from high parents to low children.
The proof below needs only m > 1/3. -/

lemma a_small : a < 1/2 := by
  by_contra! bad
  have pm : 0 < m := by linarith [h.oneThird]
  exact impossible h (by nlinarith [h.oneThird])

lemma a_large : 1/3 < a := h.oneThird.trans_le h.ma

lemma two_inputs (hz : z ∈ V) (lt : w z < 1) : (parents D V z).card = 2 := by
  apply parent_count h hz (fun _ hp => ordinary_parent h hz hp)
  nlinarith [proper_bound h hz lt,mul_lt_mul_of_pos_right (a_small h) (wpos h hz),h.oneThird]

lemma input_bound (hz : z ∈ V) (lt : w z < 1) (hx : x ∈ parents D V z) :
    w x ≤ 1 - m - a*w z := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (two_inputs h hz lt)
  have hu : u ∈ parents D V z := by simp [eq]
  have hv : v ∈ parents D V z := by simp [eq]
  have row := pair_row h hu hv ne
  have bu := (h.bounds u (par.mp hu).1).1
  have bv := (h.bounds v (par.mp hv).1).1
  rw [eq,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> linarith

lemma active_bound (hz : z ∈ low V w) (hx : x ∈ parents D V z) : w x ≤ 5/9 := by
  obtain ⟨hv,hw⟩ := lo.mp hz
  have small := input_bound h hv (by linarith) hx
  have r := (h.bounds z hv).1
  have big : 1/9 < a * w z := by
    nlinarith [mul_lt_mul_of_pos_right (a_large h) (wpos h hv),h.oneThird]
  linarith [h.oneThird]

lemma high_inputs (hz : z ∈ high V w) :
    parents D (low V w) z = parents D V z ∧ (parents D V z).card = 2 := by
  obtain ⟨hv,hg,lt⟩ := hi.mp hz
  refine ⟨?_,two_inputs h hv lt⟩
  ext x
  refine ⟨fun hx => par.mpr ⟨(lo.mp (par.mp hx).1).1,(par.mp hx).2⟩,fun hx => ?_⟩
  have bd := input_bound h hv lt hx
  have mul := mul_lt_mul_of_pos_left hg (apos h)
  exact par.mpr ⟨lo.mpr ⟨(par.mp hx).1,by linarith [h.oneThird,a_large h]⟩,(par.mp hx).2⟩

omit h in
theorem count_contradiction (f l k c b t a : ℝ)
    (af : 5 ≤ f) (amin : 1/3 < a) (amax : a < 1/2)
    (hk : 0 < k) (hb : k/2 ≤ b) (ht : 0 ≤ t)
    (covers : 2*k ≤ l)
    (high_charge : 2*c+2*a*b ≤ l)
    (low_charge : l ≤ (2+a)*c+(2/9)*t)
    (activity : b ≤ (2/3)*k-t/18)
    (counts : f*(l-k) ≤ 2*(l+k)-2*t)
    (weights : f*(l+k) ≤ 2*(f+a)*(c+b)) : False := by
  have size : 3*l ≤ 7*k-2*t := by
    linarith [mul_le_mul_of_nonneg_right af (show 0 ≤ l-k by linarith)]
  have bp : 0 < b := by linarith
  have lp : 0 < l := by linarith
  have lower : 45*k-3*l ≤ 64*b := by
    have net : f*k-a*l ≤ 2*(f+a)*(1-a)*b := by
      linarith [mul_le_mul_of_nonneg_left high_charge (show 0 ≤ f+a by linarith)]
    have start : 0 ≤ k-2*(1-a)*b := by
      linarith [mul_le_mul_of_nonneg_right amin.le bp.le]
    have slope : 0 ≤ 2*(4+a+1/3)*b-l := by
      linarith [mul_le_mul_of_nonneg_right amin.le bp.le]
    linarith [mul_nonneg (sub_nonneg.mpr af) start,
      mul_nonneg (sub_nonneg.mpr amin.le) slope]
  have upper : 14*b < 3*l + 4*t := by
    have net : a*(2+a)*b ≤ a*l/2+(2/9)*t := by
      linarith [mul_le_mul_of_nonneg_left high_charge (show 0 ≤ 2+a by linarith)]
    by_contra! bad
    have x : 0 < a := by linarith
    linarith [mul_le_mul_of_nonneg_left bad x.le, mul_le_mul_of_nonneg_right amin.le ht,
      mul_pos (sub_pos.mpr amin) (mul_pos x bp)]
  linarith


/-- The proper labels are partitioned by comparison with 1/2. -/
noncomputable def inner (V : Finset ℤ) (w : ℤ → ℝ) := low V w ∪ high V w

lemma mem_inner : z ∈ inner V w ↔ z ∈ V ∧ w z < 1 := by
  simp only [inner,mem_union,lo,hi]
  constructor
  · rintro (⟨hv,lt⟩ | ⟨hv,_,lt⟩) <;> exact ⟨hv,by linarith⟩
  · rintro ⟨hv,lt⟩
    rcases lt_or_gt_of_ne (h.bounds z hv).2.2 with l | r
    · exact Or.inl ⟨hv,l⟩
    · exact Or.inr ⟨hv,r,lt⟩

omit h in
lemma separate (V : Finset ℤ) (w : ℤ → ℝ) : Disjoint (low V w) (high V w) := by
  exact disjoint_left.mpr (fun _ l r => (lo.mp l).2.not_gt (hi.mp r).2.1)

omit h in
lemma disjoint_inputs (D V : Finset ℤ) (w : ℤ → ℝ) (z : ℤ) :
    Disjoint (parents D (low V w) z) (parents D (high V w) z) := by
  apply disjoint_left.mpr
  intro x l r
  exact disjoint_left.mp (separate V w) (par.mp l).1 (par.mp r).1

omit h in
lemma input_split (D V : Finset ℤ) (w : ℤ → ℝ) (z : ℤ) :
    parents D (inner V w) z = parents D (low V w) z ∪ parents D (high V w) z := by
  ext x
  simp only [par,inner,mem_union]
  tauto

lemma interior (hz : z ∈ inner V w) :
    parents D (inner V w) z = parents D V z ∧ (parents D V z).card = 2 := by
  obtain ⟨hv,lt⟩ := (mem_inner h).mp hz
  refine ⟨?_, two_inputs h hv lt⟩
  ext x
  refine ⟨fun r => par.mpr ⟨((mem_inner h).mp (par.mp r).1).1,(par.mp r).2⟩,fun r => ?_⟩
  have bd := ordinary_parent h hv r
  exact par.mpr ⟨(mem_inner h).mpr ⟨(par.mp r).1,by linarith [h.oneThird]⟩,(par.mp r).2⟩

lemma all_low_at_high (hz : z ∈ high V w) :
    (parents D (low V w) z).card = 2 ∧ (parents D (high V w) z).card = 0 := by
  obtain ⟨same,two⟩ := high_inputs h hz
  have hs := (interior h (mem_union.mpr (Or.inr hz))).1
  have card := congrArg Finset.card hs
  rw [input_split,card_union_of_disjoint (disjoint_inputs D V w z),same] at card
  rw [same]
  exact ⟨two,by omega⟩

lemma high_outside (z : ℤ) (hz : z ∉ inner V w) :
    (parents D (low V w) z).card ≤ (parents D (high V w) z).card := by
  by_cases hn : (parents D (low V w) z).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn, card_empty]; exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxl,hxd⟩ := par.mp hx
  obtain ⟨hxv,hxw⟩ := lo.mp hxl
  have px : x ∈ parents D V z := par.mpr ⟨hxv,hxd⟩
  have rem : a*w z + w x < 1 := by
    by_cases hv : z ∈ V
    · nlinarith [apos h,a_small h,(h.bounds z hv).2.1]
    · rw [wzero h hv]; linarith
  have other : ∃ y ∈ parents D V z, y ≠ x := by
    by_contra! none
    have eq : parents D V z = {x} := by
      ext y
      rw [mem_singleton]
      exact ⟨none y, fun e => e.symm ▸ px⟩
    have sum := has_mass h px
    rw [eq,sum_singleton] at sum
    linarith
  obtain ⟨y,py,ne⟩ := other
  have row := pair_row h py px ne
  have hv := (par.mp py).1
  have absent : z ∉ V := by
    intro hzv
    have lt : w z < 1 := by
      by_contra! ge
      have big : a*w z ≥ m := by nlinarith [h.ma,apos h]
      linarith [h.oneThird,(h.bounds x hxv).1,(h.bounds y hv).1]
    exact hz ((mem_inner h).mpr ⟨hzv,lt⟩)
  rw [wzero h absent] at row
  have highy : y ∈ high V w := hi.mpr ⟨hv,by linarith,by linarith [wpos h hxv]⟩
  have many : 1 ≤ (parents D (high V w) z).card :=
    card_pos.mpr ⟨y,par.mpr ⟨highy,(par.mp py).2⟩⟩
  apply le_trans _ many
  apply card_le_one.mpr
  intro u hu v hv'
  by_contra diff
  obtain ⟨hul,hud⟩ := par.mp hu
  obtain ⟨hvl,hvd⟩ := par.mp hv'
  exact absent (pair_join h (par.mpr ⟨(lo.mp hul).1,hud⟩)
    (par.mpr ⟨(lo.mp hvl).1,hvd⟩) diff (by linarith [(lo.mp hul).2,(lo.mp hvl).2]))

/-- A row outside the proper labels carries nonpositive total deficit. -/
lemma row_deficit (z : ℤ) :
    (∑ x ∈ parents D (inner V w) z, (1-2*w x)) ≤
      if z ∈ inner V w then 2*a*w z else 0 := by
  by_cases hi' : z ∈ inner V w
  · rw [if_pos hi']
    obtain ⟨same,two⟩ := interior h hi'
    have eq := h.row z (Or.inl ((mem_inner h).mp hi').1)
    rw [same,sum_sub_distrib,sum_const,two,← mul_sum]
    norm_num
    linarith
  rw [if_neg hi']
  by_cases hn : (parents D (inner V w) z).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  obtain ⟨u,hu⟩ := hn
  obtain ⟨hur,hud⟩ := par.mp hu
  obtain ⟨huv,hlt⟩ := (mem_inner h).mp hur
  have up : u ∈ parents D V z := par.mpr ⟨huv,hud⟩
  have same : parents D (inner V w) z = parents D V z := by
    ext x
    refine ⟨fun r => par.mpr ⟨((mem_inner h).mp (par.mp r).1).1,(par.mp r).2⟩,fun r => ?_⟩
    have small : w x < 1 := by
      by_cases e : x = u
      · rwa [e]
      · linarith [pair_row h r up e,wpos h huv,mul_nonneg (apos h).le (wnonneg h z)]
    exact par.mpr ⟨(mem_inner h).mpr ⟨(par.mp r).1,small⟩,(par.mp r).2⟩
  have eq := has_mass h up
  rw [same,sum_sub_distrib,sum_const,← mul_sum]
  simp only [nsmul_eq_mul,mul_one]
  by_cases hz : z ∈ V
  · have wz : w z = 1 := le_antisymm (h.bounds z hz).2.1
      (not_lt.mp (fun bad => hi' ((mem_inner h).mpr ⟨hz,bad⟩)))
    have one : (parents D V z).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr t ht
      by_contra ne
      have e := pair_row h hr ht ne
      rw [wz] at e
      linarith [(h.bounds r (par.mp hr).1).1,(h.bounds t (par.mp ht).1).1,h.ma,h.oneThird]
    rw [wz] at eq
    have one' : ((parents D V z).card : ℝ) ≤ 1 := by exact_mod_cast one
    linarith [a_small h]
  · rw [wzero h hz] at eq
    have two : ((parents D V z).card : ℝ) ≤ 2 := by exact_mod_cast two_parents_max h z
    linarith


def arena (D V : Finset ℤ) : Finset ℤ := V ∪ (V ×ˢ D).image (fun t => t.1+t.2)

noncomputable def mixed (D V : Finset ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ z ∈ low V w, ((parents D (high V w) z).card : ℝ)

omit h in
lemma room (D V : Finset ℤ) (hx : x ∈ V) : ∀ d ∈ D, x+d ∈ arena D V := by
  intro d hd
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,d),mem_product.mpr ⟨hx,hd⟩,rfl⟩))

omit h in
lemma select_sum (U T : Finset ℤ) (sub : U ⊆ T) (r : ℤ → ℝ) :
    (∑ z ∈ T, if z ∈ U then r z else 0) = ∑ z ∈ U, r z := by
  rw [← sum_filter]
  have eq : T.filter (fun z => z ∈ U) = U := by
    ext z
    exact mem_filter.trans ⟨And.right,fun hz => ⟨sub hz,hz⟩⟩
  rw [eq]

omit h in
lemma sum_all (D V U : Finset ℤ) (sub : U ⊆ V) (r : ℤ → ℝ) :
    (∑ z ∈ arena D V, ∑ x ∈ parents D U z, r x) = (D.card : ℝ) * ∑ x ∈ U, r x := by
  rw [exchange,mul_sum]
  apply sum_congr rfl
  intro x hx
  have eq : children D (arena D V) x = D.image (fun d => x+d) := by
    ext z
    rw [ch,mem_image]
    constructor
    · exact fun ⟨_,hz⟩ => ⟨z-x,hz,by omega⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨room D V (sub hx) d hd,by simpa using hd⟩
  rw [eq,card_image_of_injective _ (by intro i j h'; dsimp at h'; omega)]

theorem incidence_counts :
    (D.card : ℝ) * ((low V w).card - ((high V w).card : ℝ)) ≤
      2 * ((low V w).card + ((high V w).card : ℝ)) - 2 * mixed D V w := by
  let L := low V w
  let H := high V w
  let I := inner V w
  let T := arena D V
  let u := fun z => ((parents D L z).card : ℝ)
  let v := fun z => ((parents D H z).card : ℝ)
  have ls : L ⊆ V := fun _ r => (lo.mp r).1
  have hs : H ⊆ V := fun _ r => (hi.mp r).1
  have ns : I ⊆ V := fun _ r => ((mem_inner h).mp r).1
  have vt : V ⊆ T := subset_union_left
  have each : ∀ z ∈ T, u z - v z + 2*(if z ∈ L then v z else 0) ≤
      if z ∈ I then 2 else 0 := by
    intro z _
    by_cases hz : z ∈ I
    · obtain ⟨same,two⟩ := interior h hz
      have pair : u z + v z = 2 := by
        rw [← same,input_split,card_union_of_disjoint (disjoint_inputs D V w z)] at two
        dsimp [u,v,L,H]
        exact_mod_cast two
      rw [if_pos hz]
      split <;> linarith [show 0 ≤ v z by dsimp [v]; positivity]
    · have l : z ∉ L := fun e => hz (mem_union.mpr (Or.inl e))
      have le : u z ≤ v z := by
        dsimp [u,v,L,H]
        exact_mod_cast high_outside h z hz
      rw [if_neg l,if_neg hz]
      linarith
  have total := sum_le_sum each
  have us : ∑ z ∈ T, u z = (D.card : ℝ)*L.card :=
    count_all L T (fun _ hx => room D V (ls hx))
  have vs : ∑ z ∈ T, v z = (D.card : ℝ)*H.card :=
    count_all H T (fun _ hx => room D V (hs hx))
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,us,vs,select_sum L T (ls.trans vt) v,
    twice I T (ns.trans vt)] at total
  have ic : I.card = L.card+H.card := card_union_of_disjoint (separate V w)
  rw [ic,Nat.cast_add] at total
  change (D.card:ℝ) * (L.card - (H.card:ℝ)) ≤
    2 * (L.card + (H.card:ℝ)) - 2 * ∑ z ∈ L, v z
  linarith

theorem incidence_mass :
    (D.card : ℝ) * ((low V w).card + ((high V w).card : ℝ)) ≤
      2 * ((D.card : ℝ)+a) * ((∑ z ∈ low V w, w z) + ∑ z ∈ high V w, w z) := by
  let I := inner V w
  let T := arena D V
  have iv : I ⊆ V := fun _ hz => ((mem_inner h).mp hz).1
  have it : I ⊆ T := iv.trans subset_union_left
  have total := sum_le_sum (s := T) (fun z _ => row_deficit h z)
  rw [sum_all D V I iv (fun x => 1-2*w x),select_sum I T it (fun z => 2*a*w z),
    sum_sub_distrib,sum_const,← mul_sum,← mul_sum] at total
  have ic : I.card = (low V w).card+(high V w).card := card_union_of_disjoint (separate V w)
  have mass : (∑ z ∈ I, w z) = (∑ z ∈ low V w, w z) + ∑ z ∈ high V w, w z :=
    sum_union (separate V w)
  rw [mass,ic] at total
  simp only [nsmul_eq_mul,mul_one,Nat.cast_add] at total
  linarith

theorem high_coverage :
    2*((high V w).card : ℝ) ≤ ((low V w).card : ℝ) := by
  let L := low V w
  let H := high V w
  calc
    _ = ∑ z ∈ H, ((parents D L z).card : ℝ) := by
      trans ∑ _z ∈ H, (2:ℝ)
      · simp [mul_comm,H]
      · exact sum_congr rfl fun z hz => by
          rw [show (parents D L z).card = 2 from (all_low_at_high h hz).1]
          norm_num
    _ = ∑ x ∈ L, ((children D H x).card : ℝ) := exchange_card D L H
    _ ≤ ∑ _x ∈ L, (1:ℝ) := sum_le_sum fun x _ => by exact_mod_cast few_heavy h x
    _ = _ := by simp [L]

theorem low_deficit :
    2*(∑ x ∈ low V w, w x) + 2*a*(∑ x ∈ high V w, w x) ≤ ((low V w).card : ℝ) := by
  let L := low V w
  let H := high V w
  have charge : (∑ z ∈ H, 2*a*w z) ≤ ∑ x ∈ L, (1-2*w x) := by
    calc
      _ = ∑ z ∈ H, ∑ x ∈ parents D L z, (1-2*w x) := by
        refine sum_congr rfl ?_
        intro z hz
        have row := h.row z (Or.inl (hi.mp hz).1)
        obtain ⟨same,two⟩ := high_inputs h hz
        change 2*a*w z = ∑ x ∈ parents D (low V w) z, (1-2*w x)
        rw [same,sum_sub_distrib,sum_const,two,← mul_sum]
        norm_num
        linarith
      _ ≤ _ := by
        rw [exchange D L H (fun x => 1-2*w x)]
        apply sum_le_sum
        intro x hx
        have nn : 0 ≤ 1 - 2*w x := by linarith [(lo.mp hx).2]
        have one : ((children D H x).card : ℝ) ≤ 1 := by exact_mod_cast few_heavy h x
        exact mul_le_of_le_one_left nn one
  rw [← mul_sum,sum_sub_distrib,sum_const,← mul_sum] at charge
  simp only [nsmul_eq_mul,mul_one] at charge
  change 2*(∑ x ∈ L, w x) + 2*a*(∑ x ∈ H, w x) ≤ (L.card:ℝ)
  linarith


/-- A high parent of any low label weighs at most 5/9, and has at most
two low children. Thus each such edge costs at least 1/18 against
the uniform upper bound of 2/3 on the high weights. -/
theorem active_high :
    (∑ x ∈ high V w, w x) ≤ (2/3)*((high V w).card : ℝ) - mixed D V w / 18 := by
  let L := low V w
  let H := high V w
  have each : ∀ x ∈ H, w x ≤ 2/3 - ((children D L x).card : ℝ)/18 := by
    intro x hx
    obtain ⟨hv,_,lt⟩ := hi.mp hx
    by_cases hn : (children D L x).Nonempty
    · obtain ⟨z,hz⟩ := hn
      have bound := active_bound h (ch.mp hz).1 (par.mpr ⟨hv,(ch.mp hz).2⟩)
      have two : ((children D L x).card : ℝ) ≤ 2 := by exact_mod_cast few_low h x
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      linarith [proper_bound h hv lt,h.oneThird]
  have total := sum_le_sum each
  rw [sum_sub_distrib,sum_const,← sum_div,← exchange_card,nsmul_eq_mul] at total
  change (∑ x ∈ H, w x) ≤ 2/3*(H.card:ℝ) - (∑ z ∈ L, ((parents D H z).card : ℝ))/18
  linarith

lemma low_row (hz : z ∈ low V w) :
    1/3-a*w z ≤ (∑ x ∈ parents D (low V w) z, (w x - 1/3)) +
      (2/9)*((parents D (high V w) z).card : ℝ) := by
  let L := low V w
  let H := high V w
  have hz' : z ∈ inner V w := mem_union.mpr (Or.inl hz)
  obtain ⟨same,two⟩ := interior h hz'
  have eq : 1/3-a*w z = ∑ x ∈ parents D (inner V w) z, (w x - 1/3) := by
    rw [same,sum_sub_distrib,sum_const,two]
    norm_num
    linarith [h.row z (Or.inl (lo.mp hz).1)]
  rw [eq,input_split,sum_union (disjoint_inputs D V w z)]
  apply add_le_add_right
  calc
    _ ≤ ∑ _x ∈ parents D H z, (2:ℝ)/9 := by
      apply sum_le_sum
      intro x hx
      have hv := (hi.mp (par.mp hx).1).1
      linarith [active_bound h hz (par.mpr ⟨hv,(par.mp hx).2⟩)]
    _ = _ := by simp [H,mul_comm]

theorem low_excess :
    ((low V w).card : ℝ) ≤ (2+a)*(∑ x ∈ low V w, w x) + (2/9)*mixed D V w := by
  let L := low V w
  let H := high V w
  have one : (∑ z ∈ L, (1/3-a*w z)) ≤
      ∑ z ∈ L, ((∑ x ∈ parents D L z, (w x - 1/3)) + (2/9)*((parents D H z).card : ℝ)) :=
    sum_le_sum (fun _ hz => low_row h hz)
  rw [sum_sub_distrib,sum_const,← mul_sum,sum_add_distrib,exchange D L L (fun x => w x - 1/3),
    ← mul_sum,nsmul_eq_mul] at one
  have two : (∑ x ∈ L, ((children D L x).card : ℝ)*(w x - 1/3)) ≤
      ∑ x ∈ L, 2*(w x - 1/3) := by
    apply sum_le_sum
    intro x hx
    have nonneg : 0 ≤ w x - 1/3 := by linarith [(h.bounds x (lo.mp hx).1).1,h.oneThird]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few_low h x) nonneg
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at two
  change (L.card : ℝ) ≤ (2+a)*(∑ x ∈ L, w x) +
    (2/9)*(∑ z ∈ L, ((parents D H z).card : ℝ))
  linarith

/-- Above 1/3 there are at most four full-weight labels on the first die. -/
theorem four_or_fewer : D.card ≤ 4 := by
  by_contra! five
  have five' : (5:ℝ) ≤ D.card := by exact_mod_cast (show 5 ≤ D.card by omega)
  have bh : (high V w).Nonempty := by
    obtain ⟨b,g,hb,_,_,_⟩ := h.top
    exact ⟨b,hi.mpr ⟨is_top h hb, by linarith [a_small h], by linarith [apos h]⟩⟩
  have mass : ((high V w).card : ℝ)/2 ≤ ∑ x ∈ high V w, w x := by
    calc
      _ = ∑ _x ∈ high V w, (1:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun x hx => (hi.mp hx).2.1.le
  have pos : (0:ℝ) < (high V w).card := by exact_mod_cast card_pos.mpr bh
  have mixed_nn : 0 ≤ mixed D V w := sum_nonneg fun _ _ => by positivity
  exact count_contradiction _ _ _ _ _ _ _ five' (a_large h) (a_small h)
    pos mass mixed_nn (high_coverage h) (low_deficit h) (low_excess h) (active_high h)
    (incidence_counts h) (incidence_mass h)


/-- The smallest proper label needs two distinct negative steps, the
largest one two positive steps. This leaves exactly four steps. -/
theorem exactly_four (nz : (0:ℤ) ∉ D) :
    ∃ r s t u : ℤ, r < s ∧ s < 0 ∧ 0 < t ∧ t < u ∧ D = {r,s,t,u} := by
  obtain ⟨b,g,hb,hg,d,top⟩ := h.top
  have bi : b ∈ inner V w := (mem_inner h).mpr ⟨is_top h hb, by linarith [apos h]⟩
  have nn : (inner V w).Nonempty := ⟨b,bi⟩
  let c := (inner V w).min' nn
  have ci : c ∈ inner V w := (inner V w).min'_mem nn
  have minc : ∀ x ∈ inner V w, c ≤ x := fun x hx => (inner V w).min'_le x hx
  have maxb : ∀ x ∈ inner V w, x ≤ b := fun x hx =>
    top x ((mem_inner h).mp hx).1 ((mem_inner h).mp hx).2
  have two : ∀ z ∈ inner V w, ∃ x y, x ∈ inner V w ∧ y ∈ inner V w ∧
      x < y ∧ z-y ∈ D ∧ z-x ∈ D := by
    intro z hz
    obtain ⟨same,count⟩ := interior h hz
    rw [← same] at count
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp count
    have hx : x ∈ parents D (inner V w) z := by simp [eq]
    have hy : y ∈ parents D (inner V w) z := by simp [eq]
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨x,y,(par.mp hx).1,(par.mp hy).1,lt,(par.mp hy).2,(par.mp hx).2⟩
    · exact ⟨y,x,(par.mp hy).1,(par.mp hx).1,lt,(par.mp hx).2,(par.mp hy).2⟩
  obtain ⟨x,y,hx,hy,xy,hr,hs⟩ := two c ci
  obtain ⟨z,v,hz,hv,zv,ht,hu⟩ := two b bi
  have neg : c-x < 0 := lt_of_le_of_ne (sub_nonpos.mpr (minc x hx)) (by
    intro e; rw [e] at hs; exact nz hs)
  have pos : 0 < b-v := lt_of_le_of_ne (sub_nonneg.mpr (maxb v hv)) (by
    intro e; rw [← e] at ht; exact nz ht)
  refine ⟨c-y,c-x,b-v,b-z,by omega,neg,pos,by omega,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · have count : ({c-y,c-x,b-v,b-z} : Finset ℤ).card = 4 := by
      rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
    rw [count]
    exact four_or_fewer h

end Dice

namespace Dice
open Polynomial Finset OMA.S_arxiv_2209_09843

theorem as_frame {p q : ℝ[X]} {i : ℕ} (h : Uniform p q) (s : Single p i)
    {m : ℝ} (hm : ∀ j ∈ q.support, m ≤ q.coeff j) (big : 1/3 < m) :
    Frame (Shift.shifts p i) (Shift.support q) (Shift.extend q) (p.coeff i) m := by
  obtain ⟨j,hj,eqj,wj,last⟩ := upper_complement h s
  obtain ⟨v,hv,small⟩ := small_companion h s
  have hn : p.natDegree ≠ i := by
    intro e
    have := h.mp.coeff_natDegree
    rw [e] at this
    exact s.lt.ne this
  have rev : ZeroOne (q*p) := by simpa [mul_comm] using h.binary
  refine ⟨big,(hm v hv).trans small,wj ▸ hm j hj,
    no_half h.mp h.mq h.binary i,Shift.supp q,?_,?_,Shift.negative h s,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [Shift.on_nat]
    exact ⟨hm u hu,coeff_bound h.mp h.qp h.pp rev u,no_half h.mq h.mp rev u⟩
  · intro z hz
    exact Shift.row h s hz
  · refine ⟨j,q.natDegree,by rwa [Shift.on_nat],by rw [Shift.on_nat,h.mq.coeff_natDegree],
      mem_image.mpr ⟨p.natDegree,mem_erase.mpr ⟨hn,leading_mem h.mp⟩,by omega⟩,?_⟩
    intro z hz lt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [Shift.on_nat] at lt
    exact_mod_cast last u hu lt

theorem quantitative {p q : ℝ[X]} {i : ℕ} (h : Uniform p q) (s : Single p i)
    {m : ℝ} (hm : ∀ j ∈ q.support, m ≤ q.coeff j) :
    m ≤ 1/3 ∨ m + p.coeff i * m ≤ 1/2 := by
  by_contra! failure
  exact impossible (as_frame h s hm failure.1) failure.2

/-- Letac's conjecture, one exceptional positive weight a on the first die.
Some positive weight on the second die is at most (√3-1)/2. More precisely,
if the least such weight exceeds 1/3 then it is at most 1/(2+2a). -/
theorem one_defect_cutoff (P Q : ℝ[X]) (hp : P.Monic) (hq : Q.Monic)
    (pp : ∀ n, 0 ≤ P.coeff n) (qp : ∀ n, 0 ≤ Q.coeff n) (binary : ZeroOne (P*Q))
    (i : ℕ) (pos : 0 < P.coeff i) (lt : P.coeff i < 1)
    (full : ∀ u ∈ P.support, u ≠ i → P.coeff u = 1) :
    ∃ j, 0 < Q.coeff j ∧ Q.coeff j ≤ (Real.sqrt 3 - 1)/2 ∧
      (Q.coeff j ≤ 1/3 ∨ Q.coeff j ≤ 1/(2+2*P.coeff i)) := by
  have h : Uniform P Q := ⟨hp,hq,pp,qp,binary⟩
  have s : Single P i := ⟨pos,lt,full⟩
  obtain ⟨j,hj,minimal⟩ := exists_min_image Q.support Q.coeff ⟨_,leading_mem hq⟩
  obtain ⟨u,hu,small⟩ := small_companion h s
  have below := (minimal u hu).trans small
  have jp := coeff_pos_of_mem qp hj
  have sqrt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have nonneg := Real.sqrt_nonneg (3:ℝ)
  refine ⟨j,jp,?_,?_⟩
  · have quad : (Q.coeff j)^2 + Q.coeff j ≤ 1/2 := by
      rcases quantitative h s minimal with left | right
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right below jp.le]
    by_contra! bad
    have h1 : 0 < 2 * Q.coeff j + 1 - Real.sqrt 3 := by linarith
    have h2 : 0 < 2 * Q.coeff j + 1 + Real.sqrt 3 := by linarith
    nlinarith [mul_pos h1 h2]
  · rcases quantitative h s minimal with left | right
    · exact Or.inl left
    · right
      apply (le_div_iff₀ (by positivity : 0 < 2+2*P.coeff i)).mpr
      linarith


/-- If every positive coefficient on Q is above 1/3, a single submaximal
coefficient on P must be its middle supported coefficient among exactly
five. In addition its weight lies strictly between 1/3 and 1/2. -/
theorem one_third_or_middle_of_five (P Q : ℝ[X]) (hp : P.Monic) (hq : Q.Monic)
    (pp : ∀ n, 0 ≤ P.coeff n) (qp : ∀ n, 0 ≤ Q.coeff n) (binary : ZeroOne (P*Q))
    (i : ℕ) (pos : 0 < P.coeff i) (lt : P.coeff i < 1)
    (full : ∀ u ∈ P.support, u ≠ i → P.coeff u = 1) :
    (∃ j, 0 < Q.coeff j ∧ Q.coeff j ≤ 1/3) ∨
    (1/3 < P.coeff i ∧ P.coeff i < 1/2 ∧
      ∃ r s t u : ℕ, r < s ∧ s < i ∧ i < t ∧ t < u ∧ P.support = {r,s,i,t,u}) := by
  have h : Uniform P Q := ⟨hp,hq,pp,qp,binary⟩
  have hs : Single P i := ⟨pos,lt,full⟩
  obtain ⟨j,hj,minimal⟩ := exists_min_image Q.support Q.coeff ⟨_,leading_mem hq⟩
  by_cases small : Q.coeff j ≤ 1/3
  · exact Or.inl ⟨j,coeff_pos_of_mem qp hj,small⟩
  have f := as_frame h hs minimal (not_le.mp small)
  right
  refine ⟨a_large f, a_small f, ?_⟩
  have nz : (0:ℤ) ∉ Shift.shifts P i := by
    intro e
    obtain ⟨u,hu,eq⟩ := mem_image.mp e
    have ne := (mem_erase.mp hu).1
    omega
  obtain ⟨d,e,g,k,de,neg,pt,gk,eq⟩ := exactly_four f nz
  have pull : ∀ z ∈ Shift.shifts P i, ∃ v ∈ P.support, (v:ℤ)-i = z := by
    intro z hz
    obtain ⟨v,hv,hvz⟩ := mem_image.mp hz
    exact ⟨v,(mem_erase.mp hv).2,hvz⟩
  obtain ⟨r,hr,er⟩ := pull d (by simp [eq])
  obtain ⟨s,hs',es⟩ := pull e (by simp [eq])
  obtain ⟨t,ht,et⟩ := pull g (by simp [eq])
  obtain ⟨u,hu,eu⟩ := pull k (by simp [eq])
  have hi' := weight_mem pos
  refine ⟨r,s,t,u,by omega,by omega,by omega,by omega,?_⟩
  ext v
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hv
    by_cases ne : v = i
    · exact Or.inr (Or.inr (Or.inl ne))
    have key : (v:ℤ)-i ∈ Shift.shifts P i := mem_image.mpr ⟨v,mem_erase.mpr ⟨ne,hv⟩,rfl⟩
    rw [eq] at key
    simp only [mem_insert,mem_singleton] at key
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption

end Dice

/-!
# The four-step case of the one-defect counting argument

N consists only of the proper positions. An input x to row z means
that z-x is a full-weight label of the translated first factor.
-/
namespace Dice
open Finset

def Lone (D N : Finset ℤ) (x z : ℤ) : Prop :=
  ∀ y ∈ N, z-y ∈ D → y = x

structure Pattern (D N : Finset ℤ) (w : ℤ → ℝ) (a : ℝ) : Prop where
  zero : (0:ℤ) ∉ D
  min_a : 1/3 < a
  max_a : a < 1/2
  nonempty : N.Nonempty
  min_w : ∀ x ∈ N, 1/3 < w x
  inputs : ∀ z ∈ N, ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ z-x ∈ D ∧ z-y ∈ D
  cap : ∀ z, ∀ x ∈ N, ∀ y ∈ N, ∀ t ∈ N, z-x ∈ D → z-y ∈ D → z-t ∈ D →
    x ≠ y → t = x ∨ t = y
  balance : ∀ z, ∀ x ∈ N, ∀ y ∈ N, z-x ∈ D → z-y ∈ D → x ≠ y →
    (z ∈ N → a*w z + (w x + w y) = 1) ∧ (z ∉ N → w x + w y = 1)
  lone : ∀ x ∈ N, ∀ z, z-x ∈ D → Lone D N x z →
    w x = 1-a ∧ (∀ t ∈ N, t-x ∉ D) ∧ ∀ v, v-x ∈ D → Lone D N x v → v = z

namespace Pattern
variable {D N : Finset ℤ} {w : ℤ → ℝ} {a : ℝ} {A B c x y z : ℤ}
variable (h : Pattern D N w a)
include h

lemma mate (hx : x ∈ N) (hz : z ∈ N) (d : z-x ∈ D) :
    ∃ y ∈ N, z-y ∈ D ∧ y ≠ x ∧ a*w z + (w x+w y) = 1 := by
  obtain ⟨u,hu,v,hv,ne,du,dv⟩ := h.inputs z hz
  by_cases e : x = u
  · subst x
    exact ⟨v,hv,dv,ne.symm,(h.balance z u hx v hv d dv ne).1 hz⟩
  · exact ⟨u,hu,du,Ne.symm e,(h.balance z x hx u hu d du e).1 hz⟩

lemma earlier_pair (hc : ∀ z ∈ N, c ≤ z) (hz : z < c)
    (hx : x ∈ N) (d : z-x ∈ D) (nl : ¬ Lone D N x z) :
    ∃ y ∈ N, z-y ∈ D ∧ y ≠ x ∧ w x+w y = 1 := by
  unfold Lone at nl
  push Not at nl
  obtain ⟨y,hy,dy,ne⟩ := nl
  exact ⟨y,hy,dy,ne,(h.balance z x hx y hy d dy ne.symm).2 (fun m => hz.not_ge (hc z m))⟩

variable (order : 0 < B ∧ B < A)
variable (neg : ∀ d : ℤ, d < 0 → (d ∈ D ↔ d = -A ∨ d = -B))
include order neg

omit h in
lemma left_steps : -A ∈ D ∧ -B ∈ D := by
  exact ⟨(neg _ (by omega)).mpr (Or.inl rfl),(neg _ (by omega)).mpr (Or.inr rfl)⟩

omit h in
lemma before (hc : ∀ z ∈ N, c ≤ z) (hz : z < c)
    (hx : x ∈ N) (dx : z-x ∈ D) :
    x = z+A ∨ x = z+B := by
  have le := hc _ hx
  have := (neg (z-x) (by omega)).mp dx
  omega

/-- Until the larger negative step reaches the first proper label,
all nonzero subunit weights are either a or its complement. -/
lemma strip (hc : ∀ z ∈ N, c ≤ z) (hx : x ∈ N) (lim : x < c+A) :
    w x = a ∨ w x = 1-a := by
  classical
  by_contra bad
  let E := N.filter (fun t => t < c+A ∧ ¬ (w t = a ∨ w t = 1-a))
  have hn : E.Nonempty := ⟨x,mem_filter.mpr ⟨hx,lim,bad⟩⟩
  let t := E.min' hn
  have he : t ∈ E := E.min'_mem hn
  obtain ⟨ht,hl,fail⟩ := mem_filter.mp he
  have step : t-A-t ∈ D := by rw [show t-A-t = -A by omega]; exact (left_steps order neg).1
  have nl : ¬ Lone D N t (t-A) := fun e => fail (Or.inr (h.lone t ht _ step e).1)
  obtain ⟨s,hs,ds,ne,eq⟩ := earlier_pair h hc (by omega : t-A < c) ht step nl
  have choices := before order neg hc (by omega : t-A < c) hs ds
  have less : s < t := by omega
  have prior : w s = a ∨ w s = 1-a := by
    by_contra es
    have mem : s ∈ E := mem_filter.mpr ⟨hs,by omega,es⟩
    exact less.not_ge (E.min'_le s mem)
  apply fail
  rcases prior with e | e
  · right; linarith
  · left; linarith

lemma start (hc : ∀ z ∈ N, c ≤ z) (cm : c ∈ N) :
    w c = 1-a ∧ c+(A-B) ∈ N ∧ w (c+(A-B)) = a := by
  have steps' := left_steps order neg
  have d : c-A-c ∈ D := by rw [show c-A-c = -A by omega]; exact steps'.1
  have solo : Lone D N c (c-A) := by
    intro x hx dx
    have ch := before order neg hc (by omega : c-A < c) hx dx
    have le := hc _ hx
    omega
  obtain ⟨wt,_,unique⟩ := h.lone c cm _ d solo
  have e : c-B-c ∈ D := by rw [show c-B-c = -B by omega]; exact steps'.2
  have paired : ¬ Lone D N c (c-B) := by
    intro s
    have eq := unique (c-B) e s
    omega
  obtain ⟨v,hv,dv,ne,eq⟩ := earlier_pair h hc (by omega : c-B < c) cm e paired
  have choices := before order neg hc (by omega : c-B < c) hv dv
  have vec : c+(A-B) = v := by omega
  exact ⟨wt,vec.symm ▸ hv,by rw [vec]; linarith⟩

lemma first_row (hc : ∀ z ∈ N, c ≤ z) (cm : c ∈ N) :
    c+B ∈ N ∧ w (c+B) = a ∧ c+A ∈ N ∧ w (c+A) = (1-a)^2 := by
  have wc := (start h order neg hc cm).1
  have choices : ∀ t ∈ N, c-t ∈ D → t = c+A ∨ t = c+B := by
    intro t ht hd
    have le := hc t ht
    by_cases eq : c = t
    · subst t
      rw [sub_self] at hd
      exact (h.zero hd).elim
    · have ne := (neg (c-t) (by omega)).mp hd
      omega
  obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := h.inputs c cm
  have ox := choices x hx dx
  have oy := choices y hy dy
  have both : (c+B ∈ N ∧ c+A ∈ N) := by
    have e : (x = c+B ∧ y = c+A) ∨ (y = c+B ∧ x = c+A) := by omega
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨hb,ha⟩ := both
  have steps' := left_steps order neg
  have eq := (h.balance c (c+B) hb (c+A) ha
    (by rw [show c-(c+B) = -B by omega]; exact steps'.2)
    (by rw [show c-(c+A) = -A by omega]; exact steps'.1) (by omega)).1 cm
  have wb : w (c+B) = a := by
    rcases strip h order neg hc hb (by omega) with e | e
    · exact e
    · nlinarith [h.min_w _ ha,h.min_a,h.max_a]
  rw [wc,wb] at eq
  exact ⟨hb,wb,ha,by linarith⟩


/-- The two backwards steps must be in ratio two. The first three
forced proper weights are 1-a, a and (1-a)². If A-B<B then the second
copy of 1-a would require a positive input of weight 1-3a(1-a). -/
theorem spacing : A = 2*B := by
  let c := N.min' h.nonempty
  have cm : c ∈ N := N.min'_mem h.nonempty
  have hc : ∀ z ∈ N, c ≤ z := fun z hz => N.min'_le z hz
  obtain ⟨wc,hr,wr⟩ := start h order neg hc cm
  obtain ⟨hb,wb,ha,wa⟩ := first_row h order neg hc cm
  have st := left_steps order neg
  have reverse_step : ∀ t ∈ N, w t = a → t-A < c →
      t-A+B ∈ N ∧ w (t-A+B) = 1-a := by
    intro t ht wt earlier
    have d : t-A-t ∈ D := by rw [show t-A-t = -A by omega]; exact st.1
    have ns : ¬ Lone D N t (t-A) := by
      intro one
      linarith [(h.lone t ht _ d one).1,h.max_a]
    obtain ⟨v,hv,dv,ne,eq⟩ := earlier_pair h hc earlier ht d ns
    have shape := before order neg hc earlier hv dv
    have ve : t-A+B = v := by omega
    rw [ve]
    exact ⟨hv,by linarith⟩
  have back := reverse_step _ hb wb (by omega)
  have after := hc _ back.1
  have le : A ≤ 2*B := by omega
  by_contra ne
  have lt : A < 2*B := by omega
  have step : c+(A-B)-B-(c+(A-B)) ∈ D := by
    rw [show c+(A-B)-B-(c+(A-B)) = -B by omega]; exact st.2
  have nl : ¬ Lone D N (c+(A-B)) (c+(A-B)-B) := by
    intro one
    linarith [(h.lone _ hr _ step one).1,h.max_a]
  obtain ⟨s,hs,ds,ns,eqs⟩ := earlier_pair h hc (by omega : c+(A-B)-B < c) hr step nl
  have choices := before order neg hc (by omega : c+(A-B)-B < c) hs ds
  have es : s = c+2*(A-B) := by omega
  have ws : w s = 1-a := by linarith
  have d : c+(A-B)-(c+A) ∈ D := by
    rw [show c+(A-B)-(c+A) = -B by omega]; exact st.2
  obtain ⟨t,ht,dt,nt,et⟩ := mate h ha hr d
  rw [wr,wa] at et
  have wt : w t = 2*a*(1-a) := by linarith
  have next : c+A ≤ t := by
    by_contra! early
    rcases strip h order neg hc ht early with e | e
    · nlinarith [mul_pos (show 0 < a by linarith [h.min_a]) (show 0 < 1-2*a by linarith [h.max_a])]
    · nlinarith [mul_pos (show 0 < 1-a by linarith [h.max_a]) (show 0 < 1-2*a by linarith [h.max_a])]
  have dc := (neg (c+(A-B)-t) (by omega)).mp dt
  have ds' : s-t ∈ D := by rw [show s-t = -B by omega]; exact st.2
  obtain ⟨v,hv,_,_,balance⟩ := mate h ht hs ds'
  rw [ws,wt] at balance
  have strong := mul_pos (sub_pos.mpr h.min_a) (show 0 < 2/3-a by linarith [h.max_a])
  linarith [h.min_w v hv]


/-- At a first positive step between proper positions, both neighbouring
rows are exterior. Their equalities force twice the input weight to be 1-a. -/
theorem first_positive_impossible : False := by
  have ratio := spacing h order neg
  have step := (left_steps order neg).2
  let E := N.filter (fun z => ∃ y ∈ N, y < z ∧ z-y ∈ D)
  have hn : E.Nonempty := by
    let n := N.max' h.nonempty
    have nm : n ∈ N := N.max'_mem h.nonempty
    obtain ⟨x,hx,_,_,_,dx,_⟩ := h.inputs n nm
    have le : x ≤ n := N.le_max' x hx
    have ne : x ≠ n := by
      intro e
      rw [e,sub_self] at dx
      exact h.zero dx
    exact ⟨n,mem_filter.mpr ⟨nm,x,hx,lt_of_le_of_ne le ne,dx⟩⟩
  let z := E.min' hn
  have ze : z ∈ E := E.min'_mem hn
  obtain ⟨hz,y,hy,yz,d⟩ := mem_filter.mp ze
  have earlier : ∀ t ∈ N, t < z → ∀ x ∈ N, t-x ∈ D → x = t+B ∨ x = t+2*B := by
    intro t ht tz x hx dx
    have left : t < x := by
      by_contra! le
      rcases le.eq_or_lt with e | l
      · rw [e,sub_self] at dx
        exact h.zero dx
      · exact tz.not_ge (E.min'_le t (mem_filter.mpr ⟨ht,x,hx,l,dx⟩))
    have hd := (neg (t-x) (by omega)).mp dx
    omega
  have chain : ∀ t ∈ N, t < z → t+B ∈ N ∧ t+2*B ∈ N := by
    intro t ht tz
    obtain ⟨u,hu,v,hv,ne,du,dv⟩ := h.inputs t ht
    have one := earlier t ht tz u hu du
    have two := earlier t ht tz v hv dv
    have e : (u = t+B ∧ v = t+2*B) ∨ (v = t+B ∧ u = t+2*B) := by omega
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  -- A source of any positive step to z must already have a predecessor
  -- one spacing earlier. Otherwise its step of size -2B would be alone.
  have previous : ∀ s ∈ N, s < z → z-s ∈ D → s-B ∈ N := by
    intro s hs sz ds
    by_contra absent
    have alone : Lone D N s (s-2*B) := by
      intro t ht dt
      by_cases l : s-2*B-t < 0
      · have which := (neg _ l).mp dt
        by_contra ne
        exact absent (by rwa [show s-B = t by omega])
      · have pos : t < s-2*B := by
          have nonzero : s-2*B-t ≠ 0 := by intro e; rw [e] at dt; exact h.zero dt
          omega
        have after := (chain t ht (by omega)).2
        have prev := earlier s hs sz (t+2*B) after (by rw [show s-(t+2*B) = s-2*B-t by omega]; exact dt)
        omega
    have dx : s-2*B-s ∈ D := by
      rw [show s-2*B-s = -A by omega]
      exact (left_steps order neg).1
    exact (h.lone s hs _ dx alone).2.1 z hz ds
  have yp := previous y hy yz d
  have ds : z-B-(y-B) ∈ D := by rw [show z-B-(y-B) = z-y by omega]; exact d
  have dz : z-B-z ∈ D := by rw [show z-B-z = -B by omega]; exact step
  have single : ∀ t ∈ N, z-B-t ∈ D → t = y-B ∨ t = z := by
    intro t ht dt
    exact h.cap (z-B) (y-B) yp z hz t ht ds dz dt (by omega)
  have absent : z-B ∉ N := by
    intro mem
    have bad := earlier (z-B) mem (by omega) (y-B) yp ds
    omega
  have next_absent : z+B ∉ N := by
    intro mem
    have bad := single (z+B) mem (by rw [show z-B-(z+B) = -A by omega]; exact (left_steps order neg).1)
    omega
  obtain ⟨t,ht,dt,ne,balance⟩ := mate h hy hz d
  have et : t = z+2*B := by
    by_cases l : t < z
    · have tp := previous t ht l dt
      have same := single (t-B) tp (by rw [show z-B-(t-B) = z-t by omega]; exact dt)
      omega
    have diff : t ≠ z := by intro e; rw [e,sub_self] at dt; exact h.zero dt
    have which := (neg _ (by omega : z-t < 0)).mp dt
    by_contra bad
    exact next_absent (by rwa [show z+B = t by omega])
  have ys := (chain y hy yz).1
  have e₁ := (h.balance (z-B) (y-B) yp z hz ds dz (by omega)).2 absent
  have e₂ := (h.balance (z+B) (y+B) ys t ht
    (by rw [show z+B-(y+B) = z-y by omega]; exact d)
    (by rw [show z+B-t = -B by omega]; exact step) (by omega)).2 next_absent
  have e₃ := (h.balance (y-B) y hy (y+B) ys
    (by rw [show y-B-y = -B by omega]; exact step)
    (by rw [show y-B-(y+B) = -A by omega]; exact (left_steps order neg).1) (by omega)).1 yp
  have prod := congrArg (fun x : ℝ => a*x) e₁
  linarith [prod,h.min_a,h.min_w y hy]

end Pattern
end Dice

namespace Dice
open Finset Polynomial OMA.S_arxiv_2209_09843

variable {D V : Finset ℤ} {w : ℤ → ℝ} {a m : ℝ} {x y z : ℤ}
variable (h : Frame D V w a m)
include h

lemma single_row (hx : x ∈ inner V w) (dx : z-x ∈ D) (solo : Lone D (inner V w) x z) :
    w z = 1 ∧ w x = 1-a := by
  obtain ⟨xv,small⟩ := (mem_inner h).mp hx
  have hp : x ∈ parents D V z := par.mpr ⟨xv,dx⟩
  have lone : parents D V z = {x} := by
    ext t
    rw [mem_singleton]
    refine ⟨fun ht => ?_,fun e => e.symm ▸ hp⟩
    by_contra ne
    have eq := pair_row h ht hp ne
    have lt : w t < 1 := by linarith [wpos h xv,mul_nonneg (apos h).le (wnonneg h z)]
    exact ne (solo t ((mem_inner h).mpr ⟨(par.mp ht).1,lt⟩) (par.mp ht).2)
  have hr := has_mass h hp
  rw [lone,sum_singleton] at hr
  have hz : z ∈ V := by
    by_contra absent
    rw [wzero h absent] at hr
    linarith
  have unit : w z = 1 := by
    by_contra ne
    have cnt := two_inputs h hz (lt_of_le_of_ne (h.bounds z hz).2.1 ne)
    rw [lone,card_singleton] at cnt
    omega
  rw [unit] at hr
  exact ⟨unit,by linarith⟩

theorem build_pattern (nz : (0:ℤ) ∉ D) : Pattern D (inner V w) w a := by
  refine ⟨nz, a_large h,a_small h,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨b,_,hb,_,_,_⟩ := h.top
    exact ⟨b,(mem_inner h).mpr ⟨is_top h hb,by linarith [apos h]⟩⟩
  · intro x hx
    exact h.oneThird.trans_le (h.bounds x ((mem_inner h).mp hx).1).1
  · intro z hz
    obtain ⟨eq,two⟩ := interior h hz
    rw [← eq] at two
    obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp two
    have hx : x ∈ parents D (inner V w) z := by simp [pair]
    have hy : y ∈ parents D (inner V w) z := by simp [pair]
    exact ⟨x,(par.mp hx).1,y,(par.mp hy).1,ne,(par.mp hx).2,(par.mp hy).2⟩
  · intro z x hx y hy t ht dx dy dt ne
    by_contra! diff
    have too : 2 < (parents D V z).card := two_lt_card_iff.mpr
      ⟨x,y,t,par.mpr ⟨((mem_inner h).mp hx).1,dx⟩,
        par.mpr ⟨((mem_inner h).mp hy).1,dy⟩,par.mpr ⟨((mem_inner h).mp ht).1,dt⟩,
        ne,diff.1.symm,diff.2.symm⟩
    exact (two_parents_max h z).not_gt too
  · intro z x hx y hy dx dy ne
    have hv := ((mem_inner h).mp hx).1
    have hv' := ((mem_inner h).mp hy).1
    have row := pair_row h (par.mpr ⟨hv,dx⟩) (par.mpr ⟨hv',dy⟩) ne
    refine ⟨fun _ => row,fun hz => ?_⟩
    have out : z ∉ V := by
      intro zv
      have ge : 1 ≤ w z := not_lt.mp (fun lt => hz ((mem_inner h).mpr ⟨zv,lt⟩))
      have big := mul_le_mul_of_nonneg_left ge (apos h).le
      linarith [h.oneThird,h.ma,(h.bounds x hv).1,(h.bounds y hv').1]
    rw [wzero h out] at row
    linarith
  · intro x hx z dx single
    obtain ⟨unit,val⟩ := single_row h hx dx single
    refine ⟨val,?_,?_⟩
    · intro t ht dt
      obtain ⟨tv,lt⟩ := (mem_inner h).mp ht
      have eq := unit_child h unit dx (ch.mpr ⟨tv,dt⟩)
      exact lt.ne (eq.symm ▸ unit)
    · intro v dv sole
      have vunit := (single_row h hx dv sole).1
      exact unit_child h unit dx (ch.mpr ⟨is_unit h vunit,dv⟩)

theorem impossible_third (nz : (0:ℤ) ∉ D) : False := by
  obtain ⟨r,s,t,u,rs,neg,pos,tu,shape⟩ := exactly_four h nz
  apply Pattern.first_positive_impossible (build_pattern h nz) (A := -r) (B := -s) (by omega)
  intro d lt
  rw [shape]
  simp only [mem_insert,mem_singleton]
  omega

omit h in
theorem no_third {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ZeroOne (P*Q)) (i : ℕ) : P.coeff i ≠ 1 / 3 := by
  intro eq
  have hint := coeff_integral hp hq binary i
  rw [eq] at hint
  have hrat : IsIntegral ℤ (1 / 3 : ℚ) := by
    apply (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp
    simpa using hint
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have he : (3:ℚ) * z = 1 := by
    change (z:ℚ) = 1 / 3 at hz
    linarith
  have ha : 3 * z = 1 := by exact_mod_cast he
  omega

omit h in
/-- One exceptional weight on one die forces a positive weight strictly
below one third of the maximum on the other. No multiplicity or support
condition on the second die is assumed. -/
theorem one_defect_strict_third (P Q : ℝ[X]) (hp : P.Monic) (hq : Q.Monic)
    (pp : ∀ n, 0 ≤ P.coeff n) (qp : ∀ n, 0 ≤ Q.coeff n) (binary : ZeroOne (P*Q))
    (i : ℕ) (pos : 0 < P.coeff i) (lt : P.coeff i < 1)
    (full : ∀ u ∈ P.support, u ≠ i → P.coeff u = 1) :
    ∃ j, 0 < Q.coeff j ∧ Q.coeff j < 1/3 := by
  have hu : Uniform P Q := ⟨hp,hq,pp,qp,binary⟩
  have hs : Single P i := ⟨pos,lt,full⟩
  obtain ⟨j,hj,minimal⟩ := exists_min_image Q.support Q.coeff ⟨_,leading_mem hq⟩
  refine ⟨j,coeff_pos_of_mem qp hj,?_⟩
  by_contra! ge
  have ne := no_third hq hp (show ZeroOne (Q*P) by rwa [mul_comm]) j
  have f := as_frame hu hs minimal (lt_of_le_of_ne ge ne.symm)
  apply impossible_third f
  intro e
  obtain ⟨u,hu,eq⟩ := mem_image.mp e
  have diff := (mem_erase.mp hu).1
  omega

end Dice

#print axioms Dice.escape
#print axioms Dice.weight_bound
#print axioms Dice.mem_mates
#print axioms Dice.sum_mates
#print axioms Dice.mate_le
#print axioms Dice.exists_mate
#print axioms Dice.step
#print axioms Dice.upper_complement
#print axioms Dice.small_companion
#print axioms Dice.bound_of_single
#print axioms Dice.one_exceptional_weight
#print axioms Dice.Shift.translated
#print axioms Dice.Shift.row
#print axioms Dice.Shift.negative
#print axioms Dice.coeff_integral
#print axioms Dice.no_half
#print axioms Dice.pair_row
#print axioms Dice.few_low
#print axioms Dice.few_heavy
#print axioms Dice.unit_child
#print axioms Dice.sibling
#print axioms Dice.many_steps
#print axioms Dice.ordinary_parent
#print axioms Dice.two_low_outputs
#print axioms Dice.exceptional_small
#print axioms Dice.proper_inputs
#print axioms Dice.high_count
#print axioms Dice.five_steps
#print axioms Dice.low_mass
#print axioms Dice.high_mass
#print axioms Dice.many_low
#print axioms Dice.exterior_bound
#print axioms Dice.capacity
#print axioms Dice.impossible
#print axioms Dice.a_small
#print axioms Dice.two_inputs
#print axioms Dice.active_bound
#print axioms Dice.high_inputs
#print axioms Dice.count_contradiction
#print axioms Dice.interior
#print axioms Dice.all_low_at_high
#print axioms Dice.high_outside
#print axioms Dice.row_deficit
#print axioms Dice.incidence_counts
#print axioms Dice.incidence_mass
#print axioms Dice.high_coverage
#print axioms Dice.low_deficit
#print axioms Dice.active_high
#print axioms Dice.low_row
#print axioms Dice.low_excess
#print axioms Dice.four_or_fewer
#print axioms Dice.exactly_four
#print axioms Dice.as_frame
#print axioms Dice.quantitative
#print axioms Dice.one_defect_cutoff
#print axioms Dice.one_third_or_middle_of_five
#print axioms Dice.Pattern.mate
#print axioms Dice.Pattern.strip
#print axioms Dice.Pattern.start
#print axioms Dice.Pattern.first_row
#print axioms Dice.Pattern.spacing
#print axioms Dice.Pattern.first_positive_impossible
#print axioms Dice.single_row
#print axioms Dice.build_pattern
#print axioms Dice.impossible_third
#print axioms Dice.no_third
#print axioms Dice.one_defect_strict_third
