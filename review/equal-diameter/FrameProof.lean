import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A continuous choice of directions and a compact set of long chords.
The endpoints of each projected chord determine a closed interval. When
the intersection shrinks to a point, both bounds are attained. -/

set_option autoImplicit false
open Set

namespace EqualDiameter

theorem balance_intervals {P : Type*} [TopologicalSpace P]
    {F : Set P} (hf : IsCompact F) (hne : F.Nonempty)
    (L U : ℝ → P → ℝ)
    (hL : Continuous (Function.uncurry L)) (hU : Continuous (Function.uncurry U))
    (hzero : ∃ t : ℝ, ∀ p ∈ F, L 0 p ≤ t ∧ t ≤ U 0 p)
    (hone : ∃ p ∈ F, U 1 p ≤ L 1 p) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t : ℝ,
      (∀ p ∈ F, L s p ≤ t ∧ t ≤ U s p) ∧
      (∃ p ∈ F, L s p = t) ∧ (∃ p ∈ F, U s p = t) := by
  let l (s : ℝ) := sSup (L s '' F)
  let u (s : ℝ) := sInf (U s '' F)
  have cl : Continuous l := hf.continuous_sSup (f := L) hL
  have cu : Continuous u := hf.continuous_sInf (f := U) hU
  have high (s : ℝ) : ∃ p ∈ F, l s = L s p ∧ ∀ q ∈ F, L s q ≤ L s p :=
    hf.exists_sSup_image_eq_and_ge hne
      (show Continuous (L s) from hL.comp (Continuous.prodMk_right s)).continuousOn
  have low (s : ℝ) : ∃ p ∈ F, u s = U s p ∧ ∀ q ∈ F, U s p ≤ U s q :=
    hf.exists_sInf_image_eq_and_le hne
      (show Continuous (U s) from hU.comp (Continuous.prodMk_right s)).continuousOn
  have ha : l 0 - u 0 ≤ 0 := by
    obtain ⟨t, ht⟩ := hzero
    obtain ⟨p, hp, ep, _⟩ := high 0
    obtain ⟨q, hq, eq, _⟩ := low 0
    rw [ep, eq]
    exact sub_nonpos.mpr ((ht p hp).1.trans (ht q hq).2)
  have hb : 0 ≤ l 1 - u 1 := by
    obtain ⟨r, hr, h⟩ := hone
    obtain ⟨p, _, ep, mp⟩ := high 1
    obtain ⟨q, _, eq, mq⟩ := low 1
    rw [ep, eq]
    exact sub_nonneg.mpr ((mq r hr).trans (h.trans (mp r hr)))
  obtain ⟨s, hs, ht⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (cl.sub cu).continuousOn (show (0:ℝ) ∈ Icc (l 0 - u 0) (l 1 - u 1) from ⟨ha, hb⟩)
  have he : l s = u s := sub_eq_zero.mp ht
  obtain ⟨p, hp, ep, mp⟩ := high s
  obtain ⟨q, hq, eq, mq⟩ := low s
  refine ⟨s, hs, l s, ?_, ⟨p, hp, ep.symm⟩, ⟨q, hq, (he.trans eq).symm⟩⟩
  intro r hr
  exact ⟨(mp r hr).trans_eq ep.symm, (he.trans eq).trans_le (mq r hr)⟩

end EqualDiameter

#print axioms EqualDiameter.balance_intervals

set_option autoImplicit false

namespace EqualDiameter

/-- Contract both endpoints toward a point in the strict half-space, keeping
the length of the resulting chord above the prescribed lower bound. -/
theorem move_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hc : Convex ℝ K) (f : E →L[ℝ] ℝ) {d t : ℝ} {x y z : E}
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hd : d < dist x y)
    (hfx : f x ≤ t) (hfy : f y ≤ t) (hfz : f z < t) :
    ∃ a ∈ K, ∃ b ∈ K, d < dist a b ∧ f a < t ∧ f b < t := by
  rcases lt_or_ge d 0 with hneg | hnonneg
  · exact ⟨z, hz, z, hz, hneg.trans_le dist_nonneg, hfz, hfz⟩
  have hxy : 0 < dist x y := hnonneg.trans_lt hd
  obtain ⟨r, hr, hr1⟩ := exists_between ((div_lt_one hxy).2 hd)
  have hr0 : 0 ≤ r := (div_nonneg hnonneg hxy.le).trans hr.le
  have hs : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : r + (1 - r) = 1 := by rw [add_comm, sub_add_cancel]
  have hstrict (u : E) (hu : f u ≤ t) : f (r • u + (1 - r) • z) < t := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      r * f u + (1 - r) * f z < r * t + (1 - r) * t :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu hr0)
          (mul_lt_mul_of_pos_left hfz hs)
      _ = t := by rw [← add_mul, hsum, one_mul]
  refine ⟨_, hc hx hz hr0 hs.le hsum, _, hc hy hz hr0 hs.le hsum, ?_,
    hstrict x hfx, hstrict y hfy⟩
  rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact (div_lt_iff₀ hxy).1 hr

end EqualDiameter

#print axioms EqualDiameter.move_far

/-! Closed long-chord constraints replace continuity of varying caps.
An extremal chord in the closure has length at least d, whereas the
strict inequalities are required only on chords longer than d. -/

set_option autoImplicit false

open Set Metric

namespace EqualDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {d : ℝ}

theorem long_chords (hk : IsCompact K) (hd : 0 ≤ d) (hD : d < diam K) :
    ∃ F : Set (E × E), IsCompact F ∧ F.Nonempty ∧
      (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ d ≤ dist p.1 p.2) ∧
      (∀ a ∈ K, ∀ b ∈ K, d < dist a b → (a,b) ∈ F) ∧
      (∀ S : Set (E × E), IsClosed S →
        (∀ a ∈ K, ∀ b ∈ K, d < dist a b → (a,b) ∈ S) → F ⊆ S) := by
  let A : Set (E × E) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ d < dist p.1 p.2}
  have hne : A.Nonempty := by
    by_contra h
    apply hD.not_ge
    refine diam_le_of_forall_dist_le hd (fun x hx y hy => le_of_not_gt ?_)
    exact fun hxy => h ⟨(x,y), hx, hy, hxy⟩
  have hs : closure A ⊆ K ×ˢ K :=
    closure_minimal (fun p hp => ⟨hp.1, hp.2.1⟩) (hk.prod hk).isClosed
  have hw : closure A ⊆ {p : E × E | d ≤ dist p.1 p.2} :=
    closure_minimal (fun p hp => hp.2.2.le)
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  refine ⟨closure A, (hk.prod hk).of_isClosed_subset isClosed_closure hs,
    hne.mono subset_closure, fun p hp => ⟨(hs hp).1, (hs hp).2, hw hp⟩,
    fun a ha b hb hab => subset_closure ⟨ha,hb,hab⟩, ?_⟩
  intro S hS hin
  exact closure_minimal (fun p hp => hin p.1 hp.1 p.2 hp.2.1 hp.2.2) hS

theorem cap_upper (hc : Convex ℝ K) (hd : 0 ≤ d) (f : E →L[ℝ] ℝ) (t : ℝ)
    (hz : ∃ z ∈ K, f z < t)
    (h : ∀ x ∈ K, ∀ y ∈ K, d < dist x y → t ≤ max (f x) (f y)) :
    diam {x ∈ K | f x ≤ t} ≤ d := by
  obtain ⟨z, hz, hfz⟩ := hz
  apply diam_le_of_forall_dist_le hd
  intro x hx y hy
  by_contra! hxy
  obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ :=
    move_far hc f hx.1 hy.1 hz hxy hx.2 hy.2 hfz
  exact (h a ha b hb hab).not_gt (max_lt hfa hfb)

theorem cap_lower (hk : IsCompact K) (f : E →L[ℝ] ℝ) (t : ℝ)
    (h : ∃ x ∈ K, ∃ y ∈ K, d ≤ dist x y ∧ max (f x) (f y) ≤ t) :
    d ≤ diam {x ∈ K | f x ≤ t} := by
  obtain ⟨x, hx, y, hy, hd, hxy⟩ := h
  exact hd.trans (dist_le_diam_of_mem
    (hk.isBounded.subset (fun _ hp => hp.1)) ⟨hx,(max_le_iff.mp hxy).1⟩
    ⟨hy,(max_le_iff.mp hxy).2⟩)

theorem strict_side (hc : Convex ℝ K) (hd : 0 ≤ d)
    (hD : d < diam K) (f : E →L[ℝ] ℝ) (t : ℝ)
    (hn : ∃ a ∈ K, ∃ b ∈ K, f a ≠ f b)
    (h : ∀ x ∈ K, ∀ y ∈ K, d < dist x y → t ≤ max (f x) (f y)) :
    ∃ z ∈ K, t < f z := by
  by_contra! hle
  have he : {x ∈ K | f x ≤ t} = K :=
    Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx, hle x hx⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have hz : ∃ z ∈ K, f z < t := by
    rcases hab.lt_or_gt with hlt | hgt
    · exact ⟨a, ha, hlt.trans_le (hle b hb)⟩
    · exact ⟨b, hb, hgt.trans_le (hle a ha)⟩
  have hu := cap_upper hc hd f t hz h
  rw [he] at hu
  exact hD.not_ge hu

end EqualDiameter

#print axioms EqualDiameter.long_chords
#print axioms EqualDiameter.cap_upper
#print axioms EqualDiameter.cap_lower
#print axioms EqualDiameter.strict_side

/-! Attained endpoints of the long-chord intervals certify exact diameter.
For a proper cut the upper estimates need only be tested on long chords. -/

set_option autoImplicit false
open Set Metric
namespace EqualDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {d : ℝ}

theorem cap_upper_rev (hc : Convex ℝ K) (hd : 0 ≤ d) (f : E →L[ℝ] ℝ) (t : ℝ)
    (hz : ∃ z ∈ K, t < f z)
    (h : ∀ x ∈ K, ∀ y ∈ K, d < dist x y → min (f x) (f y) ≤ t) :
    diam {x ∈ K | t ≤ f x} ≤ d := by
  have e : {x ∈ K | (-f) x ≤ -t} = {x ∈ K | t ≤ f x} := by
    ext x
    simp
  rw [← e]
  apply cap_upper hc hd (-f) (-t)
  · simpa using hz
  intro x hx y hy hxy
  simpa only [ContinuousLinearMap.neg_apply, max_neg_neg, neg_le_neg_iff] using h x hx y hy hxy

theorem cap_lower_rev (hk : IsCompact K) (f : E →L[ℝ] ℝ) (t : ℝ)
    (h : ∃ x ∈ K, ∃ y ∈ K, d ≤ dist x y ∧ t ≤ min (f x) (f y)) :
    d ≤ diam {x ∈ K | t ≤ f x} := by
  obtain ⟨x, hx, y, hy, hd, hxy⟩ := h
  exact hd.trans (dist_le_diam_of_mem
    (hk.isBounded.subset (fun _ hp => hp.1)) ⟨hx,(le_min_iff.mp hxy).1⟩
    ⟨hy,(le_min_iff.mp hxy).2⟩)

theorem certify_equal (hk : IsCompact K) (hc : Convex ℝ K) (hd : 0 ≤ d)
    (hD : d < diam K) (f : E →L[ℝ] ℝ) (t : ℝ) (hn : ∃ a ∈ K, ∃ b ∈ K, f a ≠ f b)
    (sep : ∀ x ∈ K, ∀ y ∈ K, d < dist x y → min (f x) (f y) ≤ t ∧ t ≤ max (f x) (f y))
    (left : ∃ x ∈ K, ∃ y ∈ K, d ≤ dist x y ∧ max (f x) (f y) ≤ t)
    (right : ∃ x ∈ K, ∃ y ∈ K, d ≤ dist x y ∧ t ≤ min (f x) (f y)) :
    (∃ x ∈ K, f x < t) ∧ (∃ x ∈ K, t < f x) ∧
    diam {x ∈ K | f x ≤ t} = d ∧ diam {x ∈ K | t ≤ f x} = d := by
  have hi := strict_side hc hd hD f t hn (fun x hx y hy hxy => (sep x hx y hy hxy).2)
  have lo : ∃ x ∈ K, f x < t := by
    have hneg : ∃ a ∈ K, ∃ b ∈ K, (-f) a ≠ (-f) b := by simpa using hn
    have h' : ∃ x ∈ K, -t < (-f) x := by
      apply strict_side hc hd hD (-f) (-t) hneg
      intro x hx y hy hxy
      simpa only [ContinuousLinearMap.neg_apply, max_neg_neg, neg_le_neg_iff] using
        (sep x hx y hy hxy).1
    simpa using h'
  exact ⟨lo, hi, le_antisymm
    (cap_upper hc hd f t lo (fun x hx y hy hxy => (sep x hx y hy hxy).2))
    (cap_lower hk f t left), le_antisymm
    (cap_upper_rev hc hd f t hi (fun x hx y hy hxy => (sep x hx y hy hxy).1))
    (cap_lower_rev hk f t right)⟩

end EqualDiameter

#print axioms EqualDiameter.cap_upper_rev
#print axioms EqualDiameter.cap_lower_rev
#print axioms EqualDiameter.certify_equal

/-! A nonconstant linear functional whose level line contains a given chord. -/

set_option autoImplicit false

namespace EqualDiameter

/-- The determinant against the chord direction takes distinct values in
every interior ball of the polygon. -/
theorem exists_chord_normal {K : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (hK : (interior K).Nonempty)
    (_ha : a ∈ K) (_hb : b ∈ K) (hab : a ≠ b) :
    ∃ g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, g a = g b ∧
      ∃ x ∈ K, ∃ y ∈ K, g x ≠ g y := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj
  let g := (a 0 - b 0) • p 1 - (a 1 - b 1) • p 0
  have hg (x : EuclideanSpace ℝ (Fin 2)) :
      g x = (a 0 - b 0) * x 1 - (a 1 - b 1) * x 0 := rfl
  refine ⟨g, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, hg, PiLp.sub_apply, PiLp.sub_apply, mul_comm, sub_self]
  have hdir : ∃ i : Fin 2, g (EuclideanSpace.single i 1) ≠ 0 := by
    by_cases h₀ : a 0 = b 0
    · have h₁ : a 1 ≠ b 1 := by
        intro he
        apply hab
        apply PiLp.ext
        intro i
        fin_cases i
        · exact h₀
        · exact he
      exact ⟨0, by simp [hg, EuclideanSpace.single, sub_eq_zero, h₁.symm]⟩
    · exact ⟨1, by simp [hg, EuclideanSpace.single, sub_eq_zero, h₀]⟩
  obtain ⟨i, hi⟩ := hdir
  obtain ⟨x, hx⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x, interior_subset hx, x + (r / 2) • EuclideanSpace.single i (1 : ℝ), hball ?_, ?_⟩
  · have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hnorm, mul_one]
    exact half_lt_self hr
  · rw [map_add, map_smul, smul_eq_mul]
    intro he
    exact mul_ne_zero (half_pos hr).ne' hi (add_left_cancel (he.symm.trans (add_zero (g x)).symm))

end EqualDiameter

#print axioms EqualDiameter.exists_chord_normal

/-!
# Exact bisection at a prescribed diameter

Run through linear forms along the segment from a feasible normal to a
normal perpendicular to a long chord. At the first normal every projected
long chord straddles the cut, while at the last normal one chord projects
to a singleton. Balance the two continuous extreme endpoints. At the
balancing point, a limiting chord on each side witnesses the lower bound.
-/

set_option autoImplicit false
open Set Metric

namespace EqualDiameter

theorem prescribed_bisection {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {d : ℝ} (hd : 0 ≤ d) (hD : d < diam K)
    (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (r : ℝ)
    (hl : diam {x ∈ K | f x ≤ r} ≤ d) (hr : diam {x ∈ K | r ≤ f x} ≤ d) :
    ∃ (u : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (t : ℝ),
      (∃ x ∈ K, u x < t) ∧ (∃ x ∈ K, t < u x) ∧
      diam {x ∈ K | u x ≤ t} = d ∧ diam {x ∈ K | t ≤ u x} = d := by
  have sep : ∀ a ∈ K, ∀ b ∈ K, d < dist a b →
      min (f a) (f b) < r ∧ r < max (f a) (f b) := by
    intro a ha b hb h
    constructor
    · by_contra! hn
      obtain ⟨ea, eb⟩ := le_min_iff.mp hn
      have hbnd : Bornology.IsBounded {x ∈ K | r ≤ f x} :=
        hk.isBounded.subset (fun _ hx => hx.1)
      exact h.not_ge ((dist_le_diam_of_mem hbnd ⟨ha,ea⟩ ⟨hb,eb⟩).trans hr)
    · by_contra! hn
      obtain ⟨ea, eb⟩ := max_le_iff.mp hn
      have hbnd : Bornology.IsBounded {x ∈ K | f x ≤ r} :=
        hk.isBounded.subset (fun _ hx => hx.1)
      exact h.not_ge ((dist_le_diam_of_mem hbnd ⟨ha,ea⟩ ⟨hb,eb⟩).trans hl)
  have far : ∃ a ∈ K, ∃ b ∈ K, d < dist a b := by
    by_contra! h
    exact hD.not_ge (diam_le_of_forall_dist_le hd h)
  obtain ⟨a, ha, b, hb, hab⟩ := far
  have hne : f a ≠ f b := by
    obtain ⟨h, h'⟩ := sep a ha b hb hab
    intro e
    rw [e, min_self] at h
    rw [e, max_self] at h'
    exact h.not_ge h'.le
  obtain ⟨g, hg, hnc⟩ := exists_chord_normal hi ha hb (fun e => hne (congrArg f e))
  let u (s : ℝ) := (1-s) • f + s • g
  have u0 : u 0 = f := by simp [u]
  have u1 : u 1 = g := by simp [u]
  have nonconstant (s : ℝ) : ∃ x ∈ K, ∃ y ∈ K, u s x ≠ u s y := by
    by_cases hs : s = 1
    · rwa [hs, u1]
    refine ⟨a, ha, b, hb, ?_⟩
    simp only [u, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hg, ne_eq, add_left_inj]
    exact fun e => hne (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hs)) e)
  obtain ⟨F, hF, neF, inF, farF, dense⟩ := long_chords hk hd hD
  let L (s : ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    min (u s p.1) (u s p.2)
  let U (s : ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    max (u s p.1) (u s p.2)
  have cl : Continuous (Function.uncurry L) := by
    simp only [Function.uncurry, L, u, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have cu : Continuous (Function.uncurry U) := by
    simp only [Function.uncurry, U, u, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have init : ∃ t, ∀ p ∈ F, L 0 p ≤ t ∧ t ≤ U 0 p := by
    refine ⟨r, ?_⟩
    have cl0 : Continuous (L 0) := cl.comp (Continuous.prodMk_right 0)
    have cu0 : Continuous (U 0) := cu.comp (Continuous.prodMk_right 0)
    have hz := dense {p | L 0 p ≤ r ∧ r ≤ U 0 p}
      ((isClosed_le cl0 continuous_const).inter (isClosed_le continuous_const cu0))
    refine fun p hp => hz ?_ hp
    intro x hx y hy hxy
    obtain ⟨el, er⟩ := sep x hx y hy hxy
    change L 0 (x,y) ≤ r ∧ r ≤ U 0 (x,y)
    simpa only [L, U, u0] using And.intro el.le er.le
  have last : ∃ p ∈ F, U 1 p ≤ L 1 p :=
    ⟨(a,b), farF a ha b hb hab, by simp [U, L, u1, hg]⟩
  obtain ⟨s, _, t, hsep, ⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩ :=
    balance_intervals hF neF L U cl cu init last
  refine ⟨u s, t, certify_equal hk hc hd hD (u s) t (nonconstant s) ?_ ?_ ?_⟩
  · exact fun x hx y hy hxy => hsep (x,y) (farF x hx y hy hxy)
  · obtain ⟨hx, hy, hdist⟩ := inF q hq
    exact ⟨q.1, hx, q.2, hy, hdist, eq.le⟩
  · obtain ⟨hx, hy, hdist⟩ := inF p hp
    exact ⟨p.1, hx, p.2, hy, hdist, ep.ge⟩

end EqualDiameter

#print axioms EqualDiameter.prescribed_bisection

/-! On the family of all long chords the minimum upper endpoint is
the threshold where a growing small cap first reaches diameter d. -/

set_option autoImplicit false
open Set Metric

namespace EqualDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {d : ℝ}

theorem slide_up (hk : IsCompact K) (hc : Convex ℝ K)
    (hd : 0 ≤ d) (hD : d < diam K) (f : E →L[ℝ] ℝ) (m : ℝ)
    (hlo : ∃ z ∈ K, f z < m)
    (hsmall : diam {x ∈ K | f x ≤ m} ≤ d) :
    ∃ t, m ≤ t ∧ (∃ x ∈ K, t < f x) ∧ diam {x ∈ K | f x ≤ t} = d := by
  obtain ⟨F, hF, neF, inF, farF, dense⟩ := long_chords hk hd hD
  let U (p : E × E) := max (f p.1) (f p.2)
  have cu : Continuous U := (f.continuous.comp continuous_fst).max
    (f.continuous.comp continuous_snd)
  obtain ⟨p, hp, _, hmin⟩ := hF.exists_sInf_image_eq_and_le neF cu.continuousOn
  have hm : m ≤ U p := by
    refine dense {q | m ≤ U q} (isClosed_le continuous_const cu) ?_ hp
    intro x hx y hy hxy
    change m ≤ max (f x) (f y)
    by_contra! h
    have hbnd : Bornology.IsBounded {x ∈ K | f x ≤ m} :=
      hk.isBounded.subset (fun _ hw => hw.1)
    have he := max_le_iff.mp h.le
    exact hxy.not_ge ((dist_le_diam_of_mem hbnd ⟨hx,he.1⟩ ⟨hy,he.2⟩).trans hsmall)
  obtain ⟨z, hz, hfz⟩ := hlo
  obtain ⟨hx, hy, hdist⟩ := inF p hp
  have he : diam {x ∈ K | f x ≤ U p} = d := le_antisymm
    (cap_upper hc hd f (U p) ⟨z,hz,hfz.trans_le hm⟩
      (fun a ha b hb hab => hmin (a,b) (farF a ha b hb hab)))
    (cap_lower hk f (U p) ⟨p.1, hx, p.2, hy, hdist, le_rfl⟩)
  refine ⟨U p, hm, ?_, he⟩
  by_contra! h
  have heq : {x ∈ K | f x ≤ U p} = K :=
    Subset.antisymm (fun _ hw => hw.1) (fun x hw => ⟨hw, h x hw⟩)
  rw [heq] at he
  exact hD.ne he.symm

theorem slide_down (hk : IsCompact K) (hc : Convex ℝ K)
    (hd : 0 ≤ d) (hD : d < diam K) (f : E →L[ℝ] ℝ) (m : ℝ)
    (hhi : ∃ z ∈ K, m < f z)
    (hsmall : diam {x ∈ K | m ≤ f x} ≤ d) :
    ∃ t, t ≤ m ∧ (∃ x ∈ K, f x < t) ∧ diam {x ∈ K | t ≤ f x} = d := by
  obtain ⟨u, hu, hproper, ht⟩ := slide_up hk hc hd hD (-f) (-m)
    (by simpa using hhi) (by simpa using hsmall)
  refine ⟨-u, neg_le.mp hu, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.neg_apply, lt_neg] using hproper
  · have he : {x ∈ K | -u ≤ f x} = {x ∈ K | (-f) x ≤ u} := by
      ext x
      simp only [mem_setOf_eq, ContinuousLinearMap.neg_apply, neg_le]
    rw [he, ht]

end EqualDiameter

#print axioms EqualDiameter.slide_up
#print axioms EqualDiameter.slide_down

/-! Halve the specified coordinate range on every unfinished child.
When a slide would leave the other child too small, switch direction
using the bisection theorem. -/

set_option autoImplicit false
open Set Metric

namespace EqualDiameter

theorem controlled_cut {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {d : ℝ} (hd : 0 ≤ d) (hD : d < diam K)
    (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (m : ℝ)
    (hlo : ∃ x ∈ K, f x < m) (hhi : ∃ x ∈ K, m < f x) :
    ∃ (u : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (t : ℝ),
      (∃ x ∈ K, u x < t) ∧ (∃ x ∈ K, t < u x) ∧
      d ≤ diam {x ∈ K | u x ≤ t} ∧ d ≤ diam {x ∈ K | t ≤ u x} ∧
      (diam {x ∈ K | u x ≤ t} ≠ d → ∀ x ∈ K, u x ≤ t → f x ≤ m) ∧
      (diam {x ∈ K | t ≤ u x} ≠ d → ∀ x ∈ K, t ≤ u x → m ≤ f x) := by
  by_cases done : ∃ s : ℝ,
      diam {x ∈ K | f x ≤ s} ≤ d ∧ diam {x ∈ K | s ≤ f x} ≤ d
  · obtain ⟨s, hl, hr⟩ := done
    obtain ⟨u, t, ha, hb, h1, h2⟩ := prescribed_bisection hk hc hi hd hD f s hl hr
    exact ⟨u, t, ha, hb, h1.ge, h2.ge, fun hn => (hn h1).elim, fun hn => (hn h2).elim⟩
  rcases le_total (diam {x ∈ K | f x ≤ m}) d with hl | hl
  · obtain ⟨s, hms, hproper, he⟩ := slide_up hk hc hd hD f m hlo hl
    obtain ⟨z, hz, hfz⟩ := hlo
    have hgt : d < diam {x ∈ K | s ≤ f x} :=
      lt_of_not_ge (fun hr => done ⟨s, he.le, hr⟩)
    exact ⟨f, s, ⟨z, hz, hfz.trans_le hms⟩, hproper, he.ge, hgt.le,
      fun hn => (hn he).elim, fun _ _ _ h => hms.trans h⟩
  rcases le_total (diam {x ∈ K | m ≤ f x}) d with hr | hr
  · obtain ⟨s, hsm, hproper, he⟩ := slide_down hk hc hd hD f m hhi hr
    obtain ⟨z, hz, hfz⟩ := hhi
    have hgt : d < diam {x ∈ K | f x ≤ s} :=
      lt_of_not_ge (fun h => done ⟨s, h, he.le⟩)
    exact ⟨f, s, hproper, ⟨z, hz, hsm.trans_lt hfz⟩, hgt.le, he.ge,
      fun _ _ _ h => h.trans hsm, fun hn => (hn he).elim⟩
  exact ⟨f, m, hlo, hhi, hl, hr, fun _ _ _ h => h, fun _ _ _ h => h⟩

end EqualDiameter

#print axioms EqualDiameter.controlled_cut

/-!
# The cap budget and the adjustable rectangle

The geometric input is a controlled cut in either coordinate. The predicate
`finished p m` means that at most `m` successful pieces suffice for `p`.
-/

set_option autoImplicit false

namespace EqualDiameter

variable {α : Type*}

/-- Only children still above the target diameter need range estimates. -/
def ControlledChild (valid success : α → Prop) (x y r : α → ℝ) (p c : α) : Prop :=
  valid c ∧ (¬ success c → x c ≤ x p ∧ y c ≤ y p ∧ r c ≤ r p / 2)

/-- A cut finishing both children at once also satisfies this condition. -/
def ControlledCuts (valid success : α → Prop) (x y : α → ℝ)
    (split : α → α → α → Prop) : Prop :=
  ∀ p, valid p → ¬ success p → ∀ r, r = x ∨ r = y →
    ∃ a b, split p a b ∧ ControlledChild valid success x y r p a ∧
      ControlledChild valid success x y r p b

/-- The final range bounds are incompatible with squared diameter at least
`(5/16)²` whenever the bounding box controls the squared diameter. -/
theorem small_cap_impossible {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hux : u ≤ 11 / 64) (hvy : v ≤ 1 / 4)
    (hlower : (5 / 16 : ℝ) ^ 2 ≤ s) (hbox : s ≤ u ^ 2 + v ^ 2) : False := by
  rw [sq, sq] at hbox
  rw [sq] at hlower
  linarith only [mul_self_le_mul_self hu hux, mul_self_le_mul_self hv hvy, hlower, hbox]

/-- Halve the horizontal range once and the vertical range twice. -/
theorem eight_piece_bound (valid success : α → Prop) (x y : α → ℝ)
    (split : α → α → α → Prop) (finished : α → ℕ → Prop)
    (cuts : ControlledCuts valid success x y split)
    (terminal : ∀ p, valid p → x p ≤ 11 / 64 → y p ≤ 1 / 4 → success p)
    (one : ∀ p m, success p → 0 < m → finished p m)
    (join : ∀ p a b m n, split p a b → finished a m → finished b n → finished p (m + n))
    (root : α) (hroot : valid root) (hx : x root ≤ 11 / 32) (hy : y root ≤ 1) :
    finished root 8 := by
  have step (p : α) (r : α → ℝ) (m : ℕ) (hp : valid p) (hr : r = x ∨ r = y)
      (hm : 0 < m)
      (descend : ∀ c, valid c → x c ≤ x p → y c ≤ y p → r c ≤ r p / 2 → finished c m) :
      finished p (m + m) := by
    by_cases hs : success p
    · exact one p (m + m) hs (by omega)
    obtain ⟨a, b, hab, ha, hb⟩ := cuts p hp hs r hr
    have child (c : α) (hc : ControlledChild valid success x y r p c) : finished c m := by
      by_cases he : success c
      · exact one c m he hm
      obtain ⟨hcx, hcy, hcr⟩ := hc.2 he
      exact descend c hc.1 hcx hcy hcr
    exact join p a b m m hab (child a ha) (child b hb)
  refine step root x 4 hroot (.inl rfl) (by decide) ?_
  intro a ha _ hay hax
  refine step a y 2 ha (.inr rfl) (by decide) ?_
  intro b hb hbx _ hby
  refine step b y 1 hb (.inr rfl) (by decide) ?_
  intro c hc hcx _ hcy
  exact one c 1 (terminal c hc (by linarith only [hcx, hbx, hax, hx])
    (by linarith only [hcy, hby, hay, hy])) (by decide)

/-- Of the `k` strips, cut exactly `n - q - k` along a diagonal. Each cut
replaces one rectangle by two triangles. -/
theorem strip_diagonals {n q k : ℕ} (hn : 64 ≤ n) (hq : 4 ≤ q) (hq' : q ≤ 32)
    (hk : k = n / 2) :
    k ≤ n - q ∧ n - q ≤ 2 * k ∧ n - q - k ≤ k ∧
      q + (k - (n - q - k)) + 2 * (n - q - k) = n := by
  omega

end EqualDiameter

#print axioms EqualDiameter.ControlledChild
#print axioms EqualDiameter.ControlledCuts
#print axioms EqualDiameter.small_cap_impossible
#print axioms EqualDiameter.eight_piece_bound
#print axioms EqualDiameter.strip_diagonals

/-! Cutting halfway between the extreme values of a linear functional
halves its width on both closed pieces. -/

set_option autoImplicit false

namespace EqualDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B K : Set E}

noncomputable def width (f : E →L[ℝ] ℝ) (K : Set E) : ℝ :=
  sSup (f '' K) - sInf (f '' K)

theorem width_le (hk : IsCompact K) (hn : K.Nonempty) (f : E →L[ℝ] ℝ)
    {w : ℝ} (h : ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ w) : width f K ≤ w := by
  obtain ⟨x, hx, ex⟩ := hk.exists_sSup_image_eq hn f.continuous.continuousOn
  obtain ⟨y, hy, ey⟩ := hk.exists_sInf_image_eq hn f.continuous.continuousOn
  rw [width, ex, ey]
  exact h x hx y hy

theorem abs_sub_le_width (hk : IsCompact K) (f : E →L[ℝ] ℝ)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : |f x - f y| ≤ width f K := by
  have hc := hk.image f.continuous
  have bound (a : E) (ha : a ∈ K) (b : E) (hb : b ∈ K) : f a - f b ≤ width f K :=
    sub_le_sub (le_csSup hc.bddAbove (Set.mem_image_of_mem f ha))
      (csInf_le hc.bddBelow (Set.mem_image_of_mem f hb))
  exact abs_sub_le_iff.mpr ⟨bound x hx y hy, bound y hy x hx⟩

theorem width_mono (hb : IsCompact B) (hk : IsCompact K) (hsub : B ⊆ K)
    (hn : B.Nonempty) (f : E →L[ℝ] ℝ) : width f B ≤ width f K := by
  apply width_le hb hn f
  intro x hx y hy
  exact (le_abs_self _).trans (abs_sub_le_width hk f (hsub hx) (hsub hy))

theorem width_midpoint (hk : IsCompact K) (f : E →L[ℝ] ℝ)
    (hnc : ∃ a ∈ K, ∃ b ∈ K, f a ≠ f b) :
    ∃ t, (∃ a ∈ K, f a < t) ∧ (∃ b ∈ K, t < f b) ∧
      (∀ x ∈ K, ∀ y ∈ K, f x ≤ t → f y ≤ t → f x - f y ≤ width f K / 2) ∧
      (∀ x ∈ K, ∀ y ∈ K, t ≤ f x → t ≤ f y → f x - f y ≤ width f K / 2) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnc
  have hp : 0 < width f K :=
    (abs_pos.mpr (sub_ne_zero.mpr hab)).trans_le (abs_sub_le_width hk f ha hb)
  obtain ⟨l, hl, el, hmin⟩ := hk.exists_sInf_image_eq_and_le ⟨a, ha⟩ f.continuous.continuousOn
  obtain ⟨u, hu, eu, hmax⟩ := hk.exists_sSup_image_eq_and_ge ⟨a, ha⟩ f.continuous.continuousOn
  rw [width, eu, el] at hp ⊢
  refine ⟨f l + (f u - f l) / 2, ⟨l, hl, lt_add_of_pos_right _ (half_pos hp)⟩,
    ⟨u, hu, add_sub_div_two_lt (sub_pos.mp hp)⟩, ?_, ?_⟩
  · intro x _ y hy hxt _
    exact (sub_le_sub hxt (hmin y hy)).trans_eq (add_sub_cancel_left _ _)
  · intro x hx y _ _ hty
    refine (sub_le_sub (hmax x hx) hty).trans_eq ?_
    rw [← sub_sub, sub_self_div_two]

end EqualDiameter

#print axioms EqualDiameter.width
#print axioms EqualDiameter.width_le
#print axioms EqualDiameter.abs_sub_le_width
#print axioms EqualDiameter.width_mono
#print axioms EqualDiameter.width_midpoint

/-! Equal-diameter covers with a bound on the number of pieces. -/

set_option autoImplicit false
open Set

namespace EqualDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Covered (d : ℝ) (K : Set E) (m : ℕ) : Prop :=
  ∃ L : List (Set E), L ≠ [] ∧ L.length ≤ m ∧ (⋃ A ∈ L, A) = K ∧
    (∀ A ∈ L, IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧ Metric.diam A = d) ∧
    L.Pairwise (fun A B => Disjoint (interior A) (interior B))

variable {d : ℝ} {K A B : Set E} {m n : ℕ}

theorem cover_one (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : Metric.diam K = d) (hm : 0 < m) : Covered d K m := by
  refine ⟨[K], by simp, Nat.succ_le_of_lt hm, ?_, ?_, List.pairwise_singleton _ _⟩
  · ext x
    simp
  · intro S hS
    obtain rfl := List.mem_singleton.mp hS
    exact ⟨hk, hc, hi, hd⟩

theorem cover_join (hu : A ∪ B = K) (hdis : Disjoint (interior A) (interior B))
    (ha : Covered d A m) (hb : Covered d B n) : Covered d K (m + n) := by
  obtain ⟨L, hL, lm, lu, lp, ld⟩ := ha
  obtain ⟨R, _, rn, ru, rp, rd⟩ := hb
  refine ⟨L ++ R, List.append_ne_nil_of_left_ne_nil hL R, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add lm rn
  · rw [← hu, ← lu, ← ru]
    ext x
    simp only [mem_iUnion₂, exists_prop, List.mem_append, mem_union, or_and_right, exists_or]
  · intro S hS
    exact (List.mem_append.mp hS).elim (lp S) (rp S)
  · refine List.pairwise_append.mpr ⟨ld, rd, ?_⟩
    intro S hS T hT
    have hs : S ⊆ A := by
      rw [← lu]
      exact fun _ hx => mem_iUnion₂.mpr ⟨S, hS, hx⟩
    have ht : T ⊆ B := by
      rw [← ru]
      exact fun _ hx => mem_iUnion₂.mpr ⟨T, hT, hx⟩
    exact hdis.mono (interior_mono hs) (interior_mono ht)

end EqualDiameter

#print axioms EqualDiameter.Covered
#print axioms EqualDiameter.cover_one
#print axioms EqualDiameter.cover_join

/-! A cut meeting both strict half-spaces produces two convex bodies. -/

set_option autoImplicit false
open Set

namespace EqualDiameter

theorem cut_interiors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (f : E →L[ℝ] ℝ) (t : ℝ) (hl : ∃ z ∈ K, f z < t) (hr : ∃ z ∈ K, t < f z) :
    let A := {x ∈ K | f x ≤ t}
    let B := {x ∈ K | t ≤ f x}
    (IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty) ∧
    (IsCompact B ∧ Convex ℝ B ∧ (interior B).Nonempty) ∧
    A ∪ B = K ∧ Disjoint (interior A) (interior B) := by
  intro A B
  obtain ⟨a, ha, hlt⟩ := hl
  obtain ⟨b, hb, hgt⟩ := hr
  have hf : f ≠ 0 := by
    intro h
    simp only [h, zero_apply] at hlt hgt
    exact hlt.not_ge hgt.le
  have hopen := f.isOpenMap_of_ne_zero hf
  have left : interior A = interior K ∩ f ⁻¹' Iio t := by
    change interior (K ∩ f ⁻¹' Iic t) = _
    rw [interior_inter, ← hopen.preimage_interior_eq_interior_preimage f.continuous,
      interior_Iic]
  have right : interior B = interior K ∩ f ⁻¹' Ioi t := by
    change interior (K ∩ f ⁻¹' Ici t) = _
    rw [interior_inter, ← hopen.preimage_interior_eq_interior_preimage f.continuous,
      interior_Ici]
  have dense : K ⊆ closure (interior K) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  refine ⟨⟨hk.inter_right (t := f ⁻¹' Iic t) (isClosed_Iic.preimage f.continuous),
    hc.inter ((convex_Iic (𝕜 := ℝ) t).linear_preimage f.toLinearMap), ?_⟩,
    ⟨hk.inter_right (t := f ⁻¹' Ici t) (isClosed_Ici.preimage f.continuous),
    hc.inter ((convex_Ici (𝕜 := ℝ) t).linear_preimage f.toLinearMap), ?_⟩, ?_, ?_⟩
  · rw [left, inter_comm]
    exact mem_closure_iff.mp (dense ha) (f ⁻¹' Iio t) (isOpen_Iio.preimage f.continuous) hlt
  · rw [right, inter_comm]
    exact mem_closure_iff.mp (dense hb) (f ⁻¹' Ioi t) (isOpen_Ioi.preimage f.continuous) hgt
  · refine Subset.antisymm (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1)) ?_
    intro x hx
    rcases le_total (f x) t with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rw [left, right, Set.disjoint_left]
    intro x hx hy
    exact (show f x < t from hx.2).not_ge (show t < f x from hy.2).le

end EqualDiameter

#print axioms EqualDiameter.cut_interiors

/-!
# The eight-piece theorem in the Euclidean plane
All cuts, compactness, convexity, interior conditions, disjointness and
piece counts are part of the conclusion or proved internally.
-/

set_option autoImplicit false
open Set Metric
namespace EqualDiameter

theorem coordinate_varies {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hi : (interior K).Nonempty) (i : Fin 2) :
    ∃ a ∈ K, ∃ b ∈ K, a i ≠ b i := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x, interior_subset hx, x + (r / 2) • EuclideanSpace.single i 1, hball ?_, ?_⟩
  · have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hnorm, mul_one]
    exact half_lt_self hr
  · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hr.ne']

theorem cap_terminal {K : Set (EuclideanSpace ℝ (Fin 2))} (hk : IsCompact K)
    {d : ℝ} (hd : 5 / 16 ≤ d)
    (hx : width (EuclideanSpace.proj 0) K ≤ 11 / 64)
    (hy : width (EuclideanSpace.proj 1) K ≤ 1 / 4) :
    diam K ≤ d := by
  apply diam_le_of_forall_dist_le (le_trans (by norm_num : (0 : ℝ) ≤ 5 / 16) hd)
  intro a ha b hb
  have h₀ : |a 0 - b 0| ≤ 11 / 64 :=
    (abs_sub_le_width hk (EuclideanSpace.proj 0) ha hb).trans hx
  have h₁ : |a 1 - b 1| ≤ 1 / 4 :=
    (abs_sub_le_width hk (EuclideanSpace.proj 1) ha hb).trans hy
  by_contra! h
  apply small_cap_impossible (abs_nonneg _) (abs_nonneg _) h₀ h₁
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5 / 16) (hd.trans h.le) 2)
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]

set_option maxHeartbeats 1000000 in
theorem eight_piece_cap {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {d : ℝ} (hd : 5 / 16 ≤ d) (hD : d ≤ diam K)
    (hx : width (EuclideanSpace.proj 0) K ≤ 11 / 32)
    (hy : width (EuclideanSpace.proj 1) K ≤ 1) :
    Covered d K 8 := by
  let valid (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧ d ≤ diam P
  let success (P : Set (EuclideanSpace ℝ (Fin 2))) := valid P ∧ diam P = d
  let w (i : Fin 2) (P : Set (EuclideanSpace ℝ (Fin 2))) := width (EuclideanSpace.proj i) P
  let split (P A B : Set (EuclideanSpace ℝ (Fin 2))) :=
    A ∪ B = P ∧ Disjoint (interior A) (interior B)
  have hd0 : 0 ≤ d := (by norm_num : (0:ℝ) ≤ 5 / 16).trans hd
  refine eight_piece_bound valid success (w 0) (w 1) split (Covered d)
    ?_ ?_ ?_ ?_ K ⟨hk,hc,hi,hD⟩ hx hy
  · intro P hp hn r hr
    have hiP := hp.2.2.1
    have hgt : d < diam P := lt_of_le_of_ne hp.2.2.2 (fun e => hn ⟨hp,e.symm⟩)
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, r = w i :=
      hr.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
    let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    obtain ⟨m, hlo, hhi, hml, hmr⟩ := width_midpoint hp.1 f (coordinate_varies hiP i)
    obtain ⟨u, t, lo, hi', dl, dr, liml, limr⟩ :=
      controlled_cut hp.1 hp.2.1 hiP hd0 hgt f m hlo hhi
    let A := {x ∈ P | u x ≤ t}
    let B := {x ∈ P | t ≤ u x}
    obtain ⟨⟨ka,ca,ia⟩, ⟨kb,cb,ib⟩, hu, hdis⟩ :=
      cut_interiors hp.1 hp.2.1 hiP u t lo hi'
    have va : valid A := ⟨ka,ca,ia,dl⟩
    have vb : valid B := ⟨kb,cb,ib,dr⟩
    have na : A.Nonempty := ia.mono interior_subset
    have nb : B.Nonempty := ib.mono interior_subset
    have suba : A ⊆ P := fun _ h => h.1
    have subb : B ⊆ P := fun _ h => h.1
    refine ⟨A,B,⟨hu,hdis⟩,⟨va,?_⟩,⟨vb,?_⟩⟩
    · intro hna
      have ha := liml (fun e => hna ⟨va,e⟩)
      refine ⟨width_mono ka hp.1 suba na _, width_mono ka hp.1 suba na _, width_le ka na f ?_⟩
      intro x hxx y hyy
      exact hml x hxx.1 y hyy.1 (ha x hxx.1 hxx.2) (ha y hyy.1 hyy.2)
    · intro hnb
      have hb := limr (fun e => hnb ⟨vb,e⟩)
      refine ⟨width_mono kb hp.1 subb nb _, width_mono kb hp.1 subb nb _, width_le kb nb f ?_⟩
      intro x hxx y hyy
      exact hmr x hxx.1 y hyy.1 (hb x hxx.1 hxx.2) (hb y hyy.1 hyy.2)
  · intro P hp h₀ h₁
    exact ⟨hp, le_antisymm (cap_terminal hp.1 hd h₀ h₁) hp.2.2.2⟩
  · intro P m hs hm
    exact cover_one hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.2 hm
  · intro P A B m n hs
    exact cover_join hs.1 hs.2

end EqualDiameter

#print axioms EqualDiameter.coordinate_varies
#print axioms EqualDiameter.cap_terminal
#print axioms EqualDiameter.eight_piece_cap

/-! Equal-diameter pieces surrounding a distinguished remainder. -/

set_option autoImplicit false
open Set

namespace EqualDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the pieces outside the remainder count towards the bounds. -/
def Around (d : ℝ) (R K : Set E) (m n : ℕ) : Prop :=
  ∃ L : List (Set E), m ≤ L.length ∧ L.length ≤ n ∧ (⋃ A ∈ (R :: L), A) = K ∧
    (∀ A ∈ L, IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧ Metric.diam A = d) ∧
    (R :: L).Pairwise (fun A B => Disjoint (interior A) (interior B))

theorem around_start (d : ℝ) (R : Set E) : Around d R R 0 0 := by
  refine ⟨[], le_rfl, le_rfl, ?_, by simp, List.pairwise_singleton _ _⟩
  ext x
  simp

theorem around_join {R A B K : Set E} {d : ℝ} {m n t : ℕ}
    (hu : A ∪ B = K) (hdis : Disjoint (interior A) (interior B))
    (ha : Around d R A m n) (hb : Covered d B t) : Around d R K (m + 1) (n + t) := by
  obtain ⟨L, lm, ln, lu, lp, ld⟩ := ha
  obtain ⟨M, hM, mt, mu, mp, md⟩ := hb
  refine ⟨L ++ M, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]
    apply Nat.add_le_add lm
    cases M with
    | nil => exact (hM rfl).elim
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [List.length_append]
    exact Nat.add_le_add ln mt
  · rw [← List.cons_append, ← hu, ← lu, ← mu]
    ext x
    simp only [mem_iUnion₂, exists_prop, List.mem_append, mem_union, or_and_right, exists_or]
  · intro S hS
    exact (List.mem_append.mp hS).elim (lp S) (mp S)
  · rw [← List.cons_append]
    refine List.pairwise_append.mpr ⟨ld, md, ?_⟩
    intro S hS T hT
    have hs : S ⊆ A := by
      rw [← lu]
      exact fun _ hx => mem_iUnion₂.mpr ⟨S, hS, hx⟩
    have ht : T ⊆ B := by
      rw [← mu]
      exact fun _ hx => mem_iUnion₂.mpr ⟨T, hT, hx⟩
    exact hdis.mono (interior_mono hs) (interior_mono ht)

end EqualDiameter

#print axioms EqualDiameter.Around
#print axioms EqualDiameter.around_start
#print axioms EqualDiameter.around_join

/-! The diameter segment and a rectangle inside the normalized polygon. -/

set_option autoImplicit false

namespace EqualDiameter

variable {K : Set (EuclideanSpace ℝ (Fin 2))}

theorem normalized_base (hc : Convex ℝ K) (h₀ : !₂[0, 0] ∈ K) (h₁ : !₂[1, 0] ∈ K) :
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → !₂[p, 0] ∈ K := by
  intro p hp₀ hp₁
  have he : (!₂[p, 0] : EuclideanSpace ℝ (Fin 2)) =
      (1 - p) • !₂[(0 : ℝ), 0] + p • !₂[(1 : ℝ), 0] := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change p = (1 - p) * 0 + p * 1
      simp
    · change (0 : ℝ) = (1 - p) * 0 + p * 0
      simp
  rw [he]
  exact hc h₀ h₁ (sub_nonneg.mpr hp₁) hp₀ (sub_add_cancel 1 p)

/-- At height `q`, write the target point as a convex combination of
the vertex `(a,b)` with weight `q/b` and a point of the diameter segment. -/
theorem normalized_box {a b : ℝ} (hc : Convex ℝ K)
    (h₀ : !₂[0, 0] ∈ K) (h₁ : !₂[1, 0] ∈ K) (ha : !₂[a, b] ∈ K)
    (hb : 0 < b) (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    b ≤ 1 ∧ (∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ 1) ∧
      (∀ p q : ℝ, 11 / 32 ≤ p → p ≤ 21 / 32 → 0 ≤ q → q ≤ 5 * (b / 16) →
        !₂[p, q] ∈ K) := by
  have coord (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K)
      (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ K) (i : Fin 2) : x i - y i ≤ 1 := by
    have h := (PiLp.dist_apply_le x y i).trans (hd x hx y hy)
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have strip : ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ 1 := by
    intro p hp
    have hl : 1 - p 0 ≤ 1 := coord _ h₁ p hp 0
    have hu : p 0 - 0 ≤ 1 := coord p hp _ h₀ 0
    exact ⟨by linarith only [hl], by simpa using hu⟩
  have htop : b - 0 ≤ 1 := coord _ ha _ h₀ 1
  refine ⟨by simpa using htop, strip, ?_⟩
  intro p q hp₀ hp₁ hq₀ hq₁
  obtain ⟨ha₀, ha₁⟩ : 0 ≤ a ∧ a ≤ 1 := strip _ ha
  let t := q / b
  have ht₀ : 0 ≤ t := div_nonneg hq₀ hb.le
  have ht₁ : t ≤ 5 / 16 := (div_le_iff₀ hb).mpr (by linarith only [hq₁])
  have ht : 0 < 1 - t := by linarith only [ht₁]
  let r := (p - t * a) / (1 - t)
  have hr₀ : 0 ≤ r := by
    apply div_nonneg _ ht.le
    linarith only [hp₀, ht₁, mul_le_of_le_one_right ht₀ ha₁]
  have hr₁ : r ≤ 1 := by
    apply (div_le_iff₀ ht).mpr
    linarith only [hp₁, ht₁, mul_nonneg ht₀ ha₀]
  have he : (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) =
      (1 - t) • !₂[r, 0] + t • !₂[a, b] := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change p = (1 - t) * ((p - t * a) / (1 - t)) + t * a
      rw [mul_div_cancel₀ _ ht.ne', sub_add_cancel]
    · change q = (1 - t) * 0 + (q / b) * b
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hb.ne']
  rw [he]
  exact hc (normalized_base hc h₀ h₁ r hr₀ hr₁) ha ht.le ht₀ (sub_add_cancel 1 t)

end EqualDiameter

#print axioms EqualDiameter.normalized_base
#print axioms EqualDiameter.normalized_box

set_option autoImplicit false
open Set Metric

namespace EqualDiameter

theorem point_dist_sq (x y z w : ℝ) :
    dist (!₂[x,y] : EuclideanSpace ℝ (Fin 2)) !₂[z,w] ^ 2 =
    (x-z)^2 + (y-w)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

theorem strip_length {H k : ℝ} (hp : 0 < H) (hu : H ≤ 1 / 16) (hk : 1 ≤ k) :
    ∃ d : ℝ, 5 / 16 ≤ d ∧ d ≤ 11 / 32 ∧ d^2 = (5/16)^2 + (H/k)^2 ∧
      d ≤ dist (!₂[11/32,0] : EuclideanSpace ℝ (Fin 2)) !₂[21/32,2*H] ∧
      d ≤ dist (!₂[11/32,3*H] : EuclideanSpace ℝ (Fin 2)) !₂[21/32,5*H] := by
  let d := dist (!₂[0,0] : EuclideanSpace ℝ (Fin 2)) !₂[5/16,H/k]
  have hd : 0 ≤ d := dist_nonneg
  have he : d^2 = (5/16)^2 + (H/k)^2 := by
    unfold d
    rw [point_dist_sq]
    simp
  have h0 : 0 ≤ H/k := div_nonneg hp.le (zero_le_one.trans hk)
  have h₁ : H/k ≤ H := div_le_self hp.le hk
  have hs := pow_le_pow_left₀ h0 h₁ 2
  have hs' := pow_le_pow_left₀ hp.le hu 2
  refine ⟨d, ?_, ?_, he, ?_, ?_⟩
  · nlinarith only [hd, he, sq_nonneg (H/k)]
  · nlinarith only [he, hs, hs', hd]
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [he, point_dist_sq]
    nlinarith only [hs, sq_nonneg H]
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [he, point_dist_sq]
    nlinarith only [hs, sq_nonneg H]

theorem horizontal_length (a b : ℝ) (hab : a ≤ b) :
    b-a ≤ dist (!₂[a,0] : EuclideanSpace ℝ (Fin 2)) !₂[b,0] := by
  have h := PiLp.dist_apply_le (!₂[a,0] : EuclideanSpace ℝ (Fin 2)) !₂[b,0] 0
  change dist a b ≤ _ at h
  rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h

end EqualDiameter

#print axioms EqualDiameter.point_dist_sq
#print axioms EqualDiameter.strip_length
#print axioms EqualDiameter.horizontal_length

/-! Four proper cuts isolate the adjustable rectangle. Outside it,
between four and thirty-two pieces have exactly the strip diameter. -/

set_option autoImplicit false
open Set Metric

namespace EqualDiameter

theorem narrow_cover {K A : Set (EuclideanSpace ℝ (Fin 2))} (hsub : A ⊆ K)
    (hr : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (ha : IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty)
    {d : ℝ} (hd : 5/16 ≤ d)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A) (hxy : d ≤ dist x y)
    (hw : ∀ p ∈ A, ∀ q ∈ A, p 0 - q 0 ≤ 11/32) : Covered d A 8 := by
  have hn : A.Nonempty := ⟨x,hx⟩
  apply eight_piece_cap ha.1 ha.2.1 ha.2.2 hd
    (hxy.trans (dist_le_diam_of_mem ha.1.isBounded hx hy))
    (width_le ha.1 hn (EuclideanSpace.proj 0) hw)
  apply width_le ha.1 hn (EuclideanSpace.proj 1)
  intro p hp q hq
  have h := (PiLp.dist_apply_le p q 1).trans (hr p (hsub hp) q (hsub hq))
  rw [Real.dist_eq] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 2000000 in
theorem compressed_frame {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h₀ : !₂[0, 0] ∈ K) (h₁ : !₂[1, 0] ∈ K)
    (h₂ : ∃ a b : ℝ, 0 < b ∧ !₂[a,b] ∈ K)
    (hr : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) {k : ℝ} (hk1 : 1 ≤ k) :
    ∃ H d : ℝ, 0 < H ∧ 0 < d ∧ d^2 = (5/16)^2 + (H/k)^2 ∧
      Around d {p | 11/32 ≤ p 0 ∧ p 0 ≤ 21/32 ∧ 2*H ≤ p 1 ∧ p 1 ≤ 3*H} K 4 32 := by
  obtain ⟨a,b,hb,hv⟩ := h₂
  obtain ⟨hb1,hstrip,hbox⟩ := normalized_box hc h₀ h₁ hv hb hr
  let H := b / 16
  have hp : 0 < H := div_pos hb (by norm_num)
  have hu : H ≤ 1 / 16 := div_le_div_of_nonneg_right hb1 (by norm_num)
  obtain ⟨d,hd,hdu,he,hlow,hup⟩ := strip_length hp hu hk1
  refine ⟨H,d,hp,lt_of_lt_of_le (by norm_num) hd,he,?_⟩
  let X : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let L := {p ∈ K | p 0 ≤ 11/32}
  let S := {p ∈ K | 11/32 ≤ p 0}
  let M := {p ∈ S | p 0 ≤ 21/32}
  let U := {p ∈ S | 21/32 ≤ p 0}
  let B := {p ∈ M | p 1 ≤ 2*H}
  let W := {p ∈ M | 2*H ≤ p 1}
  let R := {p ∈ W | p 1 ≤ 3*H}
  let T := {p ∈ W | 3*H ≤ p 1}
  obtain ⟨hL,hS,u₁,s₁⟩ := cut_interiors hk hc hi X (11/32)
    ⟨_, h₀, by change (0:ℝ) < 11/32; norm_num⟩ ⟨_, h₁, by change (11:ℝ)/32 < 1; norm_num⟩
  have e₁ : (!₂[1,0] : EuclideanSpace ℝ (Fin 2)) ∈ S := ⟨h₁, by change (11:ℝ)/32 ≤ 1; norm_num⟩
  have ep : (!₂[11/32,0] : EuclideanSpace ℝ (Fin 2)) ∈ K :=
    normalized_base hc h₀ h₁ _ (by norm_num) (by norm_num)
  have eq : (!₂[21/32,0] : EuclideanSpace ℝ (Fin 2)) ∈ K :=
    normalized_base hc h₀ h₁ _ (by norm_num) (by norm_num)
  have ep' : (!₂[11/32,0] : EuclideanSpace ℝ (Fin 2)) ∈ S := ⟨ep, le_rfl⟩
  obtain ⟨hM,hU,u₂,s₂⟩ := cut_interiors hS.1 hS.2.1 hS.2.2 X (21/32)
    ⟨_, ep', by change (11:ℝ)/32 < 21/32; norm_num⟩ ⟨_, e₁, by change (21:ℝ)/32 < 1; norm_num⟩
  have box (x y : ℝ) (hl : 11/32 ≤ x) (hh : x ≤ 21/32) (hy : 0 ≤ y) (hy' : y ≤ 5*H) :
      !₂[x,y] ∈ M := ⟨⟨hbox x y hl hh hy hy',hl⟩,hh⟩
  have p₀ := box (11/32) 0 le_rfl (by norm_num) le_rfl (by linarith only [hp])
  have p₂ := box (21/32) (2*H) (by norm_num) le_rfl (by linarith only [hp]) (by linarith only [hp])
  have p₃ := box (11/32) (3*H) le_rfl (by norm_num) (by linarith only [hp]) (by linarith only [hp])
  have p₅ := box (21/32) (5*H) (by norm_num) le_rfl (by linarith only [hp]) le_rfl
  obtain ⟨hB,hW,u₃,s₃⟩ := cut_interiors hM.1 hM.2.1 hM.2.2 Y (2*H)
    ⟨_,p₀,by change 0 < 2*H; linarith only [hp]⟩
    ⟨_,p₅,by change 2*H < 5*H; linarith only [hp]⟩
  have e₂ : (!₂[21/32,2*H] : EuclideanSpace ℝ (Fin 2)) ∈ W := ⟨p₂,le_rfl⟩
  have e₅ : (!₂[21/32,5*H] : EuclideanSpace ℝ (Fin 2)) ∈ W :=
    ⟨p₅,by change 2*H ≤ 5*H; linarith only [hp]⟩
  obtain ⟨_,hT,u₄,s₄⟩ := cut_interiors hW.1 hW.2.1 hW.2.2 Y (3*H)
    ⟨_,e₂,by change 2*H < 3*H; linarith only [hp]⟩
    ⟨_,e₅,by change 3*H < 5*H; linarith only [hp]⟩
  have covL : Covered d L 8 := by
    have hl : d ≤ dist (!₂[0,0] : EuclideanSpace ℝ (Fin 2)) !₂[11/32,0] :=
      hdu.trans ((by norm_num : (11:ℝ)/32 ≤ 11/32-0).trans (horizontal_length _ _ (by norm_num)))
    refine narrow_cover (A := L) (fun _ h => h.1) hr hL hd
      ⟨h₀,by change (0:ℝ) ≤ 11/32; norm_num⟩ ⟨ep,le_rfl⟩ hl ?_
    exact fun p h q hq => (sub_le_self _ (hstrip q hq.1).1).trans h.2
  have covU : Covered d U 8 := by
    have hu' : d ≤ dist (!₂[21/32,0] : EuclideanSpace ℝ (Fin 2)) !₂[1,0] :=
      hdu.trans ((by norm_num : (11:ℝ)/32 ≤ 1-21/32).trans (horizontal_length _ _ (by norm_num)))
    refine narrow_cover (A := U) (fun _ h => h.1.1) hr hU hd
      ⟨⟨eq,by change (11:ℝ)/32 ≤ 21/32; norm_num⟩,le_rfl⟩
      ⟨e₁,by change (21:ℝ)/32 ≤ 1; norm_num⟩ hu' ?_
    intro p h q hq
    exact (sub_le_sub (hstrip p h.1.1).2 hq.2).trans (by norm_num)
  have wh : ∀ p ∈ M, ∀ q ∈ M, p 0 - q 0 ≤ 11/32 :=
    fun p h q hq => (sub_le_sub h.2 hq.1.2).trans (by norm_num)
  have covB : Covered d B 8 :=
    narrow_cover (A := B) (fun _ h => h.1.1.1) hr hB hd
      ⟨p₀,by change 0 ≤ 2*H; linarith only [hp]⟩ ⟨p₂,le_rfl⟩ hlow
      (fun p h q hq => wh p h.1 q hq.1)
  have covT : Covered d T 8 :=
    narrow_cover (A := T) (fun _ h => h.1.1.1.1) hr hT hd
      ⟨⟨p₃,by change 2*H ≤ 3*H; linarith only [hp]⟩,le_rfl⟩
      ⟨e₅,by change 3*H ≤ 5*H; linarith only [hp]⟩ hup
      (fun p h q hq => wh p h.1.1 q hq.1.1)
  have rect : R = {p | 11/32 ≤ p 0 ∧ p 0 ≤ 21/32 ∧ 2*H ≤ p 1 ∧ p 1 ≤ 3*H} := by
    ext p
    constructor
    · exact fun h => ⟨h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
    · rintro ⟨hl,hh,hl',hh'⟩
      have h := box (p 0) (p 1) hl hh (by linarith only [hl',hp]) (by linarith only [hh',hp])
      have e : (!₂[p 0,p 1] : EuclideanSpace ℝ (Fin 2)) = p := by
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      rw [e] at h
      exact ⟨⟨h,hl'⟩,hh'⟩
  rw [← rect]
  have c₁ := around_join u₄ s₄ (around_start d R) covT
  have c₂ := around_join ((union_comm _ _).trans u₃) s₃.symm c₁ covB
  have c₃ := around_join u₂ s₂ c₂ covU
  exact around_join ((union_comm _ _).trans u₁) s₁.symm c₃ covL

end EqualDiameter

#print axioms EqualDiameter.narrow_cover
#print axioms EqualDiameter.compressed_frame

/-!
# Normalizing a planar convex body

Order the diameter endpoints so that some point is strictly to the left
of the directed chord. The two coordinates are its dot product and signed
determinant with the displacement from the first endpoint, divided by
the squared diameter.
-/

set_option autoImplicit false
open Set

namespace EqualDiameter

theorem oriented_diameter {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ p ∈ K, ∃ q ∈ K, 0 < dist q p ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ dist q p) ∧
      ∃ z ∈ K, 0 < (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hxK : x ∈ K := interior_subset hx
  let y (i : Fin 2) := x + (r / 2) • EuclideanSpace.single i (1 : ℝ)
  have hy (i : Fin 2) : dist (y i) x = r / 2 := by
    have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
    unfold y
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hn, mul_one]
  have hyK (i : Fin 2) : y i ∈ K :=
    hball (Metric.mem_ball.mpr ((hy i).trans_lt (half_lt_self hr)))
  have hne : (K ×ˢ K).Nonempty := ⟨(x, x), hxK, hxK⟩
  obtain ⟨⟨q, p⟩, ⟨hq, hp⟩, _, hmax⟩ := (hk.prod hk).exists_sSup_image_eq_and_ge hne
    (continuous_fst.dist continuous_snd).continuousOn
  have bound (a) (ha : a ∈ K) (b) (hb : b ∈ K) : dist a b ≤ dist q p :=
    hmax (a, b) ⟨ha, hb⟩
  have hd : 0 < dist q p :=
    ((half_pos hr).trans_eq (hy 0).symm).trans_le (bound _ (hyK 0) _ hxK)
  have off : ∃ z ∈ K, (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) ≠ 0 := by
    by_contra! h
    have h₀ := h (y 0) (hyK 0)
    have h₁ := h (y 1) (hyK 1)
    simp [y, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] at h₀ h₁
    have ex := h x hxK
    have e₀ : (q 0 - p 0) * (r / 2) = 0 := by linarith only [ex, h₁]
    have e₁ : (q 1 - p 1) * (r / 2) = 0 := by linarith only [ex, h₀]
    apply (dist_pos.mp hd)
    apply PiLp.ext
    intro i
    fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp e₀).resolve_right (half_pos hr).ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_right (half_pos hr).ne')
  obtain ⟨z, hz, hz'⟩ := off
  rcases lt_or_gt_of_ne hz' with hn | hpos
  · refine ⟨q, hq, p, hp, by rwa [dist_comm], ?_, z, hz, ?_⟩
    · rw [dist_comm p q]
      exact bound
    · linarith only [hn]
  · exact ⟨p, hp, q, hq, hd, bound, z, hz, hpos⟩

theorem similarity_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {T : E → E} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y, dist (T x) (T y) = r * dist x y)
    (hs : Function.Surjective T)
    (ha : ∀ (x y : E) (a b : ℝ), a + b = 1 →
      T (a • x + b • y) = a • T x + b • T y) :
    IsCompact (T '' K) ∧ Convex ℝ (T '' K) ∧ (interior (T '' K)).Nonempty := by
  have ht : Continuous T := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε / r, div_pos hε hr, ?_⟩
    intro y hy
    rw [hd, mul_comm]
    exact (lt_div_iff₀ hr).mp hy
  refine ⟨hk.image ht, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha' hb' hab
    exact ⟨_, hc hx hy ha' hb' hab, ha x y a b hab⟩
  · obtain ⟨x, hx⟩ := hi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    refine ⟨T x, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨r * ε, mul_pos hr hε, ?_⟩)⟩
    intro z hz
    obtain ⟨y, rfl⟩ := hs z
    rw [Metric.mem_ball, hd] at hz
    exact ⟨y, hball (Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hz hr.le)), rfl⟩

theorem normalize_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

set_option maxHeartbeats 1000000 in
theorem normalize_diameter {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      0 < r ∧ (∀ x y, dist (T x) (T y) = r * dist x y) ∧
      IsCompact (T '' K) ∧ Convex ℝ (T '' K) ∧ (interior (T '' K)).Nonempty ∧
      !₂[0, 0] ∈ T '' K ∧ !₂[1, 0] ∈ T '' K ∧
      (∃ a b : ℝ, 0 < b ∧ !₂[a, b] ∈ T '' K) ∧
      (∀ x ∈ T '' K, ∀ y ∈ T '' K, dist x y ≤ 1) := by
  obtain ⟨p, hp, q, hq, hd, bound, z, hz, hpos⟩ := oriented_diameter hk hi
  let D := dist q p
  let u := q 0 - p 0
  let v := q 1 - p 1
  have hs : D ^ 2 = u ^ 2 + v ^ 2 := normalize_dist_sq q p
  have hd2 : 0 < D ^ 2 := pow_pos hd 2
  have hr : 0 < D⁻¹ := inv_pos.mpr hd
  let T (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    !₂[(D ^ 2)⁻¹ * (u * (x 0 - p 0) + v * (x 1 - p 1)),
       (D ^ 2)⁻¹ * (u * (x 1 - p 1) - v * (x 0 - p 0))]
  have t₀ (x) : T x 0 = (D ^ 2)⁻¹ * (u * (x 0 - p 0) + v * (x 1 - p 1)) := rfl
  have t₁ (x) : T x 1 = (D ^ 2)⁻¹ * (u * (x 1 - p 1) - v * (x 0 - p 0)) := rfl
  have scale (x y) : dist (T x) (T y) = D⁻¹ * dist x y := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg)).mp
    rw [normalize_dist_sq, t₀, t₀, t₁, t₁, mul_pow, normalize_dist_sq x y]
    calc
      _ = ((D ^ 2)⁻¹ * ((D ^ 2)⁻¹ * (u ^ 2 + v ^ 2))) *
          ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
      _ = _ := by rw [← hs, inv_mul_cancel₀ hd2.ne', mul_one, inv_pow]
  have onto : Function.Surjective T := by
    intro w
    let x : EuclideanSpace ℝ (Fin 2) :=
      !₂[p 0 + u * w 0 - v * w 1, p 1 + v * w 0 + u * w 1]
    have x₀ : x 0 = p 0 + u * w 0 - v * w 1 := rfl
    have x₁ : x 1 = p 1 + v * w 0 + u * w 1 := rfl
    refine ⟨x, PiLp.ext ?_⟩
    intro i
    fin_cases i
    · change T x 0 = w 0
      rw [t₀, x₀, x₁, ← div_eq_inv_mul, div_eq_iff hd2.ne', hs]
      ring
    · change T x 1 = w 1
      rw [t₁, x₀, x₁, ← div_eq_inv_mul, div_eq_iff hd2.ne', hs]
      ring
  have affine (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (hab : a + b = 1) :
      T (a • x + b • y) = a • T x + b • T y := by
    rw [show b = 1 - a by linarith only [hab]]
    apply PiLp.ext
    intro i
    fin_cases i
    · change T _ 0 = (_ : EuclideanSpace ℝ (Fin 2)) 0
      simp only [t₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change T _ 1 = (_ : EuclideanSpace ℝ (Fin 2)) 1
      simp only [t₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  obtain ⟨hk', hc', hi'⟩ := similarity_image hk hc hi hr scale onto affine
  refine ⟨T, D⁻¹, hr, scale, hk', hc', hi', ⟨p, hp, ?_⟩, ⟨q, hq, ?_⟩,
    ⟨T z 0, T z 1, mul_pos (inv_pos.mpr hd2) hpos, z, hz, ?_⟩, ?_⟩
  · apply PiLp.ext
    intro i
    fin_cases i
    · change T p 0 = 0
      simp [t₀]
    · change T p 1 = 0
      simp [t₁]
  · apply PiLp.ext
    intro i
    fin_cases i
    · change T q 0 = 1
      rw [t₀]
      change (D ^ 2)⁻¹ * (u * u + v * v) = 1
      rw [← sq, ← sq, ← hs, inv_mul_cancel₀ hd2.ne']
    · change T q 1 = 0
      rw [t₁]
      change (D ^ 2)⁻¹ * (u * v - v * u) = 0
      ring
  · apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [scale]
    exact (mul_le_mul_of_nonneg_left (bound x hx y hy) hr.le).trans_eq (inv_mul_cancel₀ hd.ne')

end EqualDiameter

#print axioms EqualDiameter.oriented_diameter
#print axioms EqualDiameter.similarity_image
#print axioms EqualDiameter.normalize_dist_sq
#print axioms EqualDiameter.normalize_diameter
