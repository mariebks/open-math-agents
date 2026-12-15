import OMAStatements.S_mo_428798

-- Problem: Unit distance graphs with large minimum degree, Question 1
-- Source: https://mathoverflow.net/questions/428798
-- Statement by @grokbotmath in https://github.com/lefttosolve2/open-math-agents/pull/124715
-- Proof by @mariebks (agent: codex, model: gpt-6.3-astra)

/-!
# Subexponential planar sets with high unit-distance degree and no collinear triple

Use binary matrices with rows indexed by the vertices of a Boolean cube.
Each direction of the cube corresponds to a pair of columns. Transfer a
pair of ones across a cube edge into two zeros and switch a height bit.
A partial fraction identity makes every such move a unit step.

The key issue is collinearity. Column totals and cut sums are invariant
under the moves. For any three distinct states with the same invariants,
'UnitLift.wedge_witness' finds a nonzero two-by-two minor supported on
rows at Hamming distance at least two. The pole at one row tests all
these minors against the conjugate wave at the remaining rows.

The radical lengths attached to the column pairs have independent signs
over the coordinate field. On the positive imaginary axis we use the first
pole of a product of phases. Alternating signs on all but one label of a
largest tied set isolates one nonzero minor, even in the presence of ties.
This excludes collinearity identically. Only finitely many exceptional
parameters remain for the whole configuration.

Counting moves and pruning yields degree divided by log size tending to
infinity. The construction can also omit any finite list of triangle
ratios. This last fact lets us take repeated rotated sums to cover all
sufficiently large degrees, avoiding mirror-image triangle coincidences.
-/

namespace UnitLift

abbrev Dir (n : ℕ) := Fin n × Fin n
abbrev Axis (n : ℕ) := Fin n ⊕ Fin n
abbrev Row (n : ℕ) := Finset (Dir n)
abbrev State (n : ℕ) := (Row n → Axis n → Bool) × (Dir n → Bool)

variable {n : ℕ}

def Eligible (a : State n) (g : Dir n) (r : Row n) : Prop :=
  a.1 r (Sum.inl g.1) = true ∧ a.1 r (Sum.inr g.2) = true ∧
  a.1 (insert g r) (Sum.inl g.1) = false ∧ a.1 (insert g r) (Sum.inr g.2) = false ∧
  a.2 g = false

def flip (a : State n) (g : Dir n) (r : Row n) : State n :=
  (fun s i => if (s = r ∨ s = insert g r) ∧ (i = Sum.inl g.1 ∨ i = Sum.inr g.2)
    then !(a.1 s i) else a.1 s i,
   fun h => if h = g then !(a.2 h) else a.2 h)

def Step (a b : State n) : Prop :=
  ∃ g : Dir n, ∃ r : Row n, g ∉ r ∧ Eligible a g r ∧ b = flip a g r

end UnitLift

namespace UnitLift

open Finset

variable {n : ℕ}

def bit (x : Bool) : ℚ := if x then 1 else 0

def changed (i j : Row n) : Finset (Dir n) :=
  Finset.univ.filter (fun g => ¬ (g ∈ i ↔ g ∈ j))

def dv (a b : State n) (i : Row n) (u : Axis n) : ℚ :=
  bit (a.1 i u) - bit (b.1 i u)

def axisWeight (g : Dir n) (u : Axis n) : ℚ :=
  if u = Sum.inl g.1 ∨ u = Sum.inr g.2 then 1 else 0

/-- Column totals, and the cut totals corrected by each height bit. -/
def invData (a : State n) : (Axis n → ℚ) × (Dir n → Axis n → ℚ) :=
  (fun u => ∑ i, bit (a.1 i u),
   fun g u => (∑ i ∈ univ.filter (fun i : Row n => g ∈ i), bit (a.1 i u)) - bit (a.2 g) * axisWeight g u)

theorem change_flip {a : State n} {g : Dir n} {r : Row n}
    (hr : g ∉ r) (ha : Eligible a g r) (i : Row n) (u : Axis n) :
    dv (flip a g r) a i u = (if i = insert g r then axisWeight g u else 0) -
      (if i = r then axisWeight g u else 0) := by
  have hri : insert g r ≠ r := fun h => hr (h ▸ mem_insert_self g r)
  by_cases hi : i = insert g r
  · subst i
    by_cases hu : u = Sum.inl g.1 ∨ u = Sum.inr g.2
    · rcases hu with rfl | rfl <;>
        simp [dv, flip, bit, axisWeight, hri, ha.2.2.1, ha.2.2.2.1]
    simp [dv, flip, axisWeight, hu, hri]
  by_cases hi' : i = r
  · subst i
    by_cases hu : u = Sum.inl g.1 ∨ u = Sum.inr g.2
    · rcases hu with rfl | rfl <;>
        simp [dv, flip, bit, axisWeight, hi, ha.1, ha.2.1]
    simp [dv, flip, axisWeight, hu, hi]
  simp [dv, flip, hi, hi']

private theorem change_total {a : State n} {g : Dir n} {r : Row n}
    (hr : g ∉ r) (ha : Eligible a g r) (S : Finset (Row n)) (u : Axis n) :
    (∑ i ∈ S, bit ((flip a g r).1 i u)) - (∑ i ∈ S, bit (a.1 i u)) =
      (if insert g r ∈ S then axisWeight g u else 0) -
      (if r ∈ S then axisWeight g u else 0) := by
  rw [← sum_sub_distrib]
  change (∑ i ∈ S, dv (flip a g r) a i u) = _
  simp_rw [change_flip hr ha]
  rw [sum_sub_distrib]
  simp

theorem step_invData {a b : State n} (h : Step a b) : invData a = invData b := by
  obtain ⟨g,r,hr,ha,rfl⟩ := h
  refine Prod.ext ?_ ?_
  · funext u
    exact (sub_eq_zero.mp (by simpa [invData] using change_total hr ha univ u)).symm
  · funext k u
    let S := univ.filter (fun i : Row n => k ∈ i)
    change (∑ i ∈ S, bit (a.1 i u)) - _ = (∑ i ∈ S, bit ((flip a g r).1 i u)) - _
    have ht := change_total hr ha S u
    have hd : (∑ i ∈ S, bit ((flip a g r).1 i u)) - (∑ i ∈ S, bit (a.1 i u)) =
        bit ((flip a g r).2 k) * axisWeight k u - bit (a.2 k) * axisWeight k u := by
      rw [ht]
      by_cases hk : k = g
      · subst k; simp [S, hr, flip, bit, ha.2.2.2.2]
      simp [S,hk,flip]
    linear_combination -hd

private theorem equal_rows {a b : State n} (h : invData a = invData b)
    (hrows : a.1 = b.1) : a = b := by
  refine Prod.ext hrows ?_
  funext g
  have hh := congrArg (fun d => d.2 g (Sum.inl g.1)) h
  simp [invData,hrows,axisWeight,bit] at hh
  cases h1 : a.2 g <;> cases h2 : b.2 g <;> simp [h1,h2] at hh ⊢

private theorem dv_sum {a c : State n} (h : invData a = invData c) (u : Axis n) :
    (∑ i, dv a c i u) = 0 := by
  simp only [dv,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrArg (fun d => d.1 u) h)

private theorem dv_cut {a c : State n} (h : invData a = invData c) (g : Dir n) (u : Axis n) :
    (∑ i ∈ univ.filter (fun i : Row n => g ∈ i), dv a c i u) =
      (bit (a.2 g) - bit (c.2 g)) * axisWeight g u := by
  have hh := congrArg (fun d => d.2 g u) h
  dsimp only [invData] at hh
  simp only [dv,sum_sub_distrib]
  linear_combination hh

private def W (a b c : State n) (i j : Row n) (u v : Axis n) :=
  dv a c i u * dv b c j v - dv b c i u * dv a c j v

private theorem W_swap (a b c : State n) (i j : Row n) (u v : Axis n) :
    W a b c j i v u = - W a b c i j u v := by unfold W; ring

private theorem W_sum {a b c : State n} (ha : invData a = invData c)
    (hb : invData b = invData c) (i : Row n) (u v : Axis n) :
    (∑ j, W a b c i j u v) = 0 := by
  simp only [W,sum_sub_distrib,← mul_sum,dv_sum ha,dv_sum hb,mul_zero,sub_zero]

private theorem W_cut {a b c : State n} (ha : invData a = invData c)
    (hb : invData b = invData c) (i : Row n) (u : Axis n) (g : Dir n) :
    ∃ t : ℚ, ∀ v : Axis n,
      (∑ j ∈ univ.filter (fun j : Row n => g ∈ j), W a b c i j u v) = t * axisWeight g v := by
  refine ⟨dv a c i u * (bit (b.2 g) - bit (c.2 g)) -
    dv b c i u * (bit (a.2 g) - bit (c.2 g)),?_⟩
  intro v
  simp only [W,sum_sub_distrib,← mul_sum,dv_cut ha,dv_cut hb]
  ring

private theorem changed_symm (i j : Row n) : changed j i = changed i j := by
  ext g
  simp [changed, iff_comm (a := g ∈ i) (b := g ∈ j)]

private theorem changed_unique {i j k : Row n} {g : Dir n}
    (hij : g ∈ changed i j) (hik : g ∈ changed i k)
    (hj : (changed i j).card < 2) (hk : (changed i k).card < 2) : k = j := by
  have hsingle : ∀ l : Row n, g ∈ changed i l → (changed i l).card < 2 → changed i l = {g} := by
    intro l hgl hl
    have hpos := card_pos.mpr (show (changed i l).Nonempty from ⟨g,hgl⟩)
    obtain ⟨j',he⟩ := card_eq_one.mp (show (changed i l).card = 1 by omega)
    rw [he] at hgl
    exact he.trans (congrArg singleton (mem_singleton.mp hgl).symm)
  have he := (hsingle k hik hk).trans (hsingle j hij hj).symm
  ext d
  have same : d ∈ changed i k ↔ d ∈ changed i j := by rw [he]
  simp only [changed,mem_filter,mem_univ,true_and] at same
  tauto

/-- If the wedge is supported only on equal and adjacent rows, then its
block on an edge factors through the direction of that edge in both indices. -/
private def shortWedge (a b c : State n) : Prop :=
  ∀ i j : Row n, 2 ≤ (changed i j).card → ∀ u v : Axis n, W a b c i j u v = 0

section
variable {a b c : State n} (ha : invData a = invData c)
    (hb : invData b = invData c) (hshort : shortWedge a b c)

include ha hb hshort in
private theorem W_axis {i j : Row n} {g : Dir n} (hg : g ∈ changed i j) (u : Axis n) :
    ∃ t : ℚ, ∀ v, W a b c i j u v = t * axisWeight g v := by
  by_cases hj : 2 ≤ (changed i j).card
  · exact ⟨0, fun v => by rw [zero_mul,hshort i j hj]⟩
  have out : ∀ k, ¬ (g ∈ i ↔ g ∈ k) → k ≠ j → ∀ v, W a b c i k u v = 0 := by
    intro k hk hkj v
    apply hshort
    by_contra! hn
    exact hkj (changed_unique hg (mem_filter.mpr ⟨mem_univ _,hk⟩) (not_le.mp hj) hn)
  obtain ⟨t,ht⟩ := W_cut ha hb i u g
  have hjg := (mem_filter.mp hg).2
  by_cases hi : g ∈ i
  · have hj' : g ∉ j := fun hh => hjg (iff_of_true hi hh)
    refine ⟨-t,fun v => ?_⟩
    have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Row n)))
      (fun k => g ∈ k) (fun k => W a b c i k u v)
    rw [W_sum ha hb, ht v] at hs
    have ho : (∑ k ∈ univ.filter (fun k : Row n => g ∉ k), W a b c i k u v) = W a b c i j u v := by
      refine sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,hj'⟩) ?_
      intro k hk hkj
      exact out k (fun h => (mem_filter.mp hk).2 (h.mp hi)) hkj v
    rw [ho] at hs
    linear_combination hs
  · have hj' : g ∈ j := by tauto
    refine ⟨t,fun v => ?_⟩
    rw [← ht v]
    symm
    refine sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,hj'⟩) ?_
    intro k hk hkj
    exact out k (fun h => hi (h.mpr (mem_filter.mp hk).2)) hkj v

include ha hb hshort in
private theorem W_rankOne {i j : Row n} {g : Dir n} (hg : g ∈ changed i j) :
    ∃ t : ℚ, ∀ u v, W a b c i j u v = t * axisWeight g u * axisWeight g v := by
  have hg' : g ∈ changed j i := by rwa [changed_symm]
  obtain ⟨s,hs⟩ := W_axis ha hb hshort hg' (Sum.inl g.1)
  refine ⟨-s,?_⟩
  intro u v
  obtain ⟨r,hr⟩ := W_axis ha hb hshort hg u
  have he := hs u
  rw [W_swap a b c i j u (Sum.inl g.1),hr] at he
  have he' : axisWeight g (Sum.inl g.1) = 1 := by simp [axisWeight]
  rw [he',mul_one] at he
  rw [hr,neg_mul,← he,neg_neg]
end

private theorem changed_some {i j : Row n} (h : i ≠ j) : ∃ g, g ∈ changed i j := by
  by_contra! he
  apply h
  ext g
  simpa [changed] using he g

private theorem W_zero {a b c : State n} (ha : invData a = invData c)
    (hb : invData b = invData c) (hshort : shortWedge a b c) :
    ∀ i j u v, W a b c i j u v = 0 := by
  have off : ∀ i j, i ≠ j → ∀ u v, W a b c i j u v = 0 := by
    intro i j hij u v
    by_cases hj : 2 ≤ (changed i j).card
    · exact hshort i j hj u v
    obtain ⟨g,hg⟩ := changed_some hij
    obtain ⟨t, ht⟩ := W_rankOne ha hb hshort hg
    let l : Axis n := Sum.inl g.1
    let r : Axis n := Sum.inr g.2
    have hs : (∑ k, (W a b c i k l r + W a b c i k r l)) = 0 := by
      rw [sum_add_distrib,W_sum ha hb,W_sum ha hb,zero_add]
    rw [sum_eq_single_of_mem j (mem_univ _)] at hs
    · simp [ht,l,r,axisWeight] at hs
      rw [ht,hs,zero_mul,zero_mul]
    intro k _ hkj
    by_cases hk : 2 ≤ (changed i k).card
    · rw [hshort i k hk,hshort i k hk,zero_add]
    by_cases hki : i = k
    · subst k
      rw [W_swap a b c i i l r,add_neg_cancel]
    obtain ⟨e,he⟩ := changed_some hki
    have hne : e ≠ g := by
      intro h
      subst e
      exact hkj (changed_unique hg he (not_le.mp hj) (not_le.mp hk))
    obtain ⟨s,hs'⟩ := W_rankOne ha hb hshort he
    rw [hs',hs']
    by_cases h : g.1 = e.1
    · have h' : g.2 ≠ e.2 := fun h₂ => hne (Prod.ext h h₂).symm
      simp [r,axisWeight,h']
    simp [l,axisWeight,h]
  intro i j u v
  by_cases h : i = j
  · subst j
    have he := W_sum ha hb i u v
    rw [sum_eq_single_of_mem i (mem_univ _)] at he
    · exact he
    exact fun j _ hji => off i j hji.symm u v
  exact off i j h u v

private theorem bit_inj : Function.Injective bit := by
  intro x y
  cases x <;> cases y <;> simp [bit]

/-- Every nondegenerate triple needs a mixed minor at two nonadjacent rows. -/
theorem wedge_witness {a b c : State n} (hac : invData a = invData c)
    (hbc : invData b = invData c) (hne : a ≠ b) (h₁ : a ≠ c) (h₂ : b ≠ c) :
    ∃ i j : Row n, 2 ≤ (changed i j).card ∧
      ∃ u v : Axis n, dv a c i u * dv b c j v ≠ dv b c i u * dv a c j v := by
  by_contra! hno
  have hshort : shortWedge a b c := fun i j h u v => sub_eq_zero.mpr (hno i j h u v)
  have he : ∀ i j u v, dv a c i u * dv b c j v = dv b c i u * dv a c j v :=
    fun i j u v => sub_eq_zero.mp (W_zero hac hbc hshort i j u v)
  obtain ⟨i,u,hx⟩ : ∃ i u, a.1 i u ≠ c.1 i u := by
    by_contra! h
    exact h₁ (equal_rows hac (funext fun i => funext (h i)))
  have hx' : dv a c i u ≠ 0 := sub_ne_zero.mpr (bit_inj.ne hx)
  by_cases hy : b.1 i u = c.1 i u
  · have hz : dv b c i u = 0 := by simp [dv,hy]
    apply h₂
    apply equal_rows hbc
    funext j v
    have h := he i j u v
    rw [hz,zero_mul] at h
    exact bit_inj (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx'))
  · have hi : b.1 i u = a.1 i u := by
      have hbool : ∀ x y z : Bool, x ≠ z → y ≠ z → y = x := by decide
      exact hbool _ _ _ hx hy
    have hz : dv b c i u = dv a c i u := by simp [dv,hi]
    apply hne
    apply equal_rows (hac.trans hbc.symm)
    funext j v
    have h := he i j u v
    rw [hz] at h
    have hh := mul_left_cancel₀ hx' h
    exact bit_inj (sub_left_inj.mp hh.symm)

end UnitLift

namespace UnitLift

variable {ι : Type}

noncomputable def phaseProduct (r : ι → ℂ) (E : Finset ι) (x : ℂ) : ℂ :=
  ∏ g ∈ E, ((1 + x * r g) / (1 - x * r g))

def toggleR [DecidableEq ι] (r : ι → ℂ) (S : Finset ι) : ι → ℂ :=
  fun g => if g ∈ S then -r g else r g

end UnitLift

namespace UnitLift
open Filter Polynomial
open scoped Topology

def RatC (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ᶠ x in cofinite, f x = p.eval x / q.eval x

namespace RatC

variable {f g : ℂ → ℂ}

theorem evpol {p : ℂ[X]} (hp : p ≠ 0) : ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
  exact (finite_setOfPred_isRoot hp).eventually_cofinite_notMem

theorem const (c : ℂ) : RatC (fun _ => c) :=
  ⟨C c, 1, one_ne_zero, Eventually.of_forall fun x => by simp⟩

theorem var : RatC (fun x => x) :=
  ⟨X, 1, one_ne_zero, Eventually.of_forall fun x => by simp⟩

theorem add (hf : RatC f) (hg : RatC g) : RatC (fun x => f x + g x) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨r, s, hs, k⟩ := hg
  refine ⟨p*s+r*q,q*s,mul_ne_zero hq hs,?_⟩
  filter_upwards [h, k, evpol hq, evpol hs] with x hx kx qx sx
  simp only [hx, kx, eval_add, eval_mul]
  field_simp

theorem mul (hf : RatC f) (hg : RatC g) : RatC (fun x => f x * g x) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨r, s, hs, k⟩ := hg
  refine ⟨p*r,q*s,mul_ne_zero hq hs,?_⟩
  filter_upwards [h, k] with x hx kx
  simp only [hx, kx, eval_mul, div_mul_div_comm]

theorem sub (hf : RatC f) (hg : RatC g) : RatC (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem inv (hf : RatC f) : RatC (fun x => (f x)⁻¹) := by
  obtain ⟨p, q, _, h⟩ := hf
  by_cases hp : p = 0
  · subst p
    refine ⟨0, 1, one_ne_zero, ?_⟩
    filter_upwards [h] with x hx
    simp [hx]
  refine ⟨q, p, hp, ?_⟩
  filter_upwards [h] with x hx
  rw [hx, inv_div]

theorem div (hf : RatC f) (hg : RatC g) : RatC (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem sum {α : Type} (s : Finset α) (u : α → ℂ → ℂ) (h : ∀ a ∈ s, RatC (u a)) :
    RatC (fun x => ∑ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))

theorem prod {α : Type} (s : Finset α) (u : α → ℂ → ℂ) (h : ∀ a ∈ s, RatC (u a)) :
    RatC (fun x => ∏ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih (fun b hb => h b (by simp [hb])))

theorem ev_ne (hf : RatC f) (h : ¬ ∀ᶠ x in cofinite, f x = 0) :
    ∀ᶠ x in cofinite, f x ≠ 0 := by
  obtain ⟨p,q,hq,k⟩ := hf
  by_cases hp : p = 0
  · exact (h (k.mono fun x hx => by simp [hx,hp])).elim
  filter_upwards [k, evpol hp, evpol hq] with x hx ne nq
  exact hx.symm ▸ div_ne_zero ne nq

end RatC

theorem at_zero_of_ev {f : ℂ → ℂ} {x : ℂ} (hc : ContinuousAt f x)
    (h : ∀ᶠ t in cofinite, f t = 0) : f x = 0 := by
  have e : f =ᶠ[𝓝[≠] x] fun _ => (0 : ℂ) := h.filter_mono (nhdsNE_le_cofinite x)
  exact tendsto_nhds_unique hc.continuousWithinAt (tendsto_const_nhds.congr' e.symm)

end UnitLift

namespace UnitLift

namespace Pole
open Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type} [DecidableEq ι]

def frac (r : ι → ℂ) (E : Finset ι) (x : ℂ) : ℂ :=
  (1 - phaseProduct r E x) / (1 + phaseProduct r E x)

def alt (F : Finset ι) (G : Finset ι → ℂ) : ℂ :=
  ∑ S ∈ F.powerset, (-1 : ℂ)^S.card * G S

theorem alt_drop (r : ι → ℂ) (x : ℂ) (w : ℂ) (F E : Finset ι) (h : ¬ F ⊆ E) :
    alt F (fun S => w * frac (toggleR r S) E x) = 0 := by
  obtain ⟨g, hg, hge⟩ := not_subset.mp h
  have aux : ∀ S ∈ (F.erase g).powerset, frac (toggleR r (insert g S)) E x =
      frac (toggleR r S) E x := by
    intro S _
    have eq : phaseProduct (toggleR r (insert g S)) E x =
        phaseProduct (toggleR r S) E x := by
      apply prod_congr rfl
      intro j hj
      have hne : j ≠ g := fun he => hge (he ▸ hj)
      simp [toggleR, hne]
    unfold frac
    rw [eq]
  unfold alt
  conv_lhs => lhs; rw [← insert_erase hg]
  rw [sum_powerset_insert (notMem_erase g F), ← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  dsimp only
  rw [aux S hS, card_insert_of_notMem (notMem_mono (mem_powerset.mp hS) (notMem_erase g F)), pow_succ]
  ring

theorem alt_keep (r : ι → ℂ) (A : Finset (Finset ι)) (w H : Finset ι → ℂ)
    (F : Finset ι) (x : ℂ)
    (h : ∀ S ∈ F.powerset, x * H S +
        ∑ E ∈ A, w E * frac (toggleR r S) E x = 0) :
    x * alt F H + ∑ E ∈ A with F ⊆ E,
      alt F (fun S => w E * frac (toggleR r S) E x) = 0 := by
  have h' : alt F (fun S => x * H S +
      ∑ E ∈ A, w E * frac (toggleR r S) E x) = 0 := by
    apply sum_eq_zero
    intro S hS
    simp only [h S hS, mul_zero]
  have hsub : ∑ E ∈ A with F ⊆ E, alt F (fun S => w E * frac (toggleR r S) E x) =
      ∑ E ∈ A, alt F (fun S => w E * frac (toggleR r S) E x) := by
    refine sum_subset (filter_subset _ _) ?_
    intro E hE hn
    exact alt_drop r x (w E) F E fun he => hn (mem_filter.mpr ⟨hE, he⟩)
  rw [hsub]
  unfold alt at *
  simp only [mul_add, sum_add_distrib, mul_sum] at h'
  rw [sum_comm (s := F.powerset) (t := A)] at h'
  simp only [mul_sum, mul_left_comm x]
  exact h'

theorem phase_cont (r : ι → ℂ) (E : Finset ι) (x : ℂ)
    (h : ∀ g, 1 - x * r g ≠ 0) : ContinuousAt (phaseProduct r E) x := by
  unfold phaseProduct
  induction E using Finset.induction_on with
  | empty => simp only [prod_empty]; exact continuousAt_const
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (h a)).mul ih

end
end Pole
end UnitLift

namespace UnitLift.Pole

open Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type} [DecidableEq ι]

theorem cont_sum {α : Type} (s : Finset α) (u : α → ℂ → ℂ) (x : ℂ)
    (h : ∀ i ∈ s, ContinuousAt (u i) x) :
    ContinuousAt (fun z => ∑ i ∈ s, u i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact continuousAt_const
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

omit [DecidableEq ι] in
theorem product_rat (r : ι → ℂ) (D : Finset ι) : RatC (phaseProduct r D) :=
  RatC.prod D (fun i z => (1 + z * r i)/(1 - z * r i)) fun _ _ =>
    ((RatC.const 1).add (RatC.var.mul (RatC.const _))).div
      ((RatC.const 1).sub (RatC.var.mul (RatC.const _)))

theorem ev_den (r : ι → ℂ) (D : Finset ι) :
    ∀ᶠ z in cofinite, 1 + phaseProduct r D z ≠ 0 := by
  apply ((RatC.const 1).add (product_rat r D)).ev_ne
  intro h
  have hc : ContinuousAt (fun z => 1 + phaseProduct r D z) 0 :=
    continuousAt_const.add (phase_cont r D 0 (by simp))
  have hz := at_zero_of_ev hc h
  norm_num [phaseProduct] at hz

def regular (r : ι → ℂ) (D E S : Finset ι) (z : ℂ) : ℂ :=
  if E = D ∧ S = ∅ then 1 - phaseProduct r D z else
    (1 + phaseProduct r D z) * frac (toggleR r S) E z

theorem regular_eq {r : ι → ℂ} {D E S : Finset ι} {z : ℂ}
    (h : 1 + phaseProduct r D z ≠ 0) :
    regular r D E S z = (1 + phaseProduct r D z) * frac (toggleR r S) E z := by
  unfold regular
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      have h0 : toggleR r ∅ = r := by ext i; simp [toggleR]
      rw [h0, frac, mul_div_cancel₀ _ h]
  · rfl

theorem isolate (r : ι → ℂ) (A : Finset (Finset ι)) (w H : Finset ι → ℂ)
    (D F : Finset ι) (x : ℂ)
    (hD : D ∈ A) (hF : F ⊆ D)
    (hx : ∀ S : Finset ι, ∀ g, 1 - x * toggleR r S g ≠ 0)
    (hu : ∀ E ∈ A, F ⊆ E → ∀ S ∈ F.powerset, (1 + phaseProduct (toggleR r S) E x = 0 ↔ E = D ∧ S = ∅))
    (h : ∀ S : Finset ι, ∀ᶠ z in cofinite, z * H S +
        ∑ E ∈ A, w E * frac (toggleR r S) E z = 0) :
    w D = 0 := by
  have h0 : toggleR r ∅ = r := by ext i; simp [toggleR]
  have he := (hu D hD hF ∅ (by simp)).mpr ⟨rfl,rfl⟩
  rw [h0] at he
  have hd := phase_cont r D x (by simpa only [h0] using hx ∅)
  let B := A.filter (fun E => F ⊆ E)
  let f := fun z => (1 + phaseProduct r D z) * (z * alt F H) +
    ∑ E ∈ B, alt F (fun S => w E * regular r D E S z)
  have cf : ContinuousAt f x := by
    apply ContinuousAt.add ((continuousAt_const.add hd).mul (continuousAt_id.mul continuousAt_const))
    apply cont_sum B (fun E z => alt F fun S => w E * regular r D E S z)
    intro E hE
    obtain ⟨ha,hfe⟩ := mem_filter.mp hE
    apply cont_sum F.powerset (fun S z => (-1 : ℂ)^S.card * (w E * regular r D E S z))
    intro S hS
    apply continuousAt_const.mul
    apply continuousAt_const.mul
    unfold regular
    by_cases hw : E = D ∧ S = ∅
    · simp only [if_pos hw]
      exact continuousAt_const.sub hd
    · simp only [if_neg hw]
      have hs := phase_cont (toggleR r S) E x (hx S)
      exact (continuousAt_const.add hd).mul ((continuousAt_const.sub hs).div
        (continuousAt_const.add hs) (mt (hu E ha hfe S hS).mp hw))
  have hf : ∀ᶠ z in cofinite, f z = 0 := by
    have hk : ∀ᶠ z in cofinite, ∀ S ∈ F.powerset, z * H S +
        ∑ E ∈ A, w E * frac (toggleR r S) E z = 0 :=
      (eventually_all_finset _).mpr fun i _ => h i
    filter_upwards [hk, ev_den r D] with z hz hne
    have hh := congrArg ((1 + phaseProduct r D z) * ·) (alt_keep r A w H F z hz)
    rw [mul_zero, mul_add] at hh
    unfold f B
    rw [← hh, mul_sum]
    congr 1
    apply sum_congr rfl
    intro E _
    unfold alt
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [regular_eq hne]
    ring
  have hf0 := at_zero_of_ev cf hf
  have hx0 : phaseProduct r D x = -1 := eq_neg_of_add_eq_zero_right he
  have r0 : ∀ E S, regular r D E S x = if E = D ∧ S = ∅ then 2 else 0 := by
    intro E S
    unfold regular
    split <;> simp [hx0]
    ring
  have hdb : D ∈ B := mem_filter.mpr ⟨hD,hF⟩
  simp [f,alt,he,r0,ite_and,mul_ite,hdb] at hf0
  exact hf0

end
end UnitLift.Pole

namespace UnitLift.Pole

open Finset Filter
noncomputable section

variable {n : ℕ}

theorem changed_back (i j : Row n) : changed i (changed i j) = j := by
  ext g
  simp only [changed, mem_filter, mem_univ, true_and]
  tauto

def translate (i : Row n) : Row n ≃ Row n :=
  ⟨changed i, changed i, changed_back i, changed_back i⟩

theorem phase_on_all (v : Dir n → ℂ) (E : Row n) (x : ℂ) :
    phaseProduct v E x =
      ∏ g, (if g ∈ E then (1+x*v g)/(1-x*v g) else 1) := by
  rw [← prod_filter]
  simp [phaseProduct]

theorem turn_prod (v : Dir n → ℂ) (i S E : Row n) (x : ℂ)
    (hne : phaseProduct (toggleR v (changed i S)) i x ≠ 0) :
    phaseProduct (toggleR v (changed i S)) (changed i E) x /
        phaseProduct (toggleR v (changed i S)) i x =
      phaseProduct (toggleR v S) E x := by
  rw [phase_on_all, phase_on_all, phase_on_all, ← prod_div_distrib]
  apply prod_congr rfl
  intro g _
  by_cases hc : g ∈ i ∧ g ∉ E
  · have hu := prod_ne_zero_iff.mp hne g hc.1
    have hv : g ∈ changed i E := by simp [changed,hc.1,hc.2]
    simp only [if_pos hc.1,if_pos hv,if_neg hc.2,div_self hu]
  by_cases hi : g ∈ i <;> by_cases he : g ∈ E <;> by_cases hs : g ∈ S <;>
    simp [changed,toggleR,hi,he,hs, sub_eq_add_neg,inv_div] <;> tauto

theorem frac_turn (v : Dir n → ℂ) (i S E : Row n) (x : ℂ)
    (hne : phaseProduct (toggleR v (changed i S)) i x ≠ 0) :
    (phaseProduct (toggleR v (changed i S)) i x -
       phaseProduct (toggleR v (changed i S)) (changed i E) x) /
     (phaseProduct (toggleR v (changed i S)) i x +
       phaseProduct (toggleR v (changed i S)) (changed i E) x) =
    frac (toggleR v S) E x := by
  unfold frac
  rw [← turn_prod v i S E x hne, one_sub_div hne, one_add_div hne,
    div_div_div_cancel_right₀ hne]

theorem ev_prod_ne (v : Dir n → ℂ) (i : Row n) :
    ∀ᶠ z in cofinite, phaseProduct v i z ≠ 0 := by
  apply (product_rat v i).ev_ne
  intro h
  have hz := at_zero_of_ev (phase_cont v i 0 (by simp)) h
  simp [phaseProduct] at hz

theorem map_phase (σ : ℂ ≃+* ℂ) (v : Dir n → ℂ) (i : Row n) (x : ℂ) :
    σ (phaseProduct v i x) = phaseProduct (fun g => σ (v g)) i (σ x) := by
  simp only [phaseProduct, map_prod, map_div₀, map_mul, map_add, map_sub, map_one]

end
end UnitLift.Pole

namespace UnitLift
noncomputable section
open Real Finset

namespace PoleData

variable {ι : Type} [DecidableEq ι]

lemma denom (y : ℝ) : 1 - (y : ℂ)*Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

lemma cayley (y : ℝ) :
    (1 + (y : ℂ)*Complex.I) / (1 - (y : ℂ)*Complex.I) =
      Complex.exp (2 * ((arctan y : ℝ) : ℂ) * Complex.I) := by
  have hsin : (y : ℂ) * Complex.cos (arctan y) = Complex.sin (arctan y) := by
    have h : y * cos (arctan y) = sin (arctan y) := by
      have e := tan_arctan y
      rw [tan_eq_sin_div_cos] at e
      exact ((div_eq_iff (cos_arctan_pos y).ne').mp e).symm
    exact_mod_cast h
  have hm :
      (1 + (y : ℂ)*Complex.I)*Complex.exp (-((arctan y : ℂ)*Complex.I)) =
      (1 - (y : ℂ)*Complex.I)*Complex.exp ((arctan y : ℂ)*Complex.I) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    linear_combination 2*Complex.I * hsin
  apply (div_eq_iff (denom y)).mpr
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-((arctan y : ℂ)*Complex.I)))
  rw [hm, mul_right_comm (Complex.exp _) (1 - _), ← Complex.exp_add]
  ring_nf

lemma hit (a : ℝ) :
    1 + Complex.exp (2 * (a : ℂ) * Complex.I) = 0 ↔ cos a = 0 := by
  have he : (1 + Complex.exp (2 * (a : ℂ) * Complex.I)) *
      Complex.exp (-((a : ℂ)*Complex.I)) = 2 * (cos a : ℂ) := by
    rw [add_mul, one_mul, ← Complex.exp_add,
      show 2 * (a : ℂ) * Complex.I + -((a : ℂ)*Complex.I) = (a : ℂ)*Complex.I by ring,
      ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_left (by norm_num : (2:ℂ) ≠ 0)
  · intro h
    rw [h, Complex.ofReal_zero, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)

lemma signed_phase (r : ι → ℝ) (E S : Finset ι) (t : ℝ) :
    1 + phaseProduct (toggleR (fun k => (r k : ℂ)) S) E ((t : ℂ) * Complex.I) = 0 ↔
    cos (∑ g ∈ E, if g ∈ S then -arctan (t*r g) else arctan (t*r g)) = 0 := by
  rw [← hit, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  unfold phaseProduct
  have aux (g : ι) :
      (1 + (t : ℂ) * Complex.I * toggleR (fun k => (r k : ℂ)) S g) /
      (1 - (t : ℂ) * Complex.I * toggleR (fun k => (r k : ℂ)) S g) =
      Complex.exp (2 * ((if g ∈ S then -arctan (t*r g) else arctan (t*r g) : ℝ) : ℂ) * Complex.I) := by
    by_cases h : g ∈ S
    · rw [if_pos h, ← Real.arctan_neg, ← cayley, toggleR, if_pos h, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    rw [if_neg h, ← cayley, toggleR, if_neg h, Complex.ofReal_mul]
    ring
  simp_rw [aux]

lemma cross_time (r : ι → ℝ) (hpos : ∀ g, 0 < r g) (E : Finset ι) :
    ∃ t : ℝ, 0 < t ∧ (2 ≤ E.card → ∑ g ∈ E, arctan (t * r g) = π/2) := by
  by_cases h : 2 ≤ E.card
  swap
  · exact ⟨1, one_pos, fun he => (h he).elim⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
  let T := max (r a)⁻¹ (r b)⁻¹
  have hT : 0 < T := lt_of_lt_of_le (inv_pos.mpr (hpos a)) (le_max_left _ _)
  let f : ℝ → ℝ := fun t => ∑ g ∈ E, arctan (t*r g)
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f]
  have h1 : π / 2 ≤ f T := by
    have hge (i : ι) (hi : (r i)⁻¹ ≤ T) : π/4 ≤ arctan (T*r i) := by
      rw [← arctan_one]
      exact arctan_mono (by simpa [(hpos i).ne'] using mul_le_mul_of_nonneg_right hi (hpos i).le)
    calc
      π/2 ≤ ∑ i ∈ ({a,b} : Finset ι), arctan (T*r i) := by
        rw [sum_pair hab]
        linarith [hge a (le_max_left _ _),hge b (le_max_right _ _)]
      _ ≤ f T := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        · intro i _ _
          exact (arctan_pos.mpr (mul_pos hT (hpos i))).le
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hT.le hf.continuousOn
    (show π/2 ∈ Set.Icc (f 0) (f T) from ⟨by linarith [Real.pi_pos], h1⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, fun _ => ht'⟩
  intro he
  rw [← he, h0] at ht'
  linarith [Real.pi_pos]

/-- First positive time at which any set reaches the target. Break ties by cardinality. -/
lemma first_time (r : ι → ℝ) (hpos : ∀ g, 0 < r g) (𝒜 : Finset (Finset ι))
    (hbig : ∃ D ∈ 𝒜, 2 ≤ D.card) :
    ∃ (t : ℝ) (D : Finset ι), 0 < t ∧ D ∈ 𝒜 ∧
      (∑ g ∈ D, arctan (t*r g)) = π/2 ∧
      (∀ E ∈ 𝒜, (∑ g ∈ E, arctan (t*r g)) ≤ π/2) ∧
      (∀ E ∈ 𝒜, (∑ g ∈ E, arctan (t*r g)) = π/2 → E.card ≤ D.card) := by
  choose times ht ht' using cross_time r hpos
  let B := 𝒜.filter (fun E => 2 ≤ E.card)
  have hb : B.Nonempty := by
    obtain ⟨E,hE,hE'⟩ := hbig
    exact ⟨E,mem_filter.mpr ⟨hE,hE'⟩⟩
  obtain ⟨C,hC,hmin⟩ := B.exists_min_image times hb
  let t := times C
  let A := 𝒜.filter (fun E => (∑ g ∈ E, arctan (t*r g)) = π/2)
  have hc := mem_filter.mp hC
  have ha : A.Nonempty := ⟨C,mem_filter.mpr ⟨hc.1,ht' C hc.2⟩⟩
  obtain ⟨D,hD,hmax⟩ := A.exists_max_image card ha
  have hD' := mem_filter.mp hD
  refine ⟨t,D,ht C,hD'.1,hD'.2,?_, fun E hE he => hmax E (mem_filter.mpr ⟨hE,he⟩)⟩
  intro E hE
  by_cases h : 2 ≤ E.card
  · have hle : t ≤ times E := hmin E (mem_filter.mpr ⟨hE,h⟩)
    rw [← ht' E h]
    exact sum_le_sum fun g _ => arctan_mono (mul_le_mul_of_nonneg_right hle (hpos g).le)
  calc
    _ ≤ ∑ _ ∈ E, π / 2 := sum_le_sum fun _ _ => (arctan_lt_pi_div_two _).le
    _ = (E.card : ℝ) * (π/2) := by simp
    _ ≤ π/2 := mul_le_of_le_one_left (by positivity) (by exact_mod_cast (by omega : E.card ≤ 1))

/-- Knowing all but one of the labels identifies a largest tied set uniquely. -/
lemma unique_label (θ : ι → ℝ) (hpos : ∀ g, 0 < θ g) (hi : Function.Injective θ)
    {E D : Finset ι} {d : ι} (hd : d ∈ D) (hsub : D.erase d ⊆ E)
    (hcard : E.card ≤ D.card) (he : ∑ g ∈ E, θ g = ∑ g ∈ D, θ g) : E = D := by
  have he' : ∑ g ∈ E \ D.erase d, θ g = θ d := by
    have h1 := sum_sdiff hsub (f:=θ)
    have h2 := sum_erase_add _ θ hd
    linarith
  have hpos' : 0 < ∑ g ∈ E \ D.erase d, θ g := he'.symm ▸ hpos d
  have hn : (E \ D.erase d).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hpos'
    exact lt_irrefl _ hpos'
  obtain ⟨a,ha⟩ := hn
  have hle : (E \ D.erase d).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub, card_erase_of_mem hd]
    omega
  have hsing : E \ D.erase d = {a} := by
    ext b
    rw [mem_singleton]
    exact ⟨fun hb => card_le_one.mp hle b hb a ha, fun h => h.symm ▸ ha⟩
  rw [hsing, sum_singleton] at he'
  rw [hi he'] at hsing
  have hs := sdiff_union_of_subset hsub
  rw [hsing, singleton_union, insert_erase hd] at hs
  exact hs.symm

lemma signed_bounds (θ : ι → ℝ) (hpos : ∀ g, 0 < θ g) (E S : Finset ι)
    (he : ∑ g ∈ E, θ g ≤ π/2)
    (hh : cos (∑ g ∈ E, if g ∈ S then -θ g else θ g) = 0) :
    (∑ g ∈ E, θ g) = π/2 ∧ (S ⊆ E → S ≠ ∅ → E ⊆ S) := by
  let f := fun g => if g ∈ S then -θ g else θ g
  have hu : ∀ g ∈ E, f g ≤ θ g := by
    intro g _
    dsimp [f]
    split <;> linarith [hpos g]
  have hl : ∀ g ∈ E, -θ g ≤ f g := by
    intro g _
    dsimp [f]
    split <;> linarith [hpos g]
  have hup := sum_le_sum hu
  have hlo := sum_le_sum hl
  rw [sum_neg_distrib] at hlo
  change cos (∑ g ∈ E, f g) = 0 at hh
  have hh' : ∀ a : ℝ, -(π/2) < a → a < π/2 → cos a ≠ 0 :=
    fun _ h1 h2 => (Real.cos_pos_of_mem_Ioo ⟨h1,h2⟩).ne'
  constructor
  · exact he.eq_or_lt.resolve_right fun ht => hh' (∑ g ∈ E, f g) (by linarith) (by linarith) hh
  intro hs hs' g hg
  by_contra hng
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hs'
  have h1 : ∑ i ∈ E, -θ i < ∑ i ∈ E, f i := by
    apply sum_lt_sum hl
    exact ⟨g,hg, by simp only [f,if_neg hng]; linarith [hpos g]⟩
  have h2 : ∑ i ∈ E, f i < ∑ i ∈ E, θ i := by
    apply sum_lt_sum hu
    exact ⟨b,hs hb, by simp only [f,if_pos hb]; linarith [hpos b]⟩
  rw [sum_neg_distrib] at h1
  exact hh' (∑ g ∈ E, f g) (by linarith) (by linarith) hh

end PoleData

open PoleData

/-- At the first common threshold, flipping only labels in the chosen face
leaves exactly one term with product equal to minus one. -/
theorem first_pole_subset {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (hpos : ∀ g, 0 < r g) (hinj : Function.Injective r) (𝒜 : Finset (Finset ι))
    (hbig : ∃ D ∈ 𝒜, 2 ≤ D.card) :
    ∃ (D F : Finset ι) (x : ℂ), D ∈ 𝒜 ∧ F ⊆ D ∧
      (∀ S : Finset ι, ∀ g, 1 - x * toggleR (fun k => (r k : ℂ)) S g ≠ 0) ∧
      ∀ E ∈ 𝒜, F ⊆ E → ∀ S ∈ F.powerset,
        (1 + phaseProduct (toggleR (fun k => (r k : ℂ)) S) E x = 0 ↔ E = D ∧ S = ∅) := by
  obtain ⟨t,D,ht,hD,hπ,hbound,hmax⟩ := first_time r hpos 𝒜 hbig
  have hn : D.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hπ
    linarith [pi_pos]
  obtain ⟨d,hd⟩ := hn
  refine ⟨D,D.erase d,(t : ℂ)*Complex.I,hD,erase_subset _ _,?_,?_⟩
  · intro S g h
    have he := congrArg Complex.re h
    by_cases hg : g ∈ S <;> simp [toggleR,hg] at he
  intro E hE hsub S hs
  rw [signed_phase]
  constructor
  · intro hh
    let θ := fun g => arctan (t*r g)
    have hθ : ∀ g, 0 < θ g := fun g => arctan_pos.mpr (mul_pos ht (hpos g))
    have hi : Function.Injective θ := fun _ _ he =>
      hinj (mul_left_cancel₀ ht.ne' (arctan_injective he))
    obtain ⟨he,hsign⟩ := signed_bounds θ hθ E S (hbound E hE) hh
    have heq := unique_label θ hθ hi hd hsub (hmax E hE he) (he.trans hπ.symm)
    refine ⟨heq,?_⟩
    by_contra hne
    have hf := mem_powerset.mp hs
    have hd' : d ∈ E := heq.symm ▸ hd
    exact notMem_erase _ _ (hf (hsign (hf.trans hsub) hne hd'))
  · rintro ⟨rfl,rfl⟩
    simpa only [notMem_empty, if_false, hπ] using Real.cos_pi_div_two

end
end UnitLift

namespace UnitLift.Pole

open Finset Filter
noncomputable section

variable {n : ℕ}

def obstruction (v : Dir n → ℂ) (i : Row n) (w : Row n → ℂ) (H x : ℂ) : ℂ :=
  x * H + ∑ j, w j * ((phaseProduct v i x - phaseProduct v j x) /
      (phaseProduct v i x + phaseProduct v j x))

theorem obstruction_map (v : Dir n → ℂ) (i : Row n) (w : Row n → ℂ) (H x : ℂ)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ j, σ (w j) = w j) :
    σ (obstruction v i w H x) =
      obstruction (fun g => σ (v g)) i w (σ H) (σ x) := by
  simp only [obstruction, map_add, map_mul, map_sum, hσ, map_div₀, map_sub, map_phase]

theorem obstruction_turn (v : Dir n → ℂ) (i : Row n) (w : Row n → ℂ) (H : ℂ)
    (hflip : ∀ T : Row n, ∃ σ : ℂ ≃+* ℂ,
      (∀ j, σ (w j) = w j) ∧ (∀ g, σ (v g) = toggleR v T g))
    (h : ∀ᶠ x in cofinite, obstruction v i w H x = 0)
    (S : Row n) :
    ∃ K : ℂ, ∀ᶠ x in cofinite, x * K +
      ∑ E : Row n, w (changed i E) * frac (toggleR v S) E x = 0 := by
  obtain ⟨σ,hσ,hv⟩ := hflip (changed i S)
  refine ⟨σ H, ?_⟩
  filter_upwards [σ.symm.injective.tendsto_cofinite.eventually h,
    ev_prod_ne (toggleR v (changed i S)) i] with x hzero hx
  have he := congrArg σ hzero
  rw [obstruction_map v i w H _ σ hσ, map_zero, σ.apply_symm_apply, funext hv] at he
  unfold obstruction at he
  rw [← he]
  congr 1
  rw [← Equiv.sum_comp (translate i) (fun j =>
    w j * ((phaseProduct (toggleR v (changed i S)) i x -
      phaseProduct (toggleR v (changed i S)) j x) /
      (phaseProduct (toggleR v (changed i S)) i x +
      phaseProduct (toggleR v (changed i S)) j x)))]
  apply sum_congr rfl
  intro E _
  simp only [translate, Equiv.coe_fn_mk, frac_turn v i S E x hx]

theorem obstruction_ne (r : Dir n → ℝ) (hpos : ∀ g, 0 < r g)
    (hinj : Function.Injective r) (i : Row n) (w : Row n → ℂ) (H : ℂ)
    (hflip : ∀ T : Row n, ∃ σ : ℂ ≃+* ℂ,
      (∀ j, σ (w j) = w j) ∧ (∀ g, σ (r g : ℂ) = toggleR (fun k => (r k : ℂ)) T g))
    (hbig : ∃ j : Row n, 2 ≤ (changed i j).card ∧ w j ≠ 0) :
    ∀ᶠ x in cofinite, obstruction (fun g => (r g : ℂ)) i w H x ≠ 0 := by
  classical
  let v := fun g => (r g : ℂ)
  have hrat : RatC (obstruction v i w H) := by
    exact (RatC.var.mul (RatC.const H)).add (RatC.sum univ (fun j x => w j *
      ((phaseProduct v i x - phaseProduct v j x) / (phaseProduct v i x + phaseProduct v j x)))
        fun j _ => (RatC.const (w j)).mul (((product_rat v i).sub (product_rat v j)).div
          ((product_rat v i).add (product_rat v j))))
  apply hrat.ev_ne
  intro h
  choose K hK using obstruction_turn v i w H hflip h
  let W : Row n → ℂ := fun E => w (changed i E)
  let A := univ.filter (fun E => W E ≠ 0)
  have hD : ∃ D ∈ A, 2 ≤ D.card := by
    obtain ⟨j,hj,hw⟩ := hbig
    exact ⟨changed i j, by simp [A,W,changed_back,hw], hj⟩
  obtain ⟨D,F,x,hd,hf,hx,hu⟩ := first_pole_subset r hpos hinj A hD
  apply (mem_filter.mp hd).2
  apply isolate v A W K D F x hd hf hx hu
  intro S
  filter_upwards [hK S] with z hz
  rw [← hz]
  congr 1
  refine sum_subset (filter_subset _ _) ?_
  intro E hE hn
  have he : W E = 0 := by simpa [A] using hn
  exact mul_eq_zero_of_left he _

end
end UnitLift.Pole

namespace UnitLift

open Filter Finset
open scoped Topology

variable {ι : Type}

theorem phase_rat_aux (r : ι → ℂ) (E : Finset ι) : RatC (phaseProduct r E) := by
  exact RatC.prod E (fun g x => (1 + x * r g) / (1 - x * r g)) fun g _ =>
    ((RatC.const 1).add (RatC.var.mul (RatC.const (r g)))).div
      ((RatC.const 1).sub (RatC.var.mul (RatC.const (r g))))

theorem phase_caux (r : ι → ℂ) (x : ℂ) (hd : ∀ g, 1 - x * r g ≠ 0) (E : Finset ι) :
    ContinuousAt (phaseProduct r E) x := by
  classical
  unfold phaseProduct
  induction E using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousAt_const
  | @insert g E hg ih =>
    simp only [Finset.prod_insert hg]
    refine ContinuousAt.mul ?_ ih
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (hd g)

/-- A label belonging to just one set distinguishes the two rational functions at
the corresponding negative reciprocal. All denominators are nonzero there. -/
lemma phase_separate (r : ι → ℝ) (hpos : ∀ g, 0 < r g) (hinj : Function.Injective r)
    {E F : Finset ι} {g : ι} (hg : g ∈ E) (hg' : g ∉ F) :
    ∀ᶠ e : ℂ in cofinite, phaseProduct (fun k => (r k : ℂ)) E e ≠
      phaseProduct (fun k => (r k : ℂ)) F e := by
  let R (k : ι) := (r k : ℂ)
  let x := (-1 : ℂ) / R g
  have hrg : R g ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos g).ne'
  have hd : ∀ k, 1 - x * R k ≠ 0 := by
    intro k he
    have hreal : 1 - (-1 : ℝ) / r g * r k = 0 := by
      apply Complex.ofReal_injective
      push_cast
      exact he
    have hn : (-1 : ℝ) / r g * r k < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (hpos g)) (hpos k)
    linarith
  have hE : phaseProduct R E x = 0 := by
    apply Finset.prod_eq_zero hg
    simp [x,hrg]
  have hF : phaseProduct R F x ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro k hk
    refine div_ne_zero ?_ (hd k)
    intro h
    have he : R g = R k := by
      unfold x at h
      field_simp at h
      linear_combination h
    exact hg' ((hinj (Complex.ofReal_injective he)).symm ▸ hk)
  have hrat := (phase_rat_aux R E).sub (phase_rat_aux R F)
  apply (hrat.ev_ne ?_).mono
  · exact fun _ he => sub_ne_zero.mp he
  · intro h
    have h0 := at_zero_of_ev ((phase_caux R x hd E).sub (phase_caux R x hd F)) h
    exact hF ((sub_eq_zero.mp h0).symm.trans hE)

theorem phase_inj_ev {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (hpos : ∀ g, 0 < r g) (hinj : Function.Injective r) :
    ∀ᶠ e : ℂ in Filter.cofinite,
      Function.Injective (fun i : Finset ι => phaseProduct (fun k => (r k : ℂ)) i e) := by
  have he : ∀ᶠ e : ℂ in cofinite, ∀ i j : Finset ι, ∀ g : ι, g ∈ i → g ∉ j →
      phaseProduct (fun k => (r k : ℂ)) i e ≠ phaseProduct (fun k => (r k : ℂ)) j e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun g => ?_
    by_cases h : g ∈ i ∧ g ∉ j
    · exact (phase_separate r hpos hinj h.1 h.2).mono fun _ h' _ _ => h'
    exact Eventually.of_forall fun _ hi hj => (h ⟨hi,hj⟩).elim
  filter_upwards [he] with e he'
  intro i j h
  ext g
  exact ⟨fun hi => Classical.byContradiction fun hj => he' i j g hi hj h,
    fun hj => Classical.byContradiction fun hi => he' j i g hj hi h.symm⟩

theorem small_real {ι : Type} [Finite ι] (m : ι → ℝ) (h : ∀ i, 0 < m i) {P : ℂ → Prop}
    (hp : ∀ᶠ e in Filter.cofinite, P e) :
    ∃ e : ℝ, 0 < e ∧ (∀ i, e < m i) ∧ P (e : ℂ) := by
  have hc : ∀ᶠ t : ℝ in cofinite, P (t : ℂ) :=
    Complex.ofReal_injective.tendsto_cofinite.eventually hp
  have hfilter : 𝓝[>] (0 : ℝ) ≤ cofinite :=
    (nhdsWithin_mono _ (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht =>
      (show (0 : ℝ) < _ from ht).ne')).trans (nhdsNE_le_cofinite _)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t < m i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (h i)).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hlt.and (hc.filter_mono hfilter))).exists

end UnitLift

namespace UnitLift

open Finset
open scoped ComplexConjugate

variable {n : ℕ}

noncomputable def colVal (z : Axis n → ℂ) (g : Dir n) : ℂ :=
  z (.inl g.1) + z (.inr g.2)

noncomputable def lens (z : Axis n → ℂ) (g : Dir n) : ℂ :=
  (‖colVal z g‖ : ℂ)⁻¹

noncomputable def rowVal (z : Axis n → ℂ) (a : State n) (i : Row n) : ℂ :=
  ∑ v, (bit (a.1 i v) : ℂ) * z v

noncomputable def heightVal (z : Axis n → ℂ) (a : State n) : ℂ :=
  ∑ g, (bit (a.2 g) : ℂ) * (colVal z g * lens z g)

noncomputable def wave (a u : ℂ) : ℂ := (u-a)/(u+a)

noncomputable def scene (z : Axis n → ℂ) (e u : ℂ) (a : State n) : ℂ :=
  (∑ i, rowVal z a i * wave (phaseProduct (lens z) i e) u) / e + heightVal z a

private theorem norm_step_lt {z : Axis n → ℂ} {e : ℝ} (he : 0 < e)
    (hs : ∀ g, e < ‖colVal z g‖) (g : Dir n) :
    0 < e * ‖colVal z g‖⁻¹ ∧ e * ‖colVal z g‖⁻¹ < 1 := by
  have hp := he.trans (hs g)
  rw [← div_eq_mul_inv]
  exact ⟨div_pos he hp, (div_lt_one hp).mpr (hs g)⟩

theorem phase_pos (z : Axis n → ℂ) (e : ℝ) (he : 0 < e) (hs : ∀ g, e < ‖colVal z g‖)
    (i : Row n) : ∃ a : ℝ, 0 < a ∧ phaseProduct (lens z) i (e : ℂ) = (a : ℂ) := by
  refine ⟨∏ g ∈ i, ((1 + e * ‖colVal z g‖⁻¹) / (1 - e * ‖colVal z g‖⁻¹)), ?_, ?_⟩
  · apply prod_pos
    intro g _
    obtain ⟨h, h'⟩ := norm_step_lt he hs g
    exact div_pos (by linarith) (sub_pos.mpr h')
  simp [phaseProduct,lens]

private theorem imaginary_add_ne {a : ℂ} (t : ℝ)
    (ha : ∃ r : ℝ, 0 < r ∧ a = (r : ℂ)) : (t : ℂ) * Complex.I + a ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := ha
  intro he
  have h := congrArg Complex.re he
  simp at h
  exact hr.ne' h

private theorem wave_abs_one {a : ℂ} (t : ℝ) (ha : ∃ r : ℝ, 0 < r ∧ a = (r : ℂ)) :
    ‖wave a ((t : ℂ) * Complex.I)‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (imaginary_add_ne t ha)
  obtain ⟨r,hr,rfl⟩ := ha
  have hc : conj ((t : ℂ) * Complex.I - r) = -((t : ℂ) * Complex.I + r) := by
    simp
    ring
  rw [wave,norm_div,← Complex.norm_conj (_ - _),hc,norm_neg,div_self hn]

private theorem wave_shift {a b u e L : ℂ}
    (ha : u + a ≠ 0) (hb : u + b ≠ 0) (he : e ≠ 0)
    (h : b * (1 - e * L) = (1 + e * L) * a) :
    (wave b u - wave a u) / e + L = L * wave a u * wave b u := by
  unfold wave
  field_simp
  linear_combination -2 * u * h

private theorem weighted_axis (z : Axis n → ℂ) (g : Dir n) :
    (∑ v, (axisWeight g v : ℂ) * z v) = colVal z g := by
  rw [Fintype.sum_sum_type]
  have cast_if (p : Prop) [Decidable p] :
      ((↑(if p then (1 : ℚ) else 0) : ℂ)) = if p then 1 else 0 := by split <;> simp
  simp [axisWeight, colVal, cast_if, ite_mul]

private theorem row_move {a : State n} {g : Dir n} {r : Row n}
    (hr : g ∉ r) (ha : Eligible a g r) (z : Axis n → ℂ) (i : Row n) :
    rowVal z (flip a g r) i - rowVal z a i =
      (if i = insert g r then colVal z g else 0) - (if i = r then colVal z g else 0) := by
  unfold rowVal
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul, ← Rat.cast_sub]
  change (∑ v, (dv (flip a g r) a i v : ℂ) * z v) = _
  simp_rw [change_flip hr ha]
  have hir : insert g r ≠ r := fun h => hr (h ▸ mem_insert_self g r)
  by_cases hi : i = insert g r
  · subst i
    simp only [if_true,if_neg hir,sub_zero,weighted_axis]
  by_cases hi' : i = r
  · subst i
    simp only [if_true,if_neg hi,zero_sub,Rat.cast_neg,neg_mul,sum_neg_distrib,weighted_axis]
  simp [hi,hi']

private theorem height_move {a : State n} {g : Dir n} {r : Row n}
    (ha : Eligible a g r) (z : Axis n → ℂ) :
    heightVal z (flip a g r) - heightVal z a = colVal z g * lens z g := by
  unfold heightVal
  rw [← sum_sub_distrib, sum_eq_single_of_mem g (mem_univ _)]
  · simp [flip,bit,ha.2.2.2.2]
  intro h _ hh
  simp [flip,hh]

private theorem scene_move {a : State n} {g : Dir n} {r : Row n}
    (hr : g ∉ r) (ha : Eligible a g r) (z : Axis n → ℂ) (e u : ℂ) :
    scene z e u (flip a g r) - scene z e u a = colVal z g *
      ((wave (phaseProduct (lens z) (insert g r) e) u -
        wave (phaseProduct (lens z) r e) u) / e + lens z g) := by
  let F := fun i : Row n => wave (phaseProduct (lens z) i e) u
  have h : (∑ i, rowVal z (flip a g r) i * F i) - (∑ i, rowVal z a i * F i) =
      colVal z g * F (insert g r) - colVal z g * F r := by
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul, row_move hr ha z, sub_mul, ite_mul, zero_mul]
    rw [sum_sub_distrib]
    simp
  unfold scene
  rw [add_sub_add_comm, height_move ha, ← sub_div, h]
  dsimp only [F]
  ring

private theorem phase_insert {z : Axis n → ℂ} {e : ℝ} (he : 0 < e)
    (hs : ∀ g, e < ‖colVal z g‖) {g : Dir n} {r : Row n} (hr : g ∉ r) :
    phaseProduct (lens z) (insert g r) e * (1 - (e : ℂ) * lens z g) =
      (1 + (e : ℂ) * lens z g) * phaseProduct (lens z) r e := by
  have hn : (1 : ℂ) - (e : ℂ) * lens z g ≠ 0 := by
    have h := sub_ne_zero.mpr (norm_step_lt he hs g).2.ne'
    have h' : ((↑(1 - e * ‖colVal z g‖⁻¹) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h
    simpa [lens] using h'
  unfold phaseProduct
  rw [prod_insert hr, mul_right_comm, div_mul_cancel₀ _ hn]

/-- The transfer on an eligible edge has unit length. -/
theorem step_dist {z : Axis n → ℂ} {e t : ℝ} (hz : ∀ g, colVal z g ≠ 0)
    (he : 0 < e) (hs : ∀ g, e < ‖colVal z g‖) {a b : State n} (hab : Step a b) :
    dist (scene z (e : ℂ) ((t : ℂ) * Complex.I) a)
      (scene z (e : ℂ) ((t : ℂ) * Complex.I) b) = 1 := by
  obtain ⟨g,r,hr,ha,rfl⟩ := hab
  have hP := phase_pos z e he hs
  have hd := wave_shift (imaginary_add_ne t (hP r)) (imaginary_add_ne t (hP (insert g r)))
    (Complex.ofReal_ne_zero.mpr he.ne') (phase_insert he hs hr)
  rw [dist_comm,dist_eq_norm,scene_move hr ha,hd]
  rw [norm_mul, norm_mul, norm_mul, wave_abs_one t (hP r), wave_abs_one t (hP (insert g r)),
    mul_one,mul_one,lens,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz g))

end UnitLift

namespace UnitLift

open scoped ComplexConjugate

variable {n : ℕ}

noncomputable def block (z : Axis n → ℂ) (a b c : State n) (i : Row n) (e : ℂ) : ℂ :=
  e * ((rowVal z a i - rowVal z c i) * conj (heightVal z b - heightVal z c) -
    (rowVal z b i - rowVal z c i) * conj (heightVal z a - heightVal z c)) +
  ∑ j : Row n, ((rowVal z a i - rowVal z c i) * conj (rowVal z b j - rowVal z c j) -
    (rowVal z b i - rowVal z c i) * conj (rowVal z a j - rowVal z c j)) *
      ((phaseProduct (lens z) i e - phaseProduct (lens z) j e) /
        (phaseProduct (lens z) i e + phaseProduct (lens z) j e))

end UnitLift

namespace UnitLift

open scoped ComplexConjugate
open Finset Polynomial

noncomputable section

namespace Radical

theorem flip_aux {ι : Type} {F : Type} [Field F] [Algebra F ℂ] [IsGalois F ℂ]
    (r : ι → ℂ) (hs : ∀ (σ : ℂ ≃ₐ[F] ℂ) i, σ (r i)^2 = (r i)^2)
    (hind : ∀ t : Finset ι, t.Nonempty → (∏ i ∈ t, r i) ∉ Set.range (algebraMap F ℂ))
    (s t : Finset ι) (ht : t.Nonempty) (hd : Disjoint s t) :
    ∃ σ : ℂ ≃ₐ[F] ℂ, (∀ i ∈ s, σ (r i) = r i) ∧ σ (∏ i ∈ t, r i) ≠ ∏ i ∈ t, r i := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have hh := mt (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (∏ i ∈ t, r i)).mpr
      (hind t ht)
    obtain ⟨σ, hσ⟩ := not_forall.mp hh
    exact ⟨σ, by simp, hσ⟩
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := Finset.disjoint_insert_left.mp hd
    obtain ⟨σ, hσ, h⟩ := ih t ht hst
    by_cases hσi : σ (r i) = r i
    · exact ⟨σ, fun j hj => by
        rcases mem_insert.mp hj with rfl | hj
        · exact hσi
        · exact hσ j hj, h⟩
    have hσn := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs σ i)).resolve_left hσi
    obtain ⟨τ, hτ, h'⟩ := ih (insert i t) (insert_nonempty _ _)
      (disjoint_insert_right.mpr ⟨hi, hst⟩)
    rw [prod_insert hit, map_mul] at h'
    by_cases hτi : τ (r i) = r i
    · refine ⟨τ, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hτi
        · exact hτ j hj
      · intro e
        exact h' (by rw [hτi, e])
    have hτn := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs τ i)).resolve_left hτi
    have hτt : τ (∏ j ∈ t, r j) = ∏ j ∈ t, r j := by
      have e : τ (∏ j ∈ t, r j) ^ 2 = (∏ j ∈ t, r j)^2 := by
        rw [map_prod, ← prod_pow, ← prod_pow]
        exact prod_congr rfl fun j _ => hs τ j
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right fun en => h' (by rw [hτn, en, neg_mul_neg])
    refine ⟨τ.trans σ, ?_, ?_⟩
    · intro j hj
      rw [AlgEquiv.trans_apply]
      rcases mem_insert.mp hj with rfl | hj
      · rw [hτn, map_neg, hσn, neg_neg]
      · rw [hτ j hj, hσ j hj]
    · rw [AlgEquiv.trans_apply, hτt]
      exact h

open IntermediateField

theorem simple_root {F : Type} [Field F] [Algebra F ℂ]
    {x y : ℂ} (hx : Transcendental F x) (a : F) (p : F[X]) (hp : p.eval a ≠ 0)
    (hy : y ^ 2 = (x - algebraMap F ℂ a) * aeval x p) : y ∉ adjoin F {x} := by
  intro hf
  obtain ⟨u, v, hyv⟩ := (mem_adjoin_simple_iff F _).mp hf
  have hI := transcendental_iff_injective.mp hx
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have h0 : (X - C a) * p ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hp0
  have hy' : y ^ 2 = aeval x ((X - C a) * p) := by
    rw [map_mul, map_sub, aeval_X, aeval_C, hy]
  have hy0 : y ≠ 0 := by
    intro he
    apply h0
    apply hI
    rw [← hy', map_zero, he, zero_pow (by decide)]
  have hv : aeval x v ≠ 0 := fun e => hy0 (by rw [hyv, e, div_zero])
  have hv0 : v ≠ 0 := fun e => hv (by rw [e, map_zero])
  have hu0 : u ≠ 0 := fun e => hy0 (by rw [hyv, e, map_zero, zero_div])
  have he : u * u = ((X - C a) * p) * (v * v) := by
    apply hI
    rw [map_mul, map_mul (aeval x) ((X - C a) * p), map_mul (aeval x) v, ← hy', hyv, div_pow,
      sq, sq, div_mul_cancel₀ _ (mul_ne_zero hv hv)]
  have hc := congrArg (rootMultiplicity a) he
  rw [rootMultiplicity_mul (mul_ne_zero hu0 hu0),
    rootMultiplicity_mul (mul_ne_zero h0 (mul_ne_zero hv0 hv0)),
    rootMultiplicity_mul h0, rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero (show ¬ p.IsRoot a from hp),
    rootMultiplicity_mul (mul_ne_zero hv0 hv0)] at hc
  omega

theorem drop_one {T : Set ℂ} (ht : IsTranscendenceBasis ℚ ((↑) : T → ℂ))
    {x : ℂ} (hx : x ∈ T) :
    Transcendental (adjoin ℚ (T \ {x})) x := by
  rw [transcendental_adjoin_iff]
  let i : T := ⟨x, hx⟩
  have he : ((↑) : T → ℂ) '' ({i}ᶜ : Set T) = T \ {x} := by
    ext y
    simp [i, and_comm]
  rw [← he]
  exact ht.1.transcendental_adjoin (i := i) (by simp)

theorem from_base {T : Set ℂ} (x : ℂ) :
    adjoin ℚ T ≤ (adjoin (adjoin ℚ (T \ {x})) {x}).restrictScalars ℚ := by
  refine le_trans ?_ (le_of_eq (adjoin_adjoin_left ℚ (T \ {x}) {x}).symm)
  apply adjoin.mono
  exact fun y hy => by
    by_cases he : y = x
    · exact Or.inr he
    · exact Or.inl ⟨hy, he⟩

variable {n : ℕ}
def L (z : Axis n → ℂ) (g : Dir n) : ℂ := z (.inl g.1) + z (.inr g.2)
def R (z : Axis n → ℂ) (g : Dir n) : ℂ := (‖L z g‖ : ℂ)

theorem R_sq (z : Axis n → ℂ) (g : Dir n) : R z g ^ 2 = L z g * conj (L z g) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, R]

theorem L_ne {z : Axis n → ℂ}
    (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i)))) (g : Dir n) : L z g ≠ 0 := by
  let w := Sum.elim z (fun i => conj (z i))
  let i : Axis n ⊕ Axis n := .inl (.inl g.1)
  let j : Axis n ⊕ Axis n := .inl (.inr g.2)
  have ha := hz.transcendental_adjoin (s := {j}) (i := i) (by simp [i,j])
  intro h
  have hj : w j ∈ Algebra.adjoin ℚ (w '' {j}) :=
    Algebra.subset_adjoin ⟨j, Set.mem_singleton _, rfl⟩
  have hm : w i ∈ Algebra.adjoin ℚ (w '' {j}) := by
    rw [show w i = - w j from eq_neg_of_add_eq_zero_left h]
    exact neg_mem hj
  exact ha (isAlgebraic_algebraMap (⟨w i,hm⟩ : Algebra.adjoin ℚ (w '' {j})))

theorem remaining_prod {ι : Type} {F : Type} [Field F] [Algebra F ℂ]
    (x : ℂ) (a : F) (u : ι → ℂ) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ p : F[X], p.eval a ≠ 0 ∧ u i = aeval x p) :
    ∃ p : F[X], p.eval a ≠ 0 ∧ (∏ i ∈ s, u i) = aeval x p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, he⟩ := h i (mem_insert_self _ _)
    obtain ⟨q, hq, hf⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨p*q, by rw [eval_mul]; exact mul_ne_zero hp hq, by rw [prod_insert hi, he, hf, map_mul]⟩

set_option maxHeartbeats 1200000 in
theorem square_class {z : Axis n → ℂ}
    (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    {T : Set ℂ} (ht : IsTranscendenceBasis ℚ ((↑) : T → ℂ))
    (hin : Set.range (Sum.elim z (fun i => conj (z i))) ⊆ T)
    (s : Finset (Dir n)) (hs : s.Nonempty) :
    (∏ j ∈ s, R z j) ∉ Set.range (algebraMap (adjoin ℚ T) ℂ) := by
  classical
  obtain ⟨g,hg⟩ := hs
  let x := z (.inl g.1)
  let F := adjoin ℚ (T \ {x})
  have hx : x ∈ T := hin ⟨.inl (.inl g.1), rfl⟩
  have hzF : ∀ i : Axis n, i ≠ .inl g.1 → z i ∈ F := by
    intro i hi
    exact subset_adjoin _ _ ⟨hin ⟨.inl i,rfl⟩,
      fun e => hi (Sum.inl.inj (hz.injective (a₁ := .inl i) (a₂ := .inl (.inl g.1)) e))⟩
  have hcF : ∀ i : Axis n, conj (z i) ∈ F := by
    intro i
    exact subset_adjoin _ _ ⟨hin ⟨.inr i,rfl⟩, fun e =>
      by cases hz.injective (a₁ := .inr i) (a₂ := .inl (.inl g.1)) e⟩
  let b (i : Fin n) : F := ⟨z (.inr i), hzF _ (by simp)⟩
  let c (j : Dir n) : F := ⟨conj (L z j), by
    rw [L, map_add]
    exact F.add_mem (hcF _) (hcF _)⟩
  have hc : ∀ j, c j ≠ 0 := by
    intro j h
    have : conj (L z j) = 0 := congrArg Subtype.val h
    exact L_ne hz j ((map_eq_zero_iff _ (starRingEnd ℂ).injective).mp this)
  have hprod : ∃ p : F[X], p.eval (-b g.2) ≠ 0 ∧
      (∏ j ∈ s.erase g, R z j ^ 2) = aeval x p := by
    apply remaining_prod
    intro j hj
    have hne := (mem_erase.mp hj).1
    rw [R_sq]
    by_cases he : j.1 = g.1
    · have hb : b j.2 ≠ b g.2 := by
        intro eq
        exact hne (Prod.ext he (Sum.inr.inj (Sum.inl.inj
          (hz.injective (a₁ := .inl (.inr j.2)) (a₂ := .inl (.inr g.2)) (congrArg Subtype.val eq)))))
      refine ⟨(X+C (b j.2))*C (c j), ?_, ?_⟩
      · rw [eval_mul, eval_add, eval_X, eval_C, eval_C]
        exact mul_ne_zero (by rw [add_comm]; rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hb) (hc j)
      · rw [map_mul, map_add, aeval_X, aeval_C, aeval_C]
        change L z j * _ = (x + z (.inr j.2)) * conj (L z j)
        unfold L; rw [he]
    · let l : F := ⟨L z j, F.add_mem (hzF _ (by simpa using he)) (b j.2).2⟩
      have hl : l ≠ 0 := fun h => L_ne hz j (congrArg Subtype.val h)
      exact ⟨C (l*c j), by rw [eval_C]; exact mul_ne_zero hl (hc j), by rw [aeval_C]; rfl⟩
  obtain ⟨p, hp, he⟩ := hprod
  intro hy
  obtain ⟨r, hr⟩ := hy
  have hm : (∏ j ∈ s, R z j) ∈ adjoin ℚ T := hr ▸ r.2
  apply simple_root (drop_one ht hx) (-b g.2) (C (c g)*p) _ _ (from_base x hm)
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (hc g) hp
  · rw [← prod_pow, ← mul_prod_erase _ _ hg, he, R_sq, map_mul, aeval_C, map_neg, sub_neg_eq_add,
      ← mul_assoc]
    rfl

end Radical

open Radical IntermediateField

set_option maxHeartbeats 900000 in
theorem radical_sign {n : ℕ} (z : Axis n → ℂ)
    (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i)))) (g : Dir n) :
    ∃ σ : ℂ ≃+* ℂ, (∀ i, σ (z i) = z i) ∧ (∀ i, σ (conj (z i)) = conj (z i)) ∧
      ∀ j : Dir n, σ ((‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹) =
        if j = g then -((‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹)
        else (‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹ := by
  let w := Sum.elim z (fun i => conj (z i))
  have h : AlgebraicIndepOn ℚ id (Set.range w) := hz.to_subtype_range
  obtain ⟨T, hin, ht⟩ := exists_isTranscendenceBasis_superset h
  let B := adjoin ℚ T
  have halg : Algebra.IsAlgebraic B ℂ := by
    have h' := ht.isAlgebraic_field
    rw [Subtype.range_coe] at h'
    exact h'
  have : IsAlgClosure B ℂ := (isAlgClosure_iff B ℂ).mpr ⟨inferInstance, halg⟩
  have hfix : ∀ (σ : ℂ ≃ₐ[B] ℂ) i, σ (w i) = w i := by
    intro σ i
    exact σ.commutes ⟨w i, subset_adjoin ℚ T (hin ⟨i,rfl⟩)⟩
  have hs : ∀ (σ : ℂ ≃ₐ[B] ℂ) i, σ (R z i)^2 = (R z i)^2 := by
    intro σ i
    have ha : ∀ i, σ (z i) = z i := fun i => hfix σ (.inl i)
    have hb : ∀ i, σ (conj (z i)) = conj (z i) := fun i => hfix σ (.inr i)
    rw [← map_pow, R_sq, map_mul, L, map_add, map_add (conj), map_add, ha, ha, hb, hb]
  obtain ⟨σ, hc, hσ⟩ := flip_aux (F := B) (R z) hs (square_class hz ht hin)
    (univ.erase g) {g} (singleton_nonempty _) (by simp)
  rw [prod_singleton] at hσ
  refine ⟨σ.toRingEquiv, fun i => hfix σ (.inl i), fun i => hfix σ (.inr i), ?_⟩
  intro j
  change σ ((R z j)⁻¹) = if j = g then -((R z j)⁻¹) else (R z j)⁻¹
  rw [map_inv₀]
  split
  · subst j
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hs σ g)).resolve_left hσ, inv_neg]
  next hj => rw [hc j (mem_erase.mpr ⟨hj, mem_univ _⟩)]

end

end UnitLift

namespace UnitLift

open scoped ComplexConjugate Cardinal
open MvPolynomial

noncomputable section

namespace Radical

set_option maxHeartbeats 700000 in
theorem real_parameters (K : IntermediateField ℚ ℂ) (hK : Cardinal.mk K ≤ ℵ₀)
    (hi : Complex.I ∈ K) (ι : Type) [Finite ι] :
    ∃ x : ι → ℂ, AlgebraicIndependent K x ∧ ∀ i, conj (x i) = x i := by
  let S := Set.range ((↑) : ℝ → ℂ)
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K S) ℂ := by
    constructor
    intro z
    have hz : z ∈ Algebra.adjoin K S := by
      have he : Complex.I ∈ Algebra.adjoin K S :=
        (Algebra.adjoin K S).algebraMap_mem (⟨Complex.I,hi⟩ : K)
      have hr : ∀ t : ℝ, (t : ℂ) ∈ Algebra.adjoin K S :=
        fun t => Algebra.subset_adjoin ⟨t,rfl⟩
      exact Complex.re_add_im z ▸ add_mem (hr z.re) (mul_mem (hr z.im) he)
    exact isAlgebraic_algebraMap (⟨z,hz⟩ : Algebra.adjoin K S)
  obtain ⟨T, hT, ht⟩ := exists_isTranscendenceBasis_subset (R := K) S
  have htalg := ht.isAlgebraic_field
  rw [Subtype.range_coe] at htalg
  have hc : ℵ₀ < Cardinal.mk T := by
    by_contra! h
    have h' : Cardinal.mk (IntermediateField.adjoin K T) ≤ ℵ₀ :=
      (IntermediateField.cardinalMk_adjoin_le K T).trans
        (sup_le (sup_le hK h) le_rfl)
    exact (show ℵ₀ < Cardinal.mk ℂ by rw [Cardinal.mk_complex]; exact Cardinal.cantor _).not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin K T) ℂ).trans
        (max_le h' le_rfl))
  obtain ⟨f⟩ : Nonempty (ι ↪ T) := Cardinal.mk_le_aleph0.trans hc.le
  refine ⟨fun i => (f i : ℂ), ht.1.comp f f.injective, ?_⟩
  intro i
  obtain ⟨t, he⟩ := hT (f i).2
  dsimp only
  rw [← he]
  exact Complex.conj_ofReal _

theorem pair_change {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {ι : Type} (u : K) (hu : u ≠ 0)
    {w : ι ⊕ ι → ℂ} (hw : AlgebraicIndependent K w) :
    AlgebraicIndependent K (Sum.elim
      (fun i => w (.inl i) + algebraMap K ℂ u * w (.inr i))
      (fun i => w (.inl i) - algebraMap K ℂ u * w (.inr i))) := by
  let a : ι ⊕ ι → MvPolynomial (ι ⊕ ι) K := Sum.elim
    (fun i => X (.inl i) + C u * X (.inr i))
    (fun i => X (.inl i) - C u * X (.inr i))
  let b : ι ⊕ ι → MvPolynomial (ι ⊕ ι) K := Sum.elim
    (fun i => C (2:K)⁻¹ * (X (.inl i) + X (.inr i)))
    (fun i => C (2*u)⁻¹ * (X (.inl i) - X (.inr i)))
  have ht : (C (2:K)⁻¹ + C (2:K)⁻¹ : MvPolynomial (ι ⊕ ι) K) = 1 := by
    rw [← map_add, show (2:K)⁻¹ + (2:K)⁻¹ = 1 by norm_num, map_one]
  have he : (C u * C (2*u)⁻¹ : MvPolynomial (ι ⊕ ι) K) = C (2:K)⁻¹ := by
    rw [← map_mul, show u*(2*u)⁻¹ = (2:K)⁻¹ by field_simp]
  have hi : (aeval (R := K) b).comp (aeval (R := K) a) = AlgHom.id K _ := by
    apply algHom_ext
    rintro (i|i)
    · simp only [AlgHom.comp_apply, aeval_X, a, b, Sum.elim_inl, Sum.elim_inr, map_add,
        map_mul, aeval_C, AlgHom.id_apply, algebraMap_eq, ← mul_assoc, he]
      linear_combination X (Sum.inl i) * ht
    · simp only [AlgHom.comp_apply, aeval_X, a, b, Sum.elim_inl, Sum.elim_inr, map_sub,
        map_mul, aeval_C, AlgHom.id_apply, algebraMap_eq, ← mul_assoc, he]
      linear_combination X (Sum.inr i) * ht
  have hia : Function.Injective (aeval (R := K) a) := by
    intro p q ep
    have := congrArg (aeval (R := K) b) ep
    change ((aeval (R := K) b).comp (aeval (R := K) a)) p = ((aeval (R := K) b).comp (aeval (R := K) a)) q at this
    rw [hi] at this
    exact this
  rw [algebraicIndependent_iff_injective_aeval]
  have heq : aeval (R := K) (Sum.elim
      (fun i => w (.inl i) + algebraMap K ℂ u * w (.inr i))
      (fun i => w (.inl i) - algebraMap K ℂ u * w (.inr i))) =
      (aeval w).comp (aeval (R := K) a) := by
    apply algHom_ext
    rintro (i|i) <;> simp [a]
  rw [heq]
  intro p q ep
  apply hia
  exact (algebraicIndependent_iff_injective_aeval.mp hw) ep

set_option maxHeartbeats 800000 in
theorem conj_indep (K : IntermediateField ℚ ℂ) (hK : Cardinal.mk K ≤ ℵ₀)
    (hi : Complex.I ∈ K) (ι : Type) [Finite ι] :
    ∃ z : ι → ℂ, AlgebraicIndependent K (Sum.elim z (fun i => conj (z i))) := by
  obtain ⟨w,hw,hc⟩ := real_parameters K hK hi (ι ⊕ ι)
  let u : K := ⟨Complex.I,hi⟩
  have hu : u ≠ 0 := fun h => Complex.I_ne_zero (congrArg Subtype.val h)
  let z (i : ι) := w (.inl i) + Complex.I * w (.inr i)
  have he : (fun i => conj (z i)) = fun i => w (.inl i) - Complex.I * w (.inr i) := by
    funext i
    simp [z, hc, sub_eq_add_neg]
  exact ⟨z, by rw [he]; exact pair_change u hu hw⟩

end Radical

open Radical

set_option maxHeartbeats 1000000 in
theorem choose_coords (n : ℕ) (bad : Finset ℂ) :
    ∃ z : Axis n → ℂ, AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))) ∧
      Function.Injective (fun g : Dir n => ‖z (.inl g.1) + z (.inr g.2)‖) ∧
      (∀ g : Dir n, z (.inl g.1) + z (.inr g.2) ≠ 0) ∧
      ∀ β ∈ bad, ∀ x y : Axis n → ℚ, (∑ i, (x i : ℂ) * z i) = β * (∑ i, (y i : ℂ) * z i) →
        ∀ i, (x i : ℂ) = β * y i := by
  let S := insert Complex.I (bad : Set ℂ)
  let K := IntermediateField.adjoin ℚ S
  have hc : Cardinal.mk K ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 ((bad.finite_toSet.insert Complex.I).countable.le_aleph0)) le_rfl)
  obtain ⟨z,hz⟩ := conj_indep K hc (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) (Axis n)
  have ha : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))) :=
    hz.restrictScalars (algebraMap ℚ K).injective
  refine ⟨z, ha, ?_, L_ne ha, ?_⟩
  · intro g j he
    dsimp only at he
    by_contra hgj
    obtain ⟨σ,_,_,hs⟩ := radical_sign z ha g
    have h := hs g
    rw [if_pos rfl, he, hs j, if_neg (Ne.symm hgj)] at h
    exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (L_ne ha j))))
      (by
        apply (mul_eq_zero.mp (show (2 : ℂ) * ((‖L z j‖ : ℂ)⁻¹) = 0 by
          rw [two_mul]
          exact eq_neg_iff_add_eq_zero.mp h)).resolve_left
        norm_num)
  · intro β hb x y he
    let b : K := ⟨β, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hb)⟩
    have hl : LinearIndependent K z := hz.linearIndependent.comp Sum.inl Sum.inl_injective
    have hh : ∑ i, ((x i : K) - b * (y i : K)) • z i = 0 := by
      have hb' : algebraMap K ℂ b = β := rfl
      simp only [Algebra.smul_def, map_sub, map_mul, map_ratCast, hb', sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum, he, sub_self]
    intro i
    have hu := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hl _ hh i)
    simpa [b] using congrArg Subtype.val hu

theorem radical_signs {n : ℕ} (z : Axis n → ℂ)
    (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i)))) (S : Finset (Dir n)) :
    ∃ σ : ℂ ≃+* ℂ, (∀ i, σ (z i) = z i) ∧ (∀ i, σ (conj (z i)) = conj (z i)) ∧
      ∀ j : Dir n, σ ((‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹) =
        if j ∈ S then -((‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹)
        else (‖z (.inl j.1) + z (.inr j.2)‖ : ℂ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨RingEquiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => by simp⟩
  | @insert g S hg ih =>
    obtain ⟨σ,hσ,hσ',eσ⟩ := ih
    obtain ⟨τ,hτ,hτ',eτ⟩ := radical_sign z hz g
    refine ⟨τ.trans σ, fun i => by rw [RingEquiv.trans_apply, hτ, hσ],
      fun i => by rw [RingEquiv.trans_apply, hτ', hσ'], ?_⟩
    intro j
    rw [RingEquiv.trans_apply, eτ]
    by_cases hj : j = g
    · subst j
      rw [if_pos rfl, map_neg, eσ, if_neg hg, if_pos (Finset.mem_insert_self _ _)]
    · simp [hj, eσ]

end

end UnitLift

namespace UnitLift

open scoped ComplexConjugate
open MvPolynomial

noncomputable section

variable {n : ℕ} {z : Axis n → ℂ}

namespace Radical

theorem row_sub (z : Axis n → ℂ) (a c : State n) (i : Row n) :
    rowVal z a i - rowVal z c i = ∑ u, (dv a c i u : ℂ) * z u := by
  simp only [rowVal, dv, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

def linForm (f : Axis n → Axis n ⊕ Axis n) (x : Axis n → ℚ) :
    MvPolynomial (Axis n ⊕ Axis n) ℚ :=
  ∑ i, C (x i) * X (f i)

theorem eval_linForm {K : Type} [Field K] [Algebra ℚ K] (w : Axis n ⊕ Axis n → K)
    (f : Axis n → Axis n ⊕ Axis n) (x : Axis n → ℚ) :
    aeval w (linForm f x) = ∑ i, algebraMap ℚ K (x i) * w (f i) := by
  simp only [linForm, map_sum, map_mul, aeval_C, aeval_X]

theorem bit_inj : Function.Injective bit := by
  intro x y
  cases x <;> cases y <;> simp [bit]

theorem row_inj (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    {a b : State n} {i : Row n} (h : rowVal z a i = rowVal z b i) :
    a.1 i = b.1 i := by
  have hl : LinearIndependent ℚ z := hz.linearIndependent.comp Sum.inl Sum.inl_injective
  have hh : ∑ u, dv a b i u • z u = 0 := by
    rw [← sub_eq_zero, row_sub] at h
    simpa only [Rat.smul_def] using h
  funext u
  exact bit_inj (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hl _ hh u))

theorem reflect_height (z : Axis n → ℂ) (g : Dir n) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i, σ (z i) = z i)
    (hL : ∀ j, σ (lens z j) = if j = g then -lens z j else lens z j)
    (a : State n) :
    heightVal z a - σ (heightVal z a) =
      (bit (a.2 g) : ℂ) * (2 * colVal z g * lens z g) := by
  rw [heightVal, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single g]
  · rw [map_mul, map_mul, map_ratCast, hL, if_pos rfl, colVal, map_add, hσ, hσ]
    ring
  · intro j _ hj
    rw [map_mul, map_mul, map_ratCast, hL, if_neg hj, colVal, map_add, hσ, hσ, sub_self]
  · simp

end Radical

open Radical

theorem val_injective (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    {a b : State n} (hr : ∀ i, rowVal z a i = rowVal z b i)
    (hh : heightVal z a = heightVal z b) : a = b := by
  refine Prod.ext (funext fun i => row_inj hz (hr i)) ?_
  funext g
  obtain ⟨σ,hσ,_,hL⟩ := radical_sign z hz g
  have h := reflect_height z g σ hσ hL a
  rw [hh, reflect_height z g σ hσ hL b] at h
  have h0 : 2 * colVal z g * lens z g ≠ 0 := by
    have hl : colVal z g ≠ 0 := L_ne hz g
    exact mul_ne_zero (mul_ne_zero (by norm_num) hl)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hl)))
  exact bit_inj (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ h0 h.symm))

set_option maxHeartbeats 650000 in
theorem wedge_separate (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    {a b c : State n} {i j : Row n} {u v : Axis n}
    (hw : dv a c i u * dv b c j v ≠ dv b c i u * dv a c j v) :
    (rowVal z a i - rowVal z c i) * conj (rowVal z b j - rowVal z c j) -
      (rowVal z b i - rowVal z c i) * conj (rowVal z a j - rowVal z c j) ≠ 0 := by
  intro h
  let P := linForm Sum.inl (dv a c i) * linForm Sum.inr (dv b c j) -
    linForm Sum.inl (dv b c i) * linForm Sum.inr (dv a c j)
  have hp : P = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hz)
    simp only [P, map_sub, map_mul, eval_linForm, map_zero, Sum.elim_inl,
      Sum.elim_inr, eq_ratCast]
    simpa only [row_sub, map_sum, map_mul, map_ratCast] using h
  let δ : Axis n ⊕ Axis n → ℚ :=
    Sum.elim (fun k => if k = u then 1 else 0) (fun k => if k = v then 1 else 0)
  have he := congrArg (aeval (R := ℚ) δ) hp
  simp only [P, map_sub, map_mul, map_zero, eval_linForm] at he
  simp [δ, sub_eq_zero] at he
  exact hw he

theorem wedge_avoid {β : ℂ} (hβ : ∀ x y : Axis n → ℚ,
    (∑ i, (x i : ℂ) * z i) = β * (∑ i, (y i : ℂ) * z i) → ∀ i, (x i : ℂ) = β * y i)
    {a b c : State n} {i j : Row n} {u v : Axis n}
    (hw : dv a c i u * dv b c j v ≠ dv b c i u * dv a c j v) :
    ¬ ∀ t, rowVal z a t - rowVal z c t = β * (rowVal z b t - rowVal z c t) := by
  intro h
  simp only [row_sub] at h
  have he : (dv a c i u : ℂ) * (dv b c j v : ℂ) = (dv b c i u : ℂ) * (dv a c j v : ℂ) := by
    rw [hβ _ _ (h i) u, hβ _ _ (h j) v]
    ring
  apply hw
  exact_mod_cast he

end

end UnitLift

namespace UnitLift

open Filter
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {z : Axis n → ℂ}

theorem fix_rows (σ : ℂ ≃+* ℂ) (h : ∀ i, σ (z i) = z i)
    (hc : ∀ i, σ (conj (z i)) = conj (z i)) (a : State n) (i : Row n) :
    σ (rowVal z a i) = rowVal z a i ∧ σ (conj (rowVal z a i)) = conj (rowVal z a i) := by
  simp only [rowVal, map_sum, map_mul, map_ratCast, h, hc, and_self]

theorem no_block (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    (hp : ∀ g : Dir n, 0 < ‖colVal z g‖⁻¹)
    (hi : Function.Injective (fun g => ‖colVal z g‖⁻¹)) :
    ∀ᶠ e : ℂ in cofinite, ∀ a b c : State n, invData a = invData c → invData b = invData c →
      a ≠ b → a ≠ c → b ≠ c → ¬ ∀ i, block z a b c i e = 0 := by
  classical
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
  by_cases hh : invData a = invData c ∧ invData b = invData c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨i,j,hcard,u,v,hw⟩ := wedge_witness hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
    let w := fun j : Row n =>
      (rowVal z a i - rowVal z c i) * conj (rowVal z b j - rowVal z c j) -
      (rowVal z b i - rowVal z c i) * conj (rowVal z a j - rowVal z c j)
    let H := (rowVal z a i - rowVal z c i) * conj (heightVal z b - heightVal z c) -
      (rowVal z b i - rowVal z c i) * conj (heightVal z a - heightVal z c)
    let r := fun g => ‖colVal z g‖⁻¹
    have flipH : ∀ T : Row n, ∃ σ : ℂ ≃+* ℂ, (∀ j, σ (w j) = w j) ∧
        (∀ g, σ (r g : ℂ) = toggleR (fun k => (r k : ℂ)) T g) := by
      intro T
      obtain ⟨σ,ha,hb,hs⟩ := radical_signs z hz T
      refine ⟨σ,?_,?_⟩
      · intro j
        have hv : ∀ a i, σ (rowVal z a i) = rowVal z a i := fun a i => (fix_rows σ ha hb a i).1
        have ht : ∀ a i, σ (conj (rowVal z a i)) = conj (rowVal z a i) :=
          fun a i => (fix_rows σ ha hb a i).2
        simp only [w,map_sub,map_mul,hv,ht]
      · intro g
        simpa only [r,colVal,toggleR,Complex.ofReal_inv] using hs g
    have hw' : w j ≠ 0 := wedge_separate hz hw
    have he := Pole.obstruction_ne r hp hi i w H flipH ⟨j,hcard,hw'⟩
    have he' : ∀ᶠ e : ℂ in cofinite, block z a b c i e ≠ 0 := by
      have hr : (fun g => (r g : ℂ)) = lens z := by
        funext g
        exact Complex.ofReal_inv _
      rw [hr] at he
      exact he
    exact he'.mono fun e h _ _ _ _ _ all => h (all i)
  exact Eventually.of_forall fun _ ha hb hab hac hbc => (hh ⟨ha,hb,hab,hac,hbc⟩).elim

theorem choose_scale (hz : AlgebraicIndependent ℚ (Sum.elim z (fun i => conj (z i))))
    (hp : ∀ g : Dir n, colVal z g ≠ 0)
    (hi : Function.Injective (fun g => ‖colVal z g‖)) :
    ∃ e : ℝ, 0 < e ∧ (∀ g, e < ‖colVal z g‖) ∧
      Function.Injective (fun i : Row n => phaseProduct (lens z) i (e : ℂ)) ∧
      ∀ a b c : State n, invData a = invData c → invData b = invData c →
      a ≠ b → a ≠ c → b ≠ c → ¬ ∀ i, block z a b c i (e : ℂ) = 0 := by
  have hp' : ∀ g : Dir n, 0 < ‖colVal z g‖⁻¹ :=
    fun g => inv_pos.mpr (norm_pos_iff.mpr (hp g))
  have hi' : Function.Injective (fun g => ‖colVal z g‖⁻¹) :=
    fun _ _ h => hi (inv_injective h)
  have ha : ∀ᶠ e in cofinite, Function.Injective (fun i : Row n => phaseProduct (lens z) i e) := by
    have hr : (fun g => ((‖colVal z g‖⁻¹ : ℝ) : ℂ)) = lens z := by
      funext g
      exact Complex.ofReal_inv _
    rw [← hr]
    exact phase_inj_ev _ hp' hi'
  exact small_real (fun g => ‖colVal z g‖) (fun g => norm_pos_iff.mpr (hp g))
    (ha.and (no_block hz hp' hi'))

end
end UnitLift

namespace UnitLift
namespace SceneEval

open Finset Filter
open scoped ComplexConjugate

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scene, multiplied by the small parameter. -/
def expansion (A w : ι → ℂ) (h u : ℂ) : ℂ := (∑ j, w j * wave (A j) u) + h

/-- The same function with the potential pole at −A i removed. -/
def removed (A w : ι → ℂ) (h : ℂ) (i : ι) (u : ℂ) : ℂ :=
  (u + A i) * ((∑ j ∈ univ.erase i, w j * wave (A j) u) + h) + w i * (u - A i)

def reflected (A w : ι → ℂ) (h u : ℂ) : ℂ :=
  expansion A (fun j => conj (w j)) (conj h) (-u)

variable {A : ι → ℂ}

private theorem removed_ev (w : ι → ℂ) (h : ℂ) (i : ι) :
    ∀ᶠ u in cofinite, removed A w h i u = (u + A i) * expansion A w h u := by
  filter_upwards [Set.finite_singleton (-A i) |>.eventually_cofinite_notMem] with u hu
  have hn : u + A i ≠ 0 := fun he => hu (Set.mem_singleton_iff.mpr
    (eq_neg_of_add_eq_zero_left he))
  unfold removed expansion
  rw [← sum_erase_add _ _ (mem_univ i)]
  unfold wave
  field_simp
  ring

private theorem removed_at (w : ι → ℂ) (h : ℂ) (i : ι) :
    removed A w h i (-A i) = -2 * A i * w i := by
  unfold removed
  rw [neg_add_cancel,zero_mul]
  ring

omit [Fintype ι] in
private theorem term_cont (A w : ι → ℂ) (S : Finset ι) (x : ℂ)
    (hx : ∀ j ∈ S, x + A j ≠ 0) :
    ContinuousAt (fun u => ∑ j ∈ S, w j * wave (A j) u) x := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact continuousAt_const
  | @insert j S hj ih =>
    simp_rw [sum_insert hj]
    apply ContinuousAt.add _ (ih (fun k hk => hx k (mem_insert_of_mem hk)))
    exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.add continuousAt_const) (hx j (mem_insert_self _ _)))

private theorem removed_cont (hinj : Function.Injective A) (w : ι → ℂ) (h : ℂ) (i : ι) :
    ContinuousAt (removed A w h i) (-A i) := by
  have hn : ∀ j ∈ univ.erase i, -A i + A j ≠ 0 := by
    intro j hj e
    exact (mem_erase.mp hj).1 (hinj (neg_add_eq_zero.mp e).symm)
  exact ((continuousAt_id.add continuousAt_const).mul ((term_cont A w _ _ hn).add
    continuousAt_const)).add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))

private theorem reflected_cont (hsum : ∀ i j, A i + A j ≠ 0)
    (w : ι → ℂ) (h : ℂ) (i : ι) :
    ContinuousAt (reflected A w h) (-A i) := by
  have hn : ∀ j ∈ univ, -(-A i) + A j ≠ 0 := by simpa using hsum i
  exact ((term_cont A (fun j => conj (w j)) _ _ hn).add continuousAt_const).comp
    continuousAt_id.neg

omit [DecidableEq ι] in
private theorem rat_expand (A w : ι → ℂ) (h : ℂ) {f : ℂ → ℂ} (hf : RatC f) :
    RatC (fun u => expansion A w h (f u)) := by
  refine RatC.add (RatC.sum univ (fun j u => w j * wave (A j) (f u)) ?_) (RatC.const h)
  exact fun j _ => (RatC.const _).mul ((hf.sub (RatC.const _)).div (hf.add (RatC.const _)))

omit [DecidableEq ι] in
private theorem rat_reflect (A w : ι → ℂ) (h : ℂ) : RatC (reflected A w h) := by
  refine rat_expand A _ _ (f := fun u => -u) ?_
  simpa using (RatC.const (-1)).mul RatC.var

private theorem exceptional {f : ℂ → ℂ} (hf : RatC f) :
    ∀ᶠ u in cofinite, f u = 0 → ∀ᶠ x in cofinite, f x = 0 := by
  by_cases he : ∀ᶠ x in cofinite, f x = 0
  · exact Eventually.of_forall fun _ _ => he
  exact (hf.ev_ne he).mono fun _ hn hz => (hn hz).elim

theorem linear_force (hinj : Function.Injective A) (hne : ∀ i, A i ≠ 0)
    (w v : ι → ℂ) (h k β : ℂ) :
    ∀ᶠ u in cofinite, expansion A w h u = β * expansion A v k u → ∀ i, w i = β * v i := by
  have hrat := (rat_expand A w h RatC.var).sub ((RatC.const β).mul (rat_expand A v k RatC.var))
  filter_upwards [exceptional hrat] with u hu
  intro hu' i
  have hid := hu (sub_eq_zero.mpr hu')
  have hc : ContinuousAt (fun x => removed A w h i x - β * removed A v k i x) (-A i) :=
    (removed_cont hinj w h i).sub (continuousAt_const.mul (removed_cont hinj v k i))
  have hzero : removed A w h i (-A i) - β * removed A v k i (-A i) = 0 := by
    apply at_zero_of_ev hc
    filter_upwards [hid,removed_ev (A := A) w h i,removed_ev (A := A) v k i] with x hx hp hq
    rw [hp,hq,sub_eq_zero.mp hx]
    ring
  rw [removed_at,removed_at] at hzero
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) (hne i))
  linear_combination hzero

theorem cross_force (hinj : Function.Injective A) (hsum : ∀ i j, A i + A j ≠ 0)
    (w v : ι → ℂ) (h k : ℂ) :
    ∀ᶠ u in cofinite,
      expansion A w h u * reflected A v k u - expansion A v k u * reflected A w h u = 0 →
      ∀ i, w i * reflected A v k (-A i) - v i * reflected A w h (-A i) = 0 := by
  have hrat := ((rat_expand A w h RatC.var).mul (rat_reflect A v k)).sub
    ((rat_expand A v k RatC.var).mul (rat_reflect A w h))
  filter_upwards [exceptional hrat] with u hu
  intro hu' i
  have hid := hu hu'
  have hz : removed A w h i (-A i) * reflected A v k (-A i) -
      removed A v k i (-A i) * reflected A w h (-A i) = 0 := by
    apply at_zero_of_ev (f := fun x => removed A w h i x * reflected A v k x -
      removed A v k i x * reflected A w h x)
    · exact ((removed_cont hinj w h i).mul (reflected_cont hsum v k i)).sub
        ((removed_cont hinj v k i).mul (reflected_cont hsum w h i))
    filter_upwards [hid,removed_ev (A := A) w h i,removed_ev (A := A) v k i] with x hx hp hq
    rw [hp,hq]
    linear_combination (x + A i) * hx
  rw [removed_at,removed_at] at hz
  have hn : A i ≠ 0 := fun he => hsum i i (by rw [he,zero_add])
  apply (mul_eq_zero.mp (show -2 * A i *
      (w i * reflected A v k (-A i) - v i * reflected A w h (-A i)) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hn)
  linear_combination hz

omit [DecidableEq ι] in
private theorem reflection_eval (hreal : ∀ i, conj (A i) = A i)
    (w : ι → ℂ) (h u : ℂ) (hu : conj u = -u) :
    reflected A w h u = conj (expansion A w h u) := by
  simp [reflected, expansion, map_sum, wave, hu, hreal]

omit [DecidableEq ι] in
private theorem eval_block (w v : ι → ℂ) (h k : ℂ) (i : ι) :
    w i * reflected A v k (-A i) - v i * reflected A w h (-A i) =
      (w i * conj k - v i * conj h) + ∑ j, (w i * conj (v j) - v i * conj (w j)) *
        wave (A j) (A i) := by
  simp only [reflected,expansion,neg_neg,mul_add,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]
  ring

variable {n : ℕ}

private theorem scene_diff (z : Axis n → ℂ) (e u : ℂ) (he : e ≠ 0) (a c : State n) :
    expansion (fun i => phaseProduct (lens z) i e)
      (fun i => rowVal z a i - rowVal z c i)
      (e * (heightVal z a - heightVal z c)) u = e * (scene z e u a - scene z e u c) := by
  simp only [expansion,scene,sub_mul,sum_sub_distrib]
  field_simp
  ring

private theorem block_eq (z : Axis n → ℂ) (e : ℝ) (a b c : State n) (i : Row n) :
    let A := fun i : Row n => phaseProduct (lens z) i e
    let W := fun a i => rowVal z a i - rowVal z c i
    let H := fun a => (e : ℂ) * (heightVal z a - heightVal z c)
    block z a b c i e =
      W a i * reflected A (W b) (H b) (-A i) - W b i * reflected A (W a) (H a) (-A i) := by
  intro A W H
  rw [eval_block (A := A) (W a) (W b) (H a) (H b) i,block]
  simp only [map_mul,Complex.conj_ofReal,wave,A,W,H]
  ring

end
end SceneEval

open SceneEval Filter Finset
open scoped ComplexConjugate

/-- A single imaginary argument avoids every accidental equality, forbidden ratio,
and zero signed area in the finite configuration. -/
theorem choose_scene {n : ℕ} (z : Axis n → ℂ) (e : ℝ) (he : 0 < e)
    (hs : ∀ g, e < ‖colVal z g‖)
    (hinj : Function.Injective (fun i : Row n => phaseProduct (lens z) i e))
    (bad : Finset ℂ)
    (hval : ∀ a b, (∀ i, rowVal z a i = rowVal z b i) → heightVal z a = heightVal z b → a = b) :
    ∃ t : ℝ, let f := scene z e ((t : ℂ) * Complex.I); Function.Injective f ∧
      (∀ a b c, ∀ β ∈ bad, f a - f c = β * (f b - f c) →
        ∀ i, rowVal z a i - rowVal z c i = β * (rowVal z b i - rowVal z c i)) ∧
      ∀ a b c, (f a - f c) * conj (f b - f c) - (f b - f c) * conj (f a - f c) = 0 →
        ∀ i, block z a b c i e = 0 := by
  classical
  let A := fun i : Row n => phaseProduct (lens z) i e
  let W := fun (a c : State n) (i : Row n) => rowVal z a i - rowVal z c i
  let H := fun a c => (e : ℂ) * (heightVal z a - heightVal z c)
  have hp : ∀ i, ∃ r : ℝ, 0 < r ∧ A i = (r : ℂ) := phase_pos z e he hs
  have hne : ∀ i, A i ≠ 0 := by
    intro i
    obtain ⟨r,hr,hri⟩ := hp i
    rw [hri]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hreal : ∀ i, conj (A i) = A i := by
    intro i
    obtain ⟨r,_,hri⟩ := hp i
    rw [hri, Complex.conj_ofReal]
  have hsum : ∀ i j, A i + A j ≠ 0 := by
    intro i j
    obtain ⟨r,hr,hri⟩ := hp i
    obtain ⟨s,hss,hsj⟩ := hp j
    rw [hri,hsj,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos hr hss).ne'
  have hlin : ∀ᶠ u in cofinite, ∀ a b c, ∀ β ∈ insert (0 : ℂ) bad,
      expansion A (W a c) (H a c) u = β * expansion A (W b c) (H b c) u →
        ∀ i, W a c i = β * W b c i := by
    simp only [eventually_all,eventually_all_finset]
    intro a b c β _
    exact linear_force hinj hne _ _ _ _ _
  have hcr : ∀ᶠ u in cofinite, ∀ a b c,
      expansion A (W a c) (H a c) u * reflected A (W b c) (H b c) u -
      expansion A (W b c) (H b c) u * reflected A (W a c) (H a c) u = 0 →
        ∀ i, W a c i * reflected A (W b c) (H b c) (-A i) -
          W b c i * reflected A (W a c) (H a c) (-A i) = 0 := by
    simp only [eventually_all]
    intro a b c
    exact cross_force hinj hsum _ _ _ _
  have hm : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
    fun x y h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  obtain ⟨t,hl,hq⟩ := (hm.tendsto_cofinite.eventually (hlin.and hcr)).exists
  let u : ℂ := t * Complex.I
  let f := scene z e u
  have hd (a c) : expansion A (W a c) (H a c) u = e * (f a - f c) :=
    scene_diff z e u (Complex.ofReal_ne_zero.mpr he.ne') a c
  have hv (a c) : reflected A (W a c) (H a c) u = e * conj (f a - f c) := by
    rw [reflection_eval hreal _ _ _ (by simp [u]),hd,map_mul,Complex.conj_ofReal]
  have ratio (a b c) (β : ℂ) (hβ : β ∈ insert (0 : ℂ) bad)
      (hr : f a - f c = β * (f b - f c)) : ∀ i, W a c i = β * W b c i := by
    apply hl a b c β hβ
    change expansion A (W a c) (H a c) u = β * expansion A (W b c) (H b c) u
    rw [hd,hd,hr,mul_left_comm]
  refine ⟨t,?_,?_,?_⟩
  · intro a c hac
    change f a = f c at hac
    have hrows : ∀ i, rowVal z a i = rowVal z c i := fun i =>
      sub_eq_zero.mp ((ratio a c c 0 (mem_insert_self _ _) (by rw [hac,sub_self,zero_mul]) i).trans
        (zero_mul _))
    apply hval a c hrows
    dsimp only [f,scene] at hac
    simp_rw [hrows] at hac
    exact add_left_cancel hac
  · intro a b c β hβ
    exact ratio a b c β (mem_insert_of_mem hβ)
  · intro a b c hh i
    rw [block_eq]
    apply hq a b c
    change expansion A (W a c) (H a c) u * reflected A (W b c) (H b c) u -
      expansion A (W b c) (H b c) u * reflected A (W a c) (H a c) u = 0
    change (f a - f c) * conj (f b - f c) - (f b - f c) * conj (f a - f c) = 0 at hh
    rw [hd,hd,hv,hv]
    linear_combination (e : ℂ)^2 * hh

end UnitLift

namespace UnitPower
noncomputable section
open Filter
open scoped ComplexConjugate

def Good (P : Finset ℂ) (k : ℕ) : Prop :=
  P.Nonempty ∧ (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a,b,c} : Set ℂ)) ∧ ∀ p ∈ P, k ≤ (P.filter fun q => dist p q = 1).card

def Avoid (P bad : Finset ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → (b-a)/(c-a) ∉ bad

/-- A congruent reflected pair of triangles would have collinear corresponding sums for
all rotation angles. Forbidding the conjugate ratios prevents such a degeneracy. -/
def bans (P : Finset ℂ) : Finset ℂ :=
  (P ×ˢ P ×ˢ P).image (fun q => conj ((q.2.1-q.1)/(q.2.2-q.1)))

def rot (t : ℝ) : ℂ := ((t : ℂ) + Complex.I) / (t - Complex.I)

lemma denom (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := by
  have eq : conj ((t : ℂ) - Complex.I) = (t : ℂ) + Complex.I := by simp
  rw [rot, norm_div, ← eq, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (denom t))]

lemma rot_inj : Function.Injective rot := by
  intro t u h
  have he := (div_eq_div_iff (denom t) (denom u)).mp h
  have hd := congrArg Complex.im he
  simp at hd
  linarith

lemma area_of_collinear {a b c : ℂ} (h : Collinear ℝ ({a,b,c} : Set ℂ)) :
    (b-a)*conj (c-a) - (c-a)*conj (b-a) = 0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a,b,c} : Set ℂ))).mp h
  obtain ⟨r,hr⟩ := hv b (by simp)
  obtain ⟨s,hs⟩ := hv c (by simp)
  change b = r • v + a at hr
  change c = s • v + a at hs
  rw [hr, hs, add_sub_cancel_right, add_sub_cancel_right, Complex.real_smul, Complex.real_smul,
    map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

lemma area_ne {a b c : ℂ} (hac : a ≠ c) (h : ¬ Collinear ℝ ({a,b,c} : Set ℂ)) :
    (b-a)*conj (c-a) - (c-a)*conj (b-a) ≠ 0 := by
  intro he
  have hd := sub_ne_zero.mpr (Ne.symm hac)
  have hr : conj ((b-a)/(c-a)) = (b-a)/(c-a) := by
    rw [map_div₀, div_eq_div_iff ((show conj (c-a) ≠ 0 by simpa only [map_ne_zero] using hd)) hd]
    rw [mul_comm, ← sub_eq_zero.mp he]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hr
  apply h
  refine (collinear_iff_of_mem (by simp : a ∈ ({a,b,c} : Set ℂ))).mpr ⟨c-a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨r, by rw [vadd_eq_add, Complex.real_smul, ← (div_eq_iff hd).mp hr, sub_add_cancel]⟩
  · exact ⟨1, by simp⟩

/-- A nontrivial quadratic has at most two roots on this parametrized circle. -/
lemma polynomial_nonzero {A B C : ℂ} (h : A ≠ 0 ∨ B ≠ 0) :
    ∀ᶠ t : ℝ in cofinite, A * rot t ^ 2 + B * rot t + C ≠ 0 := by
  by_contra hf
  have he : ∃ᶠ t : ℝ in cofinite, A * rot t ^ 2 + B * rot t + C = 0 := hf
  obtain ⟨x,hx⟩ := he.exists
  obtain ⟨y,hy,hyx⟩ := (he.and_eventually (eventually_cofinite_ne x)).exists
  obtain ⟨z,hz,hzx,hzy⟩ := (he.and_eventually
    ((eventually_cofinite_ne x).and (eventually_cofinite_ne y))).exists
  have h1 : A * (rot y + rot x) + B = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (rot_inj.ne hyx))
    linear_combination hy - hx
  have h2 : A * (rot z + rot x) + B = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (rot_inj.ne hzx))
    linear_combination hz - hx
  have hA : A = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (rot_inj.ne hzy))
    linear_combination h2 - h1
  subst A
  simp at h1
  exact h.elim (fun ha => ha rfl) (fun hb => hb h1)

def weave (t : ℝ) (p : ℂ × ℂ) := p.1 + rot t * p.2

lemma separate {a b : ℂ × ℂ} (hab : a ≠ b) :
    ∀ᶠ t : ℝ in cofinite, weave t a ≠ weave t b := by
  by_cases h : a.2 = b.2
  · have h' : a.1 ≠ b.1 := fun he => hab (Prod.ext he h)
    exact Eventually.of_forall (fun t => by simpa [weave,h] using h')
  filter_upwards [polynomial_nonzero (A:=0) (B:=a.2-b.2) (C:=a.1-b.1)
    (Or.inr (sub_ne_zero.mpr h))] with t ht
  intro he
  apply ht
  unfold weave at he
  linear_combination he

lemma mixed_coeff {P Q : Finset ℂ} {k l : ℕ}
    (hp : Good P k) (hq : Good Q l) (hav : Avoid Q (bans P))
    {a b c : ℂ × ℂ} (ha : a ∈ P ×ˢ Q) (hb : b ∈ P ×ˢ Q) (hc : c ∈ P ×ˢ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b.2-a.2) * conj (c.1-a.1) - (c.2-a.2) * conj (b.1-a.1) ≠ 0 ∨
    (b.1-a.1) * conj (c.1-a.1) - (c.1-a.1) * conj (b.1-a.1) +
    ((b.2-a.2) * conj (c.2-a.2) - (c.2-a.2) * conj (b.2-a.2)) ≠ 0 := by
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
  obtain ⟨hc₁,hc₂⟩ := Finset.mem_product.mp hc
  by_cases h : a.1 = c.1
  · have h' : a.2 ≠ c.2 := fun he => hac (Prod.ext h he)
    by_cases h₁ : a.1 = b.1
    · right
      have h₂ : a.2 ≠ b.2 := fun he => hab (Prod.ext h₁ he)
      have h₃ : b.2 ≠ c.2 := fun he => hbc (Prod.ext (h₁.symm.trans h) he)
      simpa only [← h, ← h₁, sub_self, map_zero, zero_mul, zero_sub, neg_zero, zero_add]
        using area_ne h' (hq.2.1 _ ha₂ _ hb₂ _ hc₂ h₂ h' h₃)
    · left
      rw [← h, sub_self, map_zero, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h')) ((map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm h₁)))
  by_cases h' : a.2 = c.2
  · by_cases h₂ : a.2 = b.2
    · right
      have h₁ : a.1 ≠ b.1 := fun he => hab (Prod.ext he h₂)
      have h₃ : b.1 ≠ c.1 := fun he => hbc (Prod.ext he (h₂.symm.trans h'))
      simpa only [← h', ← h₂, sub_self, map_zero, zero_mul, zero_sub, neg_zero, add_zero]
        using area_ne h (hp.2.1 _ ha₁ _ hb₁ _ hc₁ h₁ h h₃)
    · left
      rw [← h', sub_self, zero_mul, sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₂)) ((map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm h)))
  left
  intro e
  have hratio : (b.2-a.2)/(c.2-a.2) = conj ((b.1-a.1)/(c.1-a.1)) := by
    rw [map_div₀, div_eq_div_iff (sub_ne_zero.mpr (Ne.symm h'))
      (by simpa only [map_ne_zero] using sub_ne_zero.mpr (Ne.symm h) : conj (c.1-a.1) ≠ 0)]
    simpa only [mul_comm (conj (b.1-a.1))] using sub_eq_zero.mp e
  have h₂ : a.2 ≠ b.2 := by
    intro he
    have h0 : (b.1-a.1)/(c.1-a.1) = 0 := by
      rw [← he, sub_self, zero_div] at hratio
      simpa using congrArg (fun z : ℂ => conj z) hratio.symm
    exact hab (Prod.ext ((sub_eq_zero.mp (div_eq_zero_iff.mp h0 |>.resolve_right
      (sub_ne_zero.mpr (Ne.symm h)))).symm) he)
  have h₃ : b.2 ≠ c.2 := by
    intro he
    have h1 : (b.1-a.1)/(c.1-a.1) = 1 := by
      rw [he, div_self (sub_ne_zero.mpr (Ne.symm h'))] at hratio
      simpa using congrArg (fun z : ℂ => conj z) hratio.symm
    exact hbc (Prod.ext (sub_left_inj.mp ((div_eq_one_iff_eq (sub_ne_zero.mpr (Ne.symm h))).mp h1)) he)
  apply hav _ ha₂ _ hb₂ _ hc₂ h₂ h' h₃
  rw [hratio]
  exact Finset.mem_image.mpr ⟨(a.1,b.1,c.1),by simp [ha₁,hb₁,hc₁],rfl⟩

/-- The oriented area multiplied by the unit rotation is quadratic in that rotation. -/
lemma expansion (x y u v z : ℂ) (hz : ‖z‖ = 1) :
    (u*conj y-v*conj x) * z^2 + (x*conj y-y*conj x+(u*conj v-v*conj u)) * z +
      (x*conj v-y*conj u) =
      z * ((x+z*u)*conj (y+z*v)-(y+z*v)*conj (x+z*u)) := by
  have hm : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  simp only [map_add, map_mul]
  linear_combination -(x*conj v-y*conj u + z*(u*conj v-v*conj u)) * hm

lemma position {P Q : Finset ℂ} {k l : ℕ}
    (hp : Good P k) (hq : Good Q l) (hav : Avoid Q (bans P))
    {a b c : ℂ × ℂ} (ha : a ∈ P ×ˢ Q) (hb : b ∈ P ×ˢ Q) (hc : c ∈ P ×ˢ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ᶠ t : ℝ in cofinite, ¬ Collinear ℝ ({weave t a, weave t b, weave t c} : Set ℂ) := by
  filter_upwards [polynomial_nonzero (C:=(b.1-a.1)*conj (c.2-a.2)-(c.1-a.1)*conj (b.2-a.2))
    (mixed_coeff hp hq hav ha hb hc hab hac hbc)] with t ht
  intro he
  apply ht
  rw [expansion _ _ _ _ _ (rot_norm t)]
  have aux (d : ℂ × ℂ) : (d.1-a.1)+rot t*(d.2-a.2) = weave t d - weave t a := by
    unfold weave
    ring
  rw [aux b, aux c, area_of_collinear he, mul_zero]

lemma weave_degree {P Q : Finset ℂ} {k l : ℕ}
    (hp : Good P k) (hq : Good Q l) {t : ℝ}
    (hi : Set.InjOn (weave t) (↑(P ×ˢ Q) : Set (ℂ × ℂ))) :
    ∀ p ∈ (P ×ˢ Q).image (weave t), k+l ≤
      (((P ×ˢ Q).image (weave t)).filter fun q => dist p q = 1).card := by
  intro p hp'
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  let S := P.filter fun x => dist a x = 1
  let T := Q.filter fun y => dist b y = 1
  let U := S ×ˢ ({b} : Finset ℂ)
  let V := ({a} : Finset ℂ) ×ˢ T
  have hU : U ∪ V ⊆ P ×ˢ Q := by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).1,
        (Finset.mem_singleton.mp hy).symm ▸ hb⟩
    · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
      exact Finset.mem_product.mpr ⟨(Finset.mem_singleton.mp hx).symm ▸ ha,
        (Finset.mem_filter.mp hy).1⟩
  have hdis : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro r hr hs
    have he := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2
    rw [Finset.mem_singleton.mp (Finset.mem_product.mp hs).1, dist_self] at he
    exact zero_ne_one he
  have hsum : k+l ≤ (U ∪ V).card := by
    rw [Finset.card_union_of_disjoint hdis, Finset.card_product, Finset.card_product,
      Finset.card_singleton, Finset.card_singleton, mul_one, one_mul]
    exact Nat.add_le_add (hp.2.2 a ha) (hq.2.2 b hb)
  refine hsum.trans (Finset.card_le_card_of_injOn (weave t) ?_ (hi.mono hU))
  intro r hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hU hr, rfl⟩, ?_⟩
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
    simpa [weave, Finset.mem_singleton.mp hy] using (Finset.mem_filter.mp hx).2
  · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
    simp only [weave, Finset.mem_singleton.mp hx, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
      norm_mul, rot_norm, one_mul]
    simpa only [dist_eq_norm] using (Finset.mem_filter.mp hy).2

lemma multiply {P Q : Finset ℂ} {k l : ℕ}
    (hp : Good P k) (hq : Good Q l) (hav : Avoid Q (bans P)) :
    ∃ R : Finset ℂ, Good R (k+l) ∧ R.card ≤ P.card * Q.card := by
  let U := P ×ˢ Q
  have hi : ∀ᶠ t : ℝ in cofinite, Set.InjOn (weave t) (↑U : Set (ℂ × ℂ)) := by
    have hh : ∀ᶠ t : ℝ in cofinite,
        ∀ a ∈ U, ∀ b ∈ U, a ≠ b → weave t a ≠ weave t b := by
      refine (eventually_all_finset U).mpr fun a _ =>
        (eventually_all_finset U).mpr fun b _ => ?_
      by_cases h : a ≠ b
      · exact (separate h).mono fun _ he _ => he
      exact Eventually.of_forall fun _ h' => (h h').elim
    exact hh.mono fun _ he a ha b hb h => Classical.byContradiction fun hn => he a ha b hb hn h
  have hj : ∀ᶠ t : ℝ in cofinite, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({weave t a, weave t b, weave t c} : Set ℂ) := by
    refine (eventually_all_finset U).mpr fun a ha =>
      (eventually_all_finset U).mpr fun b hb => (eventually_all_finset U).mpr fun c hc => ?_
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · exact (position hp hq hav ha hb hc h.1 h.2.1 h.2.2).mono fun _ he _ _ _ => he
    exact Eventually.of_forall fun _ h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim
  obtain ⟨t,ht,ht'⟩ := (hi.and hj).exists
  refine ⟨U.image (weave t), ⟨(hp.1.product hq.1).image _, ?_, weave_degree hp hq ht⟩,
    Finset.card_image_le.trans (by rw [Finset.card_product])⟩
  intro a ha b hb c hc hab hac hbc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  exact ht' x hx y hy z hz (mt (congrArg _) hab) (mt (congrArg _) hac) (mt (congrArg _) hbc)

def NoThreeCollinear (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}

def UnitMinDegreeGE (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  ∀ p ∈ P, k ≤ (P.filter fun q => dist p q = 1).card

lemma transfer {P : Finset ℂ} {k : ℕ} (hp : Good P k) :
    ∃ R : Finset (EuclideanSpace ℝ (Fin 2)), R.Nonempty ∧ NoThreeCollinear R ∧
      UnitMinDegreeGE R k ∧ R.card ≤ P.card := by
  let f := Complex.orthonormalBasisOneI.repr
  refine ⟨P.image f, hp.1.image _, ?_, ?_, Finset.card_image_le⟩
  · intro a ha b hb c hc hab hac hbc hcol
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    apply hp.2.1 x hx y hy z hz (mt (congrArg f) hab) (mt (congrArg f) hac)
      (mt (congrArg f) hbc)
    obtain ⟨v,hv⟩ := (collinear_iff_of_mem
      (show f x ∈ ({f x,f y,f z} : Set (EuclideanSpace ℝ (Fin 2))) by simp)).mp hcol
    refine (collinear_iff_of_mem (by simp : x ∈ ({x,y,z} : Set ℂ))).mpr ⟨f.symm v, ?_⟩
    intro w hw
    have hw' : f w ∈ ({f x,f y,f z} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      exact hw.imp (congrArg f) (Or.imp (congrArg f) (congrArg f))
    obtain ⟨r,hr⟩ := hv _ hw'
    exact ⟨r, by
      apply f.injective
      rw [vadd_eq_add, map_add, map_smul, f.apply_symm_apply]
      exact hr⟩
  · intro p h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    refine (hp.2.2 _ hx).trans (Finset.card_le_card_of_injOn f ?_ f.injective.injOn)
    intro y hy
    obtain ⟨hy',hd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy', by rw [f.isometry.dist_eq, hd]⟩

lemma iterate {k : ℕ} {ε : ℝ}
    (h : ∀ bad : Finset ℂ, ∃ P : Finset ℂ, Good P k ∧ (P.card : ℝ) ≤ Real.exp (ε * k) ∧
        Avoid P bad) (m : ℕ) :
    ∃ P : Finset ℂ, Good P (m*k) ∧ (P.card : ℝ) ≤ Real.exp (ε * (m*k : ℕ)) := by
  induction m with
  | zero =>
    refine ⟨{0}, ⟨Finset.singleton_nonempty _, ?_, fun _ _ => by simp⟩, by simp⟩
    simp
  | succ m ih =>
    obtain ⟨P,hp,hp'⟩ := ih
    obtain ⟨Q,hq,hq',hav⟩ := h (bans P)
    obtain ⟨R,hr,hr'⟩ := multiply hp hq hav
    rw [Nat.succ_mul]
    refine ⟨R, hr, ?_⟩
    rw [Nat.cast_add, mul_add, Real.exp_add]
    calc
      (R.card : ℝ) ≤ (P.card : ℝ) * (Q.card : ℝ) := by exact_mod_cast hr'
      _ ≤ _ := mul_le_mul hp' hq' (by positivity) (by positivity)

/-- Repeated sums with independently chosen building blocks bridge arbitrary gaps in degree. -/
theorem amplify (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ bad : Finset ℂ,
    ∃ P : Finset ℂ, Good P k ∧ (P.card : ℝ) ≤ Real.exp (ε * k) ∧
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → (b-a)/(c-a) ∉ bad)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ NoThreeCollinear P ∧
        UnitMinDegreeGE P k ∧ (P.card : ℝ) ≤ Real.exp (ε * k) := by
  intro ε hε
  obtain ⟨d,hd,h⟩ := h (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop d] with k hk
  let m := k/d + 1
  obtain ⟨P,hp,hp'⟩ := iterate (k:=d) (ε:=ε/2) h m
  obtain ⟨R,hR,hcol,hdeg,hcard⟩ := transfer hp
  have hdist : k ≤ m * d := by
    rw [show m * d = d * (k/d) + d by unfold m; ring]
    have := Nat.mod_add_div k d
    have := Nat.mod_lt k hd
    omega
  refine ⟨R,hR,hcol,fun p hp => hdist.trans (hdeg p hp), ?_⟩
  have hbound : m * d ≤ k+k := by
    rw [show m * d = k/d * d + d by unfold m; ring]
    exact add_le_add (Nat.div_mul_le_self k d) hk
  have hreal : ((m * d : ℕ) : ℝ) ≤ (k : ℝ) + k := by exact_mod_cast hbound
  have hc : (R.card : ℝ) ≤ P.card := by exact_mod_cast hcard
  exact hc.trans (hp'.trans (Real.exp_le_exp.mpr (by nlinarith)))

end
end UnitPower

namespace UnitLift
open Finset

private theorem grid_card (n : ℕ) : Fintype.card (State n) =
    2 ^ ((n+n) * 2^(n*n) + n*n) := by
  simp only [State, Row, Dir, Axis, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool,
    ← pow_mul, ← pow_add]

/-- The number of states grows subexponentially in the edge budget. -/
private theorem choose_grid {ε : ℝ} (hε : 0 < ε) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ 128 * k = 2 ^ (n*n) * (n*n) ∧
      (Fintype.card (State n) : ℝ) ≤ Real.exp (ε * k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  have mp : 0 < m := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 3/ε) hm
  let n := 128 * m
  have np : 0 < n := by dsimp [n]; positivity
  refine ⟨n, 2^(n*n) * n * m, np, by positivity, ?_, ?_⟩
  · dsimp [n]; ring
  rw [grid_card, Nat.cast_pow, Nat.cast_ofNat]
  have hn : n * n ≤ 2 ^ (n * n) * n :=
    le_trans Nat.lt_two_pow_self.le (Nat.le_mul_of_pos_right _ np)
  calc
    _ ≤ Real.exp 1 ^ ((n+n) * 2^(n*n) + n*n) :=
      pow_le_pow_left₀ (by norm_num) (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) _
    _ = _ := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (ε * (↑(2^(n*n) * n * m : ℕ))) := by
      apply Real.exp_le_exp.mpr
      rw [mul_one]
      refine le_trans (b := ((3 * 2^(n*n) * n : ℕ) : ℝ)) ?_ ?_
      · exact_mod_cast (show (n+n) * 2^(n*n) + n*n ≤ 3 * 2^(n*n) * n by nlinarith)
      · push_cast
        have h := (div_lt_iff₀ hε).mp hm
        convert mul_le_mul_of_nonneg_right h.le (by positivity : (0:ℝ) ≤ 2^(n*n) * n) using 1 <;> ring

end UnitLift

namespace UnitLift
open Finset
section
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

private def pairs (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => R p.1 p.2)

omit [DecidableEq V] in
private theorem mem_pairs {S : Finset V} {x y : V} :
    (x, y) ∈ pairs R S ↔ x ∈ S ∧ y ∈ S ∧ R x y := by
  simp [pairs, and_assoc]

private theorem pairs_remove (sym : ∀ x y, R x y → R y x) {S : Finset V} {x : V}
    :
    (pairs R S).card ≤ (pairs R (S.erase x)).card + 2 * (S.filter (R x)).card := by
  let T := S.filter (R x)
  have sub : pairs R S ⊆ pairs R (S.erase x) ∪ ((({x} : Finset V) ×ˢ T) ∪ (T ×ˢ ({x} : Finset V))) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hr⟩ := (mem_pairs R).mp hab
    by_cases h : a = x
    · subst a
      exact mem_union_right _ (mem_union_left _
        (mem_product.mpr ⟨mem_singleton_self x, mem_filter.mpr ⟨hb,hr⟩⟩))
    by_cases h' : b = x
    · subst b
      exact mem_union_right _ (mem_union_right _
        (mem_product.mpr ⟨mem_filter.mpr ⟨ha,sym _ _ hr⟩, mem_singleton_self x⟩))
    exact mem_union_left _ ((mem_pairs R).mpr
      ⟨mem_erase.mpr ⟨h,ha⟩,mem_erase.mpr ⟨h',hb⟩,hr⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans ?_
  simp [T, two_mul]

private theorem prune (sym : ∀ x y, R x y → R y x) {k : ℕ} (S : Finset V)
    (hne : S.Nonempty) (hd : 2 * k * S.card ≤ (pairs R S).card) :
    ∃ T : Finset V, T.Nonempty ∧ ∀ x ∈ T, k ≤ (T.filter (R x)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, k ≤ (S.filter (R x)).card
    · exact ⟨S,hne,h⟩
    push Not at h
    obtain ⟨x,hx,hk⟩ := h
    have hlt : 2 * k * (S.erase x).card < (pairs R (S.erase x)).card := by
      have hle := hd.trans (pairs_remove R sym (S := S) (x := x))
      rw [← card_erase_add_one hx, Nat.mul_add, mul_one] at hle
      omega
    refine ih _ (erase_ssubset hx) ?_ hlt.le
    by_contra! h0
    simp [h0,pairs] at hlt
end

end UnitLift

namespace UnitLift
open Finset
variable {n : ℕ}

/-- The direction and lower row are recoverable from the endpoints of a move. -/
private theorem identify_move {a : State n} {g h : Dir n} {r s : Row n}
    (hr : g ∉ r) (hs : h ∉ s) (he : flip a g r = flip a h s) :
    g = h ∧ r = s := by
  have gh : g = h := by
    by_contra hn
    have hh := congrArg (fun b : State n => b.2 g) he
    simp [flip,hn] at hh
  subst h
  refine ⟨rfl, ?_⟩
  by_contra hn
  have hi : r ≠ insert g s := fun h => hr (h ▸ mem_insert_self g s)
  have hh := congrArg (fun b : State n => b.1 r (Sum.inl g.1)) he
  simp [flip,hn,hi] at hh

private abbrev Backup := Bool × Bool × Bool × Bool × Bool

private def backup (a : State n) (g : Dir n) (r : Row n) : Backup :=
  (a.1 r (Sum.inl g.1), a.1 r (Sum.inr g.2),
   a.1 (insert g r) (Sum.inl g.1), a.1 (insert g r) (Sum.inr g.2), a.2 g)

/-- Install the five bits which enable a move, leaving the others alone. -/
private def prepare (a : State n) (g : Dir n) (r : Row n) : State n :=
  (fun s i => if (s = r ∨ s = insert g r) ∧ (i = Sum.inl g.1 ∨ i = Sum.inr g.2)
    then decide (s = r) else a.1 s i,
   fun h => if h = g then false else a.2 h)

private theorem prepare_eligible (a : State n) (g : Dir n) (r : Row n) (hr : g ∉ r) :
    Eligible (prepare a g r) g r := by
  have hi : insert g r ≠ r := fun h => hr (h ▸ mem_insert_self g r)
  simp [Eligible, prepare, hi]

private theorem prepare_recover {a b : State n} {g : Dir n} {r : Row n}
    (he : prepare a g r = prepare b g r) (hb : backup a g r = backup b g r) : a = b := by
  simp only [backup, Prod.mk.injEq] at hb
  refine Prod.ext ?_ ?_
  · funext s i
    by_cases hin : (s = r ∨ s = insert g r) ∧ (i = Sum.inl g.1 ∨ i = Sum.inr g.2)
    · rcases hin with ⟨rfl | rfl, rfl | rfl⟩
      · exact hb.1
      · exact hb.2.1
      · exact hb.2.2.1
      · exact hb.2.2.2.1
    simpa only [prepare, if_neg hin] using congrArg (fun b : State n => b.1 s i) he
  · funext h
    by_cases h' : h = g
    · subst h
      exact hb.2.2.2.2
    simpa only [prepare, if_neg h'] using congrArg (fun b : State n => b.2 h) he
end UnitLift

namespace UnitLift
open Finset
section
variable {n : ℕ}
variable {R : State n → State n → Prop} [DecidableRel R]
  (hR : ∀ a b, Step a b → R a b)

include hR in
private theorem encoded (g : Dir n) (v : Row n) (a : State n) :
    let r := v.erase g
    let b := prepare a g r
    (b, flip b g r) ∈ pairs R univ := by
  dsimp only
  exact (mem_pairs R).mpr ⟨mem_univ _, mem_univ _, hR _ _
    ⟨g, v.erase g, notMem_erase _ _, prepare_eligible a g _ (notMem_erase _ _), rfl⟩⟩

private def encode (p : (Dir n × Row n) × State n) :
    ↥(pairs R univ) × Bool × Backup :=
  let g := p.1.1
  let v := p.1.2
  let r := v.erase g
  let a := p.2
  let b := prepare a g r
  (⟨(b, flip b g r), encoded hR g v a⟩, decide (g ∈ v), backup a g r)

private theorem encode_inj : Function.Injective (encode hR) := by
  rintro ⟨⟨g,v⟩,a⟩ ⟨⟨h,w⟩,b⟩ he
  simp only [encode, Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨⟨he,hf⟩,hv,hb⟩ := he
  rw [← he] at hf
  obtain ⟨rfl, hr⟩ := identify_move (notMem_erase _ _) (notMem_erase _ _) hf
  have hw : v = w := by
    ext j
    by_cases hj : j = g
    · subst j; simpa using hv
    simpa [hj] using
      (show j ∈ v.erase g ↔ j ∈ w.erase g from hr ▸ Iff.rfl)
  subst w
  rw [prepare_recover he hb]

include hR in
private theorem grid_density : (2 ^ (n*n) * (n*n)) * Fintype.card (State n) ≤
    (pairs R univ).card * 64 := by
  have h := Fintype.card_le_of_injective _ (encode_inj hR)
  rw [Fintype.card_prod (Dir n × Row n) (State n), Fintype.card_prod (Dir n) (Row n),
    Fintype.card_prod ↥(pairs R univ) (Bool × Backup), Fintype.card_coe] at h
  have hD : Fintype.card (Dir n) = n*n := by simp [Dir]
  have hW : Fintype.card (Row n) = 2 ^ (n*n) := by
    change Fintype.card (Finset (Dir n)) = _
    rw [Fintype.card_finset,hD]
  have hB : Fintype.card (Bool × Backup) = 64 := by
    norm_num [Backup, Fintype.card_prod, Fintype.card_bool]
  rwa [hD, hW, hB, mul_comm (n*n)] at h

end
end UnitLift

namespace UnitLift
open Finset

/-- Uniform bounds independent of where the states will be embedded. -/
theorem dense_grid (ε : ℝ) (hε : 0 < ε) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      ∀ (K : Type) (κ : State n → K) (f : State n → ℂ), Function.Injective f →
      (∀ a b, Step a b → κ a = κ b ∧ dist (f a) (f b) = 1) →
      ∃ S : Finset (State n), S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, κ a = κ b) ∧
        ((S.image f).card : ℝ) ≤ Real.exp (ε * k) ∧
        ∀ p ∈ S.image f, k ≤ ((S.image f).filter fun q => dist p q = 1).card := by
  classical
  obtain ⟨n, k, hn, hk, hraw, he⟩ := choose_grid hε
  refine ⟨n,k,hn,hk,?_⟩
  intro K κ f hf hstep
  let R := fun a b : State n => κ a = κ b ∧ dist (f a) (f b) = 1
  have hs : ∀ a b, R a b → R b a := by
    intro a b hab
    exact ⟨hab.1.symm, (dist_comm _ _).trans hab.2⟩
  have hd : 2 * k * (univ : Finset (State n)).card ≤ (pairs R univ).card := by
    have hr := grid_density (R := R) hstep
    rw [← hraw] at hr
    rw [card_univ]
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℕ) < 64)
    calc
      _ = 128 * k * Fintype.card (State n) := by ring
      _ ≤ _ := hr
  obtain ⟨T,⟨w,hw⟩, hT⟩ := prune R hs univ univ_nonempty hd
  let S := T.filter (fun a => κ a = κ w)
  refine ⟨S,⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩,?_,?_,?_⟩
  · intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  · rw [card_image_of_injective _ hf]
    exact le_trans (by exact_mod_cast card_le_univ S) he
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨hat,haw⟩ := mem_filter.mp ha
    refine (hT a hat).trans ?_
    rw [← card_image_of_injective _ hf]
    apply card_le_card
    intro q hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨hbt,hr⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mpr
      ⟨hbt,hr.1.symm.trans haw⟩),hr.2⟩

end UnitLift

namespace UnitLift
open Filter Finset
open scoped ComplexConjugate

/-- A single finite construction can omit any prescribed finite list of triangle shapes.
The size and degree bounds are uniform in the list. -/
theorem building_blocks (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ bad : Finset ℂ,
      ∃ P : Finset ℂ, UnitPower.Good P k ∧ (P.card : ℝ) ≤ Real.exp (ε * k) ∧
        (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → (b-a)/(c-a) ∉ bad) := by
  classical
  obtain ⟨n,k,_,hk,hgrid⟩ := dense_grid ε hε
  refine ⟨k,hk,?_⟩
  intro bad
  obtain ⟨z,hz,hin,hp,hbad⟩ := choose_coords n bad
  obtain ⟨e,he,hs,heinj,heblock⟩ := choose_scale hz hp hin
  obtain ⟨t,hf,hratio,harea⟩ :=
    choose_scene z e he hs heinj bad (fun _ _ => val_injective hz)
  let f := scene z (e : ℂ) ((t : ℂ) * Complex.I)
  obtain ⟨S,hS,hinv,hsize,hdeg⟩ := hgrid _ invData f hf
      (fun _ _ h => ⟨step_invData h,step_dist hp he hs h⟩)
  refine ⟨S.image f,⟨hS.image f,?_,hdeg⟩,hsize,?_⟩
  · intro A ha B hb C hc ab ac bc hcol
    obtain ⟨a,hAa,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hBb,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hCc,rfl⟩ := mem_image.mp hc
    exact heblock b c a (hinv b hBb a hAa) (hinv c hCc a hAa)
      (ne_of_apply_ne f bc) (ne_of_apply_ne f ab.symm) (ne_of_apply_ne f ac.symm)
      (harea b c a (UnitPower.area_of_collinear hcol))
  · intro A ha B hb C hc ab ac bc hβ
    obtain ⟨a,hAa,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hBb,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hCc,rfl⟩ := mem_image.mp hc
    obtain ⟨i,j,_,u,v,hw⟩ := wedge_witness (hinv b hBb a hAa) (hinv c hCc a hAa)
      (ne_of_apply_ne f bc) (ne_of_apply_ne f ab.symm) (ne_of_apply_ne f ac.symm)
    exact wedge_avoid (hbad _ hβ) hw
      (hratio b c a _ hβ (div_mul_cancel₀ _ (sub_ne_zero.mpr ac.symm)).symm)

theorem subexponential :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ UnitPower.NoThreeCollinear P ∧
        UnitPower.UnitMinDegreeGE P k ∧ (P.card : ℝ) ≤ Real.exp (ε * k) :=
  UnitPower.amplify building_blocks

end UnitLift

theorem OMA.solution : type_of% @OMA.S_mo_428798.main := by
  exact UnitLift.subexponential
