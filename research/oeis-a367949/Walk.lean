import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_oeis_a367949

/-- Sum of the distinct prime factors. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- Greedy next term: least unused positive k with sopf(last + k) a perfect square.
The list holds the terms so far, most recent first. -/
noncomputable def nxt (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ IsSquare (sopf (l.headI + k))}

/-- Terms so far, most recent first; starts with a(1) = 1. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nxt (build n) :: build n

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).headI

end OMA.S_oeis_a367949

namespace Mirror
open OMA.S_oeis_a367949 Finset

theorem sum_prime {p : ℕ} (hp : p.Prime) : sopf p = p := by
  simp [sopf, hp.primeFactors]

theorem sum_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sopf (p^e) = p := by
  simp [sopf, Nat.primeFactors_pow p he.ne', hp.primeFactors]

theorem sum_coprime {u v : ℕ} (hc : u.Coprime v) :
    sopf (u*v) = sopf u + sopf v := by
  unfold sopf
  rw [hc.primeFactors_mul, sum_union hc.disjoint_primeFactors]


noncomputable def v (i : ℕ) := (build i).headI

theorem v_eq (i : ℕ) : a (i+1) = v i := by simp [a,v]

theorem history (i y : ℕ) : y ∈ build i ↔ ∃ j ≤ i, v j = y := by
  induction i with
  | zero => simp [build, v, eq_comm]
  | succ i ih =>
    rw [build, List.mem_cons, ih]
    change y = v (i+1) ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨j,h,e⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases eq_or_lt_of_le h with rfl|h'
      · exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩


theorem sums_unbounded (B : ℕ) : ∃ t : ℕ, B < t ∧ IsSquare (sopf t) := by
  have h7 : Nat.Prime 7 := by decide
  have hcop : Nat.Coprime 7 2 := by decide
  refine ⟨7*2^(B+1), ?_, ?_⟩
  · have := Nat.lt_two_pow_self (n := B+1)
    omega
  · rw [sum_coprime (hcop.pow_right _),sum_prime h7,sum_prime_power Nat.prime_two (by omega)]
    exact ⟨3, rfl⟩

theorem step (i : ℕ) : 0 < v (i+1) ∧ v (i+1) ∉ build i ∧
    IsSquare (sopf (v i + v (i+1))) := by
  obtain ⟨s,hs,h⟩ := sums_unbounded ((build i).sum + v i)
  have he : {u : ℕ | 0 < u ∧ u ∉ build i ∧ IsSquare (sopf (v i + u))}.Nonempty := by
    refine ⟨s-v i,by omega,fun hn => ?_,?_⟩
    · have := List.le_sum_of_mem hn
      omega
    · rwa [Nat.add_sub_of_le (by omega : v i ≤ s)]
  exact Nat.sInf_mem he

theorem v_pos (i : ℕ) : 0 < v i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact (step i).1

theorem v_injective : Function.Injective v := by
  have ne {i j : ℕ} (h : i < j) (e : v i = v j) : False := by
    cases j with
    | zero => omega
    | succ j =>
      exact (step j).2.1 ((history j _).mpr ⟨i, by omega, e⟩)
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (ne h' h).elim
  · exact h'
  · exact (ne h' h.symm).elim


def Vis (x : ℕ) : Prop := ∃ i, v i = x

noncomputable def seen (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter Vis

theorem mem_seen {x B : ℕ} : x ∈ seen B ↔ x ≤ B ∧ Vis x := by
  classical
  simp [seen, Nat.lt_succ_iff]

theorem one_seen : Vis 1 := ⟨0,rfl⟩

theorem vis_pos {x : ℕ} (h : Vis x) : 0 < x := by
  obtain ⟨i,rfl⟩ := h
  exact v_pos i

theorem greedy {i y : ℕ} (hy : 0 < y) (hn : ¬Vis y)
    (hs : IsSquare (sopf (v i + y))) : v (i+1) ≤ y :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ build i ∧ IsSquare (sopf (v i + u))})
    ⟨hy,fun h => hn (let ⟨j,_,e⟩ := (history i _).mp h; ⟨j,e⟩),hs⟩

noncomputable def prev (y : ℕ) : ℕ := by
  classical
  exact if h : Vis y then v (h.choose-1) else 0

theorem prev_succ (i : ℕ) : prev (v (i+1)) = v i := by
  have h : Vis (v (i+1)) := ⟨_,rfl⟩
  unfold prev
  rw [dif_pos h, v_injective h.choose_spec,Nat.add_sub_cancel]

noncomputable def exceptions (B : ℕ) : Finset ℕ := (seen B).image prev

theorem exception_card (B : ℕ) : (exceptions B).card ≤ (seen B).card := card_image_le

theorem reflect {x y B : ℕ} (hx : Vis x) (hy : 0 < y) (hn : ¬Vis y) (hb : y ≤ B)
    (hs : IsSquare (sopf (x+y))) : x ∈ exceptions B := by
  obtain ⟨i,rfl⟩ := hx
  exact mem_image.mpr ⟨v (i+1),mem_seen.mpr ⟨(greedy hy hn hs).trans hb,i+1,rfl⟩,prev_succ i⟩

theorem first_missing {m : ℕ} (hm : 0 < m) (hn : ¬Vis m) :
    ∃ B, ∀ s > B, IsSquare (sopf s) → 0 < s-m ∧ ¬Vis (s-m) := by
  refine ⟨m+(exceptions m).sup id,?_⟩
  intro s hs h
  refine ⟨by omega, fun hx => ?_⟩
  have ex := reflect hx hm hn le_rfl (by rwa [Nat.sub_add_cancel (by omega : m ≤ s)])
  have hh : s-m ≤ (exceptions m).sup id := le_sup (f := id) ex
  omega

theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < v i := by
  induction B with
  | zero => exact ⟨0,fun i _ => by have := v_pos i; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j, v j = B+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro i hi
      have hi' := hN i (by omega)
      have hn : v i ≠ v j := fun he => (show i ≠ j by omega) (v_injective he)
      omega
    · push Not at h
      exact ⟨N,fun i hi => by have := hN i hi; have := h i; omega⟩

theorem exit_point {H : ℕ} (hh : 1 ≤ H) :
    ∃ x ≤ H, ∀ t, x < t → t ≤ x+H → IsSquare (sopf t) → Vis (t-x) := by
  obtain ⟨N,hN⟩ := escapes H
  have ex : ∃ i, H < v i := ⟨N,hN N le_rfl⟩
  have pn : 0 < Nat.find ex := by
    have h := Nat.find_spec ex
    by_contra! hz
    rw [show Nat.find ex = 0 by omega,show v 0 = 1 from rfl] at h
    omega
  let i := Nat.find ex - 1
  have hi : i+1 = Nat.find ex := by unfold i; omega
  have he : H < v (i+1) := hi.symm ▸ Nat.find_spec ex
  refine ⟨v i,le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by omega)),?_⟩
  intro t ht hl hs
  by_contra hn
  have := greedy (i := i) (by omega : 0 < t-v i) hn
    (by rwa [Nat.add_sub_of_le ht.le])
  omega

theorem bijective (h : ∀ m : ℕ, 0 < m → Vis m) : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · exact False.elim (Nat.not_succ_le_zero 0 hi)
    · rw [v_eq]
      exact v_pos i
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [v_eq,v_eq] at he
    rw [v_injective he]
  · intro m hm
    obtain ⟨i,rfl⟩ := h m hm
    exact ⟨i+1,show 1 ≤ i+1 by omega,v_eq i⟩

end Mirror

#print axioms Mirror.first_missing
#print axioms Mirror.exception_card
#print axioms Mirror.exit_point
#print axioms Mirror.bijective
