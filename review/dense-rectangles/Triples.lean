import RectangleDoubling
import Mathlib.Algebra.BigOperators.Intervals

/-! Positive compositions into three parts, grouped by cyclic rotation. -/

open Finset

namespace RectangleDoubling.Dense

abbrev Triple := ℕ × ℕ × ℕ

def rot (u : Triple) : Triple := (u.2.1, u.2.2, u.1)

def Good (d : ℕ) (u : Triple) : Prop :=
  0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ u.1 + u.2.1 + u.2.2 = d + 1

def orbit (u : Triple) : Finset Triple := {u, rot u, rot (rot u)}

@[simp] theorem rot_three (u : Triple) : rot (rot (rot u)) = u := rfl

theorem good_rot {d : ℕ} (u : Triple) (h : Good d u) : Good d (rot u) := by
  simp only [Good, rot] at h ⊢
  omega

theorem mem_orbit {u v : Triple} :
    v ∈ orbit u ↔ v = u ∨ v = rot u ∨ v = rot (rot u) := by
  simp only [orbit, mem_insert, mem_singleton]

@[simp] theorem orbit_rot (u : Triple) : orbit (rot u) = orbit u := by
  ext v
  simp only [mem_orbit, rot_three]
  tauto

theorem orbit_eq_of_mem {u v : Triple} (hv : v ∈ orbit u) : orbit v = orbit u := by
  rcases mem_orbit.mp hv with rfl | rfl | rfl <;> simp

theorem good_of_mem_orbit {d : ℕ} {u v : Triple} (h : Good d u)
    (hv : v ∈ orbit u) : Good d v := by
  rcases mem_orbit.mp hv with rfl | rfl | rfl
  · exact h
  · exact good_rot _ h
  · exact good_rot _ (good_rot _ h)

theorem card_orbit_iff (u : Triple) : (orbit u).card = 3 ↔ u ≠ rot u := by
  unfold orbit
  rw [card_triple_eq_three_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · intro he
    exact h (congrArg rot he).symm
  · intro he
    exact h (congrArg (fun v => rot (rot v)) he)

theorem disjoint_orbit_of_notMem {u v : Triple} (hv : v ∉ orbit u) :
    Disjoint (orbit u) (orbit v) := by
  apply disjoint_left.mpr
  intro w hu hw
  have he := (orbit_eq_of_mem hu).symm.trans (orbit_eq_of_mem hw)
  exact hv (he.symm ▸ (mem_orbit.mpr (Or.inl rfl) : v ∈ orbit v))

/-- Cut a segment of length `d + 1` after positions `j + 1` and `i + 1`,
where `j < i < d`. Each second cut gives a disjoint row of `i` triples. -/
private theorem count_triples (d : ℕ) :
    ∃ s : Finset Triple, (∀ u ∈ s, Good d u) ∧ s.card * 2 = d * (d - 1) := by
  let row : ℕ → Finset Triple :=
    fun i => (range i).image (fun j => (j + 1, i - j, d - i))
  have hrow (i : ℕ) : (row i).card = i := by
    dsimp only [row]
    rw [card_image_of_injective, card_range]
    intro a b he
    exact Nat.succ.inj (congrArg Prod.fst he)
  have hdis : (range d : Set ℕ).PairwiseDisjoint row := by
    intro i hi k hk hne
    have hi' := mem_range.mp hi
    have hk' := mem_range.mp hk
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨l, _, he⟩ := mem_image.mp hv
    have he' : d - k = d - i := congrArg (fun v : Triple => v.2.2) he
    omega
  refine ⟨(range d).biUnion row, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hui
    simp only [mem_range, Good] at hi hj ⊢
    omega
  · rw [card_biUnion hdis]
    simp only [hrow]
    exact sum_range_id_mul_two d

/-- Removing one orbit costs at most three candidates, even if the set of
candidates is not closed under rotation. -/
private theorem select_aux (K : ℕ) (s : Finset Triple)
    (hs : ∀ u ∈ s, (orbit u).card = 3) (hc : 3 * K ≤ s.card) :
    ∃ f : Fin K → Triple, (∀ i, f i ∈ s) ∧
      (∀ i j, i ≠ j → Disjoint (orbit (f i)) (orbit (f j))) := by
  induction K generalizing s with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ K ih =>
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < s.card by omega)
    have hcard := hs u hu
    have hrem : 3 * K ≤ (s \ orbit u).card := by
      have := le_card_sdiff (orbit u) s
      omega
    obtain ⟨f, hf, hd⟩ := ih (s \ orbit u)
      (fun v hv => hs v (mem_sdiff.mp hv).1) hrem
    have huf (i : Fin K) : Disjoint (orbit u) (orbit (f i)) :=
      disjoint_orbit_of_notMem (mem_sdiff.mp (hf i)).2
    refine ⟨fun i => Fin.cases (motive := fun _ => Triple) u f i, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hu
      | succ i => exact (mem_sdiff.mp (hf i)).1
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact fun h => (h rfl).elim
        | succ j => exact fun _ => huf j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact fun _ => (huf i).symm
        | succ j => exact fun h => hd i j (fun he => h (congrArg Fin.succ he))

/-- Choose disjoint full cyclic orbits. At most one composition is constant. -/
theorem select (d K : ℕ) (h : 6*K + 2 ≤ d*(d-1)) :
    ∃ f : Fin K → Triple, (∀ i, Good d (f i) ∧ (orbit (f i)).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (orbit (f i)) (orbit (f j))) := by
  obtain ⟨s, hs, hc⟩ := count_triples d
  let a := (d + 1) / 3
  let t := s \ {(a, a, a)}
  have ht : 3 * K ≤ t.card := by
    have := le_card_sdiff {(a, a, a)} s
    rw [card_singleton] at this
    dsimp only [t]
    omega
  have hfull : ∀ u ∈ t, (orbit u).card = 3 := by
    rintro ⟨x, y, z⟩ hu
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hu
    have hg := hs _ hx
    apply (card_orbit_iff _).mpr
    intro he
    apply hn
    simp only [mem_singleton, a, Good, rot, Prod.mk.injEq] at hg he ⊢
    omega
  obtain ⟨f, hf, hd⟩ := select_aux K t hfull ht
  exact ⟨f, fun i => ⟨hs _ (mem_sdiff.mp (hf i)).1, hfull _ (hf i)⟩, hd⟩

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.select
