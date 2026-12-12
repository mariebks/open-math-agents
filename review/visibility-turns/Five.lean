import Crossing
import Mathlib.Data.Nat.Find

namespace VisibilityTurns

def primitive (p q : Point) : Prop := Int.gcd (q-p).1 (q-p).2 = 1

theorem primitive_rev {p q : Point} (h : primitive p q) : primitive q p := by
  unfold primitive at *
  rw [← neg_sub q p]
  change Nat.gcd ((-(q-p)).1).natAbs ((-(q-p)).2).natAbs = 1
  rw [Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.natAbs_neg]
  exact h

theorem joint_rev {p q r : Point} {c : ℤ} (h : joint c p q r) : joint (-c) r q p := by
  rcases h with h|h
  · left
    rw [← h]
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  · right
    rw [← neg_sub r q, ← neg_sub q p,h]

theorem near_code {p u : Point} (hp : hidden p) (hd : 0 < det p u) (he : det p u ≤ 5) :
    (common 3 p ∧ det p u = 3) ∨ (common 5 p ∧ det p u = 5) := by
  rcases short_code hp hd (by omega) with h|h|h
  · exact Or.inl ⟨h.1, by omega⟩
  · exact Or.inr ⟨h.1, by omega⟩
  · omega

theorem five_block {p q r s t u : Point} {c : ℤ}
    (hc : c = 1 ∨ c = -1)
    (hp : hidden p) (hq : hidden q) (hs : hidden s) (ht : hidden t)
    (hl : joint c p q r) (hm : joint c q r s) (hr : joint c r s t)
    (h₁ : primitive p q) (h₂ : primitive q r) (h₄ : primitive s t)
    (ha : 1 ≤ det p u - det q u ∧ det p u - det q u ≤ 5)
    (hb : 0 < det q u ∧ det q u ≤ 5)
    (hz : det r u = 0)
    (hd : -5 ≤ det s u ∧ det s u < 0)
    (he : 1 ≤ det s u - det t u ∧ det s u - det t u ≤ 5) : False := by
  have hx := near_code hq hb.1 hb.2
  have hy := near_code (u := -u) hs (by rw [det_neg]; omega) (by rw [det_neg]; omega)
  rw [det_neg] at hy
  rcases hx with ⟨hx,a⟩|⟨hx,a⟩ <;> rcases hy with ⟨hy,b⟩|⟨hy,b⟩
  · exact separated hc hm h₂ (.inl rfl) hx hy
  · exact no_crossing_three_five hc hp ht hl hm hr (by omega) (by omega)
      a hz (by omega) hx hy h₁ h₄
  · exact no_crossing_three_five (u:=-u) (c:=-c) (by omega) ht hp
      (joint_rev hr) (joint_rev hm) (joint_rev hl)
      (by rw [det_neg]; omega) (by rw [det_neg]; omega)
      (by rw [det_neg]; omega) (by rw [det_neg]; omega) (by rw [det_neg]; omega)
      hy hx (primitive_rev h₄) (primitive_rev h₁)
  · exact separated hc hm h₂ (.inr rfl) hx hy

/-- The first and last steps may be taken on the retained edges.
All steps in between may drop by up to five. -/
structure Chain (p : ℕ → Point) (u : Point) (n : ℕ) (c : ℤ) : Prop where
  orient : c = 1 ∨ c = -1
  hide : ∀ j ≤ n, hidden (p j)
  steps : ∀ j < n, primitive (p j) (p (j+1))
  turns : ∀ j, j+2 ≤ n → joint c (p j) (p (j+1)) (p (j+2))
  drop : ∀ j < n, 1 ≤ det (p j) u - det (p (j+1)) u ∧
      det (p j) u - det (p (j+1)) u ≤ 5
  ends : ∀ j < n, j = 0 ∨ j + 1 = n → det (p j) u - det (p (j+1)) u ≤ 2

theorem transfer_five {p : ℕ → Point} {u : Point} {n : ℕ} {c : ℤ}
    (C : Chain p u n c) (h₀ : 0 < det (p 0) u) : 0 ≤ det (p n) u := by
  classical
  by_contra! hn
  let L (j : ℕ) := det (p j) u
  have ex : ∃ j, L j < 0 := ⟨n,hn⟩
  have hm := Nat.find_min' ex (show L n < 0 from hn)
  have hneg := Nat.find_spec ex
  have before : ∀ j < Nat.find ex, 0 ≤ L j := fun j h => le_of_not_gt (Nat.find_min ex h)
  have up : 0 < L 0 := h₀
  have down : L (Nat.find ex) ≤ -3 := by
    have h := large_det (u:=-u) (C.hide _ hm) (by rw [det_neg]; exact neg_pos.mpr hneg)
    rw [det_neg] at h
    change det (p (Nat.find ex)) u ≤ -3
    omega
  have step (j : ℕ) (hj : j < n) : 1 ≤ L j - L (j+1) ∧ L j - L (j+1) ≤ 5 :=
    C.drop j hj
  have ends (j : ℕ) (hj : j < n) (he : j = 0 ∨ j+1 = n) :
      L j - L (j+1) ≤ 2 := C.ends j hj he
  have small (j : ℕ) (hj : j ≤ n) (hp : 0 < L j) : 3 ≤ L j :=
    large_det (C.hide j hj) hp
  generalize Nat.find ex = m at hm hneg before down
  cases m with
  | zero => omega
  | succ k =>
    have hk := before k (by omega)
    have hstep := step k (by omega)
    have zero : L k = 0 := by
      by_contra hh
      have := small k (by omega) (by omega)
      omega
    have hk' : k + 1 < n := by
      by_contra hh
      have := ends k (by omega) (Or.inr (by omega))
      omega
    cases k with
    | zero => omega
    | succ j =>
      have hprev := step j (by omega)
      have leg := small j (by omega) (by omega)
      cases j with
      | zero =>
        have := ends 0 (by omega) (Or.inl rfl)
        omega
      | succ i =>
        exact five_block (u:=u) C.orient (C.hide i (by omega)) (C.hide (i+1) (by omega))
          (C.hide (i+3) (by omega)) (C.hide (i+4) (by omega))
          (C.turns i (by omega)) (C.turns (i+1) (by omega)) (C.turns (i+2) (by omega))
          (C.steps i (by omega)) (C.steps (i+1) (by omega)) (C.steps (i+3) (by omega))
          (step i (by omega)) (show 0 < L (i+1) ∧ L (i+1) ≤ 5 by omega)
          zero (show -5 ≤ L (i+1+1+1) ∧ L (i+1+1+1) < 0 by omega)
          (step (i+3) (by omega))

end VisibilityTurns

#print axioms VisibilityTurns.primitive
#print axioms VisibilityTurns.primitive_rev
#print axioms VisibilityTurns.joint_rev
#print axioms VisibilityTurns.near_code
#print axioms VisibilityTurns.five_block
#print axioms VisibilityTurns.Chain
#print axioms VisibilityTurns.transfer_five
