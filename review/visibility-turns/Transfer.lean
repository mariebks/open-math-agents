import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic

namespace VisibilityTurns

abbrev Point := ℤ × ℤ

def det (p q : Point) : ℤ := p.1 * q.2 - p.2 * q.1

/-- A common odd divisor certifies that a point is invisible. -/
def hidden (p : Point) : Prop :=
  ∃ g : ℤ, 3 ≤ g ∧ Odd g ∧ g ∣ p.1 ∧ g ∣ p.2

def turn (p q r : Point) : Prop :=
  det (q-p) (r-q) = 1 ∨ (q-p = r-q ∧ Int.gcd (q-p).1 (q-p).2 = 1)

theorem small_det {p u : Point} (hp : hidden p)
    (hd : 0 < det p u) (hle : det p u ≤ 4) :
    (3 : ℤ) ∣ p.1 ∧ (3 : ℤ) ∣ p.2 := by
  obtain ⟨g,hg,⟨k,hk⟩,h₁,h₂⟩ := hp
  have dvd : g ∣ det p u :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_left h₁) (Int.dvd_mul_of_dvd_left h₂)
  have := Int.le_of_dvd hd dvd
  have : g = 3 := by omega
  exact this ▸ And.intro h₁ h₂

theorem skip_three {p q r : Point} (ht : turn p q r)
    (hp : (3 : ℤ) ∣ p.1 ∧ (3 : ℤ) ∣ p.2)
    (hr : (3 : ℤ) ∣ r.1 ∧ (3 : ℤ) ∣ r.2) : False := by
  have d₁ : (3 : ℤ) ∣ (r-p).1 := Int.dvd_sub hr.1 hp.1
  have d₂ : (3 : ℤ) ∣ (r-p).2 := Int.dvd_sub hr.2 hp.2
  rcases ht with h|⟨h,hg⟩
  · have de : det (q-p) (r-p) = det (q-p) (r-q) := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    have hd : (3 : ℤ) ∣ det (q-p) (r-p) :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_right d₂) (Int.dvd_mul_of_dvd_right d₁)
    rw [de,h] at hd
    omega
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂ d₁ d₂
    have a : (3 : ℤ) ∣ (q-p).1 := by change (3 : ℤ) ∣ q.1-p.1; omega
    have b : (3 : ℤ) ∣ (q-p).2 := by change (3 : ℤ) ∣ q.2-p.2; omega
    have hd : (3 : ℕ) ∣ Int.gcd (q-p).1 (q-p).2 := Int.dvd_gcd a b
    omega

theorem large_det {p u : Point} (hp : hidden p) (hd : 0 < det p u) :
    3 ≤ det p u := by
  obtain ⟨g,hg,_,h₁,h₂⟩ := hp
  exact hg.trans (Int.le_of_dvd hd
    (Int.dvd_sub (Int.dvd_mul_of_dvd_left h₁) (Int.dvd_mul_of_dvd_left h₂)))

theorem det_neg (p u : Point) : det p (-u) = -det p u := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]
  ring

/-- No ray crossing in a smooth chain when each transverse increment
is at most four. The endpoints on either side of the ray would both
be multiples of three if the chain passed exactly through the ray. -/
theorem transfer (p : ℕ → Point) (u : Point) (n : ℕ)
    (hp : ∀ j ≤ n, hidden (p j))
    (hs : ∀ j < n, 1 ≤ det (p j) u - det (p (j+1)) u ∧
      det (p j) u - det (p (j+1)) u ≤ 4)
    (ht : ∀ j, j+2 ≤ n → turn (p j) (p (j+1)) (p (j+2)))
    (h₀ : 0 < det (p 0) u) : 0 ≤ det (p n) u := by
  induction n with
  | zero => exact h₀.le
  | succ n ih =>
    have hn := ih (fun j h => hp j (by omega)) (fun j h => hs j (by omega))
      (fun j h => ht j (by omega))
    by_contra! h
    have hr : 0 < det (p (n+1)) (-u) := by rw [det_neg]; omega
    have hb := large_det (hp (n+1) le_rfl) hr
    rw [det_neg] at hb
    have hn' := hs n (by omega)
    have hz : det (p n) u = 0 := by
      by_contra he
      have ha := large_det (hp n (by omega)) (show 0 < det (p n) u by omega)
      omega
    cases n with
    | zero => omega
    | succ j =>
      have hj := hs j (by omega)
      have upper : det (p (j + 1 + 1)) (-u) ≤ 4 := by rw [det_neg]; omega
      exact skip_three (ht j le_rfl)
        (small_det (hp j (by omega)) (show 0 < det (p j) u by omega) (by omega))
        (small_det (hp (j+2) le_rfl) hr upper)

end VisibilityTurns

#print axioms VisibilityTurns.det
#print axioms VisibilityTurns.hidden
#print axioms VisibilityTurns.turn
#print axioms VisibilityTurns.small_det
#print axioms VisibilityTurns.skip_three
#print axioms VisibilityTurns.large_det
#print axioms VisibilityTurns.det_neg
#print axioms VisibilityTurns.transfer
