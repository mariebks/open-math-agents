import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Small exact certificates using sorted triples

Each leaf proves either that there is insufficient volume for distinct
triples, or that their total half-surface is large enough. A branch asks
whether one triple occurs. The shortest-side condition rules out triples
incompatible with an included box. No enumeration of placements is used.
-/
namespace CuboidDoubling.Tiny
open Finset

abbrev Dim := ℕ × ℕ × ℕ

def vol (p : Dim) := p.1*p.2.1*p.2.2

def cost3 (p : Dim) := p.1*p.2.1 + p.1*p.2.2 + p.2.1*p.2.2

def valid (n : ℕ) (p : Dim) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ n

instance (n : ℕ) (p : Dim) : Decidable (valid n p) := by
  unfold valid
  infer_instance


def pool (n : ℕ) : Finset Dim :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (valid n)

theorem mem_pool {n : ℕ} {p : Dim} (h : valid n p) : p ∈ pool n := by
  refine mem_filter.mpr ⟨?_,h⟩
  simp only [mem_product,mem_Icc]
  unfold valid at h
  omega

def error (a b : ℕ) (p : Dim) := a*vol p+b - 24*cost3 p

inductive ProofTree where
  | line (a b : ℕ)
  | capacity (m : ℕ)
  | branch (p : Dim) (skipIt useIt : ProofTree)

open ProofTree

def test (n : ℕ) : ProofTree → Finset Dim → ℕ → ℕ → ℕ → Bool
  | .line a b, U, k, v, s =>
      decide (24*s + (∑ p ∈ U, error a b p) ≤ a*v + k*b + 23)
  | .capacity m, U, k, v, _ =>
      decide (v + (∑ p ∈ U, (m-vol p)) < k*m)
  | .branch p l r, U, k, v, s =>
      test n l (U.erase p) k v s &&
      test n r ((U.erase p).filter fun q => p.1+q.1 ≤ n)
        (k-1) (v-vol p) (s-cost3 p)

theorem capacity_bound (m : ℕ) {U T : Finset Dim} (ht : T ⊆ U) :
    T.card*m ≤ (∑ p ∈ T, vol p) + (∑ p ∈ U, (m-vol p)) := by
  have h : (∑ _p ∈ T, m) ≤ ∑ p ∈ T, (vol p + (m-vol p)) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h
  exact h.trans (Nat.add_le_add (le_refl _) (sum_le_sum_of_subset ht))

theorem price_bound (a b : ℕ) {U T : Finset Dim} (ht : T ⊆ U) :
    a*(∑ p ∈ T, vol p) + T.card*b ≤ 24*(∑ p ∈ T, cost3 p) + (∑ p ∈ U, error a b p) := by
  have h : (∑ p ∈ T, (a*vol p+b)) ≤ ∑ p ∈ T, (24*cost3 p + error a b p) := by
    apply sum_le_sum
    intro p _
    unfold error
    omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.add_le_add (le_refl _) (sum_le_sum_of_subset ht))

theorem sound {n : ℕ} (tree : ProofTree) {U T : Finset Dim} {k v s : ℕ}
    (ok : test n tree U k v s = true) (ht : T ⊆ U)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1+q.1 ≤ n)
    (hk : T.card = k) (hv : (∑ p ∈ T, vol p) = v) :
    s ≤ ∑ p ∈ T, cost3 p := by
  induction tree generalizing U T k v s with
  | line a b =>
    simp only [test,decide_eq_true_eq] at ok
    have h := price_bound a b ht
    rw [hk,hv] at h
    omega
  | capacity m =>
    simp only [test,decide_eq_true_eq] at ok
    have h := capacity_bound m ht
    rw [hk,hv] at h
    omega
  | branch p l r il ir =>
    rw [test,Bool.and_eq_true] at ok
    by_cases hp : p ∈ T
    · have hs : T.erase p ⊆ (U.erase p).filter (fun q => p.1+q.1 ≤ n) := by
        intro q hq
        obtain ⟨hne,h⟩ := mem_erase.mp hq
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,ht h⟩,hsep p hp q h (Ne.symm hne)⟩
      have hc : (T.erase p).card = k-1 := by rw [card_erase_of_mem hp,hk]
      have hvol : (∑ q ∈ T.erase p, vol q) = v-vol p := by
        have := sum_erase_add T vol hp
        omega
      have g := ir ok.2 hs (fun x hx y hy => hsep x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy)) hc hvol
      have := sum_erase_add T cost3 hp
      omega
    · apply il ok.1 _ hsep hk hv
      intro q h
      exact mem_erase.mpr ⟨fun he => hp (he ▸ h),ht h⟩

def four7 := branch (4,4,4)
    (branch (3,4,4) (branch (3,3,4)
      (branch (3,3,3) (line 20 136) (line 32 72)) (line 31 80)) (capacity 6))
    (capacity 6)

def four8 := branch (4,4,4)
    (branch (2,2,2) (branch (3,4,4) (line 17 180) (capacity 6)) (line 20 144))
    (capacity 6)

def four9 := branch (2,2,2) (line 14 234) (line 19 160)

def five9 := branch (5,5,5)
    (branch (4,5,5)
      (branch (4,4,5)
        (branch (4,4,4)
          (branch (3,5,5) (line 16 184)
            (branch (2,5,5) (branch (2,4,5)
              (branch (2,4,4) (line 20 144) (capacity 6)) (capacity 6)) (capacity 6)))
          (line 30 96))
        (line 30 96)) (capacity 6)) (capacity 6)

theorem impossible {T : Finset Dim} (h : ∀ p ∈ T, valid 3 p)
    (hk : 7 ≤ T.card) : 27 < ∑ p ∈ T, vol p := by
  have ht : T ⊆ pool 3 := fun _ hp => mem_pool (h _ hp)
  have hh := capacity_bound 8 ht
  have he : (∑ p ∈ pool 3, (8-vol p)) ≤ 24 := by decide +kernel
  omega

set_option maxHeartbeats 1800000 in
theorem certificate {n k s : ℕ} (h : (n=4 ∧ k=7 ∧ s=85) ∨ (n=4 ∧ k=8 ∧ s=90) ∨
      (n=4 ∧ k=9 ∧ s=97) ∨ (n=5 ∧ k=9 ∧ s=135)) :
    ∃ tree, test n tree (pool n) k (n*n*n) s = true := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨four7,by decide +kernel⟩
  · exact ⟨four8,by decide +kernel⟩
  · exact ⟨four9,by decide +kernel⟩
  · exact ⟨five9,by decide +kernel⟩

end CuboidDoubling.Tiny

#print axioms CuboidDoubling.Tiny.capacity_bound
#print axioms CuboidDoubling.Tiny.price_bound
#print axioms CuboidDoubling.Tiny.sound
#print axioms CuboidDoubling.Tiny.impossible
#print axioms CuboidDoubling.Tiny.certificate
