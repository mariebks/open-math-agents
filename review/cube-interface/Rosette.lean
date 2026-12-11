import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Cyclic interval labels

The labels below are purely combinatorial.  A start in `Fin N` and a length
in `1, ..., N-1` determine the corresponding nonempty proper cyclic interval.
-/
namespace CubeRosette
open Finset

def length {N : ℕ} (l : Fin (N-1)) : ℕ := l.val+1

private def bound {N : ℕ} [NeZero N] (hN : 2 ≤ N) (l : Fin (N-1)) : Fin N :=
  ⟨length l,by unfold length; omega⟩

private def last {N : ℕ} [NeZero N] (hN : 2 ≤ N) (l : Fin (N-1)) : Fin N :=
  ⟨l.val,by omega⟩

/-- The `length l` consecutive residues beginning at `s`. -/
def cyclicInterval {N : ℕ} [NeZero N] (hN : 2 ≤ N) (s : Fin N) (l : Fin (N-1)) :
    Finset (Fin N) :=
  (Iio (bound hN l)).image (fun i => s+i)

theorem cyclicInterval_card {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    (cyclicInterval hN s l).card = length l := by
  unfold cyclicInterval
  rw [card_image_iff.mpr (by
    intro i hi j hj he
    exact add_left_cancel he)]
  simp [bound]

theorem mem_cyclicInterval {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s x : Fin N) (l : Fin (N-1)) :
    x ∈ cyclicInterval hN s l ↔
      ∃ i : Fin N, i.val < length l ∧ s+i=x := by
  simp only [cyclicInterval,mem_image,mem_Iio,bound]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,rfl⟩

theorem cyclicInterval_nonempty {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    (cyclicInterval hN s l).Nonempty := by
  apply card_pos.mp
  rw [cyclicInterval_card]
  unfold length
  omega

theorem cyclicInterval_proper {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    cyclicInterval hN s l ≠ Finset.univ := by
  intro he
  have hc := cyclicInterval_card hN s l
  rw [he,card_univ,Fintype.card_fin] at hc
  unfold length at hc
  omega

private theorem last_mem {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    s + last hN l ∈ cyclicInterval hN s l := by
  rw [mem_cyclicInterval]
  exact ⟨last hN l,by simp [last,length],rfl⟩

private theorem last_succ_not_mem {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    s + last hN l + 1 ∉ cyclicInterval hN s l := by
  rw [mem_cyclicInterval]
  rintro ⟨i,hi,he⟩
  have he' : i = last hN l + 1 := by
    apply add_left_cancel (a:=s)
    simpa only [add_assoc] using he
  have hv := congrArg Fin.val he'
  have hvlast : (last hN l + 1).val = l.val+1 := by
    simp [Fin.val_add,last]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hvlast] at hv
  unfold length at hi
  omega

private theorem endpoint_unique {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s x : Fin N) (l : Fin (N-1))
    (hx : x ∈ cyclicInterval hN s l)
    (hout : x+1 ∉ cyclicInterval hN s l) :
    x = s + last hN l := by
  rw [mem_cyclicInterval] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  have hil : i.val ≤ l.val := by
    unfold length at hi
    omega
  have he : i.val = l.val := by
    by_contra hne
    have hstrict : i.val < l.val := by omega
    apply hout
    rw [mem_cyclicInterval]
    let j : Fin N := ⟨i.val+1,by omega⟩
    refine ⟨j,?_,?_⟩
    · unfold length
      dsimp [j]
      omega
    · have hij : i+1=j := by
        apply Fin.ext
        simp [Fin.val_add,j]
        exact Nat.mod_eq_of_lt (by omega)
      rw [← hij]
      simp only [add_assoc]
  apply congrArg (fun z : Fin N => s+z)
  apply Fin.ext
  simpa only [last] using he

theorem cyclicInterval_injective {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Function.Injective
      (fun p : Fin N × Fin (N-1) => cyclicInterval hN p.1 p.2) := by
  rintro ⟨s,l⟩ ⟨t,k⟩ he
  change cyclicInterval hN s l = cyclicInterval hN t k at he
  have hc := congrArg Finset.card he
  rw [cyclicInterval_card,cyclicInterval_card] at hc
  have hl : l=k := by
    apply Fin.ext
    unfold length at hc
    omega
  subst k
  have hm : s + last hN l ∈ cyclicInterval hN t l := by
    rw [← he]
    exact last_mem hN s l
  have hn : s + last hN l + 1 ∉ cyclicInterval hN t l := by
    rw [← he]
    exact last_succ_not_mem hN s l
  have hend := endpoint_unique hN t (s+last hN l) l hm hn
  have hst : s=t := by
    exact add_right_cancel hend
  rw [hst]

/-- The type of actual nonempty proper cyclic-interval subsets. -/
def Label (N : ℕ) [NeZero N] (hN : 2 ≤ N) :=
  {A : Finset (Fin N) // A.Nonempty ∧ A ≠ Finset.univ ∧
    ∃ s : Fin N, ∃ l : Fin (N-1), A = cyclicInterval hN s l}

def encode {N : ℕ} [NeZero N] (hN : 2 ≤ N) : Fin N × Fin (N-1) → Label N hN :=
  fun p => ⟨cyclicInterval hN p.1 p.2,
    cyclicInterval_nonempty hN p.1 p.2,
    cyclicInterval_proper hN p.1 p.2,⟨p.1,p.2,rfl⟩⟩

theorem encode_bijective {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Function.Bijective (encode hN) := by
  constructor
  · intro p q he
    apply cyclicInterval_injective hN
    exact congrArg Subtype.val he
  · rintro ⟨A,_,_,⟨s,l,rfl⟩⟩
    exact ⟨(s,l),rfl⟩

/-- Starts and lengths `1, ..., N-1` are in bijection with their actual
nonempty proper cyclic-interval subsets of `Fin N`. -/
noncomputable def rosetteEquiv {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (Fin N × Fin (N-1)) ≃ Label N hN :=
  Equiv.ofBijective (encode hN) (encode_bijective hN)

end CubeRosette

#print axioms CubeRosette.cyclicInterval_card
#print axioms CubeRosette.cyclicInterval_nonempty
#print axioms CubeRosette.cyclicInterval_proper
#print axioms CubeRosette.cyclicInterval_injective
#print axioms CubeRosette.encode_bijective
#print axioms CubeRosette.rosetteEquiv
