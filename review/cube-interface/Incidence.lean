import Rosette

/-! Local incidence relations among the cyclic interval labels. -/
namespace CubeRosette
open Finset

private def offset {N : ℕ} (k : ℕ) (hk : k < N) : Fin N := ⟨k,hk⟩

private theorem mem_start_offset_iff {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (s : Fin N) (l : Fin (N-1))
    (k : ℕ) (hk : k < N) :
    s + offset k hk ∈ cyclicInterval hN s l ↔ k < length l := by
  rw [mem_cyclicInterval]
  constructor
  · rintro ⟨i,hi,he⟩
    have hei : i = offset k hk := add_left_cancel he
    have hv := congrArg Fin.val hei
    simp only [offset] at hv
    omega
  · intro hkl
    exact ⟨offset k hk,hkl,rfl⟩

private def shortLength {N : ℕ} (l : Fin (N-2)) : Fin (N-1) :=
  ⟨l.val,by omega⟩

private def longLength {N : ℕ} (l : Fin (N-2)) : Fin (N-1) :=
  ⟨l.val+1,by omega⟩

/-- Increasing a cyclic interval's length by one, without moving its start,
adds exactly its new final member. -/
theorem consecutive_lengths {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (s : Fin N) (l : Fin (N-2)) :
    cyclicInterval (by omega) s (shortLength l) ⊆
        cyclicInterval (by omega) s (longLength l) ∧
      cyclicInterval (by omega) s (longLength l) \
          cyclicInterval (by omega) s (shortLength l) =
        {s + offset (l.val+1) (by omega)} := by
  constructor
  · intro x hx
    rw [mem_cyclicInterval] at hx ⊢
    obtain ⟨i,hi,rfl⟩ := hx
    refine ⟨i,?_,rfl⟩
    simp only [length,shortLength,longLength] at hi ⊢
    omega
  · ext x
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hx,hnot⟩
      rw [mem_cyclicInterval] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      have hiv : i.val = l.val+1 := by
        by_contra hne
        have hlt : i.val < l.val+1 := by
          simp only [length,longLength] at hi
          omega
        apply hnot
        rw [mem_cyclicInterval]
        refine ⟨i,?_,rfl⟩
        simp only [length,shortLength]
        omega
      apply congrArg (fun z : Fin N => s+z)
      apply Fin.ext
      simpa only [offset] using hiv
    · intro hx
      subst x
      constructor
      · apply (mem_start_offset_iff (by omega) s (longLength l)
          (l.val+1) (by omega)).2
        simp [length,longLength]
      · intro hm
        have := (mem_start_offset_iff (by omega) s (shortLength l)
          (l.val+1) (by omega)).1 hm
        simp only [length,shortLength] at this
        omega

/-- Moving the start forward by one removes the old start and adds exactly
the point one full interval length beyond it. -/
theorem consecutive_starts {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s : Fin N) (l : Fin (N-1)) :
    cyclicInterval hN s l \ cyclicInterval hN (s+1) l = {s} ∧
      cyclicInterval hN (s+1) l \ cyclicInterval hN s l =
        {s + offset (length l) (by unfold length; omega)} := by
  let z : Fin N := offset (length l) (by unfold length; omega)
  constructor
  · ext x
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hx,hnot⟩
      rw [mem_cyclicInterval] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      by_cases hi0 : i.val=0
      · have : i=0 := Fin.ext hi0
        simp [this]
      · exfalso
        apply hnot
        rw [mem_cyclicInterval]
        let j : Fin N := ⟨i.val-1,by omega⟩
        refine ⟨j,?_,?_⟩
        · dsimp [j]
          omega
        · have hij : (1 : Fin N)+j=i := by
            apply Fin.ext
            simp [Fin.val_add,j]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [← hij]
          simp only [add_assoc]
    · intro hx
      subst x
      constructor
      · rw [mem_cyclicInterval]
        exact ⟨0,by simp [length],by simp⟩
      · intro hm
        rw [mem_cyclicInterval] at hm
        obtain ⟨i,hi,he⟩ := hm
        have he' : s + (1+i) = s+0 := by
          simpa only [add_assoc,add_zero] using he
        have hv := congrArg Fin.val (add_left_cancel he')
        simp [Fin.val_add] at hv
        rw [Nat.mod_eq_of_lt (by unfold length at hi; omega)] at hv
        omega
  · ext x
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hx,hnot⟩
      rw [mem_cyclicInterval] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      have hil : i.val+1 = length l := by
        by_contra hne
        have hlt : i.val+1 < length l := by omega
        apply hnot
        rw [mem_cyclicInterval]
        let j : Fin N := ⟨i.val+1,by unfold length at hi; omega⟩
        refine ⟨j,hlt,?_⟩
        have hij : (1 : Fin N)+i=j := by
          apply Fin.ext
          simp [Fin.val_add,j]
          rw [Nat.mod_eq_of_lt (show 1+i.val < N by unfold length at hi; omega)]
          omega
        rw [← hij]
        simp only [add_assoc]
      have hiz : (1 : Fin N)+i=z := by
        apply Fin.ext
        simp only [z,offset]
        have hmod : (1+i.val) % N = 1+i.val :=
          Nat.mod_eq_of_lt (by unfold length at hi; omega)
        simp [Fin.val_add,hmod]
        omega
      change s+1+i=s+z
      rw [add_assoc,hiz]
    · intro hx
      subst x
      constructor
      · rw [mem_cyclicInterval]
        let i : Fin N := ⟨length l-1,by unfold length; omega⟩
        refine ⟨i,?_,?_⟩
        · dsimp [i]
          unfold length
          omega
        · have hzi : (1 : Fin N)+i=z := by
            apply Fin.ext
            simp only [z,offset]
            simp [Fin.val_add,i]
            rw [Nat.mod_eq_of_lt (by unfold length; omega)]
            unfold length
            omega
          change s+1+i=s+z
          rw [add_assoc,hzi]
      · intro hm
        change s+z ∈ cyclicInterval hN s l at hm
        have hzmem := (mem_start_offset_iff hN s l (length l)
          (by unfold length; omega)).1 hm
        exact (Nat.lt_irrefl _ hzmem)

end CubeRosette

#print axioms CubeRosette.consecutive_lengths
#print axioms CubeRosette.consecutive_starts
