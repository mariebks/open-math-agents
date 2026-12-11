import Correspondence
import Incidence
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! # All region labels, including the center and exterior

For b+1 stick cuts the exceptional labels are the center (none) and b
exterior components (some i), ordered from right to left.
The cyclic column transitions also index the circle crossings.
-/
namespace CubeRosette
variable {N : ℕ} [NeZero N]

abbrev Crossing (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

def edgeOffset (l : Fin (N-1)) : Fin N := ⟨l.val+1,by omega⟩

theorem edgeOffset_ne (l : Fin (N-1)) : edgeOffset l ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  simp [edgeOffset] at he

def directed (p : Fin N × Fin (N-1)) : Crossing N :=
  ⟨(p.1,p.1+edgeOffset p.2),by
    change p.1 ≠ p.1+edgeOffset p.2
    intro h
    have he : p.1+edgeOffset p.2=p.1+0 := by rw [add_zero,h.symm]
    exact edgeOffset_ne p.2 (add_left_cancel he)⟩

theorem directed_bijective : Function.Bijective (directed (N:=N)) := by
  constructor
  · rintro ⟨s,l⟩ ⟨t,k⟩ h
    have he : (s,s+edgeOffset l)=(t,t+edgeOffset k) := congrArg Subtype.val h
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    have hv := congrArg Fin.val (add_left_cancel he')
    simp only [edgeOffset] at hv
    have : l=k := Fin.ext (Nat.succ.inj hv)
    rw [this]
  · rintro ⟨⟨s,t⟩,hst⟩
    have hne : s ≠ t := hst
    have hd : (t-s).val ≠ 0 := by
      intro he
      have hz : t-s=0 := Fin.ext he
      exact hne (sub_eq_zero.mp hz).symm
    let l : Fin (N-1) := ⟨(t-s).val-1,by omega⟩
    have he : edgeOffset l = t-s := by
      apply Fin.ext
      simp only [edgeOffset,l]
      omega
    refine ⟨(s,l),Subtype.ext ?_⟩
    change (s,s+edgeOffset l)=(s,t)
    rw [he,add_comm,sub_add_cancel]

theorem exchanged_disks (hN : 2 ≤ N) (s : Fin N) (l : Fin (N-1)) :
    let p := (directed (s,l)).val
    cyclicInterval hN s l \ cyclicInterval hN (s+1) l = {p.1} ∧
    cyclicInterval hN (s+1) l \ cyclicInterval hN s l = {p.2} :=
  consecutive_starts hN s l

end CubeRosette

namespace CubeInterface

variable {n b : ℕ} {S : Finset ℕ}

noncomputable def specialEquiv (hc : S.card = b+1) : ↥S ≃ Option (Fin b) :=
  (S.orderIsoOfFin hc).symm.toEquiv.trans (finSuccEquiv' (Fin.last b))

theorem center_iff (hc : S.card = b+1) (t : ↥S) :
    specialEquiv hc t = none ↔ ∀ u : ↥S, u ≤ t := by
  let f := S.orderIsoOfFin hc
  change finSuccEquiv' (Fin.last b) (f.symm t) = none ↔ _
  rw [finSuccEquiv'_eq_none]
  constructor
  · intro h u
    apply f.symm.le_iff_le.mp
    rw [← h]
    exact Fin.le_last _
  · intro h
    apply le_antisymm _ (Fin.le_last _)
    have h' := f.symm.monotone (h (f (Fin.last b)))
    simpa using h'

theorem exterior_at (hc : S.card = b+1) (i : Fin b) :
    specialEquiv hc ((S.orderIsoOfFin hc) i.castSucc) = some i := by
  let f := S.orderIsoOfFin hc
  change finSuccEquiv' (Fin.last b) (f.symm (f i.castSucc)) = _
  rw [f.symm_apply_apply]
  exact finSuccEquiv'_below (show i.castSucc < Fin.last b from i.isLt)

/-- Every face maps to one proper, central or exterior label and vice versa.
For k pieces take b=k-4. -/
noncomputable def regionEquiv (hn : 3 ≤ n) (hS : internalCuts n S)
    (hc : S.card = b+1) :
    Faces n S ≃ (CubeRosette.Label (n+1) (by omega) ⊕ Option (Fin b)) :=
  (faceLabelEquiv hn hS).trans (Equiv.sumCongr (Equiv.refl _) (specialEquiv hc))

end CubeInterface

#print axioms CubeRosette.directed_bijective
#print axioms CubeRosette.exchanged_disks
#print axioms CubeInterface.center_iff
#print axioms CubeInterface.exterior_at
#print axioms CubeInterface.regionEquiv
