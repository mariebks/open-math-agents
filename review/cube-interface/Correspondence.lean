import UnitFaces
import Rosette

/-! # From actual adjacent cells to cyclic interval labels

Positive x, y and z normals distinguish the three types of internal faces.
A separator is identified by its actual cut height, retaining the data needed
to assign the exceptional regions from bottom to top.
-/

namespace CubeInterface

abbrev Faces (n : ℕ) (S : Finset ℕ) :=
  ↥(xWall n S) ⊕ ↥(yWall n S) ⊕ ↥(zWall n S)

abbrev Flat (n : ℕ) (S : Finset ℕ) :=
  (Fin (n+1) × Fin n) ⊕ ↥S

variable {n : ℕ} {S : Finset ℕ}

/-- Read the large wall from far to near, then the narrow wall last.
A unit face in level z contributes an interval of length z+1. -/
def flatten (hn : 3 ≤ n) (hS : internalCuts n S) : Faces n S → Flat n S
  | .inl ⟨(_,y,z),h⟩ =>
    let hyz := (mem_xWall hn S _).mp h
    .inl (⟨n-1-y,by omega⟩,⟨z,hyz.2.2⟩)
  | .inr (.inl ⟨(_,_,z),h⟩) =>
    .inl (⟨n,by omega⟩,⟨z,((mem_yWall hn S _).mp h).2.2⟩)
  | .inr (.inr ⟨(_,_,z),h⟩) =>
    .inr ⟨z+1,((mem_zWall hn hS _).mp h).2.2⟩

def foldBack (hn : 3 ≤ n) (hS : internalCuts n S) : Flat n S → Faces n S
  | .inl (s,z) =>
    if hs : s.val < n then
      .inl ⟨(0,n-1-s.val,z.val),(mem_xWall hn S _).mpr
        ⟨rfl,show n-1-s.val < n by omega,z.isLt⟩⟩
    else
      .inr (.inl ⟨(0,0,z.val),(mem_yWall hn S _).mpr ⟨rfl,rfl,z.isLt⟩⟩)
  | .inr t =>
    .inr (.inr ⟨(0,0,t.val-1),(mem_zWall hn hS _).mpr ⟨rfl,rfl,by
      change t.val-1+1 ∈ S
      rw [Nat.sub_add_cancel (hS t.val t.property).1]
      exact t.property⟩⟩)

theorem fold_flat (hn : 3 ≤ n) (hS : internalCuts n S) :
    Function.LeftInverse (foldBack hn hS) (flatten hn hS) := by
  rintro (⟨⟨x,y,z⟩,h⟩|⟨⟨x,y,z⟩,h⟩|⟨⟨x,y,z⟩,h⟩)
  · have hh : x=0 ∧ y<n ∧ z<n := (mem_xWall hn S _).mp h
    obtain ⟨rfl,hy,hz⟩ := hh
    simp [flatten,foldBack,show n-1-y < n by omega,show n-1-(n-1-y)=y by omega]
  · have hh : x=0 ∧ y=0 ∧ z<n := (mem_yWall hn S _).mp h
    obtain ⟨rfl,rfl,hz⟩ := hh
    simp [flatten,foldBack]
  · have hh : x=0 ∧ y=0 ∧ z+1 ∈ S := (mem_zWall hn hS _).mp h
    obtain ⟨rfl,rfl,hz⟩ := hh
    simp [flatten,foldBack]

theorem flat_fold (hn : 3 ≤ n) (hS : internalCuts n S) :
    Function.RightInverse (foldBack hn hS) (flatten hn hS) := by
  rintro (⟨⟨s,hs⟩,⟨z,hz⟩⟩|⟨t,ht⟩)
  · by_cases h : s < n
    · simp [flatten,foldBack,h,show n-1-(n-1-s)=s by omega]
    · have he : s=n := by omega
      subst s
      simp [flatten,foldBack]
  · have ht' := (hS t ht).1
    simp [flatten,foldBack,Nat.sub_add_cancel ht']

def planarEquiv (hn : 3 ≤ n) (hS : internalCuts n S) :
    Faces n S ≃ Flat n S where
  toFun := flatten hn hS
  invFun := foldBack hn hS
  left_inv := fold_flat hn hS
  right_inv := flat_fold hn hS

/-- The proper region labels are actual finite sets of containing disks.
The remaining labels retain the stick cut heights. -/
noncomputable def faceLabelEquiv (hn : 3 ≤ n) (hS : internalCuts n S) :
    Faces n S ≃ (CubeRosette.Label (n+1) (by omega) ⊕ ↥S) :=
  (planarEquiv hn hS).trans
    (Equiv.sumCongr (CubeRosette.rosetteEquiv (N:=n+1) (by omega)) (Equiv.refl _))

theorem level_is_depth (hn : 3 ≤ n) (hS : internalCuts n S) (f : Faces n S)
    (s : Fin (n+1)) (z : Fin n) (he : flatten hn hS f = .inl (s,z)) :
    ∃ A : CubeRosette.Label (n+1) (by omega),
      faceLabelEquiv hn hS f = .inl A ∧ A.val.card = z.val+1 := by
  let hN : 2 ≤ n+1 := by omega
  refine ⟨CubeRosette.encode hN (s,z),?_,?_⟩
  · change (Equiv.sumCongr (CubeRosette.rosetteEquiv hN)
      (Equiv.refl ↥S)) (flatten hn hS f) = _
    rw [he]
    rfl
  · exact CubeRosette.cyclicInterval_card hN s z

end CubeInterface
#print axioms CubeInterface.fold_flat
#print axioms CubeInterface.flat_fold
#print axioms CubeInterface.planarEquiv
#print axioms CubeInterface.faceLabelEquiv
#print axioms CubeInterface.level_is_depth
