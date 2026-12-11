import CuboidDoubling

/-!
# Four small unequal-cuboid tilings

Each box is specified by its origin followed by its three lengths. We
check coverage by volume after checking separation on a coordinate axis.
In each of these four layouts the squared space diagonals are distinct.
-/
namespace CuboidDoubling.Tiny
open Finset FaultFree

def piece (x y z a b c : ℕ) : Box :=
  ⟨⟨x,x+a⟩,⟨y,y+b⟩,⟨z,z+c⟩⟩

def arrangement (n k : ℕ) : Finset Box :=
  match n, k with
  | 4, 7 =>
      {piece 0 0 0 2 4 4, piece 2 0 0 1 1 4, piece 3 0 0 1 1 1,
       piece 3 0 1 1 1 3, piece 2 1 0 2 1 1, piece 2 2 0 2 2 1,
       piece 2 1 1 2 3 3}
  | 4, 8 =>
      {piece 0 0 0 1 1 4, piece 0 1 0 1 1 1, piece 0 1 1 1 1 3,
       piece 0 2 0 1 2 4, piece 1 0 0 3 1 2, piece 1 0 2 1 1 2,
       piece 2 0 2 2 1 2, piece 1 1 0 3 3 4}
  | 4, 9 =>
      {piece 0 0 0 1 1 4, piece 0 1 0 1 1 1, piece 0 1 1 1 1 3,
       piece 0 2 0 1 2 1, piece 0 2 1 1 2 3, piece 1 0 0 3 2 4,
       piece 1 2 0 3 2 2, piece 1 2 2 1 2 2, piece 2 2 2 2 2 2}
  | 5, 9 =>
      {piece 0 0 0 2 1 2, piece 0 0 2 2 1 3, piece 0 1 0 1 1 1,
       piece 0 1 1 1 1 4, piece 1 1 0 1 1 2, piece 1 1 2 1 1 3,
       piece 0 2 0 2 3 2, piece 0 2 2 2 3 3, piece 2 0 0 3 5 5}
  | _, _ => ∅

theorem tiling_of_volume {n : ℕ} {S : Finset Box}
    (hg : ∀ p ∈ S, p.good n)
    (hs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.x.apart q.x ∨ p.y.apart q.y ∨ p.z.apart q.z)
    (hv : (∑ p ∈ S, p.x.len * (p.y.len * p.z.len)) = n * (n * n)) :
    Tiling n S := by
  have hd : (S : Set Box).Pairwise (fun p q => Disjoint p.cells q.cells) := by
    intro p hp q hq hne
    have h := hs p hp q hq hne
    unfold Segment.apart at h
    apply disjoint_left.mpr
    intro v h₁ h₂
    rw [FaultFree.mem_cells] at h₁ h₂
    omega
  refine ⟨hg,hd,eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv'
    obtain ⟨p,hp,hv'⟩ := mem_biUnion.mp hv'
    exact Box.cells_subset_cube (hg p hp) hv'
  · rw [card_biUnion hd]
    simp only [Box.volume_card]
    simpa only [cube,Segment.len,Nat.sub_zero] using le_of_eq hv.symm

def diagonalSq (p : Box) : ℕ :=
  p.x.len*p.x.len + (p.y.len*p.y.len + p.z.len*p.z.len)

theorem unequal_of_diagonals {S : Finset Box}
    (hd : ∀ p ∈ S, ∀ q ∈ S, diagonalSq p = diagonalSq q → p = q) :
    Unequal S := by
  intro p hp q hq h
  apply hd p hp q hq
  simpa [shape,diagonalSq] using
    congrArg (fun t : Multiset ℕ => (t.map (fun i => i*i)).sum) h

theorem attain {n k s : ℕ}
    (h : (n=4 ∧ k=7 ∧ s=85) ∨ (n=4 ∧ k=8 ∧ s=90) ∨
      (n=4 ∧ k=9 ∧ s=97) ∨ (n=5 ∧ k=9 ∧ s=135)) :
    ∃ S : Finset Box, Tiling n S ∧ Unequal S ∧ S.card=k ∧ (∑ p ∈ S, p.semi) = s := by
  refine ⟨arrangement n k,tiling_of_volume ?_ ?_ ?_,unequal_of_diagonals ?_,?_,?_⟩
  all_goals
    try unfold Box.good Segment.good
    try unfold Segment.apart
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

end CuboidDoubling.Tiny
#print axioms CuboidDoubling.Tiny.tiling_of_volume
#print axioms CuboidDoubling.Tiny.unequal_of_diagonals
#print axioms CuboidDoubling.Tiny.attain
