import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-! # Unit faces of the canonical cuboid interface -/
namespace CubeInterface
open Finset

abbrev Cell3 := ℕ × ℕ × ℕ

inductive CellOwner where
  | block
  | plate
  | stick (idx : ℕ)
  deriving DecidableEq

def internalCuts (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, 0 < i ∧ i < n

def completed (S : Finset ℕ) (z : ℕ) : ℕ :=
  (S.filter fun i => i ≤ z).card

def owner (S : Finset ℕ) (c : Cell3) : CellOwner :=
  if c.1 = 0 then
    if c.2.1 = 0 then .stick (completed S c.2.2) else .plate
  else .block

def stepX (c : Cell3) : Cell3 := (c.1+1,c.2.1,c.2.2)
def stepY (c : Cell3) : Cell3 := (c.1,c.2.1+1,c.2.2)
def stepZ (c : Cell3) : Cell3 := (c.1,c.2.1,c.2.2+1)

def xWall (n : ℕ) (S : Finset ℕ) : Finset Cell3 :=
  ((range (n-1)) ×ˢ (range n ×ˢ range n)).filter fun c =>
    owner S c ≠ owner S (stepX c)

def yWall (n : ℕ) (S : Finset ℕ) : Finset Cell3 :=
  ((range n) ×ˢ (range (n-1) ×ˢ range n)).filter fun c =>
    owner S c ≠ owner S (stepY c)

def zWall (n : ℕ) (S : Finset ℕ) : Finset Cell3 :=
  ((range n) ×ˢ (range n ×ˢ range (n-1))).filter fun c =>
    owner S c ≠ owner S (stepZ c)

/-- The number of positive-coordinate unit faces separating distinct owners. -/
def wall (n : ℕ) (S : Finset ℕ) : ℕ :=
  (xWall n S).card + (yWall n S).card + (zWall n S).card

theorem completed_succ (S : Finset ℕ) (z : ℕ) :
    completed S (z+1) = completed S z + if z+1 ∈ S then 1 else 0 := by
  by_cases hz : z+1 ∈ S
  · have he : S.filter (fun i => i ≤ z+1) =
        insert (z+1) (S.filter fun i => i ≤ z) := by
      ext i
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hi,hiz⟩
        by_cases heq : i=z+1
        · exact Or.inl heq
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl|⟨hi,hiz⟩)
        · exact ⟨hz,by omega⟩
        · exact ⟨hi,by omega⟩
    unfold completed
    rw [he,card_insert_of_notMem (by simp)]
    simp [hz]
  · have he : S.filter (fun i => i ≤ z+1) = S.filter (fun i => i ≤ z) := by
      ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hi,hiz⟩
        exact ⟨hi,by
          by_contra h
          have : i=z+1 := by omega
          exact hz (this ▸ hi)⟩
      · rintro ⟨hi,hiz⟩
        exact ⟨hi,by omega⟩
    unfold completed
    rw [he]
    simp [hz]

theorem completed_ne_succ (S : Finset ℕ) (z : ℕ) :
    completed S z ≠ completed S (z+1) ↔ z+1 ∈ S := by
  rw [completed_succ]
  by_cases h : z+1 ∈ S <;> simp [h]

theorem mem_xWall {n : ℕ} (hn : 3≤n) (S : Finset ℕ) (c : Cell3) :
    c ∈ xWall n S ↔ c.1=0 ∧ c.2.1<n ∧ c.2.2<n := by
  rw [xWall,mem_filter]
  simp only [mem_product,mem_range,owner,stepX]
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,hne⟩
    by_cases h0 : c.1=0
    · exact ⟨h0,hy,hz⟩
    · simp [h0] at hne
  · rintro ⟨h0,hy,hz⟩
    refine ⟨⟨by omega,hy,hz⟩,?_⟩
    by_cases hy0 : c.2.1=0 <;> simp [h0,hy0]

theorem mem_yWall {n : ℕ} (hn : 3≤n) (S : Finset ℕ) (c : Cell3) :
    c ∈ yWall n S ↔ c.1=0 ∧ c.2.1=0 ∧ c.2.2<n := by
  rw [yWall,mem_filter]
  simp only [mem_product,mem_range,owner,stepY]
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,hne⟩
    by_cases hx0 : c.1=0
    · by_cases hy0 : c.2.1=0
      · exact ⟨hx0,hy0,hz⟩
      · simp [hx0,hy0] at hne
    · simp [hx0] at hne
  · rintro ⟨hx0,hy0,hz⟩
    refine ⟨⟨by omega,by omega,hz⟩,?_⟩
    simp [hx0,hy0]

theorem mem_zWall {n : ℕ} (hn : 3≤n) {S : Finset ℕ}
    (hS : internalCuts n S) (c : Cell3) :
    c ∈ zWall n S ↔ c.1=0 ∧ c.2.1=0 ∧ c.2.2+1 ∈ S := by
  rw [zWall,mem_filter]
  simp only [mem_product,mem_range,owner,stepZ]
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,hne⟩
    by_cases hx0 : c.1=0
    · by_cases hy0 : c.2.1=0
      · exact ⟨hx0,hy0,(completed_ne_succ S c.2.2).mp (by simpa [hx0,hy0] using hne)⟩
      · simp [hx0,hy0] at hne
    · simp [hx0] at hne
  · rintro ⟨hx0,hy0,hcut⟩
    have hc := hS (c.2.2+1) hcut
    refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
    simpa [hx0,hy0] using (completed_ne_succ S c.2.2).mpr hcut

theorem xWall_eq {n : ℕ} (hn : 3≤n) (S : Finset ℕ) :
    xWall n S = ({0} ×ˢ (range n ×ˢ range n)) := by
  ext c
  rw [mem_xWall hn]
  simp only [mem_product,mem_singleton,mem_range]

theorem yWall_eq {n : ℕ} (hn : 3≤n) (S : Finset ℕ) :
    yWall n S = ({0} ×ˢ ({0} ×ˢ range n)) := by
  ext c
  rw [mem_yWall hn]
  simp only [mem_product,mem_singleton,mem_range]

def cutFace (i : ℕ) : Cell3 := (0,0,i-1)

theorem zWall_eq {n : ℕ} (hn : 3≤n) {S : Finset ℕ} (hS : internalCuts n S) :
    zWall n S = S.image cutFace := by
  ext c
  rw [mem_zWall hn hS,mem_image]
  constructor
  · rintro ⟨hx,hy,hcut⟩
    exact ⟨c.2.2+1,hcut,by
      change ((0,0,c.2.2+1-1) : Cell3)=c
      exact Prod.ext hx.symm (Prod.ext hy.symm rfl)⟩
  · rintro ⟨i,hi,rfl⟩
    have hb := hS i hi
    exact ⟨rfl,rfl,show i-1+1 ∈ S by simpa [Nat.sub_add_cancel hb.1] using hi⟩

theorem cutFace_injOn {n : ℕ} {S : Finset ℕ} (hS : internalCuts n S) :
    Set.InjOn cutFace (S : Set ℕ) := by
  intro i hi j hj he
  have hi0 := (hS i hi).1
  have hj0 := (hS j hj).1
  have hz := congrArg (fun c : Cell3 => c.2.2) he
  simp only [cutFace] at hz
  omega

theorem xWall_card {n : ℕ} (hn : 3≤n) (S : Finset ℕ) :
    (xWall n S).card=n*n := by
  rw [xWall_eq hn,card_product,card_singleton,one_mul,card_product,card_range]

theorem yWall_card {n : ℕ} (hn : 3≤n) (S : Finset ℕ) :
    (yWall n S).card=n := by
  rw [yWall_eq hn,card_product,card_singleton,one_mul,card_product,card_singleton,
    one_mul,card_range]

theorem zWall_card {n : ℕ} (hn : 3≤n) {S : Finset ℕ} (hS : internalCuts n S) :
    (zWall n S).card=S.card := by
  rw [zWall_eq hn hS,card_image_iff.mpr (cutFace_injOn hS)]

theorem wall_card {n : ℕ} (hn : 3≤n) {S : Finset ℕ} (hS : internalCuts n S) :
    wall n S=n*n+n+S.card := by
  unfold wall
  rw [xWall_card hn,yWall_card hn,zWall_card hn hS]

end CubeInterface

#print axioms CubeInterface.mem_xWall
#print axioms CubeInterface.mem_yWall
#print axioms CubeInterface.mem_zWall
#print axioms CubeInterface.wall_card
