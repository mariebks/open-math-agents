import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Fault-free partitions of a cube
Diego Lago Gómez, arXiv:2607.15894v1, §9, question (4).

Complete proof of the fault-free law in the integer-cell model.
Theorem fault_free_range gives sharp attainment in the linear range.
Theorem fault_free_law is the large-n statement, with k fixed.
Tiling.interface_lower is independent of the upper restriction on k.
Repeated box shapes are allowed, as in Theorem 2 of the source paper.

Prepared by mariebks with Codex assistance.
-/

/- Source module Layers -/
/-!
# Charging interior layers of a cube to floating shadows

We use half-open integer intervals. The layer inequality does not require a
tiling or disjointness, only valid boxes and the stated layer witnesses.
-/
namespace FaultFree
open Finset

structure Segment where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Segment.len (a : Segment) := a.hi - a.lo
def Segment.good (a : Segment) (n : ℕ) : Prop := a.lo < a.hi ∧ a.hi ≤ n
def Segment.inside (a : Segment) (n : ℕ) : Prop := 0 < a.lo ∧ a.hi < n
instance (a : Segment) (n : ℕ) : Decidable (a.inside n) := by
  unfold Segment.inside
  infer_instance

structure Box where
  x : Segment
  y : Segment
  z : Segment
  deriving DecidableEq

def Box.good (p : Box) (n : ℕ) : Prop :=
  p.x.good n ∧ p.y.good n ∧ p.z.good n

def Box.transverse (p : Box) (n : ℕ) : Prop := p.y.inside n ∨ p.z.inside n
instance (p : Box) (n : ℕ) : Decidable (p.transverse n) := by
  unfold Box.transverse
  infer_instance

/-- Sum of the perpendicular shadow areas in exactly the floating directions. -/
def Box.shadow (p : Box) (n : ℕ) : ℕ :=
  (if p.x.inside n then p.y.len*p.z.len else 0) +
  (if p.y.inside n then p.x.len*p.z.len else 0) +
  (if p.z.inside n then p.x.len*p.y.len else 0)

def Box.surplus (p : Box) (n : ℕ) : ℕ := p.shadow n - 1

def Box.charged (p : Box) (n : ℕ) : Finset ℕ :=
  if p.transverse n then Ico (max 1 p.x.lo) (min (n-1) p.x.hi) else ∅

theorem Segment.pos {a : Segment} {n : ℕ} (h : a.good n) : 0 < a.len := by
  unfold good at h
  unfold len
  omega

theorem Box.charged_le {p : Box} {n : ℕ} (h : p.good n) :
    (p.charged n).card ≤ p.surplus n := by
  have hx := Segment.pos h.1
  have hy := Segment.pos h.2.1
  have hz := Segment.pos h.2.2
  have hxy : p.x.len ≤ p.x.len * p.y.len := Nat.le_mul_of_pos_right _ hy
  have hxz : p.x.len ≤ p.x.len * p.z.len := Nat.le_mul_of_pos_right _ hz
  have hyz := Nat.mul_pos hy hz
  by_cases ht : p.transverse n
  · simp only [charged, if_pos ht, Nat.card_Ico]
    have hcost : p.x.len + (if p.x.inside n then 1 else 0) ≤ p.shadow n := by
      unfold shadow
      rcases ht with ht | ht <;> rw [if_pos ht] <;> split_ifs <;> omega
    have hfit := h.1
    unfold Segment.good at hfit
    unfold surplus
    split_ifs at hcost with hi <;>
      simp only [Segment.inside, Segment.len] at hi hcost ⊢ <;> omega
  · simp [charged, ht]

theorem layer_bound {n : ℕ} {S : Finset Box} {L : Finset ℕ}
    (h : ∀ p ∈ S, p.good n)
    (hl : ∀ i ∈ L, 1 ≤ i ∧ i < n-1 ∧
      ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi) :
    L.card ≤ ∑ p ∈ S, p.surplus n := by
  have hsub : L ⊆ S.biUnion (fun p => p.charged n) := by
    intro i hi
    obtain ⟨hi1,hi2,p,hp,ht,hlow,hhigh⟩ := hl i hi
    refine mem_biUnion.mpr ⟨p,hp,?_⟩
    simp only [Box.charged,if_pos ht,mem_Ico]
    omega
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun p hp => Box.charged_le (h p hp)))

/-- A witness on each of a set of x-positions can lose at most the two ends. -/
theorem slice_bound {n : ℕ} {S : Finset Box} {X : Finset ℕ}
    (h : ∀ p ∈ S, p.good n)
    (hw : ∀ i ∈ X, i < n ∧ ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi) :
    X.card ≤ (∑ p ∈ S, p.surplus n) + 2 := by
  let L := (X.erase 0).erase (n-1)
  have hl : ∀ i ∈ L, 1 ≤ i ∧ i < n-1 ∧
      ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi := by
    intro i hi
    simp only [L, mem_erase] at hi
    obtain ⟨hi',w⟩ := hw i hi.2.2
    exact ⟨by omega, by omega, w⟩
  have hh := layer_bound h hl
  have hc : X.card ≤ (X.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ X
    · exact (card_erase_add_one h0).symm.le
    · rw [erase_eq_of_notMem h0]; omega
  have hd : (X.erase 0).card ≤ L.card + 1 := by
    dsimp [L]
    by_cases he : n-1 ∈ X.erase 0
    · exact (card_erase_add_one he).symm.le
    · rw [erase_eq_of_notMem he]; omega
  omega
end FaultFree


/- Source module Accounting -/
/-!
# The floating identity and corner census

All interfaces are counted once via half the surface area minus the three
exterior face pairs. The identities below are derived from a unit-cell
partition. In particular the boundary and corner counts are not assumed.
-/
namespace FaultFree
open Finset

abbrev Cell := ℕ × ℕ × ℕ

def Segment.cells (a : Segment) := Ico a.lo a.hi
def Segment.ends (a : Segment) (n : ℕ) : ℕ :=
  (if a.lo = 0 then 1 else 0) + (if a.hi = n then 1 else 0)
def Segment.spans (a : Segment) (n : ℕ) : Prop := a.lo = 0 ∧ a.hi = n
instance (a : Segment) (n : ℕ) : Decidable (a.spans n) := by
  unfold Segment.spans
  infer_instance

def Box.cells (p : Box) : Finset Cell := p.x.cells ×ˢ (p.y.cells ×ˢ p.z.cells)
def cube (n : ℕ) : Box := ⟨⟨0,n⟩,⟨0,n⟩,⟨0,n⟩⟩

def Tiling (n : ℕ) (S : Finset Box) : Prop :=
  (∀ p ∈ S, p.good n) ∧
  (S : Set Box).Pairwise (fun p q => Disjoint p.cells q.cells) ∧
  S.biUnion Box.cells = (cube n).cells

def Box.semi (p : Box) : ℕ :=
  p.y.len*p.z.len + p.x.len*p.z.len + p.x.len*p.y.len
def Box.spanned (p : Box) (n : ℕ) : ℕ :=
  (if p.x.spans n then p.y.len*p.z.len else 0) +
  (if p.y.spans n then p.x.len*p.z.len else 0) +
  (if p.z.spans n then p.x.len*p.y.len else 0)
def Box.faces (p : Box) (n : ℕ) : ℕ :=
  p.x.ends n * (p.y.len*p.z.len) + p.y.ends n * (p.x.len*p.z.len) +
  p.z.ends n * (p.x.len*p.y.len)
def Box.corners (p : Box) (n : ℕ) : ℕ := p.x.ends n * p.y.ends n * p.z.ends n

def edge (n i : ℕ) : ℕ := (if i=0 then 1 else 0) + (if i=n-1 then 1 else 0)
def faceWeight (n : ℕ) (c : Cell) := edge n c.1 + edge n c.2.1 + edge n c.2.2
def cornerWeight (n : ℕ) (c : Cell) := edge n c.1 * edge n c.2.1 * edge n c.2.2

theorem Segment.card_cells (a : Segment) : a.cells.card = a.len := by
  simp [Segment.cells,Segment.len]

theorem Segment.sum_edge {n : ℕ} {a : Segment} (ha : a.good n) :
    ∑ i ∈ a.cells, edge n i = a.ends n := by
  have ha0 : 0 ∈ a.cells ↔ a.lo = 0 := by
    simp only [Segment.cells,mem_Ico]
    unfold Segment.good at ha
    omega
  have ha1 : n-1 ∈ a.cells ↔ a.hi = n := by
    simp only [Segment.cells,mem_Ico]
    unfold Segment.good at ha
    omega
  unfold edge Segment.ends
  simp only [sum_add_distrib, sum_ite_eq', ha0, ha1]

theorem Box.sum_faces {n : ℕ} {p : Box} (h : p.good n) :
    ∑ c ∈ p.cells, faceWeight n c = p.faces n := by
  have hx := Segment.sum_edge h.1
  have hy := Segment.sum_edge h.2.1
  have hz := Segment.sum_edge h.2.2
  simp only [Box.cells,faceWeight,sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,hx,hy,hz,card_product,Segment.card_cells,Nat.cast_id,Box.faces]
  ring

theorem Box.sum_corners {n : ℕ} {p : Box} (h : p.good n) :
    ∑ c ∈ p.cells, cornerWeight n c = p.corners n := by
  have hx := Segment.sum_edge h.1
  have hy := Segment.sum_edge h.2.1
  have hz := Segment.sum_edge h.2.2
  simp only [Box.cells,cornerWeight,sum_product,← mul_sum,← sum_mul,hx,hy,hz,Box.corners]

theorem Tiling.boundary {n : ℕ} {S : Finset Box} (ht : Tiling n S) (hn : 2 ≤ n) :
    (∑ p ∈ S, p.faces n) = 6*n*n ∧ (∑ p ∈ S, p.corners n) = 8 := by
  have hc : (cube n).good n := by simp [cube,Box.good,Segment.good]; omega
  constructor
  · calc
      _ = ∑ p ∈ S, ∑ c ∈ p.cells, faceWeight n c :=
        sum_congr rfl fun p hp => (Box.sum_faces (ht.1 p hp)).symm
      _ = _ := by
        rw [← sum_biUnion ht.2.1,ht.2.2,Box.sum_faces hc]
        simp [Box.faces,cube,Segment.ends,Segment.len]
        ring
  · calc
      _ = ∑ p ∈ S, ∑ c ∈ p.cells, cornerWeight n c :=
        sum_congr rfl fun p hp => (Box.sum_corners (ht.1 p hp)).symm
      _ = _ := by
        rw [← sum_biUnion ht.2.1,ht.2.2,Box.sum_corners hc]
        norm_num [Box.corners,cube,Segment.ends]

theorem Segment.account {a : Segment} {n : ℕ} (h : a.good n) (v : ℕ) :
    v + (if a.spans n then v else 0) =
      a.ends n * v + (if a.inside n then v else 0) := by
  unfold Segment.good at h
  have hi : a.inside n ↔ a.lo ≠ 0 ∧ a.hi ≠ n := by
    unfold Segment.inside
    omega
  by_cases hl : a.lo = 0 <;> by_cases hr : a.hi = n <;>
    simp [hi,Segment.spans,Segment.ends,hl,hr]
  ring

theorem Box.account {p : Box} {n : ℕ} (h : p.good n) :
    p.semi + p.spanned n = p.faces n + p.shadow n := by
  have hx := Segment.account h.1 (p.y.len*p.z.len)
  have hy := Segment.account h.2.1 (p.x.len*p.z.len)
  have hz := Segment.account h.2.2 (p.x.len*p.y.len)
  unfold Box.semi Box.spanned Box.faces Box.shadow
  omega

theorem Segment.noEnd {n : ℕ} {a : Segment} (h : a.good n) :
    a.ends n = 0 ↔ a.inside n := by
  unfold Segment.good at h
  have hi : a.inside n ↔ a.lo ≠ 0 ∧ a.hi ≠ n := by
    unfold Segment.inside
    omega
  by_cases hl : a.lo = 0 <;> by_cases hr : a.hi = n <;>
    simp [Segment.ends, hi, hl, hr]

theorem Box.census {p : Box} {n : ℕ} (h : p.good n) :
    p.shadow n + p.corners n = p.surplus n + 1 + (p.corners n - 1) := by
  have hxy := Nat.mul_pos (Segment.pos h.1) (Segment.pos h.2.1)
  have hxz := Nat.mul_pos (Segment.pos h.1) (Segment.pos h.2.2)
  have hyz := Nat.mul_pos (Segment.pos h.2.1) (Segment.pos h.2.2)
  have hz : p.corners n = 0 ↔ p.x.inside n ∨ p.y.inside n ∨ p.z.inside n := by
    simp only [Box.corners,Nat.mul_eq_zero,Segment.noEnd h.1,Segment.noEnd h.2.1,
      Segment.noEnd h.2.2, or_assoc]
  by_cases hc : p.corners n = 0
  · have hs : 0 < p.shadow n := by
      unfold shadow
      rcases hz.mp hc with h1|h1|h1 <;> rw [if_pos h1] <;> omega
    unfold surplus
    omega
  · have hnone := mt hz.mpr hc
    have hx : ¬p.x.inside n := fun h1 => hnone (Or.inl h1)
    have hy : ¬p.y.inside n := fun h1 => hnone (Or.inr (Or.inl h1))
    have hh : ¬p.z.inside n := fun h1 => hnone (Or.inr (Or.inr h1))
    have hs : p.shadow n = 0 := by simp [shadow,hx,hy,hh]
    unfold surplus
    omega

theorem Tiling.accounting {n : ℕ} {S : Finset Box} (ht : Tiling n S) (hn : 2 ≤ n) :
    (∑ p ∈ S, p.semi) + (∑ p ∈ S, p.spanned n) + 8 =
      6*n*n + (∑ p ∈ S, p.surplus n) + S.card + (∑ p ∈ S, (p.corners n-1)) := by
  have ha := sum_congr (s₁ := S) rfl (fun p hp => Box.account (ht.1 p hp))
  have hc := sum_congr (s₁ := S) rfl (fun p hp => Box.census (ht.1 p hp))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at ha hc
  obtain ⟨hf,he⟩ := ht.boundary hn
  omega

/-- The target surface inequality reduces exactly to the surplus estimate. -/
theorem Tiling.lower_iff {n : ℕ} {S : Finset Box} (ht : Tiling n S) (hn : 2 ≤ n) :
    5*n*n + n + S.card ≤ (∑ p ∈ S, p.semi) + 6 ↔
    (∑ p ∈ S, p.spanned n) + n + 2 ≤ n*n + (∑ p ∈ S, p.surplus n)
       + (∑ p ∈ S, (p.corners n-1)) := by
  have h := ht.accounting hn
  have he : 6*n*n = 5*n*n + n*n := by ring
  omega

end FaultFree

/- Source module Construction -/
namespace FaultFree
open Finset

def Free (n : ℕ) (S : Finset Box) : Prop :=
  ∀ i : ℕ, 0 < i → i < n →
    (∃ p ∈ S, p.x.lo < i ∧ i < p.x.hi) ∧
    (∃ p ∈ S, p.y.lo < i ∧ i < p.y.hi) ∧
    (∃ p ∈ S, p.z.lo < i ∧ i < p.z.hi)

def Attains (n k : ℕ) : Prop :=
  ∃ S : Finset Box, Tiling n S ∧ Free n S ∧ S.card = k ∧
    (∑ p ∈ S, p.semi) + 6 = 5*n*n + n + k

def low : Segment := ⟨0,1⟩
def high (n : ℕ) : Segment := ⟨1,n⟩
def bottom (n : ℕ) : Segment := ⟨0,n-1⟩
def top (n : ℕ) : Segment := ⟨n-1,n⟩
def allSeg (n : ℕ) : Segment := ⟨0,n⟩

def five (n : ℕ) : Finset Box :=
  {⟨allSeg n,low,low⟩,⟨low,allSeg n,high n⟩,⟨high n,high n,allSeg n⟩,
    ⟨low,high n,low⟩,⟨high n,low,high n⟩}

theorem mem_cells (p : Box) (v : Cell) :
    v ∈ p.cells ↔ (p.x.lo ≤ v.1 ∧ v.1 < p.x.hi) ∧
      (p.y.lo ≤ v.2.1 ∧ v.2.1 < p.y.hi) ∧ (p.z.lo ≤ v.2.2 ∧ v.2.2 < p.z.hi) := by
  simp only [Box.cells,mem_product,Segment.cells,mem_Ico]

theorem five_tiling (n : ℕ) (hn : 2 ≤ n) : Tiling n (five n) := by
  refine ⟨?_,?_,?_⟩
  · simp only [five,forall_mem_insert,mem_singleton,forall_eq,Box.good,Segment.good,
      allSeg,low,high]
    omega
  · intro p hp q hq hne
    apply disjoint_left.mpr
    intro v hv hw
    simp only [Finset.mem_coe,five,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
      first | exact hne rfl | (simp only [mem_cells,allSeg,low,high] at hv hw; omega)
  · ext v
    simp only [five,mem_biUnion,exists_mem_insert,mem_singleton,exists_eq_left,mem_cells,
      allSeg,low,high,cube]
    omega

theorem five_attains (n : ℕ) (hn : 2 ≤ n) : Attains n 5 := by
  refine ⟨five n, five_tiling n hn,?_,?_,?_⟩
  · intro i hi hin
    exact ⟨⟨⟨allSeg n,low,low⟩,by simp [five],hi,hin⟩,
      ⟨⟨low,allSeg n,high n⟩,by simp [five],hi,hin⟩,
      ⟨⟨high n,high n,allSeg n⟩,by simp [five],hi,hin⟩⟩
  · have h1 : n ≠ 1 := by omega
    simp [five,allSeg,low,high,h1,Ne.symm h1]
  · have h1 : n ≠ 1 := by omega
    simp [five,allSeg,low,high,h1,Ne.symm h1,Box.semi,Segment.len]
    have he : n = n-1+1 := by omega
    generalize n - 1 = m at he ⊢
    rw [he]
    ring

def startX (n : ℕ) : Box := ⟨allSeg n,high n,bottom n⟩
def startY (n : ℕ) : Box := ⟨high n,allSeg n,top n⟩
def base (n : ℕ) : Finset Box :=
  {startX n,startY n,⟨low,low,low⟩,⟨high n,low,bottom n⟩}

def part (n c i : ℕ) : Segment := ⟨i+1, if i < c then i+2 else n⟩
def rodZ (n c i : ℕ) : Box := ⟨low,low,part n c i⟩
def rodY (n c i : ℕ) : Box := ⟨low,part n c i,top n⟩

def layout (n a b : ℕ) : Finset Box :=
  base n ∪ ((range (a+1)).image (rodZ n a) ∪ (range (b+1)).image (rodY n b))

theorem part_good {n c i : ℕ} (hc : c+2 ≤ n) (hi : i < c+1) :
    (part n c i).good n := by
  unfold Segment.good part
  simp only
  split_ifs <;> omega

theorem part_contains {n c u : ℕ} (hu : 1 ≤ u) (hu' : u < n) :
    ∃ i ∈ range (c+1), (part n c i).lo ≤ u ∧ u < (part n c i).hi := by
  refine ⟨min c (u-1), mem_range.mpr (by omega),?_⟩
  simp only [part]
  split_ifs <;> omega

theorem part_unique {n c i j u : ℕ} (hi : i < c+1) (hj : j < c+1)
    (hui : (part n c i).lo ≤ u ∧ u < (part n c i).hi)
    (huj : (part n c j).lo ≤ u ∧ u < (part n c j).hi) : i = j := by
  simp only [part] at hui huj
  split_ifs at hui huj <;> omega

end FaultFree

/- Source module Layout -/
/-!
# Geometry of the adjustable construction
Two sets of disjoint unit-width rods cover the remaining cells. The final
piece of the vertical rod still crosses the plane z = n-1.
-/
namespace FaultFree
open Finset

theorem layout_mem {n a b : ℕ} {p : Box} :
    p ∈ layout n a b ↔ p = startX n ∨ p = startY n ∨ p = ⟨low,low,low⟩ ∨
      p = ⟨high n,low,bottom n⟩ ∨
      (∃ i, i < a+1 ∧ rodZ n a i = p) ∨ (∃ i, i < b+1 ∧ rodY n b i = p) := by
  simp only [layout,base,mem_union,mem_insert,mem_singleton,mem_image,mem_range,or_assoc]

theorem layout_good {n a b : ℕ} (ha : a+3 ≤ n) (hb : b+2 ≤ n) :
    ∀ p ∈ layout n a b, p.good n := by
  intro p hp
  rcases layout_mem.mp hp with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · simp only [startX,Box.good,Segment.good,high,bottom,allSeg]; omega
  · simp only [startY,Box.good,Segment.good,high,top,allSeg]; omega
  · simp only [Box.good,Segment.good,low]; omega
  · simp only [Box.good,Segment.good,high,low,bottom]; omega
  · exact ⟨⟨Nat.zero_lt_one,by change 1 ≤ n; omega⟩,⟨Nat.zero_lt_one,by change 1 ≤ n; omega⟩,
      part_good (by omega) hi⟩
  · exact ⟨⟨Nat.zero_lt_one,by change 1 ≤ n; omega⟩,part_good hb hi,
      by simp only [rodY,top,Segment.good]; omega⟩

theorem layout_disjoint (n a b : ℕ) :
    (layout n a b : Set Box).Pairwise (fun p q => Disjoint p.cells q.cells) := by
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro v hv hw
  have hz : ∀ i j, i < a+1 → j < a+1 → v ∈ (rodZ n a i).cells →
      v ∈ (rodZ n a j).cells → rodZ n a i = rodZ n a j := by
    intro i j hi hj h1 h2
    exact congrArg (rodZ n a) (part_unique (n := n) (u := v.2.2) hi hj
      ((mem_cells _ _).mp h1).2.2 ((mem_cells _ _).mp h2).2.2)
  have hy : ∀ i j, i < b+1 → j < b+1 → v ∈ (rodY n b i).cells →
      v ∈ (rodY n b j).cells → rodY n b i = rodY n b j := by
    intro i j hi hj h1 h2
    exact congrArg (rodY n b) (part_unique (n := n) (u := v.2.1) hi hj
      ((mem_cells _ _).mp h1).2.1 ((mem_cells _ _).mp h2).2.1)
  rcases layout_mem.mp hp with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases layout_mem.mp hq with rfl|rfl|rfl|rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    first
    | exact hne rfl
    | exact hne (hz i j hi hj hv hw)
    | exact hne (hy i j hi hj hv hw)
    | simp only [mem_cells,startX,startY,rodZ,rodY,part,low,high,top,bottom,allSeg] at hv hw
      omega

theorem layout_covers {n a b : ℕ} (ha : a+3 ≤ n) (hb : b+2 ≤ n) :
    (layout n a b).biUnion Box.cells = (cube n).cells := by
  ext v
  rw [mem_biUnion,mem_cells]
  constructor
  · rintro ⟨p,hp,hv⟩
    have h := layout_good ha hb p hp
    simp only [mem_cells,Box.good,Segment.good,cube] at hv h ⊢
    omega
  · intro hv
    simp only [cube] at hv
    by_cases hy : v.2.1 = 0
    · by_cases hx : v.1 = 0
      · by_cases hz : v.2.2 = 0
        · refine ⟨⟨low,low,low⟩,layout_mem.mpr (by simp),?_⟩
          simp only [mem_cells,low]; omega
        · obtain ⟨i,hi,hi'⟩ := part_contains (c := a) (n := n) (u := v.2.2) (by omega) (by omega)
          refine ⟨rodZ n a i,layout_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨i,mem_range.mp hi,rfl⟩))))),?_⟩
          simp only [mem_cells,rodZ,low]; omega
      · by_cases hz : v.2.2 < n-1
        · refine ⟨⟨high n,low,bottom n⟩,layout_mem.mpr (by simp),?_⟩
          simp only [mem_cells,high,low,bottom]; omega
        · refine ⟨startY n,layout_mem.mpr (by simp),?_⟩
          simp only [mem_cells,startY,high,allSeg,top]; omega
    · by_cases hz : v.2.2 < n-1
      · refine ⟨startX n,layout_mem.mpr (by simp),?_⟩
        simp only [mem_cells,startX,high,allSeg,bottom]; omega
      · by_cases hx : v.1 = 0
        · obtain ⟨i,hi,hi'⟩ := part_contains (c := b) (n := n) (u := v.2.1) (by omega) (by omega)
          refine ⟨rodY n b i,layout_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨i,mem_range.mp hi,rfl⟩))))),?_⟩
          simp only [mem_cells,rodY,low,top]; omega
        · refine ⟨startY n,layout_mem.mpr (by simp),?_⟩
          simp only [mem_cells,startY,high,allSeg,top]; omega

theorem layout_tiling {n a b : ℕ} (ha : a+3 ≤ n) (hb : b+2 ≤ n) :
    Tiling n (layout n a b) :=
  ⟨layout_good ha hb, layout_disjoint n a b, layout_covers ha hb⟩

theorem layout_free {n a b : ℕ} (ha : a+3 ≤ n) :
    Free n (layout n a b) := by
  intro i hi hin
  have hx : startX n ∈ layout n a b := layout_mem.mpr (by simp)
  have hy : startY n ∈ layout n a b := layout_mem.mpr (by simp)
  refine ⟨⟨startX n,hx,hi,hin⟩,⟨startY n,hy,hi,hin⟩,?_⟩
  by_cases hz : i < n-1
  · exact ⟨startX n,hx,hi,hz⟩
  · refine ⟨rodZ n a a,layout_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨a,by omega,rfl⟩))))),?_⟩
    simp only [rodZ,part,lt_self_iff_false,if_false]
    omega
end FaultFree


/- Source module RodSums -/
namespace FaultFree
open Finset

theorem layout_size {n a b : ℕ} (ha : a+3 ≤ n) (hb : b+2 ≤ n) :
    (layout n a b).card = a+b+6 ∧
      (∑ p ∈ layout n a b, p.semi) + 6 = 5*n*n + n + (a+b+6) := by
  let Z := (range (a+1)).image (rodZ n a)
  let Y := (range (b+1)).image (rodY n b)
  have hn : 2 ≤ n := by omega
  have hn1 : n ≠ 1 := by omega
  have htop : n - (n - 1) = 1 := by omega
  have hZi : Set.InjOn (rodZ n a) (range (a+1)) := by
    intro i hi j hj hij
    have h := congrArg (fun p : Box => p.z.lo) hij
    simpa [rodZ,part] using h
  have hYi : Set.InjOn (rodY n b) (range (b+1)) := by
    intro i hi j hj hij
    have h := congrArg (fun p : Box => p.y.lo) hij
    simpa [rodY,part] using h
  have hBZ : Disjoint (base n) Z := by
    rw [disjoint_left]
    intro p hp hz
    simp only [Z,mem_image] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    simp only [base,mem_insert,mem_singleton] at hp
    rcases hp with hp|hp|hp|hp <;>
      simp [startX,startY,rodZ,allSeg,low,high,bottom,top,part] at hp
  have hBY : Disjoint (base n) Y := by
    rw [disjoint_left]
    intro p hp hy
    simp only [Y,mem_image] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    simp only [base,mem_insert,mem_singleton] at hp
    rcases hp with hp|hp|hp|hp <;>
      simp [startX,startY,rodY,allSeg,low,high,bottom,top,part,Ne.symm hn1] at hp
  have hZY : Disjoint Z Y := by
    rw [disjoint_left]
    intro p hz hy
    simp only [Z,Y,mem_image] at hz hy
    obtain ⟨i,hi,rfl⟩ := hz
    obtain ⟨j,hj,h⟩ := hy
    have h' := congrArg (fun p : Box => p.y.lo) h
    simp [rodZ,rodY,low,part] at h'
  have hbase : (base n).card = 4 ∧ (∑ p ∈ base n, p.semi) + 3*n = 5*n*n+2 := by
    constructor
    · simp [base,startX,startY,allSeg,low,high,bottom,top,hn1,Ne.symm hn1]
    · have he : n = n-1+1 := by omega
      simp [base,startX,startY,allSeg,low,high,bottom,top,Box.semi,Segment.len,
        hn1,Ne.symm hn1,htop]
      generalize n - 1 = m at he ⊢
      rw [he]
      ring
  have hZcard : Z.card = a+1 := by
    dsimp [Z]
    rw [card_image_iff.mpr hZi]
    simp
  have hYcard : Y.card = b+1 := by
    dsimp [Y]
    rw [card_image_iff.mpr hYi]
    simp
  have hZsum : (∑ p ∈ Z, p.semi) = 2*n+a-1 := by
    dsimp [Z]
    rw [sum_image hZi, sum_range_succ]
    have hu : (∑ i ∈ range a, (rodZ n a i).semi) = 3*a := by
      rw [show 3*a = ∑ _i ∈ range a, (3 : ℕ) by simp [mul_comm]]
      apply sum_congr rfl
      intro i hi
      have hil : i < a := mem_range.mp hi
      simp [rodZ,part,Box.semi,Segment.len,low,hil]
    rw [hu]
    simp [rodZ,part,Box.semi,Segment.len,low]
    omega
  have hYsum : (∑ p ∈ Y, p.semi) = 2*n+b-1 := by
    dsimp [Y]
    rw [sum_image hYi, sum_range_succ]
    have hu : (∑ i ∈ range b, (rodY n b i).semi) = 3*b := by
      rw [show 3*b = ∑ _i ∈ range b, (3 : ℕ) by simp [mul_comm]]
      apply sum_congr rfl
      intro i hi
      have hil : i < b := mem_range.mp hi
      simp [rodY,part,Box.semi,Segment.len,low,top,hil,htop]
    rw [hu]
    simp [rodY,part,Box.semi,Segment.len,low,top,htop]
    omega
  have hBZY : Disjoint (base n) (Z ∪ Y) := by
    apply disjoint_left.mpr
    intro p hp h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp hBZ hp h
    · exact disjoint_left.mp hBY hp h
  constructor
  · change (base n ∪ (Z ∪ Y)).card = _
    rw [card_union_of_disjoint hBZY,card_union_of_disjoint hZY,
      hbase.1,hZcard,hYcard]
    omega
  · change (∑ p ∈ base n ∪ (Z ∪ Y), p.semi) + 6 = _
    rw [sum_union hBZY,sum_union hZY,hZsum,hYsum]
    omega

end FaultFree

/- Source module Attainment -/
namespace FaultFree

/-- An actual fault-free tiling with exactly the conjectured interface area
exists throughout the linear range. This is the upper bound only. -/
theorem attains_range {n k : ℕ} (hn : 2 ≤ n) (hk : 5 ≤ k) (hk' : k ≤ 2*n+1) :
    Attains n k := by
  by_cases h5 : k = 5
  · rw [h5]
    exact five_attains n hn
  let a := min (k-6) (n-3)
  let b := k-6-a
  have ha : a+3 ≤ n := by unfold a; omega
  have hb : b+2 ≤ n := by unfold b a; omega
  have he : a+b+6 = k := by unfold b a; omega
  obtain ⟨hc,hs⟩ := layout_size ha hb
  rw [he] at hc hs
  exact ⟨layout n a b, layout_tiling ha hb, layout_free ha, hc, hs⟩

/-- The large-n quantifier of the original question for attainment. -/
theorem eventually_attains {k : ℕ} (hk : 5 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → Attains n k := by
  refine ⟨max 3 (k/2),by omega,?_⟩
  intro n hn
  exact attains_range (by omega) hk (by omega)

end FaultFree
#print axioms FaultFree.attains_range
#print axioms FaultFree.eventually_attains

/- Source module Estimates -/
/-!
# Arithmetic estimates for the fault-free lower bound

These lemmas isolate the polynomial and truncated-natural-number calculations
used by the geometric configuration analysis.  Their hypotheses deliberately
record the side-length and gap inequalities supplied by that analysis.
-/
namespace FaultFree

/-- The bilinear estimate for one anchored span in each coordinate direction. -/
theorem three_axes_estimate {n u v w : ℕ}
    (hu : 1 ≤ u) (hun : u ≤ n-1)
    (hv : 1 ≤ v) (hvn : v ≤ n-1)
    (hw : 1 ≤ w) (hwn : w ≤ n-1) :
    u*v + w*(n-v) + (n-w)*(n-u) + n ≤ n*n+1 := by
  have hnU : u ≤ n := by omega
  have hnV : v ≤ n := by omega
  have hnW : w ≤ n := by omega
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hnU,Nat.cast_sub hnV,
    Nat.cast_sub hnW,Nat.cast_one]
  by_cases hlow : v+w ≤ n
  · have hp := mul_nonneg (show (0:ℤ) ≤ (v:ℤ)-1 by omega)
      (show (0:ℤ) ≤ (w:ℤ)-1 by omega)
    have hq := mul_nonneg (show (0:ℤ) ≤ (u:ℤ)-1 by omega)
      (show (0:ℤ) ≤ (n:ℤ)-v-w by omega)
    linarith only [hp,hq]
  · have hp := mul_nonneg (show (0:ℤ) ≤ (n:ℤ)-1-v by omega)
      (show (0:ℤ) ≤ (n:ℤ)-1-w by omega)
    have hq := mul_nonneg (show (0:ℤ) ≤ (n:ℤ)-1-u by omega)
      (show (0:ℤ) ≤ (v:ℤ)+w-n by omega)
    linarith only [hp,hq]

/-- The three-axis estimate after replacing the three displayed shadow areas
by any smaller total spanning area. -/
theorem three_axes_upper {n u v w U : ℕ}
    (hu : 1 ≤ u) (hun : u ≤ n-1)
    (hv : 1 ≤ v) (hvn : v ≤ n-1)
    (hw : 1 ≤ w) (hwn : w ≤ n-1)
    (hU : U ≤ u*v+w*(n-v)+(n-w)*(n-u)) :
    U+n ≤ n*n+1 := by
  have h := three_axes_estimate hu hun hv hvn hw hwn
  omega

/-- At most two cross-sections, each losing one transverse unit, leave defect
at least `n`. -/
theorem two_spans_defect {n U : ℕ} (hn : 1 ≤ n)
    (hU : U ≤ n*(n-1)) :
    U+n ≤ n*n := by
  have hn1 : n-1+1=n := Nat.sub_add_cancel hn
  nlinarith

/-- One anchored cross-section leaves the stronger defect `2n-1`. -/
theorem one_span_defect {n U : ℕ} (hn : 2 ≤ n)
    (hU : U ≤ (n-1)*(n-1)) :
    U+2*n ≤ n*n+1 := by
  have hn1 : n-1+1=n := Nat.sub_add_cancel (by omega)
  nlinarith

end FaultFree

/- Source module Seam -/
namespace FaultFree
open Finset

theorem Tiling.owner {n : ℕ} {S : Finset Box} (h : Tiling n S)
    {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    ∃ p ∈ S, (x,y,z) ∈ p.cells := by
  rw [← mem_biUnion,h.2.2,mem_cells]
  exact ⟨⟨Nat.zero_le _,hx⟩,⟨Nat.zero_le _,hy⟩,⟨Nat.zero_le _,hz⟩⟩

end FaultFree

/- Source module Rotations -/
/-! # Cyclic symmetry of the cube -/
namespace FaultFree
open Finset

def Box.rot (p : Box) : Box := ⟨p.y,p.z,p.x⟩

theorem Box.rot_injective : Function.Injective Box.rot := by
  intro p q h
  cases p
  cases q
  simp only [Box.rot,Box.mk.injEq] at h
  simp only [Box.mk.injEq]
  exact ⟨h.2.2,h.1,h.2.1⟩

@[simp] theorem Box.mem_rot (p : Box) (v : Cell) :
    v ∈ p.rot.cells ↔ (v.2.2,v.1,v.2.1) ∈ p.cells := by
  simp only [mem_cells,Box.rot]
  omega

@[simp] theorem Box.semi_rot (p : Box) : p.rot.semi = p.semi := by
  simp only [Box.rot,Box.semi]
  ring

@[simp] theorem Box.spanned_rot (p : Box) (n : ℕ) :
    p.rot.spanned n = p.spanned n := by
  simp only [Box.rot,Box.spanned,mul_comm]
  ac_rfl

@[simp] theorem Box.shadow_rot (p : Box) (n : ℕ) :
    p.rot.shadow n = p.shadow n := by
  simp only [Box.rot,Box.shadow,mul_comm]
  ac_rfl

@[simp] theorem Box.surplus_rot (p : Box) (n : ℕ) :
    p.rot.surplus n = p.surplus n := by
  simp only [Box.surplus,Box.shadow_rot]

@[simp] theorem Box.corners_rot (p : Box) (n : ℕ) :
    p.rot.corners n = p.corners n := by
  simp only [Box.rot,Box.corners]
  ac_rfl

theorem Tiling.rot {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Tiling n (S.image Box.rot) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    have hg := ht.1 p hp
    exact ⟨hg.2.1,hg.2.2,hg.1⟩
  · intro r hr s hs hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    apply disjoint_left.mpr
    intro v hv hw
    exact disjoint_left.mp
      (ht.2.1 hp hq (fun he => hne (congrArg Box.rot he)))
      ((Box.mem_rot p v).mp hv) ((Box.mem_rot q v).mp hw)
  · ext v
    constructor
    · intro hv
      obtain ⟨r,hr,hv⟩ := mem_biUnion.mp hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      have hi : (v.2.2,v.1,v.2.1) ∈ (cube n).cells := by
        rw [← ht.2.2]
        exact mem_biUnion.mpr ⟨p,hp,(Box.mem_rot p v).mp hv⟩
      simp only [mem_cells,cube] at hi ⊢
      omega
    · intro hv
      have hi : (v.2.2,v.1,v.2.1) ∈ (cube n).cells := by
        simp only [mem_cells,cube] at hv ⊢
        omega
      rw [← ht.2.2] at hi
      obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨p.rot,mem_image.mpr ⟨p,hp,rfl⟩,
        (Box.mem_rot p v).mpr hi⟩

theorem Free.rot {n : ℕ} {S : Finset Box} (hf : Free n S) :
    Free n (S.image Box.rot) := by
  intro i hi hin
  obtain ⟨hx,hy,hz⟩ := hf i hi hin
  rcases hx with ⟨px,hpx,hxl,hxh⟩
  rcases hy with ⟨py,hpy,hyl,hyh⟩
  rcases hz with ⟨pz,hpz,hzl,hzh⟩
  exact ⟨⟨py.rot,mem_image.mpr ⟨py,hpy,rfl⟩,hyl,hyh⟩,
    ⟨pz.rot,mem_image.mpr ⟨pz,hpz,rfl⟩,hzl,hzh⟩,
    ⟨px.rot,mem_image.mpr ⟨px,hpx,rfl⟩,hxl,hxh⟩⟩

@[simp] theorem card_rot (S : Finset Box) :
    (S.image Box.rot).card = S.card :=
  card_image_of_injective _ Box.rot_injective

@[simp] theorem sum_semi_rot (S : Finset Box) :
    (∑ p ∈ S.image Box.rot, p.semi) = ∑ p ∈ S, p.semi := by
  rw [sum_image]
  · simp
  · exact fun _ _ _ _ h => Box.rot_injective h

end FaultFree


/- Source module NoDouble -/
/-!
# A nontrivial fault-free tiling has no box spanning two directions

If a box spans two directions, one of the ends of its remaining segment is
an interior coordinate (unless the box is the whole cube).  Fault-freeness
supplies a second box crossing that coordinate, and the two boxes then share
a cell.
-/
namespace FaultFree
open Finset

private theorem no_xy {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hf : Free n S) (hk : 2 ≤ S.card) {p : Box} (hp : p ∈ S) :
    ¬(p.x.spans n ∧ p.y.spans n) := by
  have hother : ∃ q ∈ S, q ≠ p := by
    by_contra h
    have hsub : S ⊆ {p} := by
      intro q hq
      simp only [mem_singleton]
      by_contra hqp
      exact h ⟨q, hq, hqp⟩
    have hc := card_le_card hsub
    simp only [card_singleton] at hc
    omega
  have hall : ¬(p.x.spans n ∧ p.y.spans n ∧ p.z.spans n) := by
    rintro ⟨hx,hy,hz⟩
    obtain ⟨q,hq,hqp⟩ := hother
    have hqg := ht.1 q hq
    have hvq : (q.x.lo,q.y.lo,q.z.lo) ∈ q.cells := by
      simp only [mem_cells]
      unfold Box.good Segment.good at hqg
      omega
    have hvp : (q.x.lo,q.y.lo,q.z.lo) ∈ p.cells := by
      simp only [mem_cells]
      unfold Segment.spans at hx hy hz
      unfold Box.good Segment.good at hqg
      omega
    exact disjoint_left.mp (ht.2.1 hp hq hqp.symm) hvp hvq
  have hxy : ¬(p.x.spans n ∧ p.y.spans n) := by
    rintro ⟨hx,hy⟩
    have hpg := ht.1 p hp
    have hnz : ¬ p.z.spans n := fun hz => hall ⟨hx,hy,hz⟩
    have hend : 0 < p.z.lo ∨ p.z.hi < n := by
      unfold Segment.spans at hnz
      unfold Box.good Segment.good at hpg
      omega
    rcases hend with hlo | hhi
    · obtain ⟨q,hq,hqz⟩ := (hf p.z.lo hlo (by
        unfold Box.good Segment.good at hpg
        omega)).2.2
      have hne : p ≠ q := by
        rintro rfl
        omega
      have hqg := ht.1 q hq
      have hvq : (q.x.lo,q.y.lo,p.z.lo) ∈ q.cells := by
        simp only [mem_cells]
        unfold Box.good Segment.good at hqg
        omega
      have hvp : (q.x.lo,q.y.lo,p.z.lo) ∈ p.cells := by
        simp only [mem_cells]
        unfold Segment.spans at hx hy
        unfold Box.good Segment.good at hpg hqg
        omega
      exact disjoint_left.mp (ht.2.1 hp hq hne) hvp hvq
    · obtain ⟨q,hq,hqz⟩ := (hf p.z.hi (by
        unfold Box.good Segment.good at hpg
        omega) hhi).2.2
      have hne : p ≠ q := by
        rintro rfl
        omega
      have hqg := ht.1 q hq
      have hvq : (q.x.lo,q.y.lo,p.z.hi-1) ∈ q.cells := by
        simp only [mem_cells]
        unfold Box.good Segment.good at hqg
        omega
      have hvp : (q.x.lo,q.y.lo,p.z.hi-1) ∈ p.cells := by
        simp only [mem_cells]
        unfold Segment.spans at hx hy
        unfold Box.good Segment.good at hpg hqg
        omega
      exact disjoint_left.mp (ht.2.1 hp hq hne) hvp hvq
  exact hxy

theorem Tiling.no_double {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hf : Free n S) (hk : 2 ≤ S.card) {p : Box} (hp : p ∈ S) :
    ¬(p.x.spans n ∧ p.y.spans n) ∧
      ¬(p.x.spans n ∧ p.z.spans n) ∧
      ¬(p.y.spans n ∧ p.z.spans n) := by
  have hr : p.rot ∈ S.image Box.rot := mem_image_of_mem _ hp
  have hrr : p.rot.rot ∈ (S.image Box.rot).image Box.rot := mem_image_of_mem _ hr
  have hzx := no_xy ht.rot.rot hf.rot.rot (by simpa using hk) hrr
  exact ⟨no_xy ht hf hk hp, fun h => hzx ⟨h.2,h.1⟩,
    no_xy ht.rot hf.rot (by simpa using hk) hr⟩

end FaultFree

/- Source module SpanCore -/
/-!
# Spanning boxes and the cost of a missing corner

For a spanning box, count both its surplus and its contribution to the
corner correction. Every such box contributes at least one unit. A spanning
box which does not own a corner contributes at least n-1 units.
-/
namespace FaultFree
open Finset

def Box.span (p : Box) (n : ℕ) : Prop :=
  p.x.spans n ∨ p.y.spans n ∨ p.z.spans n
instance (p : Box) (n : ℕ) : Decidable (p.span n) := by
  unfold Box.span
  infer_instance

def Box.single (p : Box) (n : ℕ) : Prop :=
  ¬(p.x.spans n ∧ p.y.spans n) ∧ ¬(p.x.spans n ∧ p.z.spans n) ∧
  ¬(p.y.spans n ∧ p.z.spans n)

def spansOf (n : ℕ) (S : Finset Box) := S.filter (fun p => p.span n)

abbrev U (n : ℕ) (S : Finset Box) := ∑ p ∈ S, p.spanned n
abbrev F (n : ℕ) (S : Finset Box) := ∑ p ∈ S, p.surplus n
abbrev C (n : ℕ) (S : Finset Box) := ∑ p ∈ S, (p.corners n - 1)
def Lower (n : ℕ) (S : Finset Box) := 5*n*n + n + S.card ≤ (∑ p ∈ S, p.semi) + 6

theorem Segment.full {a : Segment} {n : ℕ} (h : a.spans n) :
    a.len = n ∧ a.ends n = 2 ∧ ¬ a.inside n := by
  simp [Segment.len,Segment.ends,Segment.inside,h.1,h.2]

theorem Segment.short {a : Segment} {n : ℕ} (h : a.good n) (hs : ¬a.spans n) :
    a.len ≤ n-1 ∧ a.ends n ≤ 1 := by
  unfold Segment.spans at hs
  unfold Segment.good at h
  unfold Segment.len Segment.ends
  split_ifs <;> omega

theorem Box.corners_pos {p : Box} {n : ℕ} (hp : p.good n) :
    0 < p.corners n ↔ ¬p.x.inside n ∧ ¬p.y.inside n ∧ ¬p.z.inside n := by
  simp only [Nat.pos_iff_ne_zero,ne_eq,Box.corners,Nat.mul_eq_zero,Segment.noEnd hp.1,
    Segment.noEnd hp.2.1,Segment.noEnd hp.2.2,not_or,and_assoc]

theorem Box.two_corners {p : Box} {n : ℕ} (hs : p.span n) (hc : 0 < p.corners n) :
    2 ≤ p.corners n := by
  unfold corners at hc ⊢
  rcases hs with hx|hy|hz
  · rw [(Segment.full hx).2.1] at hc ⊢
    rw [mul_assoc] at hc ⊢
    omega
  · rw [(Segment.full hy).2.1,mul_comm _ 2,mul_assoc] at hc ⊢
    omega
  · rw [(Segment.full hz).2.1,mul_comm _ 2] at hc ⊢
    omega

theorem Box.shadow_large {p : Box} {n : ℕ} (hp : p.good n)
    (hs : p.span n) (hc : p.corners n = 0) : n ≤ p.shadow n := by
  have hx := Segment.pos hp.1
  have hy := Segment.pos hp.2.1
  have hz := Segment.pos hp.2.2
  have hf : p.x.inside n ∨ p.y.inside n ∨ p.z.inside n := by
    simp only [Box.corners,Nat.mul_eq_zero,Segment.noEnd hp.1,Segment.noEnd hp.2.1,
      Segment.noEnd hp.2.2,or_assoc] at hc
    exact hc
  unfold shadow
  rcases hs with h|h|h
  · obtain ⟨he,_,hn⟩ := Segment.full h
    rw [he]
    have h₁ := Nat.le_mul_of_pos_right n hy
    have h₂ := Nat.le_mul_of_pos_right n hz
    rcases hf with h'|h'|h'
    · exact False.elim (hn h')
    · rw [if_pos h']; omega
    · rw [if_pos h']; omega
  · obtain ⟨he,_,hn⟩ := Segment.full h
    rw [he]
    have h₁ := Nat.le_mul_of_pos_right n hz
    have h₂ := Nat.le_mul_of_pos_left n hx
    rcases hf with h'|h'|h'
    · rw [if_pos h']; omega
    · exact False.elim (hn h')
    · rw [if_pos h']; omega
  · obtain ⟨he,_,hn⟩ := Segment.full h
    rw [he]
    have h₁ := Nat.le_mul_of_pos_left n hy
    have h₂ := Nat.le_mul_of_pos_left n hx
    rcases hf with h'|h'|h'
    · rw [if_pos h']; omega
    · rw [if_pos h']; omega
    · exact False.elim (hn h')

theorem Box.volume_card (p : Box) :
    p.cells.card = p.x.len * (p.y.len * p.z.len) := by
  simp only [Box.cells,card_product,Segment.card_cells]

theorem Box.span_volume {n : ℕ} {p : Box} (hs : p.single n) (h : p.span n) :
    p.cells.card = n * p.spanned n := by
  rw [volume_card]
  rcases h with hx|hy|hz
  · have hy : ¬p.y.spans n := fun hy => hs.1 ⟨hx,hy⟩
    have hz : ¬p.z.spans n := fun hz => hs.2.1 ⟨hx,hz⟩
    simp [Box.spanned,hx,hy,hz,(Segment.full hx).1]
  · have hx : ¬p.x.spans n := fun hx => hs.1 ⟨hx,hy⟩
    have hz : ¬p.z.spans n := fun hz => hs.2.2 ⟨hy,hz⟩
    simp [Box.spanned,hx,hy,hz,(Segment.full hy).1]
    ring
  · have hx : ¬p.x.spans n := fun hx => hs.2.1 ⟨hx,hz⟩
    have hy : ¬p.y.spans n := fun hy => hs.2.2 ⟨hy,hz⟩
    simp [Box.spanned,hx,hy,hz,(Segment.full hz).1]
    ring

theorem U_eq (n : ℕ) (S : Finset Box) :
    U n S = ∑ p ∈ spansOf n S, p.spanned n := by
  unfold spansOf U
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro p _
  by_cases h : p.span n
  · rw [if_pos h]
  rw [if_neg h]
  simp only [Box.span,not_or] at h
  simp [Box.spanned,h.1,h.2.1,h.2.2]

theorem Tiling.volume_bound {n : ℕ} {S : Finset Box} (h : Tiling n S) (hn : 0 < n)
    (hs : ∀ p ∈ S, p.single n) :
    U n S ≤ n*n ∧ ((spansOf n S).card < S.card → U n S < n*n) := by
  have hsum : (∑ p ∈ S, p.cells.card) = n*(n*n) := by
    rw [← card_biUnion h.2.1,h.2.2,Box.volume_card]
    simp [cube,Segment.len]
  have hpoint : ∀ p ∈ S, n*p.spanned n + (if p.span n then 0 else 1) ≤ p.cells.card := by
    intro p hp
    by_cases hsp : p.span n
    · rw [if_pos hsp,Box.span_volume (hs p hp) hsp,add_zero]
    · rw [if_neg hsp]
      simp only [Box.span,not_or] at hsp
      have hg := h.1 p hp
      simp only [Box.spanned,if_neg hsp.1,if_neg hsp.2.1,if_neg hsp.2.2,
        add_zero,mul_zero,zero_add,Box.volume_card]
      exact Nat.mul_pos (Segment.pos hg.1) (Nat.mul_pos (Segment.pos hg.2.1) (Segment.pos hg.2.2))
  have hh := sum_le_sum hpoint
  have ht : (∑ p ∈ S, if p.span n then 0 else 1) + (spansOf n S).card = S.card := by
    unfold spansOf
    rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    calc
      _ = ∑ _p ∈ S, (1 : ℕ) := by
        refine sum_congr rfl ?_
        intro p _
        split_ifs <;> simp
      _ = S.card := by simp
  rw [sum_add_distrib,← mul_sum,hsum] at hh
  unfold U
  constructor
  · exact Nat.le_of_mul_le_mul_left (by omega) hn
  · intro hc
    exact Nat.lt_of_mul_lt_mul_left (show n * (∑ p ∈ S, p.spanned n) < n*(n*n) by omega)

theorem Tiling.spanning_cost {n : ℕ} {S : Finset Box} (h : Tiling n S) (hn : 3 ≤ n) :
    (spansOf n S).card ≤ F n S + C n S ∧
    (∀ q ∈ spansOf n S, q.corners n = 0 →
        (spansOf n S).card + (n-2) ≤ F n S + C n S) := by
  have haux : ∀ q : Box, (q ∈ spansOf n S → q.corners n = 0) →
      (spansOf n S).card + (if q ∈ spansOf n S then n-2 else 0) ≤ F n S + C n S := by
    intro q hq
    have hcost : ∀ p ∈ S, (if p.span n then 1 else 0) +
        (if p = q then (if q ∈ spansOf n S then n-2 else 0) else 0)
          ≤ p.surplus n + (p.corners n - 1) := by
      intro p hp
      by_cases he : p = q
      · subst p
        rw [if_pos rfl]
        by_cases hsp : q.span n
        · have hm : q ∈ spansOf n S := mem_filter.mpr ⟨hp,hsp⟩
          rw [if_pos hsp,if_pos hm]
          have hc := Box.shadow_large (h.1 q hp) hsp (hq hm)
          unfold Box.surplus
          omega
        · have hm : q ∉ spansOf n S := fun hm => hsp (mem_filter.mp hm).2
          simp [hm,hsp]
      · rw [if_neg he]
        by_cases hsp : p.span n
        · rw [if_pos hsp]
          by_cases hc : p.corners n = 0
          · have hh := Box.shadow_large (h.1 p hp) hsp hc
            unfold Box.surplus
            omega
          · have hh := Box.two_corners hsp (by omega)
            omega
        · simp [hsp]
    have hh := sum_le_sum hcost
    have hc : (∑ p ∈ S, if p.span n then 1 else 0) = (spansOf n S).card := by
      simp [spansOf]
    rw [sum_add_distrib,sum_add_distrib,hc,sum_ite_eq'] at hh
    unfold F C
    by_cases hm : q ∈ S
    · simpa only [if_pos hm] using hh
    · have hx : q ∉ spansOf n S := fun hx => hm (mem_filter.mp hx).1
      simpa only [if_neg hm,if_neg hx] using hh
  constructor
  · let q : Box := ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩⟩
    have hno : q ∉ spansOf n S := by
      intro hq
      have hf := (mem_filter.mp hq).2
      simp [q,Box.span,Segment.spans] at hf
    simpa only [if_neg hno,add_zero] using haux q (fun hq => False.elim (hno hq))
  · intro q hq hc
    simpa only [if_pos hq] using haux q (fun _ => hc)

theorem Tiling.floating_span {n : ℕ} {S : Finset Box} (h : Tiling n S) (hn : 3 ≤ n)
    (hk : 4 ≤ S.card) (hs : ∀ p ∈ S, p.single n) (ht : 3 ≤ (spansOf n S).card)
    {q : Box} (hq : q ∈ spansOf n S) (hc : q.corners n = 0) : Lower n S := by
  apply (h.lower_iff (by omega)).mpr
  obtain ⟨hu,hu'⟩ := h.volume_bound (by omega) hs
  have hh := (h.spanning_cost hn).2 q hq hc
  change U n S + n + 2 ≤ n*n + F n S + C n S
  by_cases ht' : (spansOf n S).card < S.card
  · have := hu' ht'; omega
  · omega
end FaultFree

/- Source module Flip -/
/-! # Reflection in `z` combined with interchange of `x` and `y` -/
namespace FaultFree
open Finset

def Segment.rev (a : Segment) (n : ℕ) : Segment := ⟨n-a.hi,n-a.lo⟩

def Box.flip (n : ℕ) (p : Box) : Box := ⟨p.y,p.x,p.z.rev n⟩

theorem Segment.good_rev {a : Segment} {n : ℕ} (h : a.good n) :
    (a.rev n).good n := by
  simp only [Segment.good,Segment.rev] at h ⊢
  omega

@[simp] theorem Segment.rev_rev {a : Segment} {n : ℕ} (h : a.good n) :
    (a.rev n).rev n = a := by
  cases a
  simp only [Segment.good,Segment.rev,Segment.mk.injEq] at h ⊢
  omega

@[simp] theorem Segment.len_rev {a : Segment} {n : ℕ} (h : a.good n) :
    (a.rev n).len = a.len := by
  simp only [Segment.good,Segment.rev,Segment.len] at h ⊢
  omega

theorem Box.good_flip {p : Box} {n : ℕ} (h : p.good n) :
    (p.flip n).good n := ⟨h.2.1,h.1,Segment.good_rev h.2.2⟩

@[simp] theorem Box.flip_flip {p : Box} {n : ℕ} (h : p.good n) :
    (p.flip n).flip n = p := by
  simp only [Box.flip,Segment.rev_rev h.2.2]

theorem Box.flip_injective_on {n : ℕ} {S : Finset Box}
    (h : ∀ p ∈ S, p.good n) : Set.InjOn (Box.flip n) S := by
  intro p hp q hq he
  calc
    p = (p.flip n).flip n := (Box.flip_flip (h p hp)).symm
    _ = (q.flip n).flip n := congrArg (Box.flip n) he
    _ = q := Box.flip_flip (h q hq)

@[simp] theorem Box.mem_flip {p : Box} {n : ℕ} (hp : p.good n)
    (v : Cell) (hv : v.2.2 < n) :
    v ∈ (p.flip n).cells ↔ (v.2.1,v.1,n-1-v.2.2) ∈ p.cells := by
  simp only [mem_cells,Box.flip,Segment.rev]
  unfold Box.good Segment.good at hp
  omega

@[simp] theorem Box.semi_flip {p : Box} {n : ℕ} (hp : p.good n) :
    (p.flip n).semi = p.semi := by
  have hz := Segment.len_rev hp.2.2
  simp only [Box.flip,Box.semi]
  rw [hz]
  ring

theorem Tiling.flip {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Tiling n (S.image (Box.flip n)) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact Box.good_flip (ht.1 p hp)
  · intro r hr s hs hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    have hpg := ht.1 p hp
    have hqg := ht.1 q hq
    apply disjoint_left.mpr
    intro v hv hw
    have hvn : v.2.2 < n := by
      have hg := Box.good_flip hpg
      simp only [mem_cells] at hv
      unfold Box.good Segment.good at hg
      omega
    exact disjoint_left.mp
      (ht.2.1 hp hq (fun he => hne (congrArg (Box.flip n) he)))
      ((Box.mem_flip hpg v hvn).mp hv) ((Box.mem_flip hqg v hvn).mp hw)
  · ext v
    constructor
    · intro hv
      obtain ⟨r,hr,hv⟩ := mem_biUnion.mp hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      have hpg := ht.1 p hp
      have hvn : v.2.2 < n := by
        have hg := Box.good_flip hpg
        simp only [mem_cells] at hv
        unfold Box.good Segment.good at hg
        omega
      have hi : (v.2.1,v.1,n-1-v.2.2) ∈ (cube n).cells := by
        rw [← ht.2.2]
        exact mem_biUnion.mpr ⟨p,hp,(Box.mem_flip hpg v hvn).mp hv⟩
      simp only [mem_cells,cube] at hi ⊢
      omega
    · intro hv
      have hvn : v.2.2 < n := by
        simp only [mem_cells,cube] at hv
        omega
      have hi : (v.2.1,v.1,n-1-v.2.2) ∈ (cube n).cells := by
        simp only [mem_cells,cube] at hv ⊢
        omega
      rw [← ht.2.2] at hi
      obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨p.flip n,mem_image.mpr ⟨p,hp,rfl⟩,
        (Box.mem_flip (ht.1 p hp) v hvn).mpr hi⟩

theorem Free.flip {n : ℕ} {S : Finset Box} (ht : Tiling n S) (hf : Free n S) :
    Free n (S.image (Box.flip n)) := by
  intro i hi hin
  obtain ⟨hx,hy,_⟩ := hf i hi hin
  have hj : 0 < n-i ∧ n-i < n := by omega
  obtain ⟨_,_,hz⟩ := hf (n-i) hj.1 hj.2
  rcases hx with ⟨px,hpx,hxl,hxh⟩
  rcases hy with ⟨py,hpy,hyl,hyh⟩
  rcases hz with ⟨pz,hpz,hzl,hzh⟩
  have hzg := (ht.1 pz hpz).2.2
  refine ⟨⟨py.flip n,mem_image.mpr ⟨py,hpy,rfl⟩,hyl,hyh⟩,
    ⟨px.flip n,mem_image.mpr ⟨px,hpx,rfl⟩,hxl,hxh⟩,?_⟩
  refine ⟨pz.flip n,mem_image.mpr ⟨pz,hpz,rfl⟩,?_⟩
  simp only [Box.flip,Segment.rev]
  unfold Segment.good at hzg
  omega

@[simp] theorem card_flip {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    (S.image (Box.flip n)).card = S.card :=
  card_image_iff.mpr (Box.flip_injective_on ht.1)

theorem lower_flip {n : ℕ} {S : Finset Box} (ht : Tiling n S) :
    Lower n (S.image (Box.flip n)) ↔ Lower n S := by
  have hs : (∑ p ∈ S.image (Box.flip n), p.semi) = ∑ p ∈ S, p.semi := by
    rw [sum_image (Box.flip_injective_on ht.1)]
    exact sum_congr rfl (fun p hp => Box.semi_flip (ht.1 p hp))
  unfold Lower
  rw [card_flip ht,hs]

end FaultFree


/- Source module FewSpans -/
/-!
# Reducing a hypothetical counterexample to anchored spans

Disjoint boxes are separated along some axis. For two spanning boxes,
their combined shadow is at most n(n-1), regardless of their directions.
-/
namespace FaultFree
open Finset

def Segment.apart (a b : Segment) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

theorem Segment.apart_sum {n : ℕ} {a b : Segment} (ha : a.good n) (hb : b.good n)
    (h : a.apart b) : a.len+b.len ≤ n := by
  unfold good at ha hb
  unfold apart at h
  unfold len
  omega

theorem Tiling.separated {n : ℕ} {S : Finset Box} (h : Tiling n S)
    {p q : Box} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    p.x.apart q.x ∨ p.y.apart q.y ∨ p.z.apart q.z := by
  by_contra hn
  have hp' := h.1 p hp
  have hq' := h.1 q hq
  simp only [Segment.apart,Box.good,Segment.good] at hp' hq' hn
  let v : Cell := (max p.x.lo q.x.lo,max p.y.lo q.y.lo,max p.z.lo q.z.lo)
  have hv : v ∈ p.cells := by simp only [mem_cells,v]; omega
  have hw : v ∈ q.cells := by simp only [mem_cells,v]; omega
  exact disjoint_left.mp (h.2.1 hp hq hne) hv hw

theorem Box.single_rot {p : Box} {n : ℕ} (hs : p.single n) : p.rot.single n :=
  ⟨hs.2.2, fun h => hs.1 ⟨h.2,h.1⟩,fun h => hs.2.1 ⟨h.2,h.1⟩⟩

theorem Box.good_rot {p : Box} {n : ℕ} (h : p.good n) : p.rot.good n :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem Box.bound_x {p : Box} {n : ℕ} (h : p.good n) (hs : p.single n)
    (hx : ¬p.x.spans n) : p.spanned n ≤ p.x.len*(n-1) := by
  by_cases hy : p.y.spans n
  · have hz : ¬p.z.spans n := fun hz => hs.2.2 ⟨hy,hz⟩
    simpa [spanned,hx,hy,hz] using Nat.mul_le_mul_left p.x.len (Segment.short h.2.2 hz).1
  by_cases hz : p.z.spans n
  · simpa [spanned,hx,hy,hz] using Nat.mul_le_mul_left p.x.len (Segment.short h.2.1 hy).1
  simp [spanned,hx,hy,hz]

theorem Box.bound_one {p : Box} {n : ℕ} (h : p.good n) (hs : p.single n) :
    p.spanned n ≤ (n-1)*(n-1) := by
  by_cases hx : p.x.spans n
  · have hy : ¬p.y.spans n := fun hy => hs.1 ⟨hx,hy⟩
    have hh := Box.bound_x (Box.good_rot h) (Box.single_rot hs) hy
    rw [spanned_rot] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Segment.short h.2.1 hy).1)
  exact (bound_x h hs hx).trans (Nat.mul_le_mul_right _ (Segment.short h.1 hx).1)

theorem two_bound_x {p q : Box} {n : ℕ} (hp : p.good n) (hq : q.good n)
    (hs : p.single n) (ht : q.single n) (hd : p.x.apart q.x) :
    p.spanned n + q.spanned n ≤ n*(n-1) := by
  have hadd := Segment.apart_sum hp.1 hq.1 hd
  have ha := Segment.pos hp.1
  have hb := Segment.pos hq.1
  have hpx : ¬p.x.spans n := by intro h; have := (Segment.full h).1; omega
  have hqx : ¬q.x.spans n := by intro h; have := (Segment.full h).1; omega
  calc
    _ ≤ p.x.len*(n-1)+q.x.len*(n-1) :=
      Nat.add_le_add (Box.bound_x hp hs hpx) (Box.bound_x hq ht hqx)
    _ = (p.x.len+q.x.len)*(n-1) := by rw [add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hadd

theorem Tiling.bound_two {n : ℕ} {S : Finset Box} (h : Tiling n S)
    (hs : ∀ p ∈ S, p.single n) {p q : Box} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    p.spanned n + q.spanned n ≤ n*(n-1) := by
  have hp' := h.1 p hp
  have hq' := h.1 q hq
  have ha := hs p hp
  have hb := hs q hq
  rcases h.separated hp hq hne with h₁|h₂|h₃
  · exact two_bound_x hp' hq' ha hb h₁
  · simpa only [Box.spanned_rot] using two_bound_x (Box.good_rot hp') (Box.good_rot hq')
      (Box.single_rot ha) (Box.single_rot hb) h₂
  · simpa only [Box.spanned_rot] using two_bound_x (Box.good_rot (Box.good_rot hp'))
      (Box.good_rot (Box.good_rot hq')) (Box.single_rot (Box.single_rot ha))
      (Box.single_rot (Box.single_rot hb)) h₃

theorem Tiling.few_spans {n : ℕ} {S : Finset Box} (h : Tiling n S) (hn : 3 ≤ n)
    (hs : ∀ p ∈ S, p.single n) (ht : (spansOf n S).card ≤ 2) : Lower n S := by
  apply (h.lower_iff (by omega)).mpr
  change U n S + n + 2 ≤ n*n + F n S + C n S
  have hcost := (h.spanning_cost hn).1
  have hsum := U_eq n S
  have hm : ∀ p ∈ spansOf n S, p ∈ S := fun _ hp => (mem_filter.mp hp).1
  interval_cases hv : (spansOf n S).card
  · rw [card_eq_zero.mp hv,sum_empty] at hsum
    have hsq : n+2 ≤ n*n := by nlinarith
    omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp hv
    have hpS := hm p (by simp [hp])
    rw [hp,sum_singleton] at hsum
    have hu := one_span_defect (by omega : 2 ≤ n) (Box.bound_one (h.1 p hpS) (hs p hpS))
    omega
  · obtain ⟨p,q,hne,hpq⟩ := card_eq_two.mp hv
    have hpS := hm p (by simp [hpq])
    have hqS := hm q (by simp [hpq])
    rw [hpq,sum_pair hne] at hsum
    have hu := two_spans_defect (by omega : 1 ≤ n) (h.bound_two hs hpS hqS hne)
    omega

/-- Hypotheses for the geometric part of the lower bound, by contradiction. -/
structure Counter (n : ℕ) (S : Finset Box) : Prop where
  big : 3 ≤ n
  size : 4 ≤ S.card
  tile : Tiling n S
  free : Free n S
  fails : ¬Lower n S

namespace Counter
variable {n : ℕ} {S : Finset Box} (h : Counter n S)
include h

theorem single (p : Box) (hp : p ∈ S) : p.single n :=
  h.tile.no_double h.free (le_trans (by decide : 2 ≤ 4) h.size) hp

theorem many : 3 ≤ (spansOf n S).card := by
  by_contra he
  exact h.fails (h.tile.few_spans h.big h.single (by omega))

theorem anchored {p : Box} (hp : p ∈ S) (hsp : p.span n) : 0 < p.corners n := by
  by_contra hc
  have hq : p ∈ spansOf n S := mem_filter.mpr ⟨hp,hsp⟩
  exact h.fails (h.tile.floating_span h.big h.size h.single h.many hq (by omega))

theorem count : (spansOf n S).card ≤ C n S := by
  have hle : ∀ p ∈ S, (if p.span n then 1 else 0) ≤ p.corners n-1 := by
    intro p hp
    by_cases hs : p.span n
    · have hh := Box.two_corners hs (h.anchored hp hs)
      rw [if_pos hs]; omega
    · simp [hs]
  simpa [spansOf,C] using sum_le_sum hle

theorem needs_area : n*n + F n S + C n S < U n S + n + 2 :=
  lt_of_not_ge (fun he => h.fails ((h.tile.lower_iff (by have := h.big; omega)).mpr he))

theorem dense : n*n < U n S + n := by
  have h₁ := h.needs_area
  have h₂ := h.count
  have hh := h.many
  omega

theorem rot : Counter n (S.image Box.rot) :=
  ⟨h.big,by simpa using h.size,h.tile.rot,h.free.rot,by simpa [Lower] using h.fails⟩

end Counter
end FaultFree

/- Source module ThreeAxes -/
/-!
# Spanning boxes in three directions

If all three directions occur, the transverse intervals of any two
spanners of different directions must be separated on the remaining axis.
Anchoring then forces uniqueness in each direction.
-/
namespace FaultFree
open Finset

theorem Segment.apart_symm {a b : Segment} (h : a.apart b) : b.apart a :=
  Or.symm h

theorem Segment.common_opponent {a b c : Segment} {n : ℕ}
    (ha : a.good n) (hb : b.good n) (hc : c.good n)
    (ha' : ¬a.inside n) (hb' : ¬b.inside n) (hc' : ¬c.inside n)
    (hac : a.apart c) (hbc : b.apart c) : ¬a.apart b := by
  unfold Segment.good at ha hb hc
  unfold Segment.inside at ha' hb' hc'
  unfold Segment.apart at hac hbc ⊢
  omega

theorem mem_rotated {p : Box} {S : Finset Box} (hp : p ∈ S) : p.rot ∈ S.image Box.rot :=
  mem_image_of_mem _ hp

theorem Box.x_area {p : Box} {n : ℕ} (hs : p.single n) (hx : p.x.spans n) :
    p.spanned n = p.y.len*p.z.len := by
  have hy : ¬p.y.spans n := fun hy => hs.1 ⟨hx,hy⟩
  have hz : ¬p.z.spans n := fun hz => hs.2.1 ⟨hx,hz⟩
  simp [Box.spanned,hx,hy,hz]

theorem Box.y_area {p : Box} {n : ℕ} (hs : p.single n) (hy : p.y.spans n) :
    p.spanned n = p.x.len*p.z.len := by
  have hx : ¬p.x.spans n := fun hx => hs.1 ⟨hx,hy⟩
  have hz : ¬p.z.spans n := fun hz => hs.2.2 ⟨hy,hz⟩
  simp [Box.spanned,hx,hy,hz]

theorem Box.z_area {p : Box} {n : ℕ} (hs : p.single n) (hz : p.z.spans n) :
    p.spanned n = p.x.len*p.y.len := by
  have hx : ¬p.x.spans n := fun hx => hs.2.1 ⟨hx,hz⟩
  have hy : ¬p.y.spans n := fun hy => hs.2.2 ⟨hy,hz⟩
  simp [Box.spanned,hx,hy,hz]

namespace Counter
variable {n : ℕ} {S : Finset Box} (h : Counter n S)
include h

theorem ends {p : Box} (hp : p ∈ S) (hs : p.span n) :
    ¬p.x.inside n ∧ ¬p.y.inside n ∧ ¬p.z.inside n :=
  (Box.corners_pos (h.tile.1 p hp)).mp (h.anchored hp hs)

theorem xy_sep {a b : Box} (ha : a ∈ S) (hb : b ∈ S)
    (hx : a.x.spans n) (hy : b.y.spans n) : a.z.apart b.z := by
  have hne : a ≠ b := by
    rintro rfl
    exact (h.single a ha).1 ⟨hx,hy⟩
  have hs := h.tile.separated ha hb hne
  have hga := (h.tile.1 a ha).2.1
  have hgb := (h.tile.1 b hb).1
  unfold Segment.good at hga hgb
  unfold Segment.spans at hx hy
  unfold Segment.apart at hs ⊢
  omega

theorem xz_sep {a c : Box} (ha : a ∈ S) (hc : c ∈ S)
    (hx : a.x.spans n) (hz : c.z.spans n) : a.y.apart c.y :=
  Segment.apart_symm (h.rot.rot.xy_sep (mem_rotated (mem_rotated hc))
    (mem_rotated (mem_rotated ha)) hz hx)

theorem yz_sep {b c : Box} (hb : b ∈ S) (hc : c ∈ S)
    (hy : b.y.spans n) (hz : c.z.spans n) : b.x.apart c.x :=
  h.rot.xy_sep (mem_rotated hb) (mem_rotated hc) hy hz

theorem x_unique {a p b c : Box} (ha : a ∈ S) (hp : p ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : a.x.spans n) (hx' : p.x.spans n) (hy : b.y.spans n) (hz : c.z.spans n) :
    p = a := by
  have ha' := h.ends ha (Or.inl hx)
  have hp' := h.ends hp (Or.inl hx')
  have hb' := h.ends hb (Or.inr (Or.inl hy))
  have hc' := h.ends hc (Or.inr (Or.inr hz))
  have hg := h.tile.1
  have hnoty := Segment.common_opponent (hg p hp).2.1 (hg a ha).2.1 (hg c hc).2.1
    hp'.2.1 ha'.2.1 hc'.2.1 (h.xz_sep hp hc hx' hz) (h.xz_sep ha hc hx hz)
  have hnotz := Segment.common_opponent (hg p hp).2.2 (hg a ha).2.2 (hg b hb).2.2
    hp'.2.2 ha'.2.2 hb'.2.2 (h.xy_sep hp hb hx' hy) (h.xy_sep ha hb hx hy)
  by_contra he
  have hax := (h.tile.separated hp ha he).resolve_right (fun h' => h'.elim hnoty hnotz)
  have hn := h.big
  unfold Segment.spans at hx hx'
  unfold Segment.apart at hax
  omega

theorem three_axes {a b c : Box} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : a.x.spans n) (hy : b.y.spans n) (hz : c.z.spans n) : False := by
  have he : spansOf n S = {a,b,c} := by
    ext p
    simp only [spansOf,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hp,hsp⟩
      rcases hsp with hx'|hy'|hz'
      · exact Or.inl (h.x_unique ha hp hb hc hx hx' hy hz)
      · exact Or.inr (Or.inl (Box.rot_injective (h.rot.x_unique (mem_rotated hb)
          (mem_rotated hp) (mem_rotated hc) (mem_rotated ha) hy hy' hz hx)))
      · exact Or.inr (Or.inr (Box.rot_injective (Box.rot_injective (h.rot.rot.x_unique
          (mem_rotated (mem_rotated hc)) (mem_rotated (mem_rotated hp))
          (mem_rotated (mem_rotated ha)) (mem_rotated (mem_rotated hb)) hz hz' hx hy))))
    · rintro (rfl|rfl|rfl)
      · exact ⟨ha,Or.inl hx⟩
      · exact ⟨hb,Or.inr (Or.inl hy)⟩
      · exact ⟨hc,Or.inr (Or.inr hz)⟩
  have hab : a ≠ b := by rintro rfl; exact (h.single a ha).1 ⟨hx,hy⟩
  have hac : a ≠ c := by rintro rfl; exact (h.single a ha).2.1 ⟨hx,hz⟩
  have hbc : b ≠ c := by rintro rfl; exact (h.single b hb).2.2 ⟨hy,hz⟩
  have ga := h.tile.1 a ha
  have gb := h.tile.1 b hb
  have gc := h.tile.1 c hc
  have dy := Segment.apart_sum ga.2.1 gc.2.1 (h.xz_sep ha hc hx hz)
  have dz := Segment.apart_sum ga.2.2 gb.2.2 (h.xy_sep ha hb hx hy)
  have dx := Segment.apart_sum gb.1 gc.1 (h.yz_sep hb hc hy hz)
  have hu := Segment.pos ga.2.1
  have hv := Segment.pos ga.2.2
  have hw := Segment.pos gb.1
  have hu' := Segment.pos gc.2.1
  have hv' := Segment.pos gb.2.2
  have hw' := Segment.pos gc.1
  have hsum := U_eq n S
  rw [he,sum_insert (by simp [hab,hac]),sum_pair hbc,
    Box.x_area (h.single a ha) hx,Box.y_area (h.single b hb) hy,
    Box.z_area (h.single c hc) hz,← add_assoc] at hsum
  have hU : U n S ≤ a.y.len*a.z.len + b.x.len*(n-a.z.len) +
      (n-b.x.len)*(n-a.y.len) := by
    rw [hsum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul (by omega) (by omega))
  have hh := three_axes_upper hu (by omega) hv (by omega) hw (by omega) hU
  have h₁ := h.needs_area
  have h₂ := h.count
  have h₃ := h.many
  omega
end Counter
end FaultFree

/- Source module Slices -/
/-!
# Clean slices

At a fixed x-coordinate the remaining rectangles partition a square.
If none floats in y or z, each slice rectangle owns a corner. A rectangle
spanning y owns at least two. Counting corners limits how many members
of the slice can fail to span x.
-/
namespace FaultFree
open Finset

def slice (i : ℕ) (S : Finset Box) := S.filter (fun p => i ∈ p.x.cells)
def X (n : ℕ) (S : Finset Box) := S.filter (fun p => p.x.spans n)
def Y (n : ℕ) (S : Finset Box) := S.filter (fun p => p.y.spans n)
def Z (n : ℕ) (S : Finset Box) := S.filter (fun p => p.z.spans n)
def Clean (n i : ℕ) (S : Finset Box) := ∀ p ∈ slice i S, ¬p.transverse n

def sliceWeight (n i : ℕ) (v : Cell) :=
  (if v.1 = i then 1 else 0) * (edge n v.2.1 * edge n v.2.2)

theorem Box.slice_corners {n : ℕ} {p : Box} (hg : p.good n) (i : ℕ) :
    ∑ v ∈ p.cells, sliceWeight n i v =
    if i ∈ p.x.cells then p.y.ends n * p.z.ends n else 0 := by
  have aux (x : ℕ) :
      (∑ yz ∈ p.y.cells ×ˢ p.z.cells, sliceWeight n i (x,yz)) =
        if x = i then p.y.ends n * p.z.ends n else 0 := by
    by_cases he : x = i
    · simp only [sliceWeight,if_pos he,one_mul,sum_product,← mul_sum,← sum_mul,
        Segment.sum_edge hg.2.1,Segment.sum_edge hg.2.2]
    · simp [sliceWeight,he]
  unfold Box.cells
  rw [sum_product]
  simp_rw [aux]
  rw [sum_ite_eq']

theorem Tiling.slice_corners {n i : ℕ} {S : Finset Box} (h : Tiling n S)
    (hi : i < n) :
    ∑ p ∈ slice i S, p.y.ends n * p.z.ends n = 4 := by
  have hc : (cube n).good n := by simp [cube,Box.good,Segment.good]; omega
  unfold slice
  rw [sum_filter]
  calc
    _ = ∑ p ∈ S, ∑ v ∈ p.cells, sliceWeight n i v :=
      sum_congr rfl (fun p hp => (Box.slice_corners (h.1 p hp) i).symm)
    _ = 4 := by
      rw [← sum_biUnion h.2.1,h.2.2,Box.slice_corners hc]
      norm_num [Segment.cells,Segment.ends,cube,hi]

theorem Tiling.clean_count {n i : ℕ} {S : Finset Box} (h : Tiling n S)
    (hi : i < n) (hc : Clean n i S) :
    (slice i S).card + (Y n (slice i S)).card ≤ 4 := by
  have hc' : ∀ p ∈ slice i S, 1 + (if p.y.spans n then 1 else 0) ≤
      p.y.ends n * p.z.ends n := by
    intro p hp
    have hg := h.1 p (mem_filter.mp hp).1
    have htr := hc p hp
    unfold Box.transverse at htr
    have hy : 1 ≤ p.y.ends n := Nat.pos_of_ne_zero
      (fun he => htr (Or.inl ((Segment.noEnd hg.2.1).mp he)))
    have hz : 1 ≤ p.z.ends n := Nat.pos_of_ne_zero
      (fun he => htr (Or.inr ((Segment.noEnd hg.2.2).mp he)))
    have hle := Nat.le_mul_of_pos_right (p.y.ends n) hz
    by_cases hs : p.y.spans n
    · have he := (Segment.full hs).2.1
      rw [if_pos hs]; omega
    · rw [if_neg hs]; omega
  have hh := sum_le_sum hc'
  rw [sum_add_distrib,h.slice_corners hi] at hh
  simpa [Y] using hh

theorem X_subset_slice {n i : ℕ} {S : Finset Box} (hi : i < n) :
    X n S ⊆ slice i S := by
  intro p hp
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,by simp [Segment.cells,hx.1,hx.2,hi]⟩

theorem Tiling.slice_cover {n i : ℕ} {S : Finset Box} (h : Tiling n S)
    (hi : i < n) (y z : ℕ) (hy : y < n) (hz : z < n) :
    ∃ p ∈ slice i S, p.y.lo ≤ y ∧ y < p.y.hi ∧ p.z.lo ≤ z ∧ z < p.z.hi := by
  obtain ⟨p,hp,hv⟩ := h.owner hi hy hz
  simp only [mem_cells] at hv
  exact ⟨p,mem_filter.mpr ⟨hp,mem_Ico.mpr hv.1⟩,hv.2.1.1,hv.2.1.2,hv.2.2⟩

theorem Tiling.slice_sep {n i : ℕ} {S : Finset Box} (h : Tiling n S)
    (p : Box) (hp : p ∈ slice i S) (q : Box) (hq : q ∈ slice i S) (hne : p ≠ q) :
    p.y.apart q.y ∨ p.z.apart q.z := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  apply (h.separated hp hq hne).resolve_left
  simp only [Segment.cells,mem_Ico] at hp' hq'
  unfold Segment.apart
  omega

/-- With at most one non-x-spanning rectangle on a slice, the yz shadow
of every box lies in a single member of that slice. -/
theorem Tiling.slice_project {n i : ℕ} {S : Finset Box} (h : Tiling n S)
    (hi : i < n) (hsmall : (slice i S \ X n S).card ≤ 1)
    {p : Box} (hp : p ∈ S) :
    ∃ q ∈ slice i S, q.y.lo ≤ p.y.lo ∧ p.y.hi ≤ q.y.hi ∧
      q.z.lo ≤ p.z.lo ∧ p.z.hi ≤ q.z.hi := by
  by_cases hx : p.x.spans n
  · exact ⟨p,X_subset_slice hi (mem_filter.mpr ⟨hp,hx⟩),le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hg := h.1 p hp
  unfold Box.good Segment.good at hg
  have outside : ∀ q ∈ slice i S, ¬p.y.apart q.y → ¬p.z.apart q.z → q ∈ slice i S \ X n S := by
    intro q hq hy hz
    refine mem_sdiff.mpr ⟨hq,?_⟩
    intro hX
    obtain ⟨hq',hspan⟩ := mem_filter.mp hX
    have hne : p ≠ q := by rintro rfl; exact hx hspan
    have hd := (h.separated hp hq' hne).resolve_right (fun h' => h'.elim hy hz)
    unfold Segment.spans at hspan
    unfold Segment.apart at hd
    omega
  obtain ⟨q,hq,hq'⟩ := h.slice_cover hi p.y.lo p.z.lo (by omega) (by omega)
  obtain ⟨r,hr,hr'⟩ := h.slice_cover hi (p.y.hi-1) (p.z.hi-1) (by omega) (by omega)
  have hqX := outside q hq (by unfold Segment.apart; omega) (by unfold Segment.apart; omega)
  have hrX := outside r hr (by unfold Segment.apart; omega) (by unfold Segment.apart; omega)
  have he : q = r := card_le_one.mp hsmall q hqX r hrX
  subst r
  exact ⟨q,hq,by omega,by omega,by omega,by omega⟩
end FaultFree

/- Source module PlaneCut -/
/-!
# A plane cut for corner-anchored transverse rectangles

The transverse projections in `L` form a cellwise tiling of the square.  If
none floats and none spans a transverse direction, every projection owns
exactly one corner.  The four corner owners therefore determine the tiling,
and their adjacent endpoints agree along the four sides.  The crossing-cell
argument then gives a full cut.
-/
namespace FaultFree

private theorem Segment.anchored_side {a : Segment} {n : ℕ}
    (hg : a.good n) (ha : ¬a.inside n) (hs : ¬a.spans n) :
    a.lo = 0 ∨ a.hi = n := by
  simp only [Segment.good, Segment.inside, Segment.spans] at hg ha hs
  omega

theorem plane_cut {n : ℕ} {L : Finset Box} (hn : 3 ≤ n)
    (hg : ∀ p ∈ L, p.good n)
    (hcover : ∀ y z : ℕ, y < n → z < n →
      ∃ p ∈ L, p.y.lo ≤ y ∧ y < p.y.hi ∧
        p.z.lo ≤ z ∧ z < p.z.hi)
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
      p.y.apart q.y ∨ p.z.apart q.z)
    (ha : ∀ p ∈ L, ¬p.y.inside n ∧ ¬p.z.inside n)
    (hshort : ∀ p ∈ L, ¬p.y.spans n ∧ ¬p.z.spans n) :
    (∃ i, 0 < i ∧ i < n ∧
      ∀ p ∈ L, ¬(p.y.lo < i ∧ i < p.y.hi)) ∨
    (∃ i, 0 < i ∧ i < n ∧
      ∀ p ∈ L, ¬(p.z.lo < i ∧ i < p.z.hi)) := by
  have same_corner : ∀ p ∈ L, ∀ q ∈ L, ∀ y z,
      p.y.lo ≤ y → y < p.y.hi → p.z.lo ≤ z → z < p.z.hi →
      q.y.lo ≤ y → y < q.y.hi → q.z.lo ≤ z → z < q.z.hi →
      p = q := by
    intro p hp q hq y z hpy₀ hpy₁ hpz₀ hpz₁ hqy₀ hqy₁ hqz₀ hqz₁
    by_contra hne
    rcases hsep p hp q hq hne with hy | hz
    · simp only [Segment.apart] at hy
      omega
    · simp only [Segment.apart] at hz
      omega

  obtain ⟨ll, hll, lly₀, lly₁, llz₀, llz₁⟩ :=
    hcover 0 0 (by omega) (by omega)
  obtain ⟨lr, hlr, lry₀, lry₁, lrz₀, lrz₁⟩ :=
    hcover (n-1) 0 (by omega) (by omega)
  obtain ⟨ul, hul, uly₀, uly₁, ulz₀, ulz₁⟩ :=
    hcover 0 (n-1) (by omega) (by omega)
  obtain ⟨ur, hur, ury₀, ury₁, urz₀, urz₁⟩ :=
    hcover (n-1) (n-1) (by omega) (by omega)

  have hlla : ll.y.lo = 0 ∧ ll.y.hi < n ∧
      ll.z.lo = 0 ∧ ll.z.hi < n := by
    have gg := hg ll hll
    have ss := hshort ll hll
    simp only [Box.good, Segment.good] at gg
    simp only [Segment.spans] at ss
    omega
  have hlra : 0 < lr.y.lo ∧ lr.y.hi = n ∧
      lr.z.lo = 0 ∧ lr.z.hi < n := by
    have gg := hg lr hlr
    have ss := hshort lr hlr
    simp only [Box.good, Segment.good] at gg
    simp only [Segment.spans] at ss
    omega
  have hula : ul.y.lo = 0 ∧ ul.y.hi < n ∧
      0 < ul.z.lo ∧ ul.z.hi = n := by
    have gg := hg ul hul
    have ss := hshort ul hul
    simp only [Box.good, Segment.good] at gg
    simp only [Segment.spans] at ss
    omega
  have hura : 0 < ur.y.lo ∧ ur.y.hi = n ∧
      0 < ur.z.lo ∧ ur.z.hi = n := by
    have gg := hg ur hur
    have ss := hshort ur hur
    simp only [Box.good, Segment.good] at gg
    simp only [Segment.spans] at ss
    omega

  have classify : ∀ p ∈ L, p = ll ∨ p = lr ∨ p = ul ∨ p = ur := by
    intro p hp
    have gp := hg p hp
    rcases Segment.anchored_side gp.2.1 (ha p hp).1 (hshort p hp).1 with hy | hy <;>
      rcases Segment.anchored_side gp.2.2 (ha p hp).2 (hshort p hp).2 with hz | hz
    · exact Or.inl (same_corner p hp ll hll 0 0
        (by omega) (by have := gp.2.1; simp only [Segment.good] at this; omega)
        (by omega) (by have := gp.2.2; simp only [Segment.good] at this; omega)
        lly₀ lly₁ llz₀ llz₁)
    · exact Or.inr (Or.inr (Or.inl (same_corner p hp ul hul 0 (n-1)
        (by omega) (by have := gp.2.1; simp only [Segment.good] at this; omega)
        (by have := gp.2.2; simp only [Segment.good] at this; omega) (by omega)
        uly₀ uly₁ ulz₀ ulz₁)))
    · exact Or.inr (Or.inl (same_corner p hp lr hlr (n-1) 0
        (by have := gp.2.1; simp only [Segment.good] at this; omega) (by omega)
        (by omega) (by have := gp.2.2; simp only [Segment.good] at this; omega)
        lry₀ lry₁ lrz₀ lrz₁))
    · exact Or.inr (Or.inr (Or.inr (same_corner p hp ur hur (n-1) (n-1)
        (by have := gp.2.1; simp only [Segment.good] at this; omega) (by omega)
        (by have := gp.2.2; simp only [Segment.good] at this; omega) (by omega)
        ury₀ ury₁ urz₀ urz₁)))

  have hbottom : ll.y.hi = lr.y.lo := by
    have hne : ll ≠ lr := by intro he; subst lr; omega
    have hs := hsep ll hll lr hlr hne
    have hy : ll.y.apart lr.y := by
      rcases hs with hy | hz
      · exact hy
      · simp only [Segment.apart] at hz
        omega
    simp only [Segment.apart] at hy
    have hle : ll.y.hi ≤ lr.y.lo := by omega
    apply le_antisymm hle
    by_contra hh
    obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
      hcover ll.y.hi 0 (by omega) (by omega)
    rcases classify p hp with rfl | rfl | rfl | rfl <;> omega

  have htop : ul.y.hi = ur.y.lo := by
    have hne : ul ≠ ur := by intro he; subst ur; omega
    have hs := hsep ul hul ur hur hne
    have hy : ul.y.apart ur.y := by
      rcases hs with hy | hz
      · exact hy
      · simp only [Segment.apart] at hz
        omega
    simp only [Segment.apart] at hy
    have hle : ul.y.hi ≤ ur.y.lo := by omega
    apply le_antisymm hle
    by_contra hh
    obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
      hcover ul.y.hi (n-1) (by omega) (by omega)
    rcases classify p hp with rfl | rfl | rfl | rfl <;> omega

  have hleft : ll.z.hi = ul.z.lo := by
    have hne : ll ≠ ul := by intro he; subst ul; omega
    have hs := hsep ll hll ul hul hne
    have hz : ll.z.apart ul.z := by
      rcases hs with hy | hz
      · simp only [Segment.apart] at hy
        omega
      · exact hz
    simp only [Segment.apart] at hz
    have hle : ll.z.hi ≤ ul.z.lo := by omega
    apply le_antisymm hle
    by_contra hh
    obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
      hcover 0 ll.z.hi (by omega) (by omega)
    rcases classify p hp with rfl | rfl | rfl | rfl <;> omega

  have hright : lr.z.hi = ur.z.lo := by
    have hne : lr ≠ ur := by intro he; subst ur; omega
    have hs := hsep lr hlr ur hur hne
    have hz : lr.z.apart ur.z := by
      rcases hs with hy | hz
      · simp only [Segment.apart] at hy
        omega
      · exact hz
    simp only [Segment.apart] at hz
    have hle : lr.z.hi ≤ ur.z.lo := by omega
    apply le_antisymm hle
    by_contra hh
    obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
      hcover (n-1) lr.z.hi (by omega) (by omega)
    rcases classify p hp with rfl | rfl | rfl | rfl <;> omega

  have hcut : ll.y.hi = ul.y.hi ∨ ll.z.hi = lr.z.hi := by
    by_contra hh
    simp only [not_or] at hh
    rcases lt_or_gt_of_ne hh.1 with hy | hy <;>
      rcases lt_or_gt_of_ne hh.2 with hz | hz
    · have hne : lr ≠ ul := by intro he; subst ul; omega
      rcases hsep lr hlr ul hul hne with hs | hs <;>
        simp only [Segment.apart] at hs <;> omega
    · obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
        hcover ll.y.hi lr.z.hi (by omega) (by omega)
      rcases classify p hp with rfl | rfl | rfl | rfl <;> omega
    · obtain ⟨p, hp, py₀, py₁, pz₀, pz₁⟩ :=
        hcover ul.y.hi ll.z.hi (by omega) (by omega)
      rcases classify p hp with rfl | rfl | rfl | rfl <;> omega
    · have hne : ll ≠ ur := by intro he; subst ur; omega
      rcases hsep ll hll ur hur hne with hs | hs <;>
        simp only [Segment.apart] at hs <;> omega

  rcases hcut with hy | hz
  · left
    refine ⟨ll.y.hi, ?_, hlla.2.1, ?_⟩
    · have gg := (hg ll hll).2.1
      simp only [Segment.good] at gg
      omega
    · intro p hp
      rcases classify p hp with rfl | rfl | rfl | rfl <;> omega
  · right
    refine ⟨ll.z.hi, ?_, hlla.2.2.2, ?_⟩
    · have gg := (hg ll hll).2.2
      simp only [Segment.good] at gg
      omega
    · intro p hp
      rcases classify p hp with rfl | rfl | rfl | rfl <;> omega

end FaultFree

/- Source module CleanCut -/
/-!
# A transverse cut on a slice lifts to a fault plane

If at most one rectangle in the slice fails to span x, the projection
lemma ensures that the slice crosses every interior y and z cut. A clean
slice cannot do that. This works for parallel and mixed spans alike.
-/
namespace FaultFree
open Finset

theorem Segment.forced_span {n : ℕ} {a : Segment} (ha : a.good n)
    (hw : ∀ i : ℕ, 0 < i → i < n → ∃ b : Segment,
      b.lo < i ∧ i < b.hi ∧ (a = b ∨ a.apart b)) : a.spans n := by
  unfold good at ha
  constructor
  · by_contra he
    obtain ⟨b,h1,h2,h3⟩ := hw a.lo (by omega) (by omega)
    rcases h3 with rfl|hd
    · omega
    · unfold apart at hd; omega
  · by_contra he
    obtain ⟨b,h1,h2,h3⟩ := hw a.hi (by omega) (by omega)
    rcases h3 with rfl|hd
    · omega
    · unfold apart at hd; omega

theorem Segment.no_gap {n : ℕ} {a b : Segment} (ha : a.spans n) (hb : b.good n) :
    ¬a.apart b := by
  unfold spans at ha
  unfold good at hb
  unfold apart
  omega

namespace Counter
variable {n : ℕ} {S : Finset Box} (h : Counter n S)
include h

theorem no_clean_small {i : ℕ} (hi : i < n) (hs : (slice i S \ X n S).card ≤ 1)
    (hc : Clean n i S) : False := by
  have hg : ∀ p ∈ slice i S, p.good n := fun p hp => h.tile.1 p (mem_filter.mp hp).1
  have hy : ∀ j : ℕ, 0 < j → j < n → ∃ p ∈ slice i S, p.y.lo < j ∧ j < p.y.hi := by
    intro j hj hj'
    obtain ⟨q,hq,h1,h2⟩ := (h.free j hj hj').2.1
    obtain ⟨p,hp,h3,h4,_⟩ := h.tile.slice_project hi hs hq
    exact ⟨p,hp,by omega,by omega⟩
  have hz : ∀ j : ℕ, 0 < j → j < n → ∃ p ∈ slice i S, p.z.lo < j ∧ j < p.z.hi := by
    intro j hj hj'
    obtain ⟨q,hq,h1,h2⟩ := (h.free j hj hj').2.2
    obtain ⟨p,hp,_,_,h3,h4⟩ := h.tile.slice_project hi hs hq
    exact ⟨p,hp,by omega,by omega⟩
  have hshort : ∀ p ∈ slice i S, ¬p.y.spans n ∧ ¬p.z.spans n := by
    intro p hp
    have hsingle := (h.single p (mem_filter.mp hp).1).2.2
    constructor
    · intro hpy
      refine hsingle ⟨hpy,Segment.forced_span (hg p hp).2.2 ?_⟩
      intro j hj hj'
      obtain ⟨q,hq,h1,h2⟩ := hz j hj hj'
      refine ⟨q.z,h1,h2,?_⟩
      by_cases he : p = q
      · exact Or.inl (congrArg Box.z he)
      · exact Or.inr ((h.tile.slice_sep p hp q hq he).resolve_left
          (Segment.no_gap hpy (hg q hq).2.1))
    · intro hpz
      refine hsingle ⟨Segment.forced_span (hg p hp).2.1 ?_,hpz⟩
      intro j hj hj'
      obtain ⟨q,hq,h1,h2⟩ := hy j hj hj'
      refine ⟨q.y,h1,h2,?_⟩
      by_cases he : p = q
      · exact Or.inl (congrArg Box.y he)
      · exact Or.inr ((h.tile.slice_sep p hp q hq he).resolve_right
          (Segment.no_gap hpz (hg q hq).2.2))
  have ha : ∀ p ∈ slice i S, ¬p.y.inside n ∧ ¬p.z.inside n := by
    intro p hp
    exact not_or.mp (hc p hp)
  rcases plane_cut h.big hg (h.tile.slice_cover hi) h.tile.slice_sep ha hshort with
    ⟨j,hj,hj',hcut⟩|⟨j,hj,hj',hcut⟩
  · obtain ⟨p,hp,hcross⟩ := hy j hj hj'
    exact hcut p hp hcross
  · obtain ⟨p,hp,hcross⟩ := hz j hj hj'
    exact hcut p hp hcross

theorem slice_float {i : ℕ} (hi : i < n)
    (hd : 3 ≤ (X n S).card + (Y n (slice i S)).card) :
    ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi := by
  by_contra hn
  have hc : Clean n i S := by
    intro p hp ht
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact hn ⟨p,hp,ht,mem_Ico.mp hp'⟩
  have hcount := h.tile.clean_count hi hc
  refine h.no_clean_small hi ?_ hc
  rw [card_sdiff_of_subset (X_subset_slice hi)]
  omega

theorem at_most_two_x : (X n S).card ≤ 2 := by
  by_contra he
  have hw : ∀ i ∈ range n, i < n ∧ ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi := by
    intro i hi
    exact ⟨mem_range.mp hi,h.slice_float (mem_range.mp hi) (by omega)⟩
  have hF : n ≤ F n S + 2 := by simpa only [card_range] using slice_bound h.tile.1 hw
  have h₁ := h.needs_area
  have h₂ := h.count
  have h₃ := h.many
  have h₄ := h.size
  obtain ⟨hu,hu'⟩ := h.tile.volume_bound (by have := h.big; omega) h.single
  by_cases hlt : (spansOf n S).card < S.card
  · have := hu' hlt; omega
  · omega

end Counter
end FaultFree

/- Source module Switch -/
/-!
# A switch between perpendicular spanning families

Along the z-layers, an x-spanning box occurs at the first layer of `a`, but
cannot occur at the first layer of the y-spanning box `b`.  Thus two adjacent
layers differ.  Fault-freeness supplies a box crossing their common boundary;
separation from the spanning family on either side makes this box unspanned.
-/
namespace FaultFree
open Finset

namespace Counter

theorem switch {n : ℕ} {S : Finset Box} (h : Counter n S)
    {a b : Box} (ha : a ∈ S) (hb : b ∈ S)
    (hx : a.x.spans n) (hy : b.y.spans n)
    (hz : ∀ p ∈ S, ¬p.z.spans n) :
    ∃ p ∈ S, ¬p.span n ∧ 2 ≤ p.z.len := by
  classical
  let P : ℕ → Prop := fun i =>
    ∃ p ∈ S, p.x.spans n ∧ p.z.lo ≤ i ∧ i < p.z.hi
  have hPa : P a.z.lo := by
    refine ⟨a,ha,hx,le_rfl,?_⟩
    have hg := (h.tile.1 a ha).2.2
    unfold Segment.good at hg
    omega
  have hPb : ¬ P b.z.lo := by
    rintro ⟨q,hq,hqx,hqz⟩
    have hs := h.xy_sep hq hb hqx hy
    have hgb := (h.tile.1 b hb).2.2
    unfold Segment.apart at hs
    unfold Segment.good at hgb
    omega
  have halo : a.z.lo < n := by
    have hg := (h.tile.1 a ha).2.2
    unfold Segment.good at hg
    omega
  have hblo : b.z.lo < n := by
    have hg := (h.tile.1 b hb).2.2
    unfold Segment.good at hg
    omega
  have hchange : ∃ i : ℕ, i+1 < n ∧
      ((P i ∧ ¬P (i+1)) ∨ (¬P i ∧ P (i+1))) := by
    by_contra hn
    have hsame : ∀ i : ℕ, i+1 < n → (P i ↔ P (i+1)) := by
      intro i hi
      by_cases hpi : P i <;> by_cases hpj : P (i+1)
      · exact iff_of_true hpi hpj
      · exact False.elim (hn ⟨i,hi,Or.inl ⟨hpi,hpj⟩⟩)
      · exact False.elim (hn ⟨i,hi,Or.inr ⟨hpi,hpj⟩⟩)
      · exact iff_of_false hpi hpj
    have hall : ∀ i : ℕ, i < n → (P i ↔ P 0) := by
      intro i hi
      induction i with
      | zero => exact Iff.rfl
      | succ i ih =>
          exact (hsame i (by omega)).symm.trans (ih (by omega))
    exact hPb ((hall b.z.lo hblo).2 ((hall a.z.lo halo).1 hPa))
  obtain ⟨i,hi,hdiff⟩ := hchange
  obtain ⟨p,hp,hpz⟩ := (h.free (i+1) (by omega) hi).2.2
  have hnotx : ¬ p.x.spans n := by
    intro hpx
    have hleft : P i := by
      refine ⟨p,hp,hpx,?_,?_⟩ <;> omega
    have hright : P (i+1) := by
      refine ⟨p,hp,hpx,?_,?_⟩ <;> omega
    rcases hdiff with hd | hd
    · exact hd.2 hright
    · exact hd.1 hleft
  have hnoty : ¬ p.y.spans n := by
    intro hpy
    rcases hdiff with hd | hd
    · obtain ⟨q,hq,hqx,hqz⟩ := hd.1
      have hs := h.xy_sep hq hp hqx hpy
      unfold Segment.apart at hs
      omega
    · obtain ⟨q,hq,hqx,hqz⟩ := hd.2
      have hs := h.xy_sep hq hp hqx hpy
      unfold Segment.apart at hs
      omega
  have hnotz : ¬ p.z.spans n := hz p hp
  refine ⟨p,hp,?_,?_⟩
  · unfold Box.span
    rintro (hpx | hpy | hpz')
    · exact hnotx hpx
    · exact hnoty hpy
    · exact hnotz hpz'
  · unfold Segment.len
    omega

end Counter
end FaultFree

/- Source module Gap -/
/-! # A missing row forces a strict spanning-area gap -/
namespace FaultFree
open Finset

def rows (n : ℕ) (S : Finset Box) : Finset ℕ := by
  classical
  exact (range n).filter (fun x => ∃ p ∈ S,
    p.y.spans n ∧ p.x.lo ≤ x ∧ x < p.x.hi)

namespace Counter
variable {n : ℕ} {S : Finset Box} (h : Counter n S)
include h

theorem gap {b : Box} (hb : b ∈ S) (hy : b.y.spans n)
    (hz : ∀ p ∈ S, ¬p.z.spans n)
    (hw : ∃ p ∈ S, ¬p.span n ∧ 2 ≤ p.z.len) :
    U n S + (n-(rows n S).card) < n*n := by
  classical
  let T := spansOf n S
  let A := T.biUnion Box.cells
  let G := (range n \ rows n S) ×ˢ (range n ×ˢ {b.z.lo})
  have hrows : rows n S ⊆ range n := by
    intro x hx
    exact (mem_filter.mp hx).1
  have hT : ∀ p ∈ T, p ∈ S ∧ p.span n := by
    intro p hp
    exact mem_filter.mp hp
  have hdisT : (T : Set Box).Pairwise (fun p q => Disjoint p.cells q.cells) := by
    intro p hp q hq hpq
    exact h.tile.2.1 (hT p hp).1 (hT q hq).1 hpq
  have hcardA : A.card = n * U n S := by
    calc
      A.card = ∑ p ∈ T, p.cells.card := card_biUnion hdisT
      _ = ∑ p ∈ T, n*p.spanned n := by
        refine sum_congr rfl ?_
        intro p hp
        exact Box.span_volume (h.single p (hT p hp).1) (hT p hp).2
      _ = n * (∑ p ∈ T, p.spanned n) := by rw [mul_sum]
      _ = n * U n S := by rw [U_eq]
  have hgapcard : (range n \ rows n S).card = n-(rows n S).card := by
    rw [card_sdiff_of_subset hrows,card_range]
  have hcardG : G.card = (n-(rows n S).card)*n := by
    simp only [G,card_product,card_singleton,mul_one,hgapcard,card_range]
  have hdisAG : Disjoint A G := by
    apply disjoint_left.mpr
    intro v hvA hvG
    obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hvA
    obtain ⟨hpS,hsp⟩ := hT p hp
    simp only [G,mem_product,mem_sdiff,mem_range,mem_singleton] at hvG
    simp only [mem_cells] at hvp
    rcases hsp with hx|hpy|hpz
    · have hsep := h.xy_sep hpS hb hx hy
      have hbg := (h.tile.1 b hb).2.2
      unfold Segment.apart at hsep
      unfold Segment.good at hbg
      omega
    · exact hvG.1.2 (mem_filter.mpr
        ⟨mem_range.mpr hvG.1.1,⟨p,hpS,hpy,hvp.1.1,hvp.1.2⟩⟩)
    · exact (hz p hpS) hpz
  have hsubA : A ⊆ (cube n).cells := by
    intro v hv
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    rw [← h.tile.2.2]
    exact mem_biUnion.mpr ⟨p,(hT p hp).1,hv⟩
  have hsubG : G ⊆ (cube n).cells := by
    intro v hv
    simp only [G,mem_product,mem_sdiff,mem_range,mem_singleton] at hv
    have hbg := h.tile.1 b hb
    simp only [mem_cells,cube]
    unfold Box.good Segment.good at hbg
    omega
  obtain ⟨q,hq,hqn,hqz⟩ := hw
  let z := if q.z.lo = b.z.lo then q.z.lo+1 else q.z.lo
  let v : Cell := (q.x.lo,q.y.lo,z)
  have hqg := h.tile.1 q hq
  have hvq : v ∈ q.cells := by
    simp only [mem_cells,v,z]
    unfold Box.good Segment.good at hqg
    unfold Segment.len at hqz
    split_ifs <;> omega
  have hvz : v.2.2 ≠ b.z.lo := by
    simp only [v,z]
    split_ifs <;> omega
  have hvnotA : v ∉ A := by
    intro hv
    obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hv
    have hp' := hT p hp
    have hpq : p ≠ q := by
      rintro rfl
      exact hqn hp'.2
    exact disjoint_left.mp (h.tile.2.1 hp'.1 hq hpq) hvp hvq
  have hvnotG : v ∉ G := by
    intro hv
    simp only [G,mem_product,mem_sdiff,mem_range,mem_singleton] at hv
    exact hvz hv.2.2
  have hvcube : v ∈ (cube n).cells := by
    rw [← h.tile.2.2]
    exact mem_biUnion.mpr ⟨q,hq,hvq⟩
  have hsub : A ∪ G ⊆ (cube n).cells := union_subset hsubA hsubG
  have hne : A ∪ G ≠ (cube n).cells := by
    intro he
    have : v ∈ A ∪ G := by rw [he]; exact hvcube
    simp only [mem_union] at this
    exact this.elim hvnotA hvnotG
  have hlt : (A ∪ G).card < ((cube n).cells).card :=
    card_lt_card ⟨hsub,fun hrev => hne (Subset.antisymm hsub hrev)⟩
  rw [card_union_of_disjoint hdisAG,hcardA,hcardG,Box.volume_card] at hlt
  have hcube : (cube n).x.len * ((cube n).y.len * (cube n).z.len) = n*(n*n) := by
    simp [cube,Segment.len]
  rw [hcube] at hlt
  exact Nat.lt_of_mul_lt_mul_left (show
    n*(U n S+(n-(rows n S).card)) < n*(n*n) by
      calc
        n*(U n S+(n-(rows n S).card)) =
            n*U n S+(n-(rows n S).card)*n := by ring
        _ < n*(n*n) := hlt)

end Counter
end FaultFree


/- Source module Reduction -/
/-!
# Elimination of all potential counterexamples

If there are at least two X spans, each x-coordinate reached by a Y span
requires a transverse float. All other x-coordinates contribute missing
area instead. A transition between the two directions forces strict loss.
This argument needs no division into bottom and top span configurations.
-/
namespace FaultFree
open Finset

theorem X_rot (n : ℕ) (S : Finset Box) :
    (X n (S.image Box.rot)).card = (Y n S).card := by
  unfold X
  rw [filter_image,card_rot]
  rfl

theorem Y_rot (n : ℕ) (S : Finset Box) :
    (Y n (S.image Box.rot)).card = (Z n S).card := by
  unfold Y
  rw [filter_image,card_rot]
  rfl

theorem Z_rot (n : ℕ) (S : Finset Box) :
    (Z n (S.image Box.rot)).card = (X n S).card := by
  unfold Z
  rw [filter_image,card_rot]
  rfl

theorem span_directions (n : ℕ) (S : Finset Box) :
    (spansOf n S).card ≤ (X n S).card + (Y n S).card + (Z n S).card := by
  have he : spansOf n S ⊆ X n S ∪ Y n S ∪ Z n S := by
    intro p hp
    obtain ⟨hp,hsp⟩ := mem_filter.mp hp
    simp only [X,Y,Z,mem_union,mem_filter,hp,true_and,or_assoc]
    exact hsp
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

namespace Counter
variable {n : ℕ} {S : Finset Box} (h : Counter n S)
include h

theorem flip : Counter n (S.image (Box.flip n)) :=
  ⟨h.big,by rw [card_flip h.tile]; exact h.size,h.tile.flip,Free.flip h.tile h.free,
    fun he => h.fails ((lower_flip h.tile).mp he)⟩

theorem mixed_exclusion (hX : 2 ≤ (X n S).card) (hY : 1 ≤ (Y n S).card) : False := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (X n S).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp hY
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨hb,hy⟩ := mem_filter.mp hb
  have hz : ∀ p ∈ S, ¬p.z.spans n :=
    fun p hp hpz => h.three_axes ha hb hp hx hy hpz
  have hgap := h.gap hb hy hz (h.switch ha hb hx hy hz)
  have hw : ∀ i ∈ rows n S, i < n ∧
      ∃ p ∈ S, p.transverse n ∧ p.x.lo ≤ i ∧ i < p.x.hi := by
    intro i hi
    obtain ⟨hi,p,hp,hpy,hpx⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    have hmem : p ∈ Y n (slice i S) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hp,mem_Ico.mpr hpx⟩,hpy⟩
    have hpos := card_pos.mpr (show (Y n (slice i S)).Nonempty from ⟨p,hmem⟩)
    exact ⟨hin,h.slice_float hin (by omega)⟩
  have hF : (rows n S).card ≤ F n S + 2 := slice_bound h.tile.1 hw
  have h₁ := h.needs_area
  have h₂ := h.count
  have h₃ := h.many
  omega

theorem xy_count : (X n S).card + (Y n S).card ≤ 2 := by
  have hX := h.at_most_two_x
  have hY := h.rot.at_most_two_x
  rw [X_rot] at hY
  have hxy := h.mixed_exclusion
  have hyx := h.flip.mixed_exclusion
  have he₁ : (X n (S.image (Box.flip n))).card = (Y n S).card := by
    unfold X
    rw [filter_image]
    apply card_image_iff.mpr
    exact (Box.flip_injective_on h.tile.1).mono (fun _ hp => (mem_filter.mp hp).1)
  have he₂ : (Y n (S.image (Box.flip n))).card = (X n S).card := by
    unfold Y
    rw [filter_image]
    apply card_image_iff.mpr
    exact (Box.flip_injective_on h.tile.1).mono (fun _ hp => (mem_filter.mp hp).1)
  rw [he₁,he₂] at hyx
  by_contra he
  by_cases hxx : 2 ≤ (X n S).card
  · exact hxy hxx (by omega)
  · exact hyx (by omega) (by omega)

theorem impossible : False := by
  have hxy := h.xy_count
  have hyz := h.rot.xy_count
  have hzx := h.rot.rot.xy_count
  simp only [X_rot,Y_rot,Z_rot] at hyz hzx
  have hsum := h.many.trans (span_directions n S)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (X n S).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Y n S).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (Z n S).card by omega)
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨hb,hy⟩ := mem_filter.mp hb
  obtain ⟨hc,hz⟩ := mem_filter.mp hc
  exact h.three_axes ha hb hc hx hy hz
end Counter

theorem Tiling.lower_four {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 3 ≤ n) (hf : Free n S) (hk : 4 ≤ S.card) : Lower n S := by
  by_contra h
  exact Counter.impossible (n := n) (S := S) ⟨hn,hk,ht,hf,h⟩

end FaultFree

/- Source module Law -/
/-!
# The fault-free interface law

Half the sum of the surface areas counts each internal face once plus
the three exterior face pairs. Both sides of the minimum statement
quantify over the same set of integer-cell tilings. Repetition of shapes
is allowed.
-/
namespace FaultFree
open Finset

def interfaceArea (n : ℕ) (S : Finset Box) : ℕ := (∑ p ∈ S, p.semi) - 3*n*n

def Minimum (n k v : ℕ) : Prop :=
  (∃ S : Finset Box, Tiling n S ∧ Free n S ∧ S.card = k ∧ interfaceArea n S = v) ∧
  ∀ S : Finset Box, Tiling n S → Free n S → S.card = k → v ≤ interfaceArea n S

theorem Segment.ends_test (a : Segment) (n : ℕ) :
    a.ends n ≤ 2 ∧ (a.ends n = 2 ↔ a.spans n) := by
  unfold ends spans
  split_ifs <;> omega

theorem Box.corner_max {p : Box} {n : ℕ} (hs : p.single n) : p.corners n ≤ 2 := by
  obtain ⟨hx,hx'⟩ := p.x.ends_test n
  obtain ⟨hy,hy'⟩ := p.y.ends_test n
  obtain ⟨hz,hz'⟩ := p.z.ends_test n
  unfold single at hs
  rw [← hx',← hy',← hz'] at hs
  unfold corners
  interval_cases p.x.ends n <;> interval_cases p.y.ends n <;>
    interval_cases p.z.ends n <;> omega

theorem Tiling.card_four {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 2 ≤ n) (hf : Free n S) (hk : 2 ≤ S.card) : 4 ≤ S.card := by
  have hle : (∑ p ∈ S, p.corners n) ≤ ∑ _p ∈ S, (2 : ℕ) :=
    sum_le_sum (fun _ hp => Box.corner_max (ht.no_double hf hk hp))
  rw [(ht.boundary hn).2] at hle
  simp at hle
  omega

theorem Tiling.interface_lower {n : ℕ} {S : Finset Box} (ht : Tiling n S)
    (hn : 3 ≤ n) (hf : Free n S) (hk : 2 ≤ S.card) :
    2*n*n+n+S.card-6 ≤ interfaceArea n S := by
  have h := ht.lower_four hn hf (ht.card_four (by omega) hf hk)
  have he : 5*n*n = 3*n*n+2*n*n := by ring
  unfold Lower at h
  unfold interfaceArea
  omega

theorem Attains.realize {n k : ℕ} (h : Attains n k) :
    ∃ S : Finset Box, Tiling n S ∧ Free n S ∧ S.card = k ∧
      interfaceArea n S = 2*n*n+n+k-6 := by
  obtain ⟨S,ht,hf,hk,he⟩ := h
  refine ⟨S,ht,hf,hk,?_⟩
  have hm : 5*n*n = 3*n*n+2*n*n := by ring
  unfold interfaceArea
  omega

/-- The matching construction and the universal lower bound hold together
through k = 2n + 1. -/
theorem fault_free_range (n k : ℕ) (hn : 3 ≤ n) (hk : 5 ≤ k) (hk' : k ≤ 2*n+1) :
    Minimum n k (2*n*n+n+k-6) := by
  refine ⟨(attains_range (by omega) hk hk').realize,?_⟩
  intro S ht hf hc
  subst k
  exact ht.interface_lower hn hf (by omega)

/-- Section 9, question (4) of Diego Lago Gómez, arXiv:2607.15894v1.
For every fixed k the minimum takes the proposed value for all large n.
The explicit threshold is max 3 (floor (k/2)). -/
theorem fault_free_law (k : ℕ) (hk : 5 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → Minimum n k (2*n*n+n+k-6) := by
  refine ⟨max 3 (k/2),by omega,?_⟩
  intro n hn
  exact fault_free_range n k (by omega) hk (by omega)

end FaultFree
#print axioms FaultFree.Tiling.interface_lower
#print axioms FaultFree.fault_free_range
#print axioms FaultFree.fault_free_law
