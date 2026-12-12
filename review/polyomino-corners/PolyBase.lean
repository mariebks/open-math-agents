import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyominoes with many irreducible rectangles

Source: https://mathoverflow.net/questions/510284
Credit: @liquidk

The source asks for one polyomino for each positive integer n. Each chosen
rectangle must be minimal under containment among the rectangles it tiles.
Side lengths are listed in increasing order, allowing equality for squares.
-/

namespace OMA.S_mo_510284

abbrev Cell := ℤ × ℤ

/-- A polyomino is a nonempty finite set of unit cells joined along edges. -/
def IsPolyomino (p : Finset Cell) : Prop :=
  p.Nonempty ∧ ∀ a b : {c : Cell // c ∈ p},
    Relation.ReflTransGen (fun u v : {c : Cell // c ∈ p} =>
      (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1) a b

/-- The eight symmetries of the square grid, followed by a translation. -/
def place (swap flipX flipY : Bool) (offset c : Cell) : Cell :=
  let (x, y) := if swap then (c.2, c.1) else c
  (offset.1 + (if flipX then -x else x), offset.2 + (if flipY then -y else y))

/-- Disjoint congruent copies of the tile cover exactly the region. -/
def Tiles (tile region : Finset Cell) : Prop :=
  ∃ pieces : Finset (Finset Cell),
    pieces.biUnion id = region ∧
    (∀ a ∈ pieces, ∀ b ∈ pieces, a ≠ b → Disjoint a b) ∧
    ∀ a ∈ pieces, ∃ (swap flipX flipY : Bool) (offset : Cell),
      a = tile.image (place swap flipX flipY offset)

def rectangle (sides : ℕ × ℕ) : Finset Cell :=
  ((Finset.range sides.1).product (Finset.range sides.2)).image fun c => (↑c.1, ↑c.2)

/-- For positive sorted dimensions, containment up to a grid symmetry is
equivalent to the two coordinate inequalities. -/
def Irreducible (p : Finset Cell) (sides : ℕ × ℕ) : Prop :=
  0 < sides.1 ∧ sides.1 ≤ sides.2 ∧ Tiles p (rectangle sides) ∧
    ∀ other : ℕ × ℕ, 0 < other.1 → other.1 ≤ other.2 →
      other.1 ≤ sides.1 → other.2 ≤ sides.2 → other ≠ sides →
      ¬ Tiles p (rectangle other)

end OMA.S_mo_510284

namespace PolyOrder
open Finset OMA.S_mo_510284

def corner (r : ℕ × ℕ) (a b : Bool) : Cell :=
  (if a then (r.1 : ℤ) - 1 else 0, if b then (r.2 : ℤ) - 1 else 0)

def edgeX (r : ℕ × ℕ) (a : Bool) (q : Finset Cell) : Finset Cell :=
  q.filter (fun c => c.1 = if a then (r.1 : ℤ) - 1 else 0)
def edgeY (r : ℕ × ℕ) (b : Bool) (q : Finset Cell) : Finset Cell :=
  q.filter (fun c => c.2 = if b then (r.2 : ℤ) - 1 else 0)

def Rigid (p q : Finset Cell) : Prop :=
  ∃ (s a b : Bool) (o : Cell), q = p.image (place s a b o)

def Owns (r : ℕ × ℕ) (q : Finset Cell) : Prop :=
  ∀ a b : Bool, (edgeX r a q).Nonempty → (edgeY r b q).Nonempty → corner r a b ∈ q

def Short (r : ℕ × ℕ) (q : Finset Cell) : Prop :=
  (¬ ((edgeX r false q).Nonempty ∧ (edgeX r true q).Nonempty)) ∧
  (¬ ((edgeY r false q).Nonempty ∧ (edgeY r true q).Nonempty))

def Bound (r : ℕ × ℕ) (q : Finset Cell) (e : ℕ) : Prop :=
  (∀ a, (edgeX r a q).card ≤ e) ∧ (∀ b, (edgeY r b q).card ≤ e)

theorem mem_board {z : Cell} {r : ℕ × ℕ} :
    z ∈ rectangle r ↔ 0 ≤ z.1 ∧ z.1 < (r.1 : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (r.2 : ℤ) := by
  obtain ⟨x,y⟩ := z
  change (x,y) ∈ ((range r.1 ×ˢ range r.2).image fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ))) ↔ _
  simp only [mem_image, mem_product, mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,rfl,rfl⟩
    omega
  · intro h
    exact ⟨x.toNat,y.toNat,⟨by omega, by omega⟩,by omega,by omega⟩

end PolyOrder
#print axioms PolyOrder.mem_board
