import CuboidDoubling
import TinyPrices

/-!
# Necessary conditions on the sorted dimensions of an unequal tiling

Two boxes separate on at least one axis, so their shortest sides have
sum at most the side of the cube. Sorting retains the exact volume and
surface cost of each box, and distinct shapes give distinct triples.
-/
namespace CuboidDoubling.Tiny
open Finset FaultFree

private def front (p : Dim) : Dim :=
  (min p.1 p.2.1, max p.1 p.2.1, p.2.2)

private def back (p : Dim) : Dim :=
  (p.1, min p.2.1 p.2.2, max p.2.1 p.2.2)

private def dims (r : Box) : Dim :=
  front (back (front (r.x.len,r.y.len,r.z.len)))

private def sides (p : Dim) : Multiset ℕ := p.1 ::ₘ p.2.1 ::ₘ p.2.2 ::ₘ 0

private def invariants (p : Dim) := (sides p, vol p, cost3 p)

private theorem front_invariants (p : Dim) : invariants (front p) = invariants p := by
  rcases le_total p.1 p.2.1 with h|h
  · simp only [front,min_eq_left h,max_eq_right h]
  · simp only [invariants,front,min_eq_right h,max_eq_left h,sides,vol,cost3,Prod.mk.injEq]
    exact ⟨Multiset.cons_swap _ _ _,by ring,by ring⟩

private theorem back_invariants (p : Dim) : invariants (back p) = invariants p := by
  rcases le_total p.2.1 p.2.2 with h|h
  · simp only [back,min_eq_left h,max_eq_right h]
  · simp only [invariants,back,min_eq_right h,max_eq_left h,sides,vol,cost3,Prod.mk.injEq]
    exact ⟨congrArg (fun s : Multiset ℕ => p.1 ::ₘ s) (Multiset.cons_swap _ _ _),
      by ring,by ring⟩

private theorem dims_invariants (r : Box) :
    sides (dims r) = shape r ∧ vol (dims r) = r.cells.card ∧ cost3 (dims r) = r.semi := by
  have h : invariants (dims r) = invariants (r.x.len,r.y.len,r.z.len) := by
    rw [dims,front_invariants,back_invariants,front_invariants]
  simp only [invariants,Prod.mk.injEq] at h
  refine ⟨h.1,h.2.1.trans ?_,h.2.2.trans ?_⟩
  · rw [Box.volume_card]
    simp only [vol,mul_assoc]
  · simp only [cost3,Box.semi]
    ring

private theorem dims_valid {n : ℕ} {r : Box} (hr : r.good n) : valid n (dims r) := by
  simp only [Box.good,Segment.good] at hr
  simp only [valid,dims,front,back,Segment.len]
  omega

private theorem shortest (r : Box) :
    (dims r).1 ≤ r.x.len ∧ (dims r).1 ≤ r.y.len ∧ (dims r).1 ≤ r.z.len := by
  simp only [dims,front,back]
  omega

theorem reduce {n : ℕ} {S : Finset Box} (ht : Tiling n S) (hd : Unequal S) :
    ∃ T : Finset Dim, (∀ p ∈ T, valid n p) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1+q.1 ≤ n) ∧
      T.card = S.card ∧ (∑ p ∈ T, vol p) = n*n*n ∧
      (∑ p ∈ T, cost3 p) = ∑ r ∈ S, r.semi := by
  have hinj : Set.InjOn dims (S : Set Box) := by
    intro r hr s hs he
    apply hd hr hs
    rw [← (dims_invariants r).1,← (dims_invariants s).1,he]
  refine ⟨S.image dims,?_,?_,card_image_iff.mpr hinj,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact dims_valid (ht.1 r hr)
  · intro p hp q hq hne
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨rx,ry,rz⟩ := ht.1 r hr
    obtain ⟨sx,sy,sz⟩ := ht.1 s hs
    obtain ⟨xr,yr,zr⟩ := shortest r
    obtain ⟨xs,ys,zs⟩ := shortest s
    rcases ht.separated hr hs (fun h => hne (congrArg dims h)) with h|h|h
    · exact (Nat.add_le_add xr xs).trans (Segment.apart_sum rx sx h)
    · exact (Nat.add_le_add yr ys).trans (Segment.apart_sum ry sy h)
    · exact (Nat.add_le_add zr zs).trans (Segment.apart_sum rz sz h)
  · rw [sum_image hinj]
    calc
      _ = ∑ r ∈ S, r.cells.card := sum_congr rfl fun r _ => (dims_invariants r).2.1
      _ = (cube n).cells.card := by rw [← ht.2.2,card_biUnion ht.2.1]
      _ = n*n*n := by simp [Box.volume_card,cube,Segment.len,mul_assoc]
  · rw [sum_image hinj]
    exact sum_congr rfl fun r _ => (dims_invariants r).2.2

end CuboidDoubling.Tiny
#print axioms CuboidDoubling.Tiny.reduce
