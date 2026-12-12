import RectangleDoubling
import Mathlib.Algebra.Ring.Parity

/-!
A part of an unequal tiling. Its rectangles are positive, disjoint, and
different up to rotation. Later we assemble a square from several parts.
-/

namespace RectangleDoubling.Dense
open Finset

structure Part (S : Finset Rect) : Prop where
  pos : ∀ r ∈ S, r.positive
  sep : (S : Set Rect).Pairwise (fun r s => Disjoint r.cells s.cells)
  diff : DifferentShapes S

def distShape (r s : Rect) : Prop :=
  ¬(r.w = s.w ∧ r.h = s.h) ∧ ¬(r.w = s.h ∧ r.h = s.w)

def Compatible (r s : Rect) : Prop :=
  Disjoint r.cells s.cells ∧ distShape r s

theorem separate {r s : Rect}
    (h : r.x+r.w ≤ s.x ∨ s.x+s.w ≤ r.x ∨ r.y+r.h ≤ s.y ∨ s.y+s.h ≤ r.y) :
    Disjoint r.cells s.cells := by
  apply disjoint_left.mpr
  intro p hp hq
  simp only [Rect.mem_cells] at hp hq
  omega

theorem Compatible.symm {r s : Rect} (h : Compatible r s) : Compatible s r := by
  refine ⟨h.1.symm,?_⟩
  have := h.2
  unfold distShape at *
  omega

theorem Compatible.ne {r s : Rect} (h : Compatible r s) : r ≠ s := by
  rintro rfl
  exact h.2.1 ⟨rfl,rfl⟩

theorem Part.single (r : Rect) (h : r.positive) : Part {r} := by
  constructor
  · simpa using h
  · intro x hx y hy hn
    exact False.elim (hn ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  · intro x hx y hy hn
    exact False.elim (hn ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))

theorem Part.join {S T : Finset Rect} (a : Part S) (b : Part T)
    (h : ∀ r ∈ S, ∀ s ∈ T, Compatible r s) :
    Part (S ∪ T) ∧ Disjoint S T := by
  have hd : Disjoint S T := disjoint_left.mpr fun r x y => (h r x r y).ne rfl
  have c : ∀ r ∈ S ∪ T, ∀ s ∈ S ∪ T, r ≠ s → Compatible r s := by
    intro r hr s hs hn
    rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp hs with hs|hs
    · exact ⟨a.sep hr hs hn, a.diff r hr s hs hn⟩
    · exact h r hr s hs
    · exact (h s hs r hr).symm
    · exact ⟨b.sep hr hs hn, b.diff r hr s hs hn⟩
  refine ⟨⟨?_,fun _ hr _ hs hn => (c _ hr _ hs hn).1,
    fun r hr s hs hn => (c r hr s hs hn).2⟩,hd⟩
  intro r hr
  exact (mem_union.mp hr).elim (a.pos r) (b.pos r)

theorem Part.collect {k : ℕ} (S : Fin k → Finset Rect)
    (a : ∀ i, Part (S i))
    (h : ∀ i j, i ≠ j → ∀ r ∈ S i, ∀ s ∈ S j, Compatible r s) :
    Part (univ.biUnion S) ∧ Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) S := by
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) S := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun r hr hs => (h i j hij r hr r hs).ne rfl
  have c : ∀ r ∈ univ.biUnion S, ∀ s ∈ univ.biUnion S, r ≠ s → Compatible r s := by
    intro r hr s hs hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
    by_cases he : i = j
    · subst j
      exact ⟨(a i).sep hi hj hn, (a i).diff r hi s hj hn⟩
    exact h i j he r hi s hj
  refine ⟨⟨?_,fun _ hr _ hs hn => (c _ hr _ hs hn).1,
    fun r hr s hs hn => (c r hr s hs hn).2⟩,hd⟩
  intro r hr
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
  exact (a i).pos r hi

/-- Add distinct full-width horizontal strips with total height h. -/
theorem bands (t n y h : ℕ) (ht : 0 < t) (hn : 0 < n) (hh : t*(t+1) ≤ 2*h) :
    ∃ T : Finset Rect, Part T ∧ T.card = t ∧
      (∑ r ∈ T, r.w*r.h) = n*h ∧ (∑ r ∈ T, (r.w+r.h)) = t*n+h ∧
      ∀ r ∈ T, r.x = 0 ∧ r.w = n ∧ y ≤ r.y ∧ r.y+r.h ≤ y+h ∧ 2*r.h+t*(t-1) ≤ 2*h := by
  induction t generalizing h with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 0
    · subst t
      let r : Rect := ⟨0,y,n,h⟩
      refine ⟨{r},Part.single r ⟨hn,by change 0<h; omega⟩,?_⟩
      simp [r]
    -- Keep the preceding strips at their minimum possible total height.
    let k := t*(t+1)/2
    have even : 2*k = t*(t+1) := by
      obtain ⟨u,hu⟩ := Nat.even_mul_succ_self t
      unfold k
      omega
    have kh : k + (t+1) ≤ h := by nlinarith
    obtain ⟨T,hT,ct,at',st,bt⟩ := ih k (by omega) (by omega)
    let R : Rect := ⟨0,y+k,n,h-k⟩
    have pR : R.positive := ⟨hn,by change 0<h-k; omega⟩
    have hsmall : ∀ r ∈ T, r.h ≤ t := by
      intro r hr
      have hh' := (bt r hr).2.2.2.2
      have hx : t*(t-1)+2*t = 2*k := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : t ≤ t* t := by nlinarith
        rw [Nat.mul_add, Nat.mul_one] at even
        omega
      omega
    have hc : ∀ r ∈ T, ∀ s ∈ ({R} : Finset Rect), Compatible r s := by
      intro r hr s hs
      obtain rfl := mem_singleton.mp hs
      have bd := bt r hr
      have sm := hsmall r hr
      constructor
      · apply separate
        simp only [R]
        omega
      · simp only [distShape,R]
        omega
    obtain ⟨p,dis⟩ := hT.join (Part.single R pR) hc
    refine ⟨T ∪ {R},p,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,ct,card_singleton]
    · rw [sum_union dis,at',sum_singleton]
      change n*k + n*(h-k) = _
      rw [← mul_add, Nat.add_sub_of_le (by omega : k ≤ h)]
    · rw [sum_union dis,st,sum_singleton]
      change t*n+k+(n+(h-k)) = _
      rw [Nat.succ_mul]
      omega
    · intro r hr
      have ht' : (t+1)*(t+1-1) = 2*k := by simp [even, mul_comm]
      rcases mem_union.mp hr with ht | hs
      · have := bt r ht
        have := hsmall r ht
        omega
      · obtain rfl := mem_singleton.mp hs
        change 0 = 0 ∧ n = n ∧ y ≤ y+k ∧ y+k+(h-k) ≤ y+h ∧
          2*(h-k)+(t+1)*(t+1-1) ≤ 2*h
        rw [ht']
        omega

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.Part.join
#print axioms RectangleDoubling.Dense.Part.collect
#print axioms RectangleDoubling.Dense.bands
