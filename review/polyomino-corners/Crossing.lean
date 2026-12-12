import PolyBase

namespace PolyOrder
open OMA.S_mo_510284 Finset

-- The signed crossing count of a ray pointing right between two successive rows.
def above (z v : Cell) : ℤ := if z.2 < v.2 then 1 else 0
def step (z v w : Cell) : ℤ := if z.1 < v.1 then above z w - above z v else 0
def mark (z v : Cell) : ℤ := if z.1 < v.1 ∧ v.2 = z.2 + 1 then 1 else 0

def Adj (a b : Cell) : Prop :=
  (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1

theorem step_right {v w : Cell} (s : Adj v w) (x y : ℤ)
    (a : (x+1,y) ≠ v) (b : (x+1,y) ≠ w) :
    step (x,y) v w = step (x+1,y) v w := by
  simp only [Ne, Prod.ext_iff, not_and] at a b
  unfold Adj at s
  simp only [step, above]
  split_ifs <;> omega

theorem step_up {v w : Cell} (s : Adj v w) (x y : ℤ)
    (a : (x,y+1) ≠ v) (b : (x,y+1) ≠ w) :
    step (x,y) v w - step (x,y+1) v w = mark (x,y) w - mark (x,y) v := by
  simp only [Ne, Prod.ext_iff, not_and] at a b
  unfold Adj at s
  simp only [step, above, mark]
  split_ifs <;> omega

theorem step_origin {v w : Cell} (s : Adj v w) (vx : 0 ≤ v.1)
    (a : (0,0) ≠ v) (b : (0,0) ≠ w) :
    step (0,0) v w = above (0,0) w - above (0,0) v := by
  simp only [Ne, Prod.ext_iff, not_and] at a b
  unfold Adj at s
  simp only [step, above]
  split_ifs <;> omega

theorem ray_count {q : Finset Cell} (hq : IsPolyomino q)
    (nn : ∀ w ∈ q, 0 ≤ w.1 ∧ 0 ≤ w.2) (hn : (0,0) ∉ q)
    {a b : Cell} (ha : a ∈ q) (hb : b ∈ q) :
    ∃ f : Cell → ℤ,
        f (0,0) = above (0,0) b - above (0,0) a ∧
        (∀ x y, (x+1,y) ∉ q → f (x,y) = f (x+1,y)) ∧
        (∀ x y, (x,y+1) ∉ q → f (x,y) - f (x,y+1) = mark (x,y) b - mark (x,y) a) ∧
        (∀ z, ((∀ w ∈ q, w.1 ≤ z.1) ∨ (∀ w ∈ q, w.2 ≤ z.2)) → f z = 0) := by
  let P (t : {c : Cell // c ∈ q}) := ∃ f : Cell → ℤ,
        f (0,0) = above (0,0) t.val - above (0,0) a ∧
        (∀ x y, (x+1,y) ∉ q → f (x,y) = f (x+1,y)) ∧
        (∀ x y, (x,y+1) ∉ q → f (x,y) - f (x,y+1) = mark (x,y) t.val - mark (x,y) a) ∧
        (∀ z, ((∀ w ∈ q, w.1 ≤ z.1) ∨ (∀ w ∈ q, w.2 ≤ z.2)) → f z = 0)
  have go (t : {c : Cell // c ∈ q}) (path : Relation.ReflTransGen
      (fun v w : {c : Cell // c ∈ q} => Adj v.val w.val) ⟨a,ha⟩ t) : P t := by
    induction path with
    | refl => exact ⟨fun _ => 0,by simp,by simp,by simp,by simp⟩
    | @tail v w _ s ih =>
      obtain ⟨f,fo,fr,fu,fz⟩ := ih
      have avoid {z : Cell} (h : z ∉ q) (u : {c : Cell // c ∈ q}) : z ≠ u.val :=
        fun e => h (e.symm ▸ u.property)
      refine ⟨fun z => f z + step z v.val w.val,?_,?_,?_,?_⟩
      all_goals dsimp only
      · rw [fo,step_origin s (nn _ v.property).1 (avoid hn v) (avoid hn w)]
        omega
      · intro x y h
        rw [fr x y h, step_right s x y (avoid h v) (avoid h w)]
      · intro x y h
        have h₁ := fu x y h
        have h₂ := step_up s x y (avoid h v) (avoid h w)
        omega
      · intro z h
        rw [fz z h, zero_add]
        rcases h with hx|hy
        · exact if_neg (not_lt.mpr (hx _ v.property))
        simp [step,above,not_lt.mpr (hy _ v.property),not_lt.mpr (hy _ w.property)]
  exact go ⟨b,hb⟩ (hq.2 ⟨a,ha⟩ ⟨b,hb⟩)

end PolyOrder
#print axioms PolyOrder.ray_count
