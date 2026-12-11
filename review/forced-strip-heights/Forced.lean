import ProfileBounds
import Exclude

/-!
# Every prescribed strip height of at least two is forced on an infinite family

For prescribed d ≥ 1 and sufficiently large z the minimizing square
must have an edge slab of dimensions n and n-(d+1), at either orientation.
The finite theorem covers the entire triangular interval of side lengths.
-/
namespace RectangleDoubling.Profile
open Finset
open scoped Classical

def EdgeSlab (n D : ℕ) (P : Finset Plate) : Prop :=
  ∃ p ∈ P, (p.w=n ∧ (p.y=0 ∨ p.y+p.h=n) ∧ p.h+D=n) ∨
    (p.h=n ∧ (p.x=0 ∨ p.x+p.w=n) ∧ p.w+D=n)

theorem of_cells {n D : ℕ} {S : Finset Rect} (h : HasSlab n D S) :
    EdgeSlab n D (S.image Rect.place) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r.place,mem_image_of_mem _ hr,?_⟩
  rcases he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · refine Or.inl ⟨h₁,?_,h₃⟩
    change (r.y:ℝ)=0 ∨ (r.y:ℝ)+r.h=n
    exact_mod_cast h₂
  · refine Or.inr ⟨h₁,?_,h₃⟩
    change (r.x:ℝ)=0 ∨ (r.x:ℝ)+r.w=n
    exact_mod_cast h₂

/-- Simultaneously asserts existence, a two-sided estimate, the cuboid
transfer, and a necessary condition on every minimizing square tiling. -/
theorem forced {n d z : ℕ} (hd : 1 ≤ d) (hz : 4*(4*d+2)^3 ≤ z)
    (hlo : let r := 4*z*z-(4*d*z+1); r*(r+1) ≤ 2*n)
    (hhi : let r := 4*z*z-(4*d*z+1); 2*n < (r+1)*(r+2)) :
    ∃ e : ℕ, (2*d+1)*(4*z*z) ≤ e + 2*(4*d+2)*(2*d*z+1) ∧
      e ≤ (2*d+1)*(4*z*z)+9*d*z+5*d ∧
      GeometricMinimum n (4*z*z) ((n:ℤ)+e) ∧
      CuboidDoubling.SurfaceMinimum n (4*z*z+1) (8*n*n+2*(n+e)) ∧
      ∀ P : Finset Plate, ClosedTiling n P → UniqueDimensions P →
        P.card=4*z*z → geometricWall n P=(n:ℤ)+e → EdgeSlab n (d+1) P := by
  have hlarge : 10*(d+1) ≤ z := by
    have ha : 1 ≤ (4*d+2)^2 := by nlinarith
    linarith [Nat.mul_le_mul_left (4*(4*d+2)) ha]
  obtain ⟨hn,e,hl,hu,hg,hb⟩ := centers hd hlarge hlo hhi
  refine ⟨e,hl,hu,hg,hb,?_⟩
  intro P ht hd' hc hw
  have hn' : 0 < n := by omega
  obtain ⟨S,hS,rfl⟩ := (closed_iff_cell hn').mp ht
  rw [card_image_of_injective S Rect.place_injective] at hc
  rw [geometricWall_image] at hw
  have hs : 2 ≤ 4*d*z+1 := by nlinarith
  have hm : 4*d*z+1 ≤ 4*z*z := by nlinarith [Nat.mul_le_mul_right z hlarge]
  apply of_cells
  by_contra ha
  have hw' := lower_unless hS (dimensions_image.mp hd') hc hs hm hn hn'
    hhi (fun _ hh hne => exclude hd hz hh hne) ha
  omega

end RectangleDoubling.Profile

#print axioms RectangleDoubling.Profile.of_cells
#print axioms RectangleDoubling.Profile.forced
