import Parts
import Block

/-!
Place one six-tile block for each selected cyclic class. A single
extra tile finishes the last row, including the case of an empty row.
-/

open Finset
namespace RectangleDoubling.Dense

theorem row_order {C i j : ℕ} (_hc : 0 < C) (h : i < j) :
    i/C < j/C ∨ (i/C = j/C ∧ i%C < j%C) := by
  have le := Nat.div_le_div_right h.le (c := C)
  by_cases he : i/C = j/C
  · have hi := Nat.mod_add_div i C
    have hj := Nat.mod_add_div j C
    rw [he] at hi
    exact Or.inr ⟨he,by omega⟩
  · exact Or.inl (by omega)

def slot (d C i : ℕ) : Rect :=
  ⟨i%C * (2*d), i/C * (d+1), 2*d, d+1⟩

theorem earlier {r s : Rect} {d C i j : ℕ} (hc : 0 < C) (h : i < j)
    (hr : r.fits (slot d C i))
    (hx : j%C*(2*d) ≤ s.x) (hy : j/C*(d+1) ≤ s.y) :
    Disjoint r.cells s.cells := by
  simp only [Rect.fits,slot] at hr
  apply separate
  rcases row_order hc h with hl|⟨_,hl⟩
  · have he := Nat.mul_le_mul_right (d+1) (show i/C+1 ≤ j/C from hl)
    rw [Nat.succ_mul] at he
    omega
  · have he := Nat.mul_le_mul_right (2*d) (show i%C+1 ≤ j%C from hl)
    rw [Nat.succ_mul] at he
    omega

theorem core {d C K : ℕ} (hd : 2 ≤ d) (hc : 0 < C)
    (hK : 6*K+2 ≤ d*(d-1)) :
    ∃ S : Finset Rect, Tiling ⟨0,0,C*(2*d),(K/C+1)*(d+1)⟩ S ∧ DifferentShapes S ∧
      S.card = 6*K+1 ∧ (∑ r ∈ S, (r.w+r.h)) ≤ K*(8*d+2)+C*(2*d)+(d+1) ∧
      ∀ r ∈ S, r.h ≤ d+1 := by
  obtain ⟨f, hf, hdj⟩ := select d K hK
  have ex (i : Fin K) := block d (i.val%C*(2*d)) (i.val/C*(d+1)) (f i)
    (hf i).1 (hf i).2
  choose S til diff count cost identity using ex
  have fit (i : Fin K) (r : Rect) (hr : r ∈ S i) : r.fits (slot d C i.val) :=
    (til i).1.1 r hr |>.2
  have pa (i : Fin K) : Part (S i) :=
    ⟨fun r hr => ((til i).1.1 r hr).1,(til i).1.2,diff i⟩
  have sep (i j : Fin K) (hij : i < j)
      (r : Rect) (hr : r ∈ S i) (s : Rect) (hs : s ∈ S j) :
      Disjoint r.cells s.cells :=
    earlier hc hij (fit i r hr) (fit j s hs).1 (fit j s hs).2.2.1
  have cross (i j : Fin K) (hij : i ≠ j)
      (r : Rect) (hr : r ∈ S i) (s : Rect) (hs : s ∈ S j) : Compatible r s := by
    constructor
    · rcases lt_or_gt_of_ne hij with h | h
      · exact sep i j h r hr s hs
      · exact (sep j i h s hs r hr).symm
    obtain ⟨_,lr,_,u,hu,e,a⟩ := identity i r hr
    obtain ⟨_,ls,_,v,hv,g,b⟩ := identity j s hs
    have aux (he : r.w = s.w ∧ r.h = s.h) : False := by
      rw [← he.1] at b
      have eq := decode (good_of_mem_orbit (hf i).1 hu)
        (good_of_mem_orbit (hf j).1 hv) (e.symm.trans (he.2.trans g)) a b
      exact disjoint_left.mp (hdj i j hij) hu (eq.symm ▸ hv)
    exact ⟨aux,fun h => aux (by omega)⟩
  let T := univ.biUnion S
  obtain ⟨pt,ds⟩ := Part.collect S pa cross
  let R : Rect := ⟨K%C*(2*d), K/C*(d+1), (C-K%C)*(2*d), d+1⟩
  have lt := Nat.mod_lt K hc
  have posR : R.positive := ⟨Nat.mul_pos (by omega) (by omega), by simp [R]⟩
  have sepR : ∀ r ∈ T, ∀ s ∈ ({R} : Finset Rect), Compatible r s := by
    intro r hr s hs
    obtain rfl := mem_singleton.mp hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    refine ⟨earlier hc i.isLt (fit i r hi) le_rfl le_rfl,?_⟩
    have := (identity i r hi).1
    have hw : 2*d ≤ (C-K%C)*(2*d) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [distShape,R]
    omega
  obtain ⟨pu,du⟩ := pt.join (Part.single R posR) sepR
  refine ⟨T ∪ {R},?_,pu.diff,?_,?_,?_⟩
  · apply Packing.tiling_of_area
    · refine ⟨fun r hr => ⟨pu.pos r hr,?_⟩,pu.sep⟩
      rcases mem_union.mp hr with ht|hs
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
        have fx := fit i r hi
        have wx := Nat.mul_le_mul_right (2*d) (show i.val%C+1 ≤ C from Nat.mod_lt i.val hc)
        have wy := Nat.mul_le_mul_right (d+1) (Nat.succ_le_succ (Nat.div_le_div_right
          (c:=C) i.isLt.le))
        rw [Nat.succ_mul] at wx
        rw [Nat.succ_mul,Nat.succ_mul] at wy
        simp only [Rect.fits,slot,zero_add,Nat.succ_mul (K/C) (d+1)] at fx ⊢
        omega
      · obtain rfl := mem_singleton.mp hs
        have exw : K%C*(2*d)+(C-K%C)*(2*d) = C*(2*d) := by
          rw [← add_mul, Nat.add_sub_of_le lt.le]
        simp only [Rect.fits,R,zero_add,Nat.succ_mul (K/C) (d+1)]
        omega
    · have area (i : Fin K) : (∑ r ∈ S i, r.w*r.h) = 2*d*(d+1) := (til i).area
      rw [sum_union du,sum_singleton,sum_biUnion ds]
      simp only [area,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,R]
      have hk : K+(C-K%C) = C*(K/C+1) := by
        have := Nat.mod_add_div K C
        rw [mul_add,mul_one]
        omega
      calc
        _ = (K+(C-K%C))*(2*d)*(d+1) := by ring
        _ = _ := by rw [hk]; ring
  · rw [card_union_of_disjoint du,card_singleton,
        card_biUnion ds]
    simp [count,mul_comm]
  · rw [sum_union du,sum_singleton,sum_biUnion ds]
    simp only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,R]
    have := Nat.mul_le_mul_right (2*d) (Nat.sub_le C (K%C))
    omega
  · intro r hr
    rcases mem_union.mp hr with ht|hs
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      have := (identity i r hi).1
      omega
    · obtain rfl := mem_singleton.mp hs
      exact le_rfl

end RectangleDoubling.Dense

#print axioms RectangleDoubling.Dense.row_order
#print axioms RectangleDoubling.Dense.earlier
#print axioms RectangleDoubling.Dense.core
