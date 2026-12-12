import Belt
import StripArea

namespace PolyOrder
open Finset OMA.S_mo_510284

theorem corner_density {p : Finset Cell} {r : ℕ × ℕ} {d e : ℕ}
    (hp : IsPolyomino p) (h1 : 0 < r.1) (h2 : 0 < r.2) (hr : d ≤ r.2)
    (bound : Limits p d e) (ht : Tiles p (rectangle r)) :
    p.card * (r.1 + r.2) + e * (d*d) ≤ e * (d * (r.1 + r.2) + p.card) := by
  obtain ⟨tiles,hc,hd,hm⟩ := ht
  have here (q) (hq : q ∈ tiles) (z) (hz : z ∈ q) : z ∈ rectangle r := by
    rw [← hc]
    exact mem_biUnion.mpr ⟨q,hq,hz⟩
  have caps (q) (hq : q ∈ tiles) := bound q (hm q hq) (by
    intro w hw
    have := mem_board.mp (here q hq w hw)
    exact ⟨this.1,this.2.2.1⟩)
  have cnt := belt_count (e := e) h1 h2 hc hd
    (fun _ hq => owns_corner hp h1 h2 hc hd hm hq)
    (fun q hq => ⟨(caps q hq).1,(caps q hq).2.1⟩)
  have sub : belt r tiles ⊆ tiles := by
    intro q hq
    rcases mem_union.mp hq with x|y
    · exact (mem_filter.mp x).1
    · exact (mem_filter.mp y).1
  have within (q) (hq : q ∈ belt r tiles) (z) (hz : z ∈ q) :
      z ∈ rectangle r ∧ (z.1 < (d : ℤ) ∨ z.2 < (d : ℤ)) := by
    have h := sub hq
    have lim := (caps q h).2.2 z hz
    refine ⟨here q h z hz,?_⟩
    rcases mem_union.mp hq with x|y
    · obtain ⟨v,hv⟩ := (mem_filter.mp x).2
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      change v.1 = 0 at e
      have := (lim v hv).1
      omega
    · obtain ⟨v,hv⟩ := (mem_filter.mp y).2
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      change v.2 = 0 at e
      have := (lim v hv).2
      omega
  have strip := strip_area hr
    (fun q hq => rigid_card (p := p) (hm q (sub hq)))
    (fun q hq u hu => hd q (sub hq) u (sub hu)) within
  calc
    _ ≤ p.card * (((belt r tiles).card + 1) * e) + e * (d*d) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ cnt) _
    _ = e * ((belt r tiles).card * p.card + d * d + p.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right strip _)

theorem strict_density {p : Finset Cell} {r : ℕ × ℕ} {d e : ℕ}
    (hp : IsPolyomino p) (h1 : 0 < r.1) (h2 : 0 < r.2) (hr : d ≤ r.2)
    (bound : Limits p d e) (ht : Tiles p (rectangle r)) (small : p.card < d*d) :
    p.card < d * e := by
  have cap := corner_density hp h1 h2 hr bound ht
  have ze : 0 < e := by
    by_contra! he
    have : e = 0 := by omega
    rw [this,zero_mul,zero_mul,add_zero] at cap
    exact (Nat.not_lt.mpr cap) (Nat.mul_pos (card_pos.mpr hp.1) (by omega))
  by_contra! h
  have u := Nat.mul_le_mul_right (r.1+r.2) h
  have v := Nat.mul_lt_mul_of_pos_left small ze
  rw [Nat.mul_add e,← Nat.mul_assoc e d (r.1+r.2), Nat.mul_comm e d] at cap
  omega

end PolyOrder
#print axioms PolyOrder.corner_density
#print axioms PolyOrder.strict_density
