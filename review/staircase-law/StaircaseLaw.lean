import RectangleDoubling

/-!
# An unbounded family of staircase steps for distinct rectangles

Prepared by GitHub user mariebks with Codex assistance.
-/

/-!
# A bound for every tiled strip of height at least three

With a spanning tile, remove just its contribution to the sum of
H times semiperimeter minus area. All other shapes cost at least 3H,
apart from a few small exceptions whose deficits sum to at most H+4.
-/
namespace RectangleDoubling.Skip
open Finset

private def deficit (H : ℕ) (r : Rect) : ℕ :=
  (if r.w=1 ∧ r.h=1 then H+1 else 0) +
  (if r.w+r.h=3 then 2 else 0) +
  (if r.w=2 ∧ r.h=2 then 1 else 0)

private theorem charge {H : ℕ} (hH : 3 ≤ H) {r : Rect} (hp : r.positive) (hb : r.h ≤ H) :
    r.w*r.h + 3*H ≤ H*(r.w+r.h) + deficit H r := by
  obtain ⟨hw,hh⟩ := hp
  unfold deficit
  by_cases h3 : 3 ≤ r.h
  · have h := Nat.mul_le_mul_right r.w hb
    have := Nat.mul_le_mul_left H h3
    apply le_trans _ (Nat.le_add_right _ _)
    nlinarith
  by_cases w3 : 3 ≤ r.w
  · have h := Nat.mul_le_mul_right (H-r.h) w3
    have he : H-r.h+r.h = H := by omega
    have ht := congrArg (fun a => r.w * a) he
    apply le_trans _ (Nat.le_add_right _ _)
    nlinarith [Nat.mul_le_mul_left r.h hH]
  interval_cases h : r.h <;> interval_cases w : r.w <;> simp [*] <;> omega

private theorem budget {S : Finset Rect} (h : DifferentShapes S)
    (hp : ∀ r ∈ S, r.positive) (H : ℕ) :
    (∑ r ∈ S, deficit H r) ≤ H+4 := by
  have h₁ := h.unit_count
  have h₂ : (S.filter (fun r => r.w+r.h=3)).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hs,hf⟩ := mem_filter.mp hs
    obtain ⟨hrw,hrh⟩ := hp r hr
    obtain ⟨hsw,hsh⟩ := hp s hs
    by_contra hne
    obtain ⟨hd,ht⟩ := h r hr s hs hne
    omega
  have h₃ : (S.filter (fun r => r.w=2 ∧ r.h=2)).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr,he,hf⟩ := mem_filter.mp hr
    obtain ⟨hs,hg,hi⟩ := mem_filter.mp hs
    by_contra hne
    exact (h r hr s hs hne).1 ⟨he.trans hg.symm,hf.trans hi.symm⟩
  have hu := Nat.mul_le_mul_right (H+1) h₁
  unfold deficit
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem full_cost {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hh : 3 ≤ B.h) {c : Rect} (hc : c ∈ S) (hf : c.h = B.h) :
    3*(S.card:ℤ)-5 ≤ wall B S := by
  let R := S.erase c
  have hr : R ⊆ S := erase_subset c S
  have hp : ∀ r ∈ R, r.positive := fun r h => (ht.1.1 r (hr h)).1
  have hb : ∀ r ∈ R, r.h ≤ B.h := by
    intro r h
    have hw := (ht.1.1 r (hr h)).2
    unfold Rect.fits at hw
    omega
  have hle := sum_le_sum (s:=R) (fun r h => charge hh (hp r h) (hb r h))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hle
  have hD := budget (hd.subset hr) hp B.h
  have ha : (∑ r ∈ R, r.w*r.h) + c.w*B.h = B.w*B.h := by
    rw [← ht.area,← hf]
    exact sum_erase_add S (fun r => r.w*r.h) hc
  have hs : (∑ r ∈ R, (r.w+r.h)) + (c.w+B.h) = ∑ r ∈ S, (r.w+r.h) := by
    rw [← hf]
    exact sum_erase_add S (fun r => r.w+r.h) hc
  have hk : R.card+1 = S.card := card_erase_add_one hc
  by_contra h
  unfold wall at h
  have hsm : (∑ r ∈ R, (r.w+r.h)) + c.w + 3 ≤ B.w + 3*R.card := by omega
  have hm := Nat.mul_le_mul_left B.h hsm
  nlinarith

theorem thick_area {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hh : 3 ≤ B.h) (hw : 0 < B.w) :
    (B.w:ℤ) ≤ wall B S ∨ 3*(S.card:ℤ)-5 ≤ wall B S := by
  by_cases hc : ∃ c ∈ S, c.h = B.h
  · obtain ⟨c,hc,hf⟩ := hc
    exact Or.inr (full_cost ht hd hh hc hf)
  left
  have hsmall : ∀ r ∈ S, r.h < B.h := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hne : r.h ≠ B.h := fun h => hc ⟨r,hr,h⟩
    unfold Rect.fits at hf
    omega
  have hw' := ht.1.width_lower 2 (fun _ hx => ht.column_two (by omega) hsmall hx)
  have ht' := ht.transpose
  have hh' := ht'.1.width_lower 1 (fun _ hx => ht'.column_one hw hx)
  rw [sum_image (fun _ _ _ _ he => Rect.transpose_injective he)] at hh'
  simp only [Rect.transpose,one_mul] at hh'
  unfold wall
  rw [sum_add_distrib]
  omega

end RectangleDoubling.Skip
#print axioms RectangleDoubling.Skip.full_cost
#print axioms RectangleDoubling.Skip.thick_area

/-!
# Necessary width and wall conditions for all two-row tilings

The effective index is the number of short tiles if one of them has
width two. Otherwise increment the index to charge the missing width.
-/
namespace RectangleDoubling.Ladder
open Finset

def cut (m s : ℕ) := 2*((m-s)*(m-s+1)) + s*(s+1)
def halfTri (s : ℕ) := (s*(s+1)+3)/4
def price (m s : ℕ) := 2*m + halfTri s - s - 4

theorem effective {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hh : B.h = 2) :
    ∃ t : ℕ, cut (S.card+1) t ≤ 4*B.w+4 ∧
      2*((S.card:ℤ)+1)+halfTri t ≤ wall B S + t + 4 := by
  let F := S.filter fun r => r.h = 2
  let T := S.filter fun r => r.h = 1
  have hheight : ∀ r ∈ S, r.h = 1 ∨ r.h = 2 := by
    intro r hr
    have hp := ht.1.1 r hr
    simp only [Rect.positive, Rect.fits] at hp
    omega
  have hFS : F ⊆ S := by
    intro r hr
    exact (mem_filter.mp hr).1
  have hTS : T ⊆ S := by
    intro r hr
    exact (mem_filter.mp hr).1
  have hFheight : ∀ r ∈ F, r.h = 2 := by
    intro r hr
    exact (mem_filter.mp hr).2
  have hTheight : ∀ r ∈ T, r.h = 1 := by
    intro r hr
    exact (mem_filter.mp hr).2
  have hdis : Disjoint F T := by
    apply disjoint_left.mpr
    intro r hr hs
    have h2 := hFheight r hr
    have h1 := hTheight r hs
    omega
  have hcover : F ∪ T = S := by
    ext r
    simp only [mem_union, F, T, mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      exact (hheight r hr).elim (fun h => Or.inr ⟨hr,h⟩)
        (fun h => Or.inl ⟨hr,h⟩)
  have hcard : F.card + T.card = S.card := by
    rw [← card_union_of_disjoint hdis, hcover]

  have hFinj : Set.InjOn Rect.w (F : Set Rect) := by
    intro r hr s hs he
    by_contra hne
    exact (hd r (hFS hr) s (hFS hs) hne).1
      ⟨he,(hFheight r hr).trans (hFheight s hs).symm⟩
  have hTinj : Set.InjOn Rect.w (T : Set Rect) := by
    intro r hr s hs he
    by_contra hne
    exact (hd r (hTS hr) s (hTS hs) hne).1
      ⟨he,(hTheight r hr).trans (hTheight s hs).symm⟩
  have hFpos : ∀ x ∈ F.image Rect.w, 0 < x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (ht.1.1 r (hFS hr)).1.1
  have hTpos : ∀ x ∈ T.image Rect.w, 0 < x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact (ht.1.1 r (hTS hr)).1.1
  have hFbound : F.card*(F.card+1) ≤ 2*∑ r ∈ F, r.w := by
    have h := distinct_positive_sum (F.image Rect.w) hFpos
    rw [card_image_iff.mpr hFinj, sum_image hFinj] at h
    exact h
  have hTbound : T.card*(T.card+1) ≤ 2*∑ r ∈ T, r.w := by
    have h := distinct_positive_sum (T.image Rect.w) hTpos
    rw [card_image_iff.mpr hTinj, sum_image hTinj] at h
    exact h

  have hsplit (g : Rect → ℕ) :
      (∑ r ∈ S, g r) = (∑ r ∈ F, g r) + ∑ r ∈ T, g r := by
    rw [← sum_union hdis, hcover]
  have hFarea : (∑ r ∈ F, r.w*r.h) = 2*∑ r ∈ F, r.w := by
    calc
      _ = ∑ r ∈ F, 2*r.w := by
        apply sum_congr rfl
        intro r hr
        rw [hFheight r hr]
        omega
      _ = _ := by rw [mul_sum]
  have hTarea : (∑ r ∈ T, r.w*r.h) = ∑ r ∈ T, r.w := by
    apply sum_congr rfl
    intro r hr
    rw [hTheight r hr, mul_one]
  have harea : 2*(∑ r ∈ F, r.w) + (∑ r ∈ T, r.w) = 2*B.w := by
    have ha := ht.area
    rw [hsplit (fun r => r.w*r.h), hFarea, hTarea, hh] at ha
    omega

  have hFcost : (∑ r ∈ F, (r.w+r.h)) =
      (∑ r ∈ F, r.w) + 2*F.card := by
    rw [sum_add_distrib]
    have he : (∑ r ∈ F, r.h) = ∑ _r ∈ F, (2 : ℕ) := by
      apply sum_congr rfl
      intro r hr
      exact hFheight r hr
    rw [he]
    simp [mul_comm]
  have hTcost : (∑ r ∈ T, (r.w+r.h)) =
      (∑ r ∈ T, r.w) + T.card := by
    rw [sum_add_distrib]
    have he : (∑ r ∈ T, r.h) = ∑ _r ∈ T, (1 : ℕ) := by
      apply sum_congr rfl
      intro r hr
      exact hTheight r hr
    rw [he]
    simp
  have hcost : (∑ r ∈ S, (r.w+r.h)) =
      (∑ r ∈ F, r.w) + (∑ r ∈ T, r.w) +
        2*F.card + T.card := by
    rw [hsplit (fun r => r.w+r.h), hFcost, hTcost]
    omega
  have hFextra (h1 : 1 ∉ F.image Rect.w) :
      (F.card+1)*(F.card+2) ≤ 2*(1+∑ r ∈ F, r.w) := by
    have h := distinct_positive_sum (insert 1 (F.image Rect.w)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact hFpos x hx)
    rw [card_insert_of_notMem h1, sum_insert h1,
      card_image_iff.mpr hFinj, sum_image hFinj] at h
    exact h
  have hTinsert (h2 : 2 ∉ T.image Rect.w) :
      (T.card+1)*(T.card+2) ≤ 2*(2+∑ r ∈ T, r.w) := by
    have h := distinct_positive_sum (insert 2 (T.image Rect.w)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact hTpos x hx)
    rw [card_insert_of_notMem h2, sum_insert h2,
      card_image_iff.mpr hTinj, sum_image hTinj] at h
    exact h
  have hcross (h2 : 2 ∈ T.image Rect.w) : 1 ∉ F.image Rect.w := by
    intro h1
    obtain ⟨r,hr,hrw⟩ := mem_image.mp h2
    obtain ⟨q,hq,hqw⟩ := mem_image.mp h1
    have hne : q ≠ r := by
      intro he
      subst r
      have := hFheight q hq
      have := hTheight q hr
      omega
    exact (hd q (hFS hq) r (hTS hr) hne).2
      ⟨hqw.trans (hTheight r hr).symm,
        (hFheight q hq).trans hrw.symm⟩

  unfold wall
  rw [hcost,hh]
  by_cases h2 : 2 ∈ T.image Rect.w
  · have hb := hFextra (hcross h2)
    refine ⟨T.card,?_,?_⟩
    · unfold cut
      rw [show S.card+1-T.card = F.card+1 by omega,
        show F.card+1+1=F.card+2 by omega]
      omega
    · unfold halfTri
      omega
  · have hb := hTinsert h2
    refine ⟨T.card+1,?_,?_⟩
    · unfold cut
      rw [show S.card+1-(T.card+1) = F.card by omega,
        show T.card+1+1=T.card+2 by omega]
      omega
    · unfold halfTri
      rw [show T.card+1+1=T.card+2 by omega]
      omega

theorem cut_mono {m u v : ℕ} (hu : u ≤ v) (hv : v ≤ m) (hd : 3*v ≤ 2*m+2) :
    cut m v ≤ cut m u := by
  induction v, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ v h ih =>
    have prior := ih (by omega) (by omega)
    apply le_trans _ prior
    unfold cut
    rw [show m-v=m-(v+1)+1 by omega]
    have he : m-(v+1)+(v+1)=m := by omega
    nlinarith

theorem price_eq {m s : ℕ} (hm : s+2 ≤ m) :
    (price m s : ℤ) + s + 4 = 2*(m:ℤ)+halfTri s := by
  unfold price
  omega

theorem two_rows {B : Rect} {S : Finset Rect} {m s : ℕ}
    (ht : Tiling B S) (hd : DifferentShapes S) (hh : B.h = 2)
    (hc : S.card+1=m) (hs : 3 ≤ s) (hm : s+2 ≤ m)
    (hdn : 3*s ≤ 2*m+5) (hn : 4*B.w+4 < cut m (s-1)) :
    (price m s : ℤ) ≤ wall B S := by
  obtain ⟨t,hw,hp⟩ := effective ht hd hh
  rw [hc] at hw
  have hl : s ≤ t := by
    by_contra! h
    have := cut_mono (m:=m) (u:=t) (v:=s-1) (by omega) (by omega) (by omega)
    omega
  have hprod : s*(s+1)+4*t ≤ t*(t+1)+4*s := by
    have h := Nat.mul_le_mul_right (t-s) (show 3 ≤ t+s by omega)
    have e : t-s+s=t := by omega
    have h1 := congrArg (fun x => t*x) e
    have h2 := congrArg (fun x => s*x) e
    nlinarith
  have hprice := price_eq hm
  unfold halfTri at hp hprice
  omega

end RectangleDoubling.Ladder
#print axioms RectangleDoubling.Ladder.effective
#print axioms RectangleDoubling.Ladder.two_rows

/-!
# Lower bound for a ladder step

An edge-spanning tile leaves a strip.  Height two is controlled by the
effective-index estimate, height at least three by the area charge, and a
height-one remainder is incompatible with the upper cut inequality.
-/
namespace RectangleDoubling.Ladder
open Finset

private theorem n_pos {n m s : ℕ} (hs : 3 ≤ s) (hm : s+2 ≤ m)
    (hn : price m s ≤ n) :
    0 < n := by
  have he := price_eq hm
  have hh : 0 < halfTri s := by
    have hprod : 12 ≤ s*(s+1) := by nlinarith
    unfold halfTri
    omega
  have hp : (0 : ℤ) < (price m s : ℤ) := by
    have hm' : (s : ℤ)+2 ≤ m := by exact_mod_cast hm
    omega
  have hp' : 0 < price m s := by exact_mod_cast hp
  omega

private theorem edge_lower {n m s : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 3≤s) (hm : s+2≤m) (hdn : 3*s ≤ 2*m+5)
    (hn : price m s ≤ n) (htk : price m s +8 ≤ 3*m)
    (hhi : 4*n+4 < cut m (s-1))
    {r : Rect} (hr : r ∈ S) (hw : r.w=n)
    (he : r.y=0 ∨ r.y+r.h=n) :
    (n:ℤ)+price m s ≤ wall (square n) S := by
  let B := remainder n r
  let U := S.erase r
  have hp : Packing B U := ht.remainder_packing hr hw he
  have ha : (∑ p ∈ U, p.w*p.h) = B.w*B.h := ht.remainder_area hr hw
  have htu : Tiling B U := hp.tiling_of_area ha
  have hcard : U.card+1=m := by
    have h := card_erase_add_one hr
    dsimp only [U]
    omega
  have hdu : DifferentShapes U := hd.subset (erase_subset r S)
  have hbw : B.w=n := rfl
  have hpos : 0 < B.h := by
    have hu : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨p,hp⟩ := hu
    have hf := (htu.1.1 p hp).2
    have hh := (htu.1.1 p hp).1.2
    unfold Rect.fits at hf
    omega
  have hn' : 0 < n := n_pos hs hm hn
  have hrem : (price m s:ℤ) ≤ wall B U := by
    by_cases hthree : 3 ≤ B.h
    · rcases RectangleDoubling.Skip.thick_area htu hdu hthree (by omega) with hwide | hcost
      · rw [hbw] at hwide
        have hnz : (price m s:ℤ) ≤ n := by exact_mod_cast hn
        omega
      · have hc' : (U.card:ℤ)+1=m := by exact_mod_cast hcard
        have hk' : (price m s:ℤ)+8 ≤ 3*m := by exact_mod_cast htk
        omega
    · have hsmall : B.h=1 ∨ B.h=2 := by omega
      rcases hsmall with hone | htwo
      · have hwidth := strip_distinct_widths hp hdu hone ha
        have hu : U.card=m-1 := by omega
        have hm1 : m-1+1=m := by omega
        rw [hu,hm1,hbw] at hwidth
        have hcut := cut_mono (m:=m) (u:=2) (v:=s-1)
          (by omega) (by omega) (by omega)
        have hupper : 4*n+4 < cut m 2 := lt_of_lt_of_le hhi hcut
        unfold cut at hupper
        have hm2 : m-2+1=m-1 := by omega
        rw [hm2] at hupper
        nlinarith
      · apply two_rows htu hdu htwo hcard hs hm hdn
        rw [hbw]
        exact hhi
  rw [ht.remainder_wall hr hw]
  change (n:ℤ)+price m s ≤ (n:ℤ)+wall B U
  omega

private theorem full_width_lower {n m s : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 3≤s) (hm : s+2≤m) (hdn : 3*s ≤ 2*m+5)
    (hn : price m s ≤ n) (htk : price m s +8 ≤ 3*m)
    (hhi : 4*n+4 < cut m (s-1))
    {r : Rect} (hr : r ∈ S) (hw : r.w=n) :
    (n:ℤ)+price m s ≤ wall (square n) S := by
  by_cases he : r.y=0 ∨ r.y+r.h=n
  · exact edge_lower ht hd hc hs hm hdn hn htk hhi hr hw he
  · have hf := (ht.1.1 r hr).2
    simp only [Rect.fits,square] at hf
    have hy : 0<r.y := by omega
    have hy' : r.y+r.h<n := by omega
    have hl := ht.interior_lower hr hw hy hy'
    have hnz : (price m s:ℤ) ≤ n := by exact_mod_cast hn
    omega

theorem ladder_lower {n m s : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 3≤s) (hm : s+2≤m) (hdn : 3*s ≤ 2*m+5)
    (hn : price m s ≤ n) (htk : price m s +8 ≤ 3*m)
    (hhi : 4*n+4 < cut m (s-1)) :
    (n:ℤ)+price m s ≤ wall (square n) S := by
  have hn' : 0 < n := n_pos hs hm hn
  by_cases hx : ∃ r∈S, r.w=n
  · obtain ⟨r,hr,hw⟩ := hx
    exact full_width_lower ht hd hc hs hm hdn hn htk hhi hr hw
  by_cases hy : ∃ r∈S, r.h=n
  · obtain ⟨r,hr,hh⟩ := hy
    have hT : Tiling (square n) (S.image Rect.transpose) := by
      simpa [square,Rect.transpose] using ht.transpose
    have hL := full_width_lower hT hd.transpose (by simpa using hc)
      hs hm hdn hn htk hhi (mem_image_of_mem Rect.transpose hr) hh
    have hw : wall (square n) (S.image Rect.transpose)=wall (square n) S := by
      simpa [square,Rect.transpose] using wall_transpose (square n) S
    simpa [hw] using hL
  have hwidth : ∀ r∈S, r.w<n := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hne : r.w≠n := fun he => hx ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hheight : ∀ r∈S, r.h<n := by
    intro r hr
    have hf := (ht.1.1 r hr).2
    have hne : r.h≠n := fun he => hy ⟨r,hr,he⟩
    simp only [Rect.fits,square] at hf
    omega
  have hws := ht.width_two hn' hheight
  have hhs := ht.height_two hn' hwidth
  have hws' : (2*n:ℤ) ≤ ((∑ r∈S,r.w):ℤ) := by exact_mod_cast hws
  have hhs' : (2*n:ℤ) ≤ ((∑ r∈S,r.h):ℤ) := by exact_mod_cast hhs
  have hnz : (price m s:ℤ) ≤ n := by exact_mod_cast hn
  rw [wall_square]
  omega

end RectangleDoubling.Ladder

#print axioms RectangleDoubling.Ladder.ladder_lower

namespace RectangleDoubling.Ladder
open Finset

private def rodAt (y : ℕ) (r : Rect) : Rect := ⟨r.x,y,r.w,1⟩

def rods (ws : List ℕ) (x y : ℕ) : Finset Rect :=
  (columns ws x).image (rodAt y)

private theorem rodAt_injOn (ws : List ℕ) (x y : ℕ)
    (hp : ∀ w∈ws,0<w) : Set.InjOn (rodAt y) (columns ws x : Set Rect) := by
  intro a ha b hb he
  have hba := columns_bounds ws x hp a ha
  have hbb := columns_bounds ws x hp b hb
  rcases a with ⟨ax,ay,aw,ah⟩
  rcases b with ⟨bx,by',bw,bh⟩
  simp only [rodAt,Rect.mk.injEq] at he hba hbb ⊢
  omega

theorem rods_bounds (ws : List ℕ) (x y : ℕ) (hp : ∀ w∈ws,0<w) :
    ∀ r ∈ rods ws x y,
      0<r.w ∧ x≤r.x ∧ r.x+r.w≤x+ws.sum ∧ r.y=y ∧ r.h=1 := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  have hb := columns_bounds ws x hp a ha
  exact ⟨hb.1,hb.2.1,hb.2.2.1,rfl,rfl⟩

theorem rods_card (ws : List ℕ) (x y : ℕ) (hp : ∀ w∈ws,0<w) :
    (rods ws x y).card=ws.length := by
  unfold rods
  rw [card_image_iff.mpr (rodAt_injOn ws x y hp),columns_card ws x hp]

theorem rods_sum (ws : List ℕ) (x y : ℕ) (hp : ∀ w∈ws,0<w) :
    (∑ r∈rods ws x y,r.w)=ws.sum := by
  unfold rods
  rw [sum_image (rodAt_injOn ws x y hp)]
  simpa only [rodAt] using columns_sum ws x hp

theorem rods_width_mem (ws : List ℕ) (x y : ℕ) {r : Rect}
    (hr : r∈rods ws x y) : r.w∈ws := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  simpa only [rodAt] using columns_width_mem ws x ha

theorem rods_width_inj (ws : List ℕ) (x y : ℕ) (hn : ws.Nodup) :
    ∀ r∈rods ws x y, ∀ s∈rods ws x y, r.w=s.w → r=s := by
  intro r hr s hs he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
  have hab := columns_width_inj ws x hn a ha b hb (by
    simpa only [rodAt] using he)
  rw [hab]

theorem rods_disjoint (ws : List ℕ) (x y : ℕ) (hp : ∀ w∈ws,0<w) :
    (rods ws x y : Set Rect).Pairwise
      (fun r s => Disjoint r.cells s.cells) := by
  intro r hr s hs hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
  have hab : a ≠ b := by
    intro he
    exact hne (congrArg (rodAt y) he)
  have hd := columns_disjoint ws x hp ha hb hab
  have hba := columns_bounds ws x hp a ha
  have hbb := columns_bounds ws x hp b hb
  apply disjoint_left.mpr
  intro p hpa hpb
  have hpa' : (p.1,0) ∈ a.cells := by
    simp only [Rect.mem_cells,rodAt] at hpa ⊢
    omega
  have hpb' : (p.1,0) ∈ b.cells := by
    simp only [Rect.mem_cells,rodAt] at hpb ⊢
    omega
  exact disjoint_left.mp hd hpa' hpb'

end RectangleDoubling.Ladder

#print axioms RectangleDoubling.Ladder.rods_bounds
#print axioms RectangleDoubling.Ladder.rods_card
#print axioms RectangleDoubling.Ladder.rods_sum
#print axioms RectangleDoubling.Ladder.rods_width_mem
#print axioms RectangleDoubling.Ladder.rods_width_inj
#print axioms RectangleDoubling.Ladder.rods_disjoint

namespace RectangleDoubling.Ladder

private def Valid (s δ : ℕ) (a b : List ℕ) : Prop :=
  δ ≤ 1 ∧ (s*(s+1)) % 4 = 2*δ ∧ (a++b).Nodup ∧
  (∀ w ∈ a++b, 0 < w) ∧
  4*a.sum = s*(s+1)+2*δ ∧ 4*b.sum = s*(s+1)+2*δ ∧
  a.length+b.length=s ∧
  ∀ w ∈ a++b, w ≤ s+δ ∧ (δ=1 → w≠s)

private theorem nodup_extend {a b : List ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (hold : (a++b).Nodup)
    (hout : ∀ z ∈ [x₁,x₂,y₁,y₂], z ∉ a++b)
    (h12 : x₁≠x₂) (h1y1 : x₁≠y₁) (h1y2 : x₁≠y₂)
    (h2y1 : x₂≠y₁) (h2y2 : x₂≠y₂) (hy : y₁≠y₂) :
    ((x₁::x₂::a)++(y₁::y₂::b)).Nodup := by
  obtain ⟨ha,hb,hab⟩ := List.nodup_append.mp hold
  have hy1b : y₁ ∉ b := by
    intro h
    exact hout y₁ (by simp) (by simp [h])
  have hy2b : y₂ ∉ b := by
    intro h
    exact hout y₂ (by simp) (by simp [h])
  have hyb : (y₁::y₂::b).Nodup := by
    simp only [List.nodup_cons]
    exact ⟨by simp [hy,hy1b],hy2b,hb⟩
  have hab' : (a++(y₁::y₂::b)).Nodup := by
    rw [List.nodup_append]
    refine ⟨ha,hyb,?_⟩
    intro u hu v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|hv
    · intro he
      exact hout v (by simp) (List.mem_append.mpr (Or.inl (he ▸ hu)))
    · intro he
      exact hout v (by simp) (List.mem_append.mpr (Or.inl (he ▸ hu)))
    · exact hab u hu v hv
  have hx2 : x₂ ∉ a++(y₁::y₂::b) := by
    simp only [List.mem_append,List.mem_cons]
    rintro (h|h|h|h)
    · exact hout x₂ (by simp) (by simp [h])
    · exact h2y1 h
    · exact h2y2 h
    · exact hout x₂ (by simp) (by simp [h])
  have hx1 : x₁ ∉ x₂::(a++(y₁::y₂::b)) := by
    simp only [List.mem_cons,List.mem_append]
    rintro (h|h|h|h|h)
    · exact h12 h
    · exact hout x₁ (by simp) (by simp [h])
    · exact h1y1 h
    · exact h1y2 h
    · exact hout x₁ (by simp) (by simp [h])
  change (x₁::x₂::(a++(y₁::y₂::b))).Nodup
  exact List.nodup_cons.mpr ⟨hx1,List.nodup_cons.mpr ⟨hx2,hab'⟩⟩

private theorem balance_aux (s : ℕ) (hs : 3≤s) :
    ∃ δ a b, Valid s δ a b := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hbase : s≤6
    · interval_cases s
      · exact ⟨0,[1,2],[3],by unfold Valid; decide⟩
      · exact ⟨0,[1,4],[2,3],by unfold Valid; decide⟩
      · exact ⟨1,[2,6],[1,3,4],by unfold Valid; decide⟩
      · exact ⟨1,[4,7],[1,2,3,5],by unfold Valid; decide⟩
    · let t := s-4
      have ht : 3≤t := by dsimp [t]; omega
      have hts : t+4=s := by dsimp [t]; omega
      obtain ⟨δ,a,b,hδ,hmod,hnod,hpos,ha,hb,hlen,hbound⟩ := ih t (by omega) ht
      have hprod : s*(s+1)=t*(t+1)+4*(2*t+5) := by rw [← hts]; ring
      have hmod' : (s*(s+1))%4=2*δ := by omega
      rcases Nat.eq_zero_or_pos δ with hδ0|hδp
      · subst δ
        refine ⟨0,(t+1)::(t+4)::a,(t+2)::(t+3)::b,?_,hmod',?_,?_,?_,?_,?_,?_⟩
        · omega
        · apply nodup_extend hnod
          · intro z hz hold
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
            rcases hz with rfl|rfl|rfl|rfl <;>
              have hh := hbound _ hold <;> omega
          all_goals omega
        · intro w hw
          simp only [List.mem_append,List.mem_cons] at hw
          rcases hw with (rfl|rfl|hw)|(rfl|rfl|hw)
          all_goals try omega
          all_goals exact hpos _ (by simp [hw])
        · simp only [List.sum_cons]
          nlinarith
        · simp only [List.sum_cons]
          nlinarith
        · simp only [List.length_cons]
          omega
        · intro w hw
          simp only [List.mem_append,List.mem_cons] at hw
          rcases hw with (rfl|rfl|hw)|(rfl|rfl|hw)
          all_goals try exact ⟨by omega,by omega⟩
          all_goals
            have hh := hbound w (by simp [hw])
            exact ⟨by omega,by omega⟩
      · have hδ1 : δ=1 := by omega
        subst δ
        refine ⟨1,t::(t+5)::a,(t+2)::(t+3)::b,?_,hmod',?_,?_,?_,?_,?_,?_⟩
        · omega
        · apply nodup_extend hnod
          · intro z hz hold
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
            rcases hz with rfl|rfl|rfl|rfl
            · exact (hbound _ hold).2 rfl rfl
            all_goals
              have hh := hbound _ hold
              omega
          all_goals omega
        · intro w hw
          simp only [List.mem_append,List.mem_cons] at hw
          rcases hw with (rfl|rfl|hw)|(rfl|rfl|hw)
          all_goals try omega
          all_goals exact hpos _ (by simp [hw])
        · simp only [List.sum_cons]
          nlinarith
        · simp only [List.sum_cons]
          nlinarith
        · simp only [List.length_cons]
          omega
        · intro w hw
          simp only [List.mem_append,List.mem_cons] at hw
          rcases hw with (rfl|rfl|hw)|(rfl|rfl|hw)
          all_goals try exact ⟨by omega,by omega⟩
          all_goals
            have hh := hbound w (by simp [hw])
            exact ⟨by omega,by omega⟩

theorem balance (s : ℕ) (hs : 3 ≤ s) :
    ∃ a b : List ℕ, (a++b).Nodup ∧ (∀ w ∈ a++b, 0 < w) ∧
      a.sum = (s*(s+1)+3)/4 ∧ b.sum = (s*(s+1)+3)/4 ∧
      a.length+b.length=s := by
  obtain ⟨δ,a,b,hδ,hmod,hnod,hpos,ha,hb,hlen,hbound⟩ := balance_aux s hs
  have htarget : 4*((s*(s+1)+3)/4)=s*(s+1)+2*δ := by omega
  refine ⟨a,b,hnod,hpos,?_,?_,hlen⟩
  · omega
  · omega

end RectangleDoubling.Ladder

#print axioms RectangleDoubling.Ladder.balance

/-!
# A family realizing every eligible step

Use columns of height two to the left and two rows of sticks to the right.
All columns have width at least two, so even a length-two stick is allowed.
-/
namespace RectangleDoubling.Ladder
open Finset

private def slab (n : ℕ) : Rect := ⟨0,2,n,n-2⟩

private def layout (n : ℕ) (ws a b : List ℕ) : Finset Rect :=
  insert (slab n) (columns ws 0 ∪ (rods a ws.sum 0 ∪ rods b ws.sum 1))

theorem construct {n : ℕ} {ws a b : List ℕ} (hn : 5 ≤ n)
    (hw : ∀ w ∈ ws, 2 ≤ w) (hnw : ws.Nodup)
    (hp : ∀ w ∈ a++b, 0 < w) (hnab : (a++b).Nodup)
    (ha : ws.sum + a.sum = n) (hb : ws.sum + b.sum = n) :
    Tiling (square n) (layout n ws a b) ∧ DifferentShapes (layout n ws a b) ∧
    (layout n ws a b).card = ws.length+a.length+b.length+1 ∧
    wall (square n) (layout n ws a b) =
      (n:ℤ) + a.sum + 2*ws.length + a.length + b.length - 2 := by
  have hw' : ∀ w ∈ ws, 0 < w := by intro w h; have := hw w h; omega
  have hpa : ∀ w ∈ a, 0 < w := fun w h => hp w (List.mem_append.mpr (Or.inl h))
  have hpb : ∀ w ∈ b, 0 < w := fun w h => hp w (List.mem_append.mpr (Or.inr h))
  obtain ⟨hna,hnb,hcross⟩ := List.nodup_append.mp hnab
  have hc := columns_bounds ws 0 hw'
  have hA := rods_bounds a ws.sum 0 hpa
  have hB := rods_bounds b ws.sum 1 hpb
  have hP : Packing (square n) (layout n ws a b) := by
    constructor
    · intro r hr
      simp only [layout,mem_insert,mem_union] at hr
      simp only [Rect.positive,Rect.fits,square]
      rcases hr with rfl|h|h|h
      · simp only [slab]; omega
      · have := hc _ h; omega
      · have := hA _ h; omega
      · have := hB _ h; omega
    · intro r hr s hs hne
      simp only [mem_coe,layout,mem_insert,mem_union] at hr hs
      have hd₁ := columns_disjoint ws 0 hw'
      have hd₂ := rods_disjoint a ws.sum 0 hpa
      have hd₃ := rods_disjoint b ws.sum 1 hpb
      rcases hr with rfl|h|h|h <;> rcases hs with rfl|g|g|g
      all_goals try exact False.elim (hne rfl)
      all_goals first
        | exact hd₁ h g hne
        | exact hd₂ h g hne
        | exact hd₃ h g hne
        | skip
      all_goals
        first | have hr' := hc _ h | have hr' := hA _ h | have hr' := hB _ h | skip
        first | have hs' := hc _ g | have hs' := hA _ g | have hs' := hB _ g | skip
        apply disjoint_left.mpr
        intro p h1 h2
        simp only [Rect.mem_cells,slab] at h1 h2
        omega
  have hD : DifferentShapes (layout n ws a b) := by
    intro r hr s hs hne
    simp only [layout,mem_insert,mem_union] at hr hs
    have hC : ∀ r ∈ columns ws 0, 2 ≤ r.w ∧ r.h = 2 := by
      intro t h
      exact ⟨hw _ (columns_width_mem ws 0 h),(hc t h).2.2.2.2⟩
    have hR : ∀ r ∈ rods a ws.sum 0, ∀ t ∈ rods b ws.sum 1, r.w ≠ t.w := by
      intro p h q g
      exact hcross _ (rods_width_mem a ws.sum 0 h) _ (rods_width_mem b ws.sum 1 g)
    rcases hr with rfl|h|h|h <;> rcases hs with rfl|g|g|g
    all_goals try exact False.elim (hne rfl)
    all_goals
      first | have hr' := hC _ h | have hr' := hA _ h | have hr' := hB _ h | skip
      first | have hs' := hC _ g | have hs' := hA _ g | have hs' := hB _ g | skip
      first
        | have hh := mt (columns_width_inj ws 0 hnw _ h _ g) hne
        | have hh := mt (rods_width_inj a ws.sum 0 hna _ h _ g) hne
        | have hh := mt (rods_width_inj b ws.sum 1 hnb _ h _ g) hne
        | have hh := hR _ h _ g
        | have hh := hR _ g _ h
        | skip
      try dsimp only [slab]
      omega
  have hab : Disjoint (rods a ws.sum 0) (rods b ws.sum 1) := by
    apply disjoint_left.mpr
    intro r h g
    have ha' := hA r h
    have hb' := hB r g
    omega
  have hcw : Disjoint (columns ws 0) (rods a ws.sum 0 ∪ rods b ws.sum 1) := by
    apply disjoint_left.mpr
    intro r h g
    have h2 := hc r h
    rcases mem_union.mp g with g|g
    · have := hA r g; omega
    · have := hB r g; omega
  have hslab : slab n ∉ columns ws 0 ∪ (rods a ws.sum 0 ∪ rods b ws.sum 1) := by
    simp only [mem_union]
    rintro (h|h|h)
    · have := hc _ h; simp only [slab] at this; omega
    · have := hA _ h; simp only [slab] at this; omega
    · have := hB _ h; simp only [slab] at this; omega
  have sums (f : Rect → ℕ) : (∑ r ∈ layout n ws a b, f r) =
      f (slab n) + ((∑ r ∈ columns ws 0, f r) +
        ((∑ r ∈ rods a ws.sum 0, f r) + ∑ r ∈ rods b ws.sum 1, f r)) := by
    rw [layout,sum_insert hslab,sum_union hcw,sum_union hab]
  have ah {U : Finset Rect} {h : ℕ} (he : ∀ r ∈ U, r.h=h) :
      (∑ r ∈ U, r.w*r.h) = (∑ r ∈ U, r.w)*h := by
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [he r hr]
  have sh {U : Finset Rect} {h : ℕ} (he : ∀ r ∈ U, r.h=h) :
      (∑ r ∈ U, r.h) = U.card*h := by
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id]
  have cw := fun r h => (hc r h).2.2.2.2
  have ca := fun r h => (hA r h).2.2.2.2
  have cb := fun r h => (hB r h).2.2.2.2
  refine ⟨hP.tiling_of_area ?_,hD,?_,?_⟩
  · rw [sums,ah cw,ah ca,ah cb,columns_sum ws 0 hw',rods_sum a _ _ hpa,rods_sum b _ _ hpb]
    simp only [slab,square]
    have h : n-2+2=n := by omega
    nlinarith
  · rw [layout,card_insert_of_notMem hslab,card_union_of_disjoint hcw,
      card_union_of_disjoint hab,columns_card ws 0 hw',rods_card a _ _ hpa,rods_card b _ _ hpb]
    omega
  · unfold wall
    rw [sums,sum_add_distrib,sum_add_distrib,sum_add_distrib,sh cw,sh ca,sh cb,
      columns_sum ws 0 hw',rods_sum a _ _ hpa,rods_sum b _ _ hpb,
      columns_card ws 0 hw',rods_card a _ _ hpa,rods_card b _ _ hpb]
    simp only [slab,square]
    omega

end RectangleDoubling.Ladder
#print axioms RectangleDoubling.Ladder.construct

namespace RectangleDoubling.Ladder

theorem attain {n m s : ℕ}
    (hs : 3 ≤ s) (hm : s+2 ≤ m) (hn : 5 ≤ n)
    (hlo : cut m s ≤ 4*n+4) :
    ∃ S : Finset Rect, Tiling (square n) S ∧ DifferentShapes S ∧ S.card=m ∧
      wall (square n) S = (n:ℤ)+price m s := by
  obtain ⟨a,b,hnab,hp,ha,hb,hc⟩ := balance s hs
  let k := m-s-2
  have he : m-s=k+2 := by unfold k; omega
  have he' : k+s+2=m := by omega
  unfold cut at hlo
  rw [he] at hlo
  have hsize : 4*((ascending k).sum+k+2)+s*(s+1) ≤ 4*n := by
    nlinarith [ascending_sum k]
  have hlen : (ascending k).sum+k+5 ≤ n-a.sum+3 := by omega
  obtain ⟨hw,hpos,hwid,hcount⟩ := widths_properties _ _ hlen
  obtain ⟨ht,hd,hcard,hwall⟩ := construct hn hpos hw hp hnab (by omega) (by omega)
  have hcst := price_eq hm
  unfold halfTri at hcst
  exact ⟨_,ht,hd,by omega,by omega⟩

/-- A uniform statement for every eligible staircase index, including
indices that grow with the number of tiles. -/
theorem staircase {n m s : ℕ} (hs : 3 ≤ s) (hm : s+2 ≤ m)
    (hn : price m s ≤ n) (htk : price m s + 8 ≤ 3*m)
    (hlo : cut m s ≤ 4*n+4) (hhi : 4*n+4 < cut m (s-1)) :
    MinimumWall n m ((n:ℤ)+price m s) := by
  have he := price_eq hm
  have hh : s*(s+1) ≤ 4*halfTri s := by unfold halfTri; omega
  have hdn : 3*s ≤ 2*m+5 := by
    have h1 : 2*m+halfTri s = price m s+s+4 := by omega
    nlinarith [sq_nonneg ((s:ℤ)-4),sq_nonneg ((s:ℤ)-5)]
  have h5 : 5 ≤ n := by
    have : 3 ≤ halfTri s := by nlinarith
    omega
  exact ⟨attain hs hm h5 hlo,fun _ ht hd hc => ladder_lower ht hd hc hs hm hdn hn htk hhi⟩

end RectangleDoubling.Ladder
#print axioms RectangleDoubling.Ladder.attain
#print axioms RectangleDoubling.Ladder.staircase

namespace RectangleDoubling.Ladder

private theorem halfTri_bounds (s : ℕ) :
    s*(s+1) ≤ 4*halfTri s ∧ 4*halfTri s ≤ s*(s+1)+3 := by
  unfold halfTri
  omega

/-- A convenient uniform range in which successive effective indices are
well separated and their proposed wall price is below the thick-strip cost. -/
theorem extensive {m s : ℕ} (hs : 4 ≤ s) (hm : s*s+8 ≤ m) :
    s+2 ≤ m ∧ price m s + 8 ≤ 3*m ∧
      4*price m s + 4 ≤ cut m s ∧ cut m s + 4 ≤ cut m (s-1) := by
  have hms : s ≤ m := by nlinarith
  have hsub : m-s+s=m := Nat.sub_add_cancel hms
  have hds : 2*s ≤ m-s := by nlinarith
  have hd8 : 8 ≤ m-s := by omega
  have hmul := Nat.mul_le_mul_left (m-s) hd8
  have hh := halfTri_bounds s
  have hprice : price m s + s + 4 = 2*m + halfTri s := by
    unfold price
    omega
  refine ⟨by nlinarith,?_,?_,?_⟩
  · nlinarith
  · unfold cut
    nlinarith
  · unfold cut
    rw [show s-1+1=s by omega, show m-(s-1)=m-s+1 by omega]
    nlinarith

end RectangleDoubling.Ladder

#print axioms RectangleDoubling.Ladder.extensive

namespace RectangleDoubling.Ladder

/-- First side satisfying the effective width constraint. -/
def start (m s : ℕ) := (cut m s + 3) / 4 - 1

theorem start_iff (m s n : ℕ) : start m s ≤ n ↔ cut m s ≤ 4*n+4 := by
  unfold start
  omega

theorem interval {n m s : ℕ} (hs : 4 ≤ s) (hm : s*s+8 ≤ m)
    (hlo : start m s ≤ n) (hhi : n < start m (s-1)) :
    MinimumWall n m ((n:ℤ)+price m s) := by
  obtain ⟨hh,ht,hw,_⟩ := extensive hs hm
  rw [start_iff] at hlo
  have h : 4*n+4 < cut m (s-1) := by
    by_contra! h
    exact (not_le.mpr hhi) ((start_iff _ _ _).mpr h)
  exact staircase (by omega) hh (by omega) ht hlo h

theorem nonempty {m s : ℕ} (hs : 4 ≤ s) (hm : s*s+8 ≤ m) :
    start m s < start m (s-1) := by
  obtain ⟨_,_,hw,hd⟩ := extensive hs hm
  unfold start
  omega

/-- The first skipped additive constant, in the range directly below
the unit step. This starts at m=9, much earlier than the uniform corollary. -/
theorem skipped {n m : ℕ} (hm : 9 ≤ m) (hlo : (m-5)*(m-4)+14 ≤ 2*n)
    (hhi : 2*n < (m-4)*(m-3)+8) :
    MinimumWall n m ((n:ℤ)+2*m-1) := by
  have hA : m-5+1 = m-4 := by omega
  have hB : m-4+1 = m-3 := by omega
  have hC : 2*m ≤ n+1 := by
    have he : m-5+5=m := by omega
    have h : 4 ≤ m-5 := by omega
    rw [← hA] at hlo
    nlinarith
  have hp : price m 5+1 = 2*m := by unfold price halfTri; omega
  have h₁ : cut m 5 ≤ 4*n+4 := by
    unfold cut
    rw [hA]
    omega
  have h₂ : 4*n+4 < cut m (5-1) := by
    change 4*n+4 < cut m 4
    unfold cut
    rw [hB]
    omega
  rw [show (n:ℤ)+2*m-1=(n:ℤ)+price m 5 by omega]
  exact staircase (by decide) (by omega) (by omega) (by omega) h₁ h₂

/-- The minimum itself can fall by any positive integer when n grows
by exactly one, while the number of tiles stays fixed. -/
theorem drops (d : ℕ) (hd : 1 ≤ d) :
    ∃ n m : ℕ, ∃ w : ℤ, 0 < n ∧
      MinimumWall n m (w+d) ∧ MinimumWall (n+1) m w := by
  let s := 2*d+4
  let m := s*s+8
  have hs : 6 ≤ s := by unfold s; omega
  have hm : s*s+8 ≤ m := le_rfl
  have hs' : 4 ≤ s-1 := by omega
  have hm' : (s-1)*(s-1)+8 ≤ m := by
    have h := Nat.mul_le_mul (show s-1≤s by omega) (show s-1≤s by omega)
    omega
  have h1 := nonempty (s:=s) (by omega) hm
  have h2 := nonempty hs' hm'
  let n := start m (s-1) - 1
  have ha : start m s ≤ n := by unfold n; omega
  have hb : n+1 = start m (s-1) := by unfold n; omega
  have hm₁ := extensive (s:=s) (by omega) hm
  have hm₂ := extensive hs' hm'
  have hn : 0 < n := by
    have hcut := (start_iff _ _ _).mp ha
    have hp := price_eq hm₁.1
    omega
  have hdiff : halfTri s = halfTri (s-1) + d + 2 := by
    have h : s*(s+1)=(s-1)*(s-1+1)+4*(d+2) := by
      rw [show s-1=2*d+3 by omega]
      unfold s
      ring
    unfold halfTri
    omega
  have hstep : price m s = price m (s-1) + d + 1 := by
    have hp₁ := price_eq hm₁.1
    have hp₂ := price_eq hm₂.1
    omega
  refine ⟨n,m,((n+1:ℕ):ℤ)+price m (s-1),hn,?_,?_⟩
  · rw [show ((n+1:ℕ):ℤ)+price m (s-1)+d = (n:ℤ)+price m s by omega]
    exact interval (by omega) hm ha (by omega)
  · exact interval hs' hm' (by omega) (by omega)

end RectangleDoubling.Ladder
#print axioms RectangleDoubling.Ladder.drops
#print axioms RectangleDoubling.Ladder.interval
#print axioms RectangleDoubling.Ladder.nonempty
#print axioms RectangleDoubling.Ladder.skipped
