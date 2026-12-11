import ProfileWidth

/-!
# An explicit lower test for arbitrary strip heights

A column meeting two or more pieces can pay for half the width of
every piece it meets. Nonfull pieces of a fixed height have distinct
widths. Pricing their widths at a common value a costs at most
a(a-1)/2 per height. The height charge truncates that sum uniformly.
-/
namespace RectangleDoubling.Profile
open Finset

private theorem twice_range (a : ℕ) :
    2 * (∑ w ∈ range a, w) + a = a*a := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ]; nlinarith

theorem deficit {H : ℕ} {U : Finset Rect} (hd : DifferentShapes U)
    (hp : ∀ r ∈ U, r.positive ∧ r.h < H) (a : ℕ) :
    2*a*U.card ≤ 2*((∑ r ∈ U, r.w) + 2*(∑ r ∈ U, r.h)) +
      min (H-1) a * (a*(a-1)) := by
  let T := U.filter (fun r => r.w < a ∧ r.h ≤ a)
  let d : Rect → ℕ × ℕ := fun r => (r.h-1, a-r.w)
  have hi : Set.InjOn d (T : Set Rect) := by
    intro r hr s hs he
    obtain ⟨hr,hrw,_⟩ := mem_filter.mp hr
    obtain ⟨hs,hsw,_⟩ := mem_filter.mp hs
    obtain ⟨⟨_,h₁⟩,_⟩ := hp r hr
    obtain ⟨⟨_,h₂⟩,_⟩ := hp s hs
    simp only [d, Prod.mk.injEq] at he
    by_contra hn
    exact (hd r hr s hs hn).1 (by omega)
  have hsub : T.image d ⊆ range (min (H-1) a) ×ˢ range a := by
    intro p h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hrw,hrh⟩ := mem_filter.mp hr
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp r hr
    simp only [mem_product,mem_range,d]
    omega
  have hb := sum_le_sum_of_subset (f:=fun p : ℕ × ℕ => p.2) hsub
  rw [sum_image hi,sum_product] at hb
  simp only [d,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at hb
  have ht : 2*(∑ w ∈ range a, w) = a*(a-1) := by
    cases a with
    | zero => simp
    | succ a => rw [Nat.succ_sub_one]; nlinarith [twice_range (a+1)]
  have hbd := Nat.mul_le_mul_left 2 hb
  rw [← mul_assoc, mul_comm 2 (min (H-1) a), mul_assoc, ht] at hbd
  have hw : (∑ _r ∈ U, a) ≤ ∑ r ∈ U, (r.w+2*r.h+
      if r.w < a ∧ r.h ≤ a then a-r.w else 0) := by
    apply sum_le_sum
    intro r _
    split <;> omega
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter] at hw
  change U.card*a ≤ _ + ∑ r ∈ T, (a-r.w) at hw
  rw [mul_assoc 2 a U.card,mul_comm a U.card]
  omega

theorem capacity {B : Rect} {S : Finset Rect} (ht : Tiling B S)
    (hd : DifferentShapes S) (hb : 0 < B.h) :
    let F := S.filter (fun r => r.h = B.h)
    F.card*(F.card+1) ≤ 2*B.w := by
  intro F
  have hi : Set.InjOn Rect.w (F : Set Rect) := by
    intro r hr s hs he
    obtain ⟨hr,h₁⟩ := mem_filter.mp hr
    obtain ⟨hs,h₂⟩ := mem_filter.mp hs
    by_contra hn
    exact (hd r hr s hs hn).1 ⟨he,h₁.trans h₂.symm⟩
  have hw := distinct_positive_sum (F.image Rect.w) (by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    exact (ht.1.1 r (mem_filter.mp hr).1).1.1)
  rw [card_image_iff.mpr hi,sum_image hi] at hw
  have harea : (∑ r ∈ F, r.w)*B.h ≤ B.w*B.h := by
    rw [← ht.area,sum_mul]
    calc
      _ = ∑ r ∈ F, r.w*r.h := by
        apply sum_congr rfl
        intro r hr
        rw [(mem_filter.mp hr).2]
      _ ≤ _ := sum_le_sum_of_subset (show F ⊆ S from filter_subset _ _)
  exact hw.trans (Nat.mul_le_mul_left 2 (Nat.le_of_mul_le_mul_right harea hb))

/-- Test at each height H. k caps the contribution of full columns.
Choosing k=H works for small H. A constant k handles all larger H. -/
def Test (m s v H : ℕ) : Prop :=
  ∃ k a : ℕ, k ≤ H ∧ 2*k ≤ a ∧
    4*v + min (H-1) a * (a*(a-1)) ≤ 4*k*(m-2) + 2*(a-2*k)*(s-1)

theorem strip {B : Rect} {S : Finset Rect} {m s v : ℕ}
    (ht : Tiling B S) (hd : DifferentShapes S) (hb : 0 < B.h)
    (hc : S.card+1=m) (hs : 2 ≤ s) (hm : s ≤ m)
    (hn : v ≤ B.w) (hw : 0 < B.w)
    (hcapa : 2*B.w < (m-s+1)*(m-s+2))
    (test : 2 ≤ B.h → Test m s v B.h) :
    (v:ℤ) ≤ wall B S := by
  by_cases hf : ∀ r ∈ S, r.h ≠ B.h
  · have := no_full ht hb hw hf
    omega
  push Not at hf
  obtain ⟨c,hc',hfull⟩ := hf
  let F := S.filter (fun r => r.h = B.h)
  let U := S.filter (fun r => r.h ≠ B.h)
  have hfpos : 1 ≤ F.card := card_pos.mpr ⟨c,mem_filter.mpr ⟨hc',hfull⟩⟩
  have hct : F.card + U.card = S.card :=
    card_filter_add_card_filter_not (fun r : Rect => r.h = B.h)
  have hfbound : F.card ≤ m-s := by
    have h := capacity ht hd hb
    change F.card*(F.card+1) ≤ 2*B.w at h
    by_contra! he
    have hn' : (m-s+1)*(m-s+2) ≤ F.card*(F.card+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hu : s-1 ≤ U.card := by omega
  have hp : ∀ r ∈ U, r.positive ∧ r.h < B.h := by
    intro r hr
    obtain ⟨hr,hne⟩ := mem_filter.mp hr
    obtain ⟨hp,hfit⟩ := ht.1.1 r hr
    unfold Rect.fits at hfit
    exact ⟨hp,by omega⟩
  have hh : 2 ≤ B.h := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨⟨_,h₀⟩,h₁⟩ := hp r hr
    omega
  obtain ⟨k,a,hk,ha,hprice⟩ := test hh
  have hdef := deficit (hd.subset (show U ⊆ S from filter_subset _ _)) hp a
  have hw' := widths ht hb
  change 2*B.w ≤ 2*(∑ r ∈ F, r.w) + (∑ r ∈ U, r.w) at hw'
  have hsw : (∑ r ∈ F, r.w)+(∑ r ∈ U, r.w) = ∑ r ∈ S, r.w :=
    sum_filter_add_sum_filter_not S (fun r => r.h = B.h) Rect.w
  have hsh : F.card*B.h+(∑ r ∈ U, r.h) = ∑ r ∈ S, r.h := by
    have he : (∑ r ∈ F, r.h) = F.card*B.h := by
      calc
        _ = ∑ _r ∈ F, B.h := sum_congr rfl (fun _ hr => (mem_filter.mp hr).2)
        _ = _ := by simp
    rw [← he]
    exact sum_filter_add_sum_filter_not S (fun r => r.h = B.h) Rect.h
  have hslope := Nat.mul_le_mul_left (2*(a-2*k)) hu
  have hfull' := Nat.mul_le_mul_left (F.card-1) hk
  have he : 4*k*(m-2)+2*(a-2*k)*U.card + 4*B.h ≤
      4*(F.card*B.h)+2*a*U.card := by
    rw [show m-2=F.card-1+U.card by omega]
    have h1 := congrArg (fun x => x*B.h) (show F.card-1+1=F.card by omega)
    have h2 := congrArg (fun x => x*U.card) (show a-2*k+2*k=a by omega)
    nlinarith only [hfull',h1,h2]
  unfold wall
  rw [sum_add_distrib]
  omega

def HasSlab (n D : ℕ) (S : Finset Rect) : Prop :=
  ∃ r ∈ S, (r.w=n ∧ (r.y=0 ∨ r.y+r.h=n) ∧ r.h+D=n) ∨
    (r.h=n ∧ (r.x=0 ∨ r.x+r.w=n) ∧ r.w+D=n)

private theorem full_width_lower {n m s v D : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 2 ≤ s) (hm : s ≤ m) (hn : v ≤ n) (hn' : 0 < n)
    (hhi : 2*n < (m-s+1)*(m-s+2)) (test : ∀ H : ℕ, 2 ≤ H → H ≠ D → Test m s v H)
    {r : Rect} (hr : r ∈ S) (hw : r.w=n)
    (ha : (r.y=0 ∨ r.y+r.h=n) → r.h+D ≠ n) :
    (n:ℤ)+v ≤ wall (square n) S := by
  by_cases he : r.y=0 ∨ r.y+r.h=n
  · let B := remainder n r
    let U := S.erase r
    have hp : Packing B U := ht.remainder_packing hr hw he
    have hu : Tiling B U := hp.tiling_of_area (ht.remainder_area hr hw)
    have hcard : U.card+1=m := (card_erase_add_one hr).trans hc
    have hpos : 0 < B.h := by
      obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < U.card by omega)
      obtain ⟨⟨_,h₁⟩,h₂⟩ := hu.1.1 p hp'
      unfold Rect.fits at h₂
      omega
    have hex : B.h ≠ D := by
      change n-r.h ≠ D
      change 0 < n-r.h at hpos
      have := ha he
      omega
    have hh := strip hu (hd.subset (erase_subset r S)) hpos hcard hs hm hn hn' hhi (fun hh => test B.h hh hex)
    rw [ht.remainder_wall hr hw]
    exact add_le_add_right hh _
  · have hf := (ht.1.1 r hr).2
    simp only [Rect.fits,square] at hf
    have hy : 0<r.y := by omega
    have hy' : r.y+r.h<n := by omega
    have hl := ht.interior_lower hr hw hy hy'
    have hnz : (v:ℤ) ≤ n := by exact_mod_cast hn
    omega

theorem lower_unless {n m s v D : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 2 ≤ s) (hm : s ≤ m) (hn : v ≤ n) (hn' : 0 < n)
    (hhi : 2*n < (m-s+1)*(m-s+2)) (test : ∀ H : ℕ, 2 ≤ H → H ≠ D → Test m s v H)
    (ha : ¬ HasSlab n D S) :
    (n:ℤ)+v ≤ wall (square n) S := by
  by_cases hx : ∃ r∈S, r.w=n
  · obtain ⟨r,hr,hw⟩ := hx
    exact full_width_lower ht hd hc hs hm hn hn' hhi test hr hw
      (fun he h => ha ⟨r,hr,Or.inl ⟨hw,he,h⟩⟩)
  by_cases hy : ∃ r∈S, r.h=n
  · obtain ⟨r,hr,hh⟩ := hy
    have hT : Tiling (square n) (S.image Rect.transpose) := by
      simpa [square,Rect.transpose] using ht.transpose
    have hL := full_width_lower hT hd.transpose (by simpa using hc)
      hs hm hn hn' hhi test (mem_image_of_mem Rect.transpose hr) hh
        (fun he h => ha ⟨r,hr,Or.inr ⟨hh,he,h⟩⟩)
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
  have hnz : (v:ℤ) ≤ n := by exact_mod_cast hn
  rw [wall_square]
  omega


theorem lower {n m s v : ℕ} {S : Finset Rect}
    (ht : Tiling (square n) S) (hd : DifferentShapes S) (hc : S.card=m)
    (hs : 2 ≤ s) (hm : s ≤ m) (hn : v ≤ n) (hn' : 0 < n)
    (hhi : 2*n < (m-s+1)*(m-s+2)) (test : ∀ H : ℕ, 2 ≤ H → Test m s v H) :
    (n:ℤ)+v ≤ wall (square n) S := by
  apply lower_unless (D:=n+1) ht hd hc hs hm hn hn' hhi (fun H hh _ => test H hh)
  rintro ⟨r,_,h⟩
  omega

/-- A single numerical check handles every height from K onward. -/
theorem tail {m s v K H : ℕ} (h : K ≤ H)
    (hb : 4*v+2*K*(2*K*(2*K-1)) ≤ 4*K*(m-2)) : Test m s v H := by
  refine ⟨K,2*K,h,le_rfl,?_⟩
  have hm := Nat.mul_le_mul_right (2*K*(2*K-1)) (min_le_right (H-1) (2*K))
  omega

end RectangleDoubling.Profile
#print axioms RectangleDoubling.Profile.deficit
#print axioms RectangleDoubling.Profile.capacity
#print axioms RectangleDoubling.Profile.strip
#print axioms RectangleDoubling.Profile.lower_unless
#print axioms RectangleDoubling.Profile.lower
#print axioms RectangleDoubling.Profile.tail
