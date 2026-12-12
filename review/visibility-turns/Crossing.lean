import Transfer

namespace VisibilityTurns

def joint (c : ℤ) (p q r : Point) : Prop :=
  det (q-p) (r-q) = c ∨ q-p = r-q

def common (g : ℤ) (p : Point) : Prop := g ∣ p.1 ∧ g ∣ p.2

theorem short_code {p u : Point} (h : hidden p) (hl : 0 < det p u)
    (hr : det p u ≤ 10) :
    (common 3 p ∧ (det p u = 3 ∨ det p u = 6 ∨ det p u = 9)) ∨
    (common 5 p ∧ (det p u = 5 ∨ det p u = 10)) ∨
    (common 7 p ∧ det p u = 7) := by
  obtain ⟨g,hg,⟨k,hk⟩,a,b⟩ := h
  have hd : g ∣ det p u :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_left a) (Int.dvd_mul_of_dvd_left b)
  have := Int.le_of_dvd hl hd
  have cases : g = 3 ∨ g = 5 ∨ g = 7 ∨ g = 9 := by omega
  unfold common
  rcases cases with rfl|rfl|rfl|rfl <;> omega

theorem shared {p q : Point} {g : ℤ} (a : common g p) (b : common g q) (e : Point) :
    g ∣ det e (q-p) :=
  Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.dvd_sub b.2 a.2))
    (Int.dvd_mul_of_dvd_right (Int.dvd_sub b.1 a.1))

theorem separated {p q r : Point} {g c : ℤ} (hc : c = 1 ∨ c = -1)
    (ht : joint c p q r) (he : Int.gcd (q-p).1 (q-p).2 = 1)
    (hg : g = 3 ∨ g = 5) (hp : common g p) (hr : common g r) : False := by
  rcases ht with ht|ht
  · have hd := shared hp hr (q-p)
    have h : det (q-p) (r-p) = det (q-p) (r-q) := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [h, ht] at hd
    rcases hg with rfl|rfl <;> omega
  · have e₁ := congrArg Prod.fst ht
    have e₂ := congrArg Prod.snd ht
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    unfold common at hp hr
    have a : g ∣ (q-p).1 ∧ g ∣ (q-p).2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      rcases hg with rfl|rfl <;> omega
    have hd : g.toNat ∣ Int.gcd (q-p).1 (q-p).2 :=
      Int.dvd_gcd (by rw [Int.toNat_of_nonneg (by omega : 0 ≤ g)]; exact a.1)
        (by rw [Int.toNat_of_nonneg (by omega : 0 ≤ g)]; exact a.2)
    rw [he] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega

theorem no_crossing_three_five {p q r s t u : Point} {c : ℤ}
    (hc : c = 1 ∨ c = -1)
    (hp : hidden p) (ht : hidden t)
    (hl : joint c p q r) (hm : joint c q r s) (hr : joint c r s t)
    (hd : 3 < det p u ∧ det p u ≤ 8)
    (hk : -10 ≤ det t u ∧ det t u < -5)
    (a : det q u = 3) (b : det r u = 0) (d : det s u = -5)
    (hw : common 3 q) (hmov : common 5 s)
    (hq : Int.gcd (q-p).1 (q-p).2 = 1)
    (hs : Int.gcd (t-s).1 (t-s).2 = 1) : False := by
  have mul (e f : Point) : det (f-e) u = det f u - det e u := by
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  have e₁ : det (r-q) u = -3 := by rw [mul,b,a]; decide
  have e₂ : det (s-r) u = -5 := by rw [mul,d,b]; decide
  have hmid : det (r-q) (s-r) = c := hm.resolve_right (by intro h; rw [h] at e₁; omega)
  have hleft : det (q-p) (r-q) = c := by
    apply hl.resolve_right
    intro h
    have hh : det (q-p) u = -3 := by rw [h,e₁]
    rw [mul] at hh
    have hp3 : common 3 p := by
      have := short_code (u:=u) hp (by omega) (by omega)
      rcases this with k|k|k
      · exact k.1
      · omega
      · omega
    have dvd : (3 : ℕ) ∣ Int.gcd (q-p).1 (q-p).2 :=
      Int.dvd_gcd (Int.dvd_sub hw.1 hp3.1) (Int.dvd_sub hw.2 hp3.2)
    omega
  have hright : det (s-r) (t-s) = c := by
    apply hr.resolve_right
    intro h
    have hh : det (t-s) u = -5 := by rw [← h,e₂]
    rw [mul] at hh
    have ht5 : common 5 t := by
      have k := short_code (u:=-u) ht (by rw [det_neg]; omega) (by rw [det_neg]; omega)
      rw [det_neg] at k
      rcases k with k|k|k
      · omega
      · exact k.1
      · omega
    have dvd : (5 : ℕ) ∣ Int.gcd (t-s).1 (t-s).2 :=
      Int.dvd_gcd (Int.dvd_sub ht5.1 hmov.1) (Int.dvd_sub ht5.2 hmov.2)
    omega
  have pl (i j k : Point) :
      det j u * det i k = det i u * det j k + det k u * det i j := by
    unfold det
    ring
  have l := pl (q-p) (r-q) (s-r)
  have g := pl (r-q) (s-r) (t-s)
  rw [e₁,e₂,hmid,hleft,mul,a] at l
  rw [e₁,e₂,hmid,hright,mul,d] at g
  have hp7 : common 7 p := by
    have k := short_code (u:=u) hp (by omega) (by omega)
    rcases k with k|k|k
    · rcases hc with rfl|rfl <;> simp only [mul_one,mul_neg,neg_mul] at l <;> omega
    · rcases hc with rfl|rfl <;> simp only [mul_one,mul_neg,neg_mul] at l <;> omega
    · exact k.1
  have ht7 : common 7 t := by
    have k := short_code (u:=-u) ht (by rw [det_neg]; omega) (by rw [det_neg]; omega)
    rw [det_neg] at k
    rcases k with k|k|k
    · rcases hc with rfl|rfl <;> simp only [mul_one,mul_neg,neg_mul] at g <;> omega
    · rcases hc with rfl|rfl <;> simp only [mul_one,mul_neg,neg_mul] at g <;> omega
    · exact k.1
  have diff : det (r-q) (t-p) = det (r-q) (t-s) := by
    have de : det (r-q) (t-p) =
        det (r-q) (t-s) + det (r-q) (s-r) - det (q-p) (r-q) := by
      simp only [det,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [de,hmid,hleft]
    omega
  have hdvd := shared hp7 ht7 (r-q)
  rw [diff] at hdvd
  rcases hc with rfl|rfl <;> simp only [mul_one,mul_neg,neg_mul] at g <;> omega

end VisibilityTurns

#print axioms VisibilityTurns.joint
#print axioms VisibilityTurns.common
#print axioms VisibilityTurns.short_code
#print axioms VisibilityTurns.shared
#print axioms VisibilityTurns.separated
#print axioms VisibilityTurns.no_crossing_three_five
