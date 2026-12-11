import FormalConjectures.OEIS.«261307»

/-!
# A necessary condition for composite returns in OEIS A261307

Credit: @mariebks.

Let m < n be consecutive positive zero indices, P = 7m+6, and k the number
of decrements greater than one in the intervening countdown. We show that
if 7n+6 is composite, then

  P ≤ 9 ((16(k+1))^(3(⌊√(4k)⌋+1)) (k+1))².

In particular, for bounded k only finitely many restarts can be exceptions.
This does not prove that every return after the initial one is prime.

The key gap estimate compares the two distinct rationals a(i+1)/(7i+6)
and a(j)/(7j+6). After cross multiplication the positive difference is
divisible by both step sizes as a product. An interval with large endpoint
steps must contain another substantial step unless it is long in time.
A recursive count by primitive lattice points quantifies this observation.

The final length estimate formalizes the composite-terminal event count
argument from the discussion of lefttosolve2/open-math-agents PR #103155,
comment 7624688857. Here it follows by telescoping residues modulo the
least prime factor of the current potential.
-/

namespace Countdown
open Finset OeisA261307

/-- Split a gap between two marked points of weights u,v at another point of
weight u+v. A primitive positive lattice point describes a path in this tree. -/
theorem packing {S : Finset ℕ} {N : ℕ} {strong : ℕ → ℕ → Prop}
    (split : ∀ i j u v : ℕ, i < j → 0 < u → 0 < v → u+v ≤ N →
      strong i u → strong j v → ∃ t ∈ S, i < t ∧ t < j ∧ strong t (u+v))
    (i j u v : ℕ) (hij : i < j) (hu : 0 < u) (hv : 0 < v)
    (hi : strong i u) (hj : strong j v)
    (T : Finset (ℕ × ℕ))
    (good : ∀ z ∈ T, 0 < z.1 ∧ 0 < z.2 ∧ Nat.Coprime z.1 z.2 ∧ u*z.1+v*z.2 ≤ N) :
    T.card ≤ (S.filter fun t => i < t ∧ t < j).card := by
  by_cases h : T.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨ha,hb,_,hc⟩ := good z hz
    obtain ⟨t,ht,hit,htj,hst⟩ := split i j u v hij hu hv
      (by nlinarith [Nat.mul_le_mul_left u ha, Nat.mul_le_mul_left v hb]) hi hj
    let A := T.filter fun p => p.2 < p.1
    let B := T.filter fun p => p.1 < p.2
    let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1-p.2,p.2)
    let g : ℕ × ℕ → ℕ × ℕ := fun p => (p.1,p.2-p.1)
    have hA : A.card ≤ (S.filter fun r => i < r ∧ r < t).card := by
      have inj : Set.InjOn f ↑A := by
        intro p hp q hq he
        have h₁ := (mem_filter.mp hp).2
        have h₂ := (mem_filter.mp hq).2
        simp only [f, Prod.mk.injEq] at he
        exact Prod.ext (by omega) (by omega)
      rw [← card_image_of_injOn inj]
      apply packing split i t u (u+v) hit hu (by omega) hi hst
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      obtain ⟨_,hb',hg,hw⟩ := good q hq
      change 0 < q.1-q.2 ∧ 0 < q.2 ∧ Nat.Coprime (q.1-q.2) q.2 ∧
        u*(q.1-q.2)+(u+v)*q.2 ≤ N
      exact ⟨by omega,hb',(Nat.coprime_sub_self_left hlt.le).mpr hg,
        by nlinarith [congrArg (u*·) (Nat.sub_add_cancel hlt.le)]⟩
    have hB : B.card ≤ (S.filter fun r => t < r ∧ r < j).card := by
      have inj : Set.InjOn g ↑B := by
        intro p hp q hq he
        have h₁ := (mem_filter.mp hp).2
        have h₂ := (mem_filter.mp hq).2
        simp only [g, Prod.mk.injEq] at he
        exact Prod.ext (by omega) (by omega)
      rw [← card_image_of_injOn inj]
      apply packing split t j (u+v) v htj (by omega) hv hst hj
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      obtain ⟨ha',_,hg,hw⟩ := good q hq
      change 0 < q.1 ∧ 0 < q.2-q.1 ∧ Nat.Coprime q.1 (q.2-q.1) ∧
        (u+v)*q.1+v*(q.2-q.1) ≤ N
      exact ⟨ha',by omega,(Nat.coprime_sub_self_right hlt.le).mpr hg,
        by nlinarith [congrArg (v*·) (Nat.sub_add_cancel hlt.le)]⟩
    have hT : T ⊆ insert (1,1) (A ∪ B) := by
      intro p hp
      rcases lt_trichotomy p.1 p.2 with hlt|he|hlt
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hp,hlt⟩))
      · have hg := (good p hp).2.2.1
        rw [Nat.Coprime, he, Nat.gcd_self] at hg
        exact mem_insert.mpr (Or.inl (Prod.ext (he.trans hg) hg))
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hp,hlt⟩))
    let L := S.filter fun r => i < r ∧ r < t
    let R := S.filter fun r => t < r ∧ r < j
    have hd : Disjoint L R := by
      rw [disjoint_left]
      intro x hx hy
      exact lt_asymm (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.1
    have hm : t ∉ L ∪ R := by simp [L,R]
    have hs : insert t (L ∪ R) ⊆ S.filter fun r => i < r ∧ r < j := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_filter.mpr ⟨ht,hit,htj⟩
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨a,b,c⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨a,b,c.trans htj⟩
      · obtain ⟨a,b,c⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨a,hit.trans b,c⟩
    have hcard := card_le_card hs
    rw [card_insert_of_notMem hm,card_union_of_disjoint hd] at hcard
    exact (card_le_card hT).trans ((card_insert_le _ _).trans
      ((Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hA hB)) 1).trans hcard))
  · simp [not_nonempty_iff_eq_empty.mp h]
termination_by j-i
decreasing_by all_goals omega

/-- A square contains at most (N/d)² pairs of multiples of d. -/
lemma multiples (N d : ℕ) (hd : 0 < d) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ d ∣ p.1 ∧ d ∣ p.2) :
    d^2*S.card ≤ N^2 := by
  let F : ℕ × ℕ → ℕ × ℕ := fun p => (d*p.1,d*p.2)
  have hs : S ⊆ ((Icc 1 (N/d)) ×ˢ (Icc 1 (N/d))).image F := by
    intro p hp
    obtain ⟨hx,hx',hy,hy',dx,dy⟩ := hS p hp
    obtain ⟨a,ha⟩ := dx
    obtain ⟨b,hb⟩ := dy
    have pa : 1 ≤ a := by by_contra! e; simp [show a = 0 by omega] at ha; omega
    have pb : 1 ≤ b := by by_contra! e; simp [show b = 0 by omega] at hb; omega
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨pa,(Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm,← ha]; exact hx')⟩,
       mem_Icc.mpr ⟨pb,(Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm,← hb]; exact hy')⟩⟩,
      Prod.ext ha.symm hb.symm⟩
  have c := (card_le_card hs).trans card_image_le
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at c
  calc
    _ ≤ d^2 * ((N/d)*(N/d)) := Nat.mul_le_mul_left _ c
    _ = (N/d*d)^2 := by ring
    _ ≤ N^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self N d) _

/-- Telescope the upper bounds for divisors strictly exceeding a. -/
lemma tail_bound (N a : ℕ) (ha : 0 < a) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ a < Nat.gcd p.1 p.2) :
    a*S.card ≤ N^2 := by
  by_cases han : a < N
  · let T := S.filter fun p => Nat.gcd p.1 p.2 = a+1
    let U := S.filter fun p => ¬ Nat.gcd p.1 p.2 = a+1
    have hT : (a+1)^2*T.card ≤ N^2 := by
      apply multiples N (a+1) (by omega)
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hS p hp
      exact ⟨h₁,h₂,h₃,h₄,he ▸ Nat.gcd_dvd_left _ _,he ▸ Nat.gcd_dvd_right _ _⟩
    have hU : (a+1)*U.card ≤ N^2 := by
      apply tail_bound N (a+1) (by omega)
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hS p hp
      exact ⟨h₁,h₂,h₃,h₄,by omega⟩
    have he : T.card + U.card = S.card := card_filter_add_card_filter_not _
    rw [← he]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
    nlinarith [Nat.mul_le_mul_left a hU, Nat.zero_le ((a+1)*T.card)]
  · have emp : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      obtain ⟨h₁,h₂,_,_,h₅⟩ := hS p hp
      have := Nat.gcd_le_left p.2 h₁
      omega
    simp [emp]
termination_by N-a
decreasing_by omega

lemma primitive_square (N : ℕ) :
    N^2 ≤ 4 * (((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p => Nat.Coprime p.1 p.2).card := by
  let S := Icc 1 N ×ˢ Icc 1 N
  let A := S.filter fun p => Nat.Coprime p.1 p.2
  let B := S.filter fun p => Nat.gcd p.1 p.2 = 2
  let C := S.filter fun p => 2 < Nat.gcd p.1 p.2
  have hB : 2^2*B.card ≤ N^2 := by
    apply multiples N 2 (by decide)
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,
      he ▸ Nat.gcd_dvd_left _ _,he ▸ Nat.gcd_dvd_right _ _⟩
  have hC : 2*C.card ≤ N^2 := by
    apply tail_bound N 2 (by decide)
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,he⟩
  have hs : S ⊆ A ∪ (B ∪ C) := by
    intro p hp
    have hpos := Nat.gcd_pos_of_pos_left p.2 (mem_Icc.mp (mem_product.mp hp).1).1
    simp only [A,B,C,mem_union,mem_filter,hp,true_and,Nat.Coprime]
    omega
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le B C) A.card))
  have hcard : S.card = N^2 := by simp [S,pow_two]
  change N^2 ≤ 4*A.card
  omega

lemma separation {x y b c g h : ℕ} (hx : g ∣ x) (hb : g ∣ b)
    (hy : h ∣ y) (hc : h ∣ c) (hxy : y ≤ x) (hp : 0 < y) (hlt : b < c) :
    g*h + y*b ≤ x*c := by
  have hs : y*b < x*c := (Nat.mul_lt_mul_of_pos_left hlt hp).trans_le
    (Nat.mul_le_mul_right _ hxy)
  have hd : g*h ∣ x*c - y*b := Nat.dvd_sub
    (Nat.mul_dvd_mul hx hc) (by rw [mul_comm y]; exact Nat.mul_dvd_mul hb hy)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hs) hd
  omega

lemma total_drop {x g : ℕ → ℕ} {l j : ℕ} (hlj : l ≤ j)
    (step : ∀ r, l ≤ r → r < j → x r = g r + x (r+1)) :
    x l = x j + ∑ r ∈ Ico l j, g r := by
  induction j, hlj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hj, sum_insert (by simp), ih
      (fun r hr hr' => step r hr (by omega)), step j hj (by omega)]
    omega

/-- Charge the unit decrements to elapsed time, and each larger one to a mark. -/
lemma scaled_drop {x g : ℕ → ℕ} {S : Finset ℕ} {l j P D : ℕ} (hlj : l ≤ j)
    (step : ∀ r, l ≤ r → r < j → x r = g r + x (r+1))
    (mark : ∀ r, l ≤ r → r < j → 1 < g r → r ∈ S)
    (small : ∀ r ∈ S, l ≤ r → r < j → D * g r < P) :
    D*x l ≤ D*x j + (j-l)*D + S.card*P := by
  rw [total_drop hlj step, mul_add, mul_sum, add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ r ∈ Ico l j, (D + if r ∈ S then P else 0) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hl,hu⟩ := mem_Ico.mp hr
      by_cases h : r ∈ S
      · rw [if_pos h]
        have := small r h hl hu
        omega
      · rw [if_neg h, add_zero]
        simpa using Nat.mul_le_mul_left D (le_of_not_gt (mt (mark r hl hu) h))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, Nat.cast_id, Nat.cast_id, Nat.card_Ico]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card
        (show (Ico l j).filter (· ∈ S) ⊆ S from fun _ hr => (mem_filter.mp hr).2))) _

lemma gap_forces_mark {m n i j P D k x y g h : ℕ}
    (hm0 : 0 < m) (hm : m ≤ i) (hij : i < j) (hj : j ≤ n) (hp : P = 7*m+6)
    (hn : n-m ≤ P+1) (hy : y ≤ P)
    (hsep : g*h + y*(7*i+6) ≤ x*(7*j+6))
    (hdrop : D*x ≤ D*y + (j-(i+1))*D + k*P)
    (hshort : D*(n-m) < P) :
    D*(g*h) < 16*(k+1)*P^2 := by
  have hcoef : 7*j+6 ≤ 8*P+7 := by omega
  have hd : D*x ≤ D*y+(k+1)*P := by
    have h₁ := Nat.mul_le_mul_left D (show j-(i+1) ≤ n-m by omega)
    nlinarith
  have ht : D*j ≤ D*i+P := by
    have := Nat.mul_le_mul_left D (show j ≤ i+(n-m) by omega)
    nlinarith
  have hb : 7*j+6 ≤ 9*P := by omega
  have h₁ := Nat.mul_le_mul_left D hsep
  have h₂ := Nat.mul_le_mul_right (7*j+6) hd
  have h₃ := Nat.mul_le_mul_left ((k+1)*P) hb
  have h₄ := Nat.mul_le_mul_right y ht
  have h₅ := Nat.mul_le_mul_left P hy
  have h₆ : 0 < P := by omega
  have h₇ : D*j < D*i+P := by
    have := Nat.mul_le_mul_left D (show j ≤ i+(n-m) by omega)
    nlinarith
  by_cases e : y = 0
  · subst y
    nlinarith [Nat.zero_le (k*P^2)]
  · nlinarith [Nat.mul_lt_mul_of_pos_right h₇ (show 0 < y by omega),
      Nat.zero_le (k*P^2)]

/-- No assumptions on the primality of the restart or of the terminal.
S need only contain all the steps of size greater than one. -/
theorem epoch {x g : ℕ → ℕ} {m n P R N : ℕ} {S : Finset ℕ}
    (hm : 0 < m) (hmn : m < n) (hp : P = 7*m+6)
    (hg : g m = P) (hr : x (m+1) = P) (hz : x n = 0)
    (pos : ∀ r, m < r → r < n → 0 < x r)
    (step : ∀ r, m < r → r < n → x r = g r + x (r+1))
    (div : ∀ r, m ≤ r → r < n → g r ∣ 7*r+6 ∧ g r ∣ x r)
    (mark : ∀ r, m < r → r < n → 1 < g r → r ∈ S)
    (hR : R = 16*(S.card+1)) (short : R^(3*N)*(n-m) < P) :
    N^2 ≤ 4*S.card := by
  by_cases hN : N = 0
  · simp [hN]
  have hP : 0 < P := by omega
  have rpos : 0 < R := by omega
  have pow_short : ∀ w : ℕ, w ≤ 3*N → R^w*(n-m) < P := by
    intro w hw
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right rpos hw)) short
  have hlen := pow_short 0 (by omega)
  rw [pow_zero,one_mul] at hlen
  have chain : ∀ l j, m < l → l ≤ j → j ≤ n → x j ≤ x l := by
    intro l j hl hlj hj
    have := total_drop (x:=x) (g:=g) hlj
      (fun r a b => step r (by omega) (by omega))
    omega
  have drop : ∀ i j D, m ≤ i → i < j → j ≤ n →
      (∀ r ∈ S, i+1 ≤ r → r < j → D*g r < P) →
      D*x (i+1) ≤ D*x j + (j-(i+1))*D + S.card*P := by
    intro i j D hi hij hj hs
    exact scaled_drop (by omega) (g:=g)
      (fun r a b => step r (by omega) (by omega))
      (fun r a b => mark r (by omega) (by omega)) hs
  obtain ⟨b,hb,hmb,hbn,hbig⟩ :
      ∃ b ∈ S, m < b ∧ b < n ∧ P ≤ R*g b := by
    by_contra! H
    have h := drop m n R le_rfl hmn le_rfl (fun r a b c => H r a b c)
    rw [hr,hz] at h
    have h₁ := pow_short 1 (by omega)
    rw [pow_one] at h₁
    have h₂ := Nat.mul_le_mul_left R (show n-(m+1) ≤ n-m by omega)
    nlinarith [congrArg (· * P) hR, Nat.zero_le (S.card*P)]
  let strong := fun i u : ℕ => m ≤ i ∧ i < n ∧ P ≤ R^(u-1)*g i
  have split : ∀ i j u v : ℕ, i < j → 0 < u → 0 < v → u+v ≤ 3*N →
      strong i u → strong j v → ∃ t ∈ S, i < t ∧ t < j ∧ strong t (u+v) := by
    intro i j u v hij hu hv huv hi hj
    obtain ⟨hmi,hin,hi⟩ := hi
    obtain ⟨hmj,hjn,hj⟩ := hj
    by_contra! H
    let D := R^(u+v-1)
    have hdt := drop i j D hmi hij hjn.le (by
      intro r a b c
      exact lt_of_not_ge fun hr' => H r a b c ⟨by omega,by omega,hr'⟩)
    obtain ⟨hbi,hxi⟩ := div i hmi hin
    obtain ⟨hbj,hxj⟩ := div j hmj hjn
    have hxi' : g i ∣ x (i+1) := by
      rcases hmi.eq_or_lt with he|hlt
      · subst i
        rw [hg,hr]
      · rw [step i hlt hin] at hxi
        exact Nat.dvd_add_self_left.mp hxi
    have sep := separation hxi' hbi hxj hbj (chain (i+1) j (by omega) hij hjn.le)
      (pos j (hmi.trans_lt hij) hjn) (by omega)
    have y := chain (m+1) j (by omega) (hmi.trans_lt hij) hjn.le
    rw [hr] at y
    have upper := gap_forces_mark hm hmi hij hjn.le hp (by omega) y sep hdt
      (pow_short (u+v-1) (by omega))
    have lower : R*P^2 ≤ D*(g i*g j) := by
      calc
        R*P^2 = R*(P*P) := by ring
        _ ≤ R*((R^(u-1)*g i)*(R^(v-1)*g j)) := Nat.mul_le_mul_left R (Nat.mul_le_mul hi hj)
        _ = D*(g i*g j) := by
          unfold D
          conv_rhs => rw [show u+v-1 = (u-1)+(v-1)+1 by omega, pow_succ, pow_add]
          ring
    rw [← hR] at upper
    exact (not_lt_of_ge lower) upper
  have ha : strong m 1 := ⟨le_rfl,hmn,by simp [hg]⟩
  have hc : strong b 2 := ⟨hmb.le,hbn,by simpa using hbig⟩
  apply (primitive_square N).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_filter_le S (fun r => m < r ∧ r < b))
  apply packing split m b 1 2 hmb (by decide) (by decide) ha hc
  intro p h
  obtain ⟨h,hcop⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨ha',hb'⟩ := mem_Icc.mp h₁
  obtain ⟨hc',hd'⟩ := mem_Icc.mp h₂
  exact ⟨ha',hc',hcop,by omega⟩

lemma mod_step {p x : ℕ} (hp : 1 < p) (h : ¬ p ∣ x + 1) :
    (x+1) % p = x % p + 1 := by
  have ht := Nat.mod_lt x (show 0 < p by omega)
  rw [← Nat.mod_add_mod x p 1]
  apply Nat.mod_eq_of_lt
  by_contra! he
  have ha : (x+1) % p = 0 := by
    rw [← Nat.mod_add_mod x p 1, show x%p + 1 = p by omega, Nat.mod_self]
  exact h (Nat.dvd_of_mod_eq_zero ha)

/-- A residue is the remaining budget for unit steps. At a nonunit step the
potential decreases and the budget can be refreshed at most to its square root. -/
lemma countdown {l n : ℕ} {x g c : ℕ → ℕ} (hln : l ≤ n)
    (hterm : ¬ Nat.Prime (c n))
    (hc : ∀ r, c r = 7*r+6+7*x r)
    (hg : ∀ r, g r = Nat.gcd (x r) (c r))
    (step : ∀ r, l ≤ r → r < n → x r = g r + x (r+1))
    (pos : ∀ r, l ≤ r → r < n → 0 < x r) :
    ¬ Nat.Prime (c l) ∧
    n-l ≤ x l % (c l).minFac +
      ((Ico l n).filter fun r => 1 < g r).card * (c l).sqrt := by
  refine Nat.decreasingInduction' (P := fun i => ¬ Nat.Prime (c i) ∧
    n-i ≤ x i % (c i).minFac +
      ((Ico i n).filter fun r => 1 < g r).card * (c i).sqrt) ?_ hln ?_
  · intro i hi hli ih
    obtain ⟨hnp,hlen⟩ := ih
    have hs := step i hli hi
    have hx := pos i hli hi
    have hgpos : 0 < g i := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hx
    have hcm : c (i+1) ≤ c i := by rw [hc,hc]; omega
    have hcpos : 1 < c i := by rw [hc]; omega
    have hI : Ico i n = insert i (Ico (i+1) n) := by
      ext r
      simp only [mem_Ico,mem_insert]
      omega
    rw [hI,filter_insert]
    by_cases h : 1 < g i
    · have hcomp : ¬ Nat.Prime (c i) := by
        intro pr
        have hd : g i ∣ c i := by rw [hg]; exact Nat.gcd_dvd_right _ _
        rcases (Nat.dvd_prime pr).mp hd with he|he
        · omega
        · have := hc i
          omega
      refine ⟨hcomp,?_⟩
      rw [if_pos h,card_insert_of_notMem (by simp),add_mul,one_mul]
      have hres : x (i+1) % (c (i+1)).minFac < (c i).sqrt :=
        (Nat.mod_lt _ (Nat.minFac_pos _)).trans_le
          (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by rw [hc]; omega) hnp).trans hcm))
      have hmono := Nat.mul_le_mul_left
        ((Ico (i+1) n).filter fun r => 1 < g r).card (Nat.sqrt_le_sqrt hcm)
      omega
    · have he : g i = 1 := by omega
      have hc' : c (i+1) = c i := by rw [hc,hc]; omega
      rw [hc'] at hnp hlen
      have hp := (Nat.minFac_prime (show c i ≠ 1 by omega)).one_lt
      have hnd : ¬ (c i).minFac ∣ x (i+1) + 1 := by
        intro hd
        have hd' : (c i).minFac ∣ x i := by rwa [hs,he,add_comm]
        have hd'' : (c i).minFac ∣ g i := by
          rw [hg]; exact Nat.dvd_gcd hd' (Nat.minFac_dvd _)
        exact (not_le_of_gt hp) ((Nat.le_of_dvd hgpos hd'').trans he.le)
      refine ⟨hnp,?_⟩
      rw [if_neg h,show x i = x (i+1)+1 by omega,mod_step hp hnd]
      omega
  · exact ⟨hterm,by simp⟩

lemma rec_step (r : ℕ) (hr : 0 < r) :
    a (r+1) = Int.natAbs ((a r : ℤ) - (Nat.gcd (a r) (7*r+6) : ℤ)) := by
  cases r with
  | zero => omega
  | succ r => rw [a]

/-- For consecutive zeros with a composite terminal, the restart P cannot
be arbitrarily large relative to the number k of nonunit decrements. -/
theorem composite_cost (m n k P N : ℕ) (hm : 0 < m) (hmn : m < n)
    (h0 : a m = 0) (hz : a n = 0) (pos : ∀ r, m < r → r < n → 0 < a r)
    (hp : P = 7*m+6)
    (hk : k = ((Ico (m+1) n).filter fun r => 1 < Nat.gcd (a r) (7*r+6)).card)
    (bad : ¬ Nat.Prime (7*n+6)) (size : 9*((16*(k+1))^(3*N)*(k+1))^2 < P) :
    N^2 ≤ 4*k := by
  let g := fun r => Nat.gcd (a r) (7*r+6)
  let c := fun r => 7*r+6+7*a r
  have hg : ∀ r, g r = Nat.gcd (a r) (c r) := by
    intro r
    exact (Nat.gcd_add_mul_right_right _ _ _).symm
  have hstep : ∀ r, m < r → r < n → a r = g r + a (r+1) := by
    intro r hl hu
    have hle := Nat.gcd_le_left (7*r+6) (pos r hl hu)
    rw [rec_step r (by omega),Int.natAbs_natCast_sub_natCast_of_ge hle]
    exact (Nat.add_sub_of_le hle).symm
  have hr : a (m+1) = P := by
    rw [rec_step m hm,h0,hp,Nat.gcd_zero_left,
      Int.natAbs_natCast_sub_natCast_of_le (Nat.zero_le _), Nat.sub_zero]
  have hc : c (m+1) = 8*P+7 := by simp only [c,hr]; omega
  have ht : ¬ Nat.Prime (c n) := by simpa [c,hz] using bad
  obtain ⟨hcomp,hl⟩ := countdown (l:=m+1) (n:=n) (x:=a) (g:=g) (c:=c)
    hmn ht (fun _ => rfl) hg hstep pos
  have hmf := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (show 0 < c (m+1) by omega) hcomp)
  have hres := (Nat.mod_lt (a (m+1)) (Nat.minFac_pos _)).trans_le hmf
  change k = ((Ico (m+1) n).filter fun r => 1 < g r).card at hk
  rw [← hk,hc] at hl
  rw [hc] at hres
  have hlen : n-m ≤ (k+1)*(8*P+7).sqrt := by rw [add_mul,one_mul]; omega
  let R := 16*(k+1)
  have hs : R^(3*N)*(n-m) < P := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hlen)
    rw [← mul_assoc]
    have hsq : (8*P+7).sqrt ^2 ≤ 9*P :=
      (Nat.sqrt_le' _).trans (by omega)
    have hpos : 0 < P := by omega
    change 9*(R^(3*N)*(k+1))^2 < P at size
    have hlt : (R^(3*N)*(k+1)*(8*P+7).sqrt)^2 < P^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ hsq).trans_lt (by
        nlinarith only [Nat.mul_lt_mul_of_pos_right size hpos])
    exact lt_of_not_ge fun he => (not_le_of_gt hlt) (Nat.pow_le_pow_left he _)
  rw [hk]
  apply epoch (x:=a) (g:=g) (P:=P) (R:=R) hm hmn hp _ hr hz pos hstep _ _ _ hs
  · simp [g,h0,hp]
  · exact fun r _ _ => ⟨Nat.gcd_dvd_right _ _,Nat.gcd_dvd_left _ _⟩
  · exact fun r hl hu h => mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,h⟩
  · unfold R
    rw [hk]

/-- A bound depending only on the number of nonunit steps, independent of
the elapsed time, the previous history and the primality of the restart. -/
theorem composite_restart_bound (m n k : ℕ) (hm : 0 < m) (hmn : m < n)
    (h0 : a m = 0) (hz : a n = 0) (pos : ∀ r, m < r → r < n → 0 < a r)
    (hk : k = ((Ico (m+1) n).filter fun r => 1 < Nat.gcd (a r) (7*r+6)).card)
    (bad : ¬ Nat.Prime (7*n+6)) :
    7*m+6 ≤ 9*((16*(k+1))^(3*((4*k).sqrt+1))*(k+1))^2 := by
  by_contra! h
  exact (not_le_of_gt (Nat.lt_succ_sqrt' (4*k)))
    (composite_cost m n k (7*m+6) ((4*k).sqrt+1) hm hmn h0 hz pos rfl hk bad h)

end Countdown

#print axioms Countdown.epoch
#print axioms Countdown.composite_restart_bound
