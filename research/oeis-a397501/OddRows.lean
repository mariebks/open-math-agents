import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Repeated subset sums in odd rows of Pascal's triangle

The four-site relation used here is the classical family in the
binomial bisection problem. We count distinct values by restricting
the free subset to a superincreasing prefix, without any assumption
on uniqueness of representations. A separate bound counts ordered
pairs of representations without that restriction.
Definitions from the statement of A397501 by Sudharsan Rajendiran.
Bounds and formalization by @mariebks.
-/
namespace OMA.S_oeis_a397501
open Finset
/-- The subset sums of `binomial(n, i)` over subsets `S` of `{0, ..., (n-1)/2}`. -/
def ssum (n : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, Nat.choose n i

/-- A397551(n): the number of subset-sum values of `binomial(n, 0), ..., binomial(n, (n-1)/2)`
with at least two distinct representing subsets. -/
def A397551 (n : ℕ) : ℕ :=
  (((Finset.range ((n - 1) / 2 + 1)).powerset.image (ssum n)).filter (fun σ =>
    2 ≤ ((Finset.range ((n - 1) / 2 + 1)).powerset.filter (fun S => ssum n S = σ)).card)).card

lemma twice_le {n j : ℕ} (h : 3*(j+1) ≤ n+1) :
    2*n.choose j ≤ n.choose (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.choose_succ_right_eq]
  calc
    _ = n.choose j * (2*(j+1)) := by simp only [Nat.succ_eq_add_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

lemma dominates {n k : ℕ} (h : 3*k ≤ n+1) :
    ssum n (range k) < n.choose k := by
  induction k with
  | zero => simp [ssum]
  | succ k ih =>
    have hp := ih (by omega)
    have hb := twice_le h
    unfold ssum at *
    rw [sum_range_succ]
    omega

lemma prefix_injective {n k : ℕ} (h : 3*k ≤ n+1)
    {A B : Finset ℕ} (ha : A ⊆ range (k+1)) (hb : B ⊆ range (k+1))
    (eq : ssum n A = ssum n B) : A=B := by
  suffices ∀ t : ℕ, t ≤ k+1 → ∀ A B : Finset ℕ, A ⊆ range t → B ⊆ range t →
      ssum n A = ssum n B → A=B from this _ le_rfl A B ha hb eq
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht U V hu hv he
    have side (C D : Finset ℕ) (hd : D ⊆ range (t+1))
        (e : ssum n C = ssum n D) (hc : t ∈ C) : t ∈ D := by
      by_contra hnot
      have sub : D ⊆ range t := by
        intro i hi
        have hx := mem_range.mp (hd hi)
        exact mem_range.mpr (lt_of_le_of_ne (by omega) (by intro eqt; exact hnot (eqt ▸ hi)))
      have small : ssum n D ≤ ssum n (range t) := sum_le_sum_of_subset sub
      have large : n.choose t ≤ ssum n C := single_le_sum (fun _ _ => Nat.zero_le _) hc
      have hh := dominates (n:=n) (k:=t) (by omega)
      omega
    have iff := Iff.intro (side U V hv he) (side V U hu he.symm)
    have cut (C : Finset ℕ) (hc : C ⊆ range (t+1)) : C.erase t ⊆ range t := by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have hx := mem_range.mp (hc hmem)
      exact mem_range.mpr (by omega)
    by_cases htu : t ∈ U
    · have htv := iff.mp htu
      have ee : ssum n (U.erase t) = ssum n (V.erase t) := by
        unfold ssum at *
        rw [← add_sum_erase _ _ htu,← add_sum_erase _ _ htv] at he
        exact Nat.add_left_cancel he
      have hh := ih (by omega) _ _ (cut U hu) (cut V hv) ee
      exact (insert_erase htu).symm.trans ((congrArg (insert t) hh).trans (insert_erase htv))
    · have htv : t ∉ V := fun h => htu (iff.mpr h)
      exact ih (by omega) U V (by simpa [htu] using cut U hu) (by simpa [htv] using cut V hv) he

/-- Row n = 4t²−3, with the stencil starting at k = 2t²−t−3. -/
lemma four {t m k n : ℕ} (ht : 2 ≤ t) (hm : m+2 = 2*t^2)
    (hk : k+t+1=m) (hn : n=2*m+1) :
    n.choose k + n.choose (k+3) = n.choose (k+1) + n.choose (k+2) := by
  have h0 := Nat.choose_succ_right_eq n k
  have h1 := Nat.choose_succ_right_eq n (k+1)
  have h2 := Nat.choose_succ_right_eq n (k+2)
  have m0 : n-k = m+t+2 := by omega
  have m1 : n-(k+1)=m+t+1 := by omega
  have m2 : n-(k+2)=m+t := by omega
  rw [m0] at h0
  rw [m1] at h1
  rw [m2] at h2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k+1)*(k+2)*(k+3) by positivity)
  have poly : (k+1)*(k+2)*(k+3)+(m+t+2)*(m+t+1)*(m+t) =
      (m+t+2)*(k+2)*(k+3)+(m+t+2)*(m+t+1)*(k+3) := by
    subst m
    nlinarith [congrArg (fun z : ℕ => z*(k+t+2)) hm]
  calc
    _ = n.choose k * ((k+1)*(k+2)*(k+3)+(m+t+2)*(m+t+1)*(m+t)) := by
      linear_combination (norm := ring) (m+t+1)*(m+t)*h0 + (k+1)*(m+t)*h1 + (k+1)*(k+2)*h2
    _ = _ := by
      rw [poly]
      linear_combination (norm := ring) ((k+2)*(k+3)+(m+t+1)*(k+3))*h0.symm + (k+1)*(k+3)*h1.symm


lemma many {n m t k r : ℕ} (ht : 2 ≤ t) (hm : m+2=2*t^2) (hk : k+t+1=m)
    (hn : n=2*m+1) (h₁ : 3*r ≤ n+1) (h₂ : r < k) :
    2^(r+1) ≤ A397551 n := by
  classical
  let v := n.choose k + n.choose (k+3)
  let f (S : Finset ℕ) := v + ssum n S
  let H := range ((n-1)/2+1)
  let D := (range (r+1)).powerset
  have hd : D.card = 2^(r+1) := by simp [D,card_powerset]
  rw [← hd]
  unfold A397551
  apply Finset.card_le_card_of_injOn f
  · intro S hS
    have hs := mem_powerset.mp hS
    have small (i : ℕ) (hi : i ∈ S) : i < k := by
      have := mem_range.mp (hs hi)
      omega
    have hfree (i : ℕ) (hi : k ≤ i) : i ∉ S := fun h => (small i h).not_ge hi
    let A := insert k (insert (k+3) S)
    let B := insert (k+1) (insert (k+2) S)
    have hA : A ∈ H.powerset := by
      apply mem_powerset.mpr
      intro j hj
      simp only [A,mem_insert] at hj
      apply mem_range.mpr
      rcases hj with h|h|h
      · omega
      · omega
      · have := small _ h; omega
    have hB : B ∈ H.powerset := by
      apply mem_powerset.mpr
      intro j hj
      simp only [B,mem_insert] at hj
      apply mem_range.mpr
      rcases hj with h|h|h
      · omega
      · omega
      · have := small _ h; omega
    have e₁ : ssum n A = f S := by
      have h : k ∉ insert (k+3) S := by simp [hfree k le_rfl]
      unfold A f v ssum
      rw [sum_insert h, sum_insert (hfree _ (by omega)),Nat.add_assoc]
    have e₂ : ssum n B = f S := by
      have h : k+1 ∉ insert (k+2) S := by simp [hfree (k+1) (by omega)]
      unfold B f v ssum
      rw [sum_insert h, sum_insert (hfree _ (by omega)), four ht hm hk hn, Nat.add_assoc]
    have hdif : A ≠ B := by
      intro eq
      have h : k ∈ B := by rw [← eq]; exact mem_insert_self _ _
      simp [B,hfree k le_rfl] at h
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨A,hA,e₁⟩,?_⟩
    change 2 ≤ (H.powerset.filter (fun T => ssum n T = f S)).card
    have sub : ({A,B} : Finset (Finset ℕ)) ⊆ H.powerset.filter (fun T => ssum n T = f S) := by
      intro T hT
      simp only [mem_insert,mem_singleton] at hT
      rcases hT with rfl|rfl
      · exact mem_filter.mpr ⟨hA,e₁⟩
      · exact mem_filter.mpr ⟨hB,e₂⟩
    simpa [hdif] using card_le_card sub
  · intro A ha B hb he
    exact prefix_injective h₁ (mem_powerset.mp ha) (mem_powerset.mp hb)
      (Nat.add_left_cancel (show v + ssum n A = v + ssum n B from he))

/-- In every row 4t²−3 with t ≥ 3 the number of distinct repeated subset sums
is at least 2^(floor((n+1)/3)+1), independently of any uniqueness conjecture. -/
theorem exponential (t n : ℕ) (ht : 3 ≤ t) (hn : n+3=4*t^2) :
    2^((n+1)/3+1) ≤ A397551 n := by
  let m := 2*t^2-2
  let k := m-(t+1)
  have ht' : 3*t ≤ t^2 := by nlinarith
  have hm : m + 2 = 2*t^2 := by unfold m; omega
  have hk : k+t+1=m := by unfold k; omega
  apply many (t:=t) (k:=k) (m:=m) (by omega) hm hk (by omega) (by omega)
  omega


open Classical in
/-- A397501(n): set partitions of `{0, ..., n}` whose parts all have power-of-2 binomial sums. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : Finpartition (Finset.range (n + 1)) =>
    ∀ p ∈ P.parts, ∃ e : ℕ, ∑ k ∈ p, Nat.choose n k = 2 ^ e)).card


open Classical

/- The counting argument from @i-kacba in reduction R1, PR 111060.
We retain the ordered pair count before the comparison with A397551. -/
set_option maxHeartbeats 1600000 in
lemma pair_lower (m : ℕ) :
    let X := (range (m+1)).powerset
    let pairs := (X ×ˢ X).filter (fun p => ssum (2*m+1) p.1 = ssum (2*m+1) p.2)
    2 + pairs.card ≤ 2 * a (2*m+1) := by
  classical
  dsimp only
  let row (n : ℕ) := range (n+1)
  let half (m : ℕ) := range (m+1)
  let pairs (m : ℕ) := ((half m).powerset ×ˢ (half m).powerset).filter
    (fun p => ssum (2*m+1) p.1 = ssum (2*m+1) p.2)

  let balanced (m : ℕ) := (row (2*m+1)).powerset.filter (fun S => ssum (2*m+1) S = 4^m)
  let reflect (m : ℕ) (S : Finset ℕ) := S.image (fun i => 2*m+1-i)
  let encode (m : ℕ) (p : Finset ℕ × Finset ℕ) :=
    p.1 ∪ reflect m (half m \ p.2)
  let decode (m : ℕ) (A : Finset ℕ) :=
    (A ∩ half m, (half m).filter (fun i => 2*m+1-i ∉ A))

  have mem_reflect {m i : ℕ} {S : Finset ℕ} (hS : S ⊆ half m) :
      i ∈ reflect m S ↔ i ≤ 2*m+1 ∧ 2*m+1-i ∈ S := by
    constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_range.mp (hS hj)
      exact ⟨by omega, by rwa [show 2*m+1-(2*m+1-j)=j by omega]⟩
    · rintro ⟨hi,h⟩
      exact mem_image.mpr ⟨_,h,by omega⟩

  have decode_encode {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) (hT : p.2 ⊆ half m) : decode m (encode m p) = p := by
    have ht : half m \ p.2 ⊆ half m := sdiff_subset
    apply Prod.ext <;> ext i
    · simp only [decode, encode, mem_inter, mem_union, mem_reflect ht, mem_sdiff, mem_range, half]
      constructor
      · rintro ⟨h,hi⟩
        rcases h with h|h
        · exact h
        · omega
      · intro hi
        exact ⟨Or.inl hi, mem_range.mp (hS hi)⟩
    · simp only [decode, encode, mem_filter, mem_range, half, mem_union, mem_reflect ht, mem_sdiff]
      constructor
      · rintro ⟨hi,h⟩
        by_contra he
        apply h
        right
        have hflip : 2*m+1-(2*m+1-i)=i := by omega
        rw [hflip]
        exact ⟨by omega,hi,he⟩
      · intro hi
        have hi' := mem_range.mp (hT hi)
        refine ⟨hi', ?_⟩
        rintro (h|⟨_,_,h⟩)
        · have := mem_range.mp (hS h)
          omega
        · rw [show 2*m+1-(2*m+1-i)=i by omega] at h
          exact h hi

  have encode_decode {m : ℕ} {A : Finset ℕ} (hA : A ⊆ row (2*m+1)) :
      encode m (decode m A) = A := by
    ext i
    simp only [encode, decode, mem_union, mem_inter, mem_reflect (sdiff_subset (t := _)),
      mem_filter, mem_sdiff, half, mem_range, not_and, not_not]
    constructor
    · rintro (⟨hi,_⟩|⟨hi,hj,h⟩)
      · exact hi
      · simpa only [show 2*m+1-(2*m+1-i)=i by omega] using h hj
    · intro hi
      have hi' := mem_range.mp (hA hi)
      by_cases h : i < m+1
      · exact Or.inl ⟨hi,h⟩
      · refine Or.inr ⟨by omega, by omega, ?_⟩
        intro _
        rwa [show 2*m+1-(2*m+1-i)=i by omega]

  have encode_subset {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) : encode m p ⊆ row (2*m+1) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have := mem_range.mp (hS h)
      exact mem_range.mpr (by omega)
    · have := (mem_reflect sdiff_subset).mp h
      exact mem_range.mpr (by omega)

  have encode_weight {m : ℕ} {p : Finset ℕ × Finset ℕ}
      (hS : p.1 ⊆ half m) (hT : p.2 ⊆ half m) :
      ssum (2*m+1) (encode m p) + ssum (2*m+1) p.2 = ssum (2*m+1) p.1 + 4^m := by
    let n := 2*m+1
    have hd : Disjoint p.1 (reflect m (half m \ p.2)) := by
      apply disjoint_left.mpr
      intro i hi hj
      have := mem_range.mp (hS hi)
      have hh := (mem_reflect sdiff_subset).mp hj
      have := mem_range.mp (mem_sdiff.mp hh.2).1
      omega
    have hw : ssum n (reflect m (half m \ p.2)) = ssum n (half m \ p.2) := by
      unfold reflect ssum
      rw [sum_image]
      · apply sum_congr rfl
        intro i hi
        have := mem_range.mp (mem_sdiff.mp hi).1
        exact Nat.choose_symm (by dsimp [n]; omega)
      · intro i hi j hj h
        have := mem_range.mp (mem_sdiff.mp hi).1
        have := mem_range.mp (mem_sdiff.mp hj).1
        dsimp at h
        omega
    have hc := Finset.sum_sdiff (f := Nat.choose n) hT
    change ssum n (half m \ p.2) + ssum n p.2 = _ at hc
    rw [Nat.sum_range_choose_halfway] at hc
    change (∑ i ∈ p.1 ∪ reflect m (half m \ p.2), n.choose i) + _ = _
    rw [sum_union hd]
    change ssum n p.1 + ssum n (reflect m (half m \ p.2)) + _ = _
    rw [hw, Nat.add_assoc, hc]

  have balanced_card (m : ℕ) : (balanced m).card = (pairs m).card := by
    classical
    symm
    apply card_nbij' (encode m) (decode m)
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hS,hT⟩ := mem_product.mp hp
      have hS := mem_powerset.mp hS
      have hT := mem_powerset.mp hT
      have := encode_weight hS hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (encode_subset hS),by omega⟩
    · intro A hA
      obtain ⟨hA,he⟩ := mem_filter.mp hA
      have hA := mem_powerset.mp hA
      have hS : (decode m A).1 ⊆ half m := inter_subset_right
      have hT : (decode m A).2 ⊆ half m := filter_subset _ _
      have hw := encode_weight hS hT
      rw [encode_decode hA] at hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hS, mem_powerset.mpr hT⟩,by omega⟩
    · intro p hp
      obtain ⟨hS,hT⟩ := mem_product.mp (mem_filter.mp hp).1
      exact decode_encode (mem_powerset.mp hS) (mem_powerset.mp hT)
    · intro A hA
      exact encode_decode (mem_powerset.mp (mem_filter.mp hA).1)

  let Part (n : ℕ) := Finpartition (row n)
  let Good (n : ℕ) (P : Part n) := ∀ p ∈ P.parts, ∃ e : ℕ, ssum n p = 2^e
  let goods (n : ℕ) := univ.filter (Good n)
  let twos (m : ℕ) := (goods (2*m+1)).filter (fun P => P.parts.card = 2)
  let many (m : ℕ) := (goods (2*m+1)).filter (fun P => 3 ≤ P.parts.card)

  have row_nonempty (n : ℕ) : (row n).Nonempty :=
    ⟨0, mem_range.mpr (by omega)⟩

  have two_parts {n : ℕ} {P : Part n} (hP : P.parts.card = 2) {p : Finset ℕ}
      (hp : p ∈ P.parts) : P.parts = {p, row n \ p} := by
    obtain ⟨x,y,hxy,hparts⟩ := card_eq_two.mp hP
    have hx : x ∈ P.parts := by simp [hparts]
    have hy : y ∈ P.parts := by simp [hparts]
    have hd : Disjoint x y := P.disjoint hx hy hxy
    have hu : x ∪ y = row n := by simpa [hparts] using P.biUnion_parts
    have pair : ∀ {a b : Finset ℕ}, Disjoint a b → a ∪ b = row n → row n \ a = b := by
      intro a b hab hun
      rw [← hun]
      ext i
      have hd : i ∈ a → i ∉ b := fun hi => disjoint_left.mp hab hi
      simp only [mem_sdiff, mem_union]
      tauto
    rw [hparts] at hp ⊢
    rcases (by simpa only [mem_insert, mem_singleton] using hp : p = x ∨ p = y) with rfl|rfl
    · rw [pair hd hu]
    · rw [pair hd.symm (by simpa [union_comm] using hu)]
      ext i
      simp only [mem_insert, mem_singleton, or_comm]

  have equal_halves {e f k : ℕ} (h : 2^e + 2^f = 2^(k+1)) :
      2^e = 2^k := by
    have le_of_lt : ∀ j : ℕ, 2^j < 2^(k+1) → 2^j ≤ 2^k := by
      intro j hj
      exact Nat.pow_le_pow_right (by decide) (by
        by_contra! h'
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h'
        omega)
    have h1 := le_of_lt e (by have := Nat.two_pow_pos f; omega)
    have h2 := le_of_lt f (by have := Nat.two_pow_pos e; omega)
    rw [pow_succ] at h
    omega

  have total (m : ℕ) : ssum (2*m+1) (row (2*m+1)) = 4^m + 4^m := by
    rw [ssum, Nat.sum_range_choose, pow_succ, pow_mul]
    norm_num
    omega

  have two_weight {m : ℕ} {P : Part (2*m+1)} (hP : P ∈ twos m)
      {p : Finset ℕ} (hp : p ∈ P.parts) : ssum (2*m+1) p = 4^m := by
    obtain ⟨hg,hc⟩ := mem_filter.mp hP
    have hg : Good (2*m+1) P := (mem_filter.mp hg).2
    obtain ⟨e,he⟩ := hg p hp
    have hp' : row (2*m+1) \ p ∈ P.parts := by simp [two_parts hc hp]
    obtain ⟨f,hf⟩ := hg _ hp'
    have hs := sum_sdiff (f := Nat.choose (2*m+1)) (P.subset hp)
    change ssum _ _ + ssum _ _ = ssum _ _ at hs
    rw [he, hf, ssum, Nat.sum_range_choose] at hs
    have := equal_halves (k := 2*m) (by rw [add_comm]; exact hs : 2^e+2^f=2^(2*m+1))
    simpa [he, pow_mul] using this

  have exists_two {m : ℕ} {p : Finset ℕ} (h : p ∈ balanced m) :
      ∃ P ∈ twos m, p ∈ P.parts := by
    obtain ⟨hp, hw⟩ := mem_filter.mp h
    have hp := mem_powerset.mp hp
    let q := row (2*m+1) \ p
    have hs := sum_sdiff (f := Nat.choose (2*m+1)) hp
    change ssum (2*m+1) q + ssum (2*m+1) p = ssum _ _ at hs
    rw [total] at hs
    have hq : ssum (2*m+1) q = 4^m := by omega
    have hp0 : p ≠ ∅ := by
      rintro rfl
      simp [ssum] at hw
      exact (Nat.pow_pos (by decide : 0 < 4)).ne hw
    have hq0 : q ≠ ∅ := by
      rintro h
      simp [h, ssum] at hq
      exact (Nat.pow_pos (by decide : 0 < 4)).ne hq
    have hd : Disjoint p q := disjoint_sdiff
    have hpq : p ≠ q := by
      rintro he
      rw [← he] at hd
      exact hp0 (by simpa using hd)
    let P : Part (2*m+1) := Finpartition.ofExistsUnique {p,q} (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hp
      · exact sdiff_subset) (by
      intro i hi
      by_cases hip : i ∈ p
      · refine ⟨p, ⟨by simp, hip⟩, ?_⟩
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with ⟨rfl|rfl, ht⟩
        · rfl
        · exact False.elim ((mem_sdiff.mp ht).2 hip)
      · refine ⟨q, ⟨by simp,mem_sdiff.mpr ⟨hi,hip⟩⟩, ?_⟩
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        exact ht.1.resolve_left (fun he => hip (he ▸ ht.2))) (by simpa [eq_comm] using And.intro hp0 hq0)
    have hp' : P.parts = {p,q} := rfl
    refine ⟨P, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,by simp [hp',hpq]⟩,
      by simp [hp']⟩
    intro t ht
    simp only [hp',mem_insert,mem_singleton] at ht
    use 2*m
    rcases ht with rfl|rfl <;> simpa [pow_mul] using ‹ssum (2*m+1) _ = 4^m›

  have twice_twos (m : ℕ) : (balanced m).card = 2 * (twos m).card := by
    have he : balanced m = (twos m).biUnion Finpartition.parts := by
      ext p
      rw [mem_biUnion]
      constructor
      · exact exists_two
      · rintro ⟨P,hP,hp⟩
        exact mem_filter.mpr ⟨mem_powerset.mpr (P.subset hp), two_weight hP hp⟩
    rw [he, card_biUnion]
    · calc
        _ = ∑ _P ∈ twos m, 2 := sum_congr rfl (fun P hP => (mem_filter.mp hP).2)
        _ = _ := by simp [mul_comm]
    · intro P hP Q hQ hPQ
      apply disjoint_left.mpr
      intro p hp hq
      exact hPQ (Finpartition.ext ((two_parts (mem_filter.mp hP).2 hp).trans
        (two_parts (mem_filter.mp hQ).2 hq).symm))

  have split_card (m : ℕ) : a (2*m+1) = 1 + (twos m).card + (many m).card := by
    let n := 2*m+1
    let I : Part n := Finpartition.indiscrete (row_nonempty n).ne_empty
    have hi : I.parts = {row n} := rfl
    have hio : I.parts.card = 1 := by simp [hi]
    have hig : I ∈ goods n := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro p hp
      have h : p = row n := by simpa [hi] using hp
      exact ⟨n,by rw [h, ssum, Nat.sum_range_choose]⟩
    have singleton : ∀ P : Part n, P.parts.card = 1 → P = I := by
      intro P hP
      obtain ⟨x,hx⟩ := card_eq_one.mp hP
      have hu : x = row n := by simpa [hx] using P.biUnion_parts
      exact Finpartition.ext (by simp [hi,hx,hu])
    have hall : goods n = insert I (twos m ∪ many m) := by
      ext P
      simp only [mem_insert, mem_union, twos, many, mem_filter]
      constructor
      · intro hg
        have hpos := (P.parts_nonempty (row_nonempty n).ne_empty).card_pos
        by_cases h : P.parts.card = 1
        · exact Or.inl (singleton P h)
        · by_cases h2 : P.parts.card = 2
          · exact Or.inr (Or.inl ⟨hg,h2⟩)
          · exact Or.inr (Or.inr ⟨hg,by omega⟩)
      · rintro (rfl|⟨hg,_⟩|⟨hg,_⟩)
        · exact hig
        · exact hg
        · exact hg
    have hd : Disjoint (twos m) (many m) := by
      apply disjoint_left.mpr
      intro P hP hQ
      have := (mem_filter.mp hP).2
      have := (mem_filter.mp hQ).2
      omega
    have hIn : I ∉ twos m ∪ many m := by simp [twos, many, hio]
    have ha : a n = (goods n).card := by
      unfold a goods
      congr 1
    rw [show a (2*m+1) = (goods n).card from ha]
    rw [hall, card_insert_of_notMem hIn, card_union_of_disjoint hd]
    omega


  have hcount := split_card m
  have htwo := twice_twos m
  rw [balanced_card] at htwo
  change 2 + (pairs m).card ≤ 2 * a (2*m+1)
  omega


/-- Two unrelated masks might produce the same weight, but never the same
ordered pair of sets. Include all diagonal pairs and both orientations
of the relation under all free choices. -/
lemma pairs_many (t m k : ℕ) (ht : 2 ≤ t) (hm : m+2=2*t^2) (hk : k+t+1=m) :
    let X := (range (m+1)).powerset
    let pairs := (X ×ˢ X).filter (fun p => ssum (2*m+1) p.1 = ssum (2*m+1) p.2)
    2^(m+1)+2*2^(m-3) ≤ pairs.card := by
  classical
  intro X pairs
  let n := 2*m+1
  let H := range (m+1)
  let W := Ico k (k+4)
  let T := (H \ W).powerset
  let L (S : Finset ℕ) := insert k (insert (k+3) S)
  let R (S : Finset ℕ) := insert (k+1) (insert (k+2) S)
  let diag := X.image (fun S => (S,S))
  let front := T.image (fun S => (L S,R S))
  let back := T.image (fun S => (R S,L S))
  have free {S : Finset ℕ} (hs : S ∈ T) {j : ℕ} (lo : k ≤ j) (hi : j < k+4) : j ∉ S :=
    fun hj => (mem_sdiff.mp (mem_powerset.mp hs hj)).2 (mem_Ico.mpr ⟨lo,hi⟩)
  have ok {S : Finset ℕ} (hs : S ∈ T) : (L S,R S) ∈ pairs ∧ (R S,L S) ∈ pairs := by
    have ha : L S ∈ X := by
      apply mem_powerset.mpr
      intro j hj
      simp only [L,mem_insert] at hj
      rcases hj with h|h|h
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (by omega)
      · exact (mem_sdiff.mp (mem_powerset.mp hs h)).1
    have hb : R S ∈ X := by
      apply mem_powerset.mpr
      intro j hj
      simp only [R,mem_insert] at hj
      rcases hj with h|h|h
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (by omega)
      · exact (mem_sdiff.mp (mem_powerset.mp hs h)).1
    have h : k ∉ insert (k+3) S := by simp [free hs (j:=k) le_rfl (by omega)]
    have g : k+1 ∉ insert (k+2) S := by simp [free hs (j:=k+1) (by omega) (by omega)]
    have eq : ssum n (L S) = ssum n (R S) := by
      unfold L R ssum
      rw [sum_insert h,sum_insert (free hs (by omega) (by omega)),sum_insert g,
        sum_insert (free hs (by omega) (by omega)),← Nat.add_assoc,← Nat.add_assoc,
        four ht hm hk (show n=2*m+1 by rfl)]
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,eq.symm⟩⟩
  have cross {S U : Finset ℕ} (hu : U ∈ T) : L S ≠ R U := by
    intro h
    have hg : k ∈ R U := by rw [← h]; exact mem_insert_self _ _
    simp [R,free hu (j:=k) le_rfl (by omega)] at hg
  have unmask {S : Finset ℕ} (hs : S ∈ T) : ((L S).erase k).erase (k+3) = S := by
    have h : k ∉ insert (k+3) S := by simp [free hs (j:=k) le_rfl (by omega)]
    unfold L
    rw [erase_insert h,erase_insert (free hs (by omega) (by omega))]
  have inj {S U : Finset ℕ} (hs : S ∈ T) (hu : U ∈ T) (eq : L S = L U) : S = U := by
    rw [← unmask hs,eq,unmask hu]
  have df : Disjoint diag front := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨S,_,rfl⟩ := mem_image.mp hp
    obtain ⟨U,hU,e⟩ := mem_image.mp hq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact cross hU (e₁.trans e₂.symm)
  have db : Disjoint diag back := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨S,_,rfl⟩ := mem_image.mp hp
    obtain ⟨U,hU,e⟩ := mem_image.mp hq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact cross hU (e₂.trans e₁.symm)
  have fb : Disjoint front back := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨S,_,rfl⟩ := mem_image.mp hp
    obtain ⟨U,hU,e⟩ := mem_image.mp hq
    exact cross hU (Prod.mk.inj e).1.symm
  have sub : diag ∪ front ∪ back ⊆ pairs := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨S,hs,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,hs⟩,rfl⟩
      · obtain ⟨S,hs,rfl⟩ := mem_image.mp h
        exact (ok hs).1
    · obtain ⟨S,hs,rfl⟩ := mem_image.mp h
      exact (ok hs).2
  have hD : diag.card = 2^(m+1) := by
    unfold diag
    rw [card_image_of_injective X
      (show Function.Injective (fun S : Finset ℕ => (S,S)) from fun _ _ h => (Prod.mk.inj h).1)]
    simp [X,card_powerset]
  have hT : T.card = 2^(m-3) := by
    have sw : W ⊆ H := fun i hi => by
      obtain ⟨_,h⟩ := mem_Ico.mp hi
      exact mem_range.mpr (by omega)
    unfold T
    rw [card_powerset,card_sdiff_of_subset sw]
    unfold H W
    rw [card_range,Nat.card_Ico,show m+1-(k+4-k)=m-3 by omega]
  have hF : front.card = T.card :=
    card_image_of_injOn (fun _ hs _ hu h => inj hs hu (Prod.mk.inj h).1)
  have hB : back.card = T.card :=
    card_image_of_injOn (fun _ hs _ hu h => inj hs hu (Prod.mk.inj h).2)
  have hc := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨db,fb⟩),card_union_of_disjoint df,
    hD,hF,hB,hT] at hc
  omega

/-- At least 9/8 of the standard two-block count, plus the single block. -/
theorem extra_partitions (t m : ℕ) (ht : 2 ≤ t) (hm : m+2=2*t^2) :
    2^m + 1 + 2^(m-3) ≤ a (2*m+1) := by
  have ht' : 2*t ≤ t^2 := by nlinarith
  have pp := pairs_many t m (m-(t+1)) ht hm (by omega)
  have hl := pair_lower m
  dsimp only at pp hl
  rw [pow_succ] at pp
  omega

end OMA.S_oeis_a397501

#print axioms OMA.S_oeis_a397501.prefix_injective
#print axioms OMA.S_oeis_a397501.four
#print axioms OMA.S_oeis_a397501.exponential
#print axioms OMA.S_oeis_a397501.pair_lower
#print axioms OMA.S_oeis_a397501.pairs_many
#print axioms OMA.S_oeis_a397501.extra_partitions

