import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A simultaneous bound on all prime exponents of OEIS A220849
https://oeis.org/A220849

Orthogonality of the coordinates of the divisor grid projects a centered
rank permutation onto the space spanned by all prime exponents.
-/

namespace DivisorRanks
open Finset

def a (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e

private lemma moments (k : ℕ) :
    (∑ j ∈ range k, (2 * (j : ℚ) + 1 - k)) = 0 ∧
    3 * (∑ j ∈ range k, (2 * (j : ℚ) + 1 - k)^2) = (k : ℚ) * (k^2 - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have aux (j : ℕ) : 2 * (j : ℚ) + 1 - (↑k + 1) = (2 * j + 1 - k) - 1 := by ring
    have sq (x : ℚ) : (x-1)^2 = x^2 - 2*x + 1 := by ring
    simp only [Nat.cast_succ, aux]
    constructor
    · rw [sum_range_succ, sum_sub_distrib, ih.1, sum_const, card_range, nsmul_eq_mul]
      ring
    · rw [sum_range_succ]
      simp_rw [sq]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ih.1, sum_const, card_range, nsmul_eq_mul]
      linarith [ih.2]

def earlier (s : Finset ℕ) (d : ℕ) := (s.filter (· < d)).card

private lemma rankImage (s : Finset ℕ) :
    s.image (earlier s) = range s.card ∧ Set.InjOn (earlier s) s := by
  have strict : StrictMonoOn (earlier s) (s : Set ℕ) := by
    intro x hx y hy h
    apply card_lt_card
    exact ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 h⟩,
      fun bad => lt_irrefl x (mem_filter.mp (bad (mem_filter.mpr ⟨hx,h⟩))).2⟩
  refine ⟨eq_of_subset_of_card_le ?_ ?_, strict.injOn⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    apply card_lt_card
    exact ⟨filter_subset _ _, fun bad => lt_irrefl y (mem_filter.mp (bad hy)).2⟩
  · rw [card_range, card_image_of_injOn strict.injOn]

def rank (n d : ℕ) : ℚ := 2 * (earlier n.divisors d : ℚ) + 1 - n.divisors.card

theorem rankVariance (n : ℕ) :
    (∑ d ∈ n.divisors, rank n d) = 0 ∧
    3 * (∑ d ∈ n.divisors, rank n d ^ 2) =
      (n.divisors.card : ℚ) * ((n.divisors.card : ℚ)^2 - 1) := by
  have h := moments n.divisors.card
  obtain ⟨he, hi⟩ := rankImage n.divisors
  rw [← he, sum_image hi, sum_image hi] at h
  exact h

def coord (n p d : ℕ) : ℚ := 2 * (d.factorization p : ℚ) - n.factorization p

private lemma primary {n p e : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (he : e ∈ (ordCompl[p] n).divisors) (j : ℕ) :
    (p^j * e).factorization p = j := by
  have hne : ¬ p ∣ e := fun h => Nat.not_dvd_ordCompl hp hn (dvd_trans h (Nat.mem_divisors.mp he).1)
  rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) (Nat.pos_of_mem_divisors he).ne',
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hne, add_zero]

private lemma count_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.divisors.card = (ordCompl[p] n).divisors.card * (n.factorization p + 1) := by
  have h := ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)).card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.divisors_prime_pow hp, card_map, card_range,
    mul_comm] at h
  exact h

private lemma sum_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (f : ℕ → ℚ) :
    (∑ d ∈ n.divisors, f d) =
      ∑ e ∈ (ordCompl[p] n).divisors, ∑ j ∈ range (n.factorization p + 1), f (p^j * e) := by
  let s := (ordCompl[p] n).divisors ×ˢ range (n.factorization p + 1)
  let g : ℕ × ℕ → ℕ := fun x => p^x.2 * x.1
  have hi : Set.InjOn g s := by
    intro x hx y hy he
    obtain ⟨hx1,hx2⟩ := mem_product.mp hx
    obtain ⟨hy1,hy2⟩ := mem_product.mp hy
    change p^x.2 * x.1 = p^y.2 * y.1 at he
    have hh := congrArg (fun z : ℕ => z.factorization p) he
    rw [primary hn hp hx1, primary hn hp hy1] at hh
    rw [hh] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he) hh
  have hs : s.image g = n.divisors := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx1,hx2⟩ := mem_product.mp hx
      have hj := Nat.le_of_lt_succ (mem_range.mp hx2)
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hn⟩
      have hm := mul_dvd_mul (pow_dvd_pow p hj) (Nat.mem_divisors.mp hx1).1
      rwa [Nat.ordProj_mul_ordCompl_eq_self] at hm
    · rw [count_split hn hp, card_image_of_injOn hi, show s = _ from rfl, card_product, card_range]
  simpa only [s, g, sum_product] using
    ((congrArg (fun t : Finset ℕ => ∑ d ∈ t, f d) hs.symm).trans (sum_image hi))

theorem coordVariance {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑ d ∈ n.divisors, coord n p d) = 0 ∧
    3 * (∑ d ∈ n.divisors, coord n p d ^ 2) =
      (n.divisors.card : ℚ) * n.factorization p * ((n.factorization p : ℚ) + 2) := by
  have h := moments (n.factorization p + 1)
  simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
  rw [sum_split hn hp, sum_split hn hp, count_split hn hp]
  constructor
  · apply sum_eq_zero
    intro e he
    simp_rw [coord, primary hn hp he]
    exact h.1
  · rw [mul_sum]
    have hsq (e : ℕ) (he : e ∈ (ordCompl[p] n).divisors) :
        3 * (∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) ^ 2) =
        ((n.factorization p : ℚ) + 1) * (((n.factorization p : ℚ) + 1)^2 - 1) := by
      simp_rw [coord, primary hn hp he]
      exact h.2
    rw [sum_congr rfl hsq, sum_const, nsmul_eq_mul]
    push_cast
    ring

theorem orthogonal {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hne : p ≠ q) :
    (∑ d ∈ n.divisors, coord n p d * coord n q d) = 0 := by
  rw [sum_split hn hp]
  apply sum_eq_zero
  intro e he
  have hc (j : ℕ) : coord n q (p^j * e) = coord n q e := by
    simp [coord, Nat.factorization_mul (pow_ne_zero j hp.ne_zero)
      (Nat.pos_of_mem_divisors he).ne', hp.factorization_pow, hne]
  simp_rw [hc]
  rw [← sum_mul]
  have h := (moments (n.factorization p + 1)).1
  simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
  simp_rw [coord, primary hn hp he, h, zero_mul]

def gap (n p : ℕ) : ℚ :=
  (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) * n.factorization p -
    4 * (a n).factorization p

private lemma sum_val (n p : ℕ) :
    ((a n).factorization p : ℚ) =
      ∑ e ∈ n.divisors, ((n.divisors.filter (e ≤ ·)).card : ℚ) * e.factorization p := by
  have hnz (d : ℕ) (e : ℕ) (he : e ∈ n.divisors.filter (· ≤ d)) :
      e ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp he).1).ne'
  unfold a
  rw [Nat.factorization_prod_apply (fun d _ => prod_ne_zero_iff.mpr (hnz d))]
  simp_rw [Nat.factorization_prod_apply (hnz _), sum_filter]
  rw [sum_comm]
  simp only [← sum_filter, sum_const, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]

theorem gap_eq (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) :
    gap n p = ∑ d ∈ n.divisors, coord n p d * rank n d := by
  have sup (d : ℕ) :
      4 * (((n.divisors.filter (d ≤ ·)).card : ℚ) * d.factorization p) =
        (n.divisors.card + 1 : ℚ) * n.factorization p +
        (n.divisors.card + 1 : ℚ) * coord n p d -
        (n.factorization p : ℚ) * rank n d - coord n p d * rank n d := by
    have eq : (n.divisors.filter (d ≤ ·)).card + earlier n.divisors d = n.divisors.card := by
      simpa [earlier, not_le] using card_filter_add_card_filter_not (s := n.divisors) (d ≤ ·)
    have eq' : ((n.divisors.filter (d ≤ ·)).card : ℚ) + earlier n.divisors d = n.divisors.card := by
      exact_mod_cast eq
    rw [eq_sub_of_add_eq eq']
    unfold rank coord
    ring
  unfold gap
  rw [sum_val, mul_sum]
  simp_rw [sup]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, (coordVariance hn hp).1, (rankVariance n).1]
  ring

private def weight (n p : ℕ) : ℚ :=
  3 * gap n p / ((n.factorization p : ℚ) * (n.factorization p + 2 : ℚ))

private def proj (n d : ℕ) : ℚ := ∑ p ∈ n.primeFactors, weight n p * coord n p d

private lemma pairing (n : ℕ) (f : ℕ → ℚ) :
    (∑ d ∈ n.divisors, proj n d * f d) =
    ∑ p ∈ n.primeFactors, weight n p * ∑ d ∈ n.divisors, coord n p d * f d := by
  simp only [proj, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]

private lemma complete {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ d ∈ n.divisors, proj n d * coord n p d) = n.divisors.card * gap n p := by
  rw [pairing, sum_eq_single_of_mem p hp]
  · obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos : 0 < (n.factorization p : ℚ) := by
      exact_mod_cast hp'.factorization_pos_of_dvd hn hd
    have h := (coordVariance hn hp').2
    simp_rw [sq] at h
    unfold weight
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination gap n p * h
  · intro q hq hne
    rw [orthogonal hn (Nat.prime_of_mem_primeFactors hq) hne, mul_zero]

/-- The whole valuation vector of A220849 lies in an explicit ellipsoid.
The common radius depends only on the divisor count. -/
theorem simultaneous {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, 9 * gap n p ^ 2 /
      ((n.factorization p : ℚ) * (n.factorization p + 2 : ℚ))) ≤
      (n.divisors.card : ℚ)^2 * ((n.divisors.card : ℚ)^2 - 1) := by
  let D : ℚ := n.divisors.card
  have hpos : 0 < D := by
    have hm : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩
    unfold D
    exact_mod_cast card_pos.mpr ⟨1, hm⟩
  let S : ℚ := ∑ p ∈ n.primeFactors, weight n p * gap n p
  have cross : (∑ d ∈ n.divisors, proj n d * rank n d) = S := by
    rw [pairing]
    exact sum_congr rfl fun p hp => by rw [← gap_eq n p hn (Nat.prime_of_mem_primeFactors hp)]
  have norm : (∑ d ∈ n.divisors, proj n d ^ 2) = D * S := by
    simp only [sq]
    rw [pairing]
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    simp_rw [mul_comm (coord n p _), complete hn hp]
    unfold D
    ring
  have h : 0 ≤ ∑ d ∈ n.divisors, (D * rank n d - proj n d)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have ex (d : ℕ) : (D * rank n d - proj n d)^2 =
      D^2 * (rank n d)^2 - (2*D) * (proj n d * rank n d) + (proj n d)^2 := by ring
  simp_rw [ex] at h
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, cross, norm] at h
  have v : 3 * (∑ d ∈ n.divisors, rank n d^2) = D * (D^2 - 1) := (rankVariance n).2
  have hs : 3 * S ≤ D^2 * (D^2 - 1) := by
    apply le_of_mul_le_mul_left _ hpos
    linear_combination 3 * h + D^2 * v
  refine le_trans (le_of_eq ?_) hs
  unfold S
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold weight
  ring

private lemma monotone_rank (n : ℕ) : Monotone (rank n) := by
  intro x y h
  have hle : earlier n.divisors x ≤ earlier n.divisors y := by
    apply card_le_card
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, lt_of_lt_of_le (mem_filter.mp hd).2 h⟩
  unfold rank
  gcongr

theorem gap_nonneg {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) : 0 ≤ gap n p := by
  rw [gap_eq n p hn hp, sum_split hn hp]
  apply sum_nonneg
  intro e he
  let m := n.factorization p / 2
  let b := rank n (p^m * e)
  have hv : ∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) = 0 := by
    have h := (moments (n.factorization p + 1)).1
    simp only [Nat.cast_succ, add_sub_add_right_eq_sub] at h
    simp_rw [coord, primary hn hp he]
    exact h
  have hmono : Monotone (fun j : ℕ => rank n (p^j * e)) := by
    intro i j h
    exact monotone_rank n (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos h))
  calc
    0 = ∑ j ∈ range (n.factorization p + 1), coord n p (p^j * e) * b := by
      rw [← sum_mul, hv, zero_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases hj : j ≤ m
      · apply mul_le_mul_of_nonpos_left (hmono hj)
        rw [coord, primary hn hp he, sub_nonpos]
        unfold m at hj
        exact_mod_cast (show 2*j ≤ n.factorization p by omega)
      · apply mul_le_mul_of_nonneg_left (hmono (le_of_not_ge hj))
        rw [coord, primary hn hp he, sub_nonneg]
        unfold m at hj
        exact_mod_cast (show n.factorization p ≤ 2*j by omega)

/-- If two products agree, every collection of primes at which the
exponents have increased pays into the same strict upper bound. -/
theorem collision_bound {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (ht : m.divisors.card ≤ n.divisors.card)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors)
    (hg : ∀ p ∈ s, m.factorization p ≤ n.factorization p) :
    (∑ p ∈ s, 9 * ((n.factorization p : ℚ) - m.factorization p)^2 /
      ((n.factorization p : ℚ) * (n.factorization p + 2 : ℚ))) < 1 := by
  let D : ℚ := n.divisors.card
  let U : ℚ := m.divisors.card
  have hpos : 0 < D := by
    unfold D
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  have hu : U ≤ D := by unfold U D; exact_mod_cast ht
  have hu0 : 0 ≤ U := by unfold U; positivity
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ D^4 by positivity)
  rw [mul_one, mul_sum]
  refine lt_of_le_of_lt (le_trans ?_ (simultaneous hn)) ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity))
    apply sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (hs hp)
    have hu' : (m.factorization p : ℚ) ≤ n.factorization p := by exact_mod_cast hg p hp
    have hmn : U * (U + 1) * (m.factorization p : ℚ) ≤
        D * (D + 1) * (m.factorization p : ℚ) := by gcongr
    have hb : 0 ≤ U * (U + 1) * (m.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ) := by
      rw [← he]
      exact gap_nonneg hm hprime
    have hgap : D^2 * ((n.factorization p : ℚ) - m.factorization p) ≤ gap n p := by
      change _ ≤ D * (D + 1) * (n.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ)
      linear_combination hmn + hb + D * hu'
    rw [← mul_div_assoc,
      show D^4 * (9 * ((n.factorization p : ℚ) - m.factorization p)^2) =
        9 * (D^2 * ((n.factorization p : ℚ) - m.factorization p))^2 by ring]
    have hn0 := sub_nonneg.mpr hu'
    gcongr
  · change D^2 * (D^2 - 1) < D^4
    nlinarith [sq_pos_of_pos hpos]

private lemma triangular (s : Finset ℕ) :
    2 * (∑ d ∈ s, ((s.filter (d ≤ ·)).card : ℚ)) = (s.card : ℚ) * (s.card + 1 : ℚ) := by
  have hh (d : ℕ) : ((s.filter (d ≤ ·)).card : ℚ) = s.card - (earlier s d : ℚ) := by
    apply eq_sub_of_add_eq
    have h : (s.filter (d ≤ ·)).card + earlier s d = s.card := by
      simpa [earlier, not_le] using card_filter_add_card_filter_not (s := s) (d ≤ ·)
    exact_mod_cast h
  have h := (moments s.card).1
  obtain ⟨he, hi⟩ := rankImage s
  rw [← he, sum_image hi, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  simp_rw [hh]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

private def level (n p j : ℕ) := n.divisors.filter (fun d => j ≤ d.factorization p)

private lemma level_size {n p j : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hj : j ≤ n.factorization p) :
    ((level n p j).card : ℚ) =
      ((ordCompl[p] n).divisors.card : ℚ) * ((n.factorization p : ℚ) + 1 - j) := by
  have hu : ((level n p j).card : ℚ) =
      ∑ d ∈ n.divisors, if j ≤ d.factorization p then (1 : ℚ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hu, sum_split hn hp]
  have hc : (range (n.factorization p + 1)).filter (j ≤ ·) = Ico j (n.factorization p + 1) := by
    ext i
    simp [and_comm]
  have hw (e : ℕ) (he : e ∈ (ordCompl[p] n).divisors) :
      (∑ i ∈ range (n.factorization p + 1),
        if j ≤ (p^i * e).factorization p then (1 : ℚ) else 0) =
      (n.factorization p : ℚ) + 1 - j := by
    simp_rw [primary hn hp he]
    rw [← sum_filter, hc, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]

private lemma level_cost (n p j : ℕ) :
    ((level n p j).card : ℚ) * ((level n p j).card + 1 : ℚ) ≤
      2 * ∑ d ∈ n.divisors, if j ≤ d.factorization p then
          ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0 := by
  rw [← triangular, ← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro d hd
  exact_mod_cast card_le_card (filter_subset_filter (d ≤ ·)
    (show level n p j ⊆ n.divisors from filter_subset _ _))

/-- The first two nontrivial levels give a uniform lower bound whenever p² divides n. -/
theorem square_cost {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (he : 2 ≤ n.factorization p) :
    10 * (n.divisors.card : ℚ)^2 + 18 * n.divisors.card ≤ 36 * ((a n).factorization p : ℚ) := by
  have h12 : (∑ d ∈ n.divisors, if 1 ≤ d.factorization p then
      ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0) +
      (∑ d ∈ n.divisors, if 2 ≤ d.factorization p then
      ((n.divisors.filter (d ≤ ·)).card : ℚ) else 0) ≤ ((a n).factorization p : ℚ) := by
    rw [← sum_add_distrib, sum_val]
    apply sum_le_sum
    intro d _
    split_ifs with h1 h2 h3
    · have h : 2 ≤ (d.factorization p : ℚ) := by exact_mod_cast h2
      rw [← mul_two]
      gcongr
    · rw [add_zero]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h1)
    · omega
    · rw [add_zero]
      positivity
  have hl : 2 * (n.divisors.card : ℚ) ≤ 3 * (level n p 1).card := by
    rw [level_size hn hp (by omega), count_split hn hp]
    push_cast
    have h : (2 : ℚ) ≤ n.factorization p := by exact_mod_cast he
    linear_combination ((ordCompl[p] n).divisors.card : ℚ) * h
  have hr : (n.divisors.card : ℚ) ≤ 3 * (level n p 2).card := by
    rw [level_size hn hp he, count_split hn hp]
    push_cast
    have h : (2 : ℚ) ≤ n.factorization p := by exact_mod_cast he
    linear_combination 2 * ((ordCompl[p] n).divisors.card : ℚ) * h
  have hl2 := pow_le_pow_left₀ (by positivity) hl 2
  have hr2 := pow_le_pow_left₀ (by positivity) hr 2
  linear_combination 36 * h12 + 18 * level_cost n p 1 + 18 * level_cost n p 2 +
    2 * hl2 + 2 * hr2 + 6 * hl + 6 * hr

private lemma share_bound (D x y g : ℚ) (hx : 1 < x) (hy : 0 ≤ y)
    (hg : D^2 * (x + 8*y) ≤ 10*g) :
    D^4 * ((72/25) * (y / x)) ≤ 9 * g^2 / ((x-1)*(x+1)) := by
  have hx0 : 0 < x := by linarith
  have hge : 0 ≤ D^2 * (x+8*y) := by positivity
  have hsq := pow_le_pow_left₀ hge hg 2
  have haux : 32 * D^4 * x * y ≤ 100 * g^2 := by
    linear_combination hsq + D^4 * sq_nonneg (x-8*y)
  have hden : 0 < (x-1)*(x+1) := by
    have : 0 < x-1 := by linarith
    positivity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hx0 hden]
  have hnon : 0 ≤ D^4 * y := by positivity
  linear_combination (9/100) * x * haux + (72/25) * hnon

private def gains (m n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => m.factorization p < n.factorization p)

private def loss (m n p : ℕ) : ℚ :=
  ((n.factorization p : ℚ) - m.factorization p) / ((n.factorization p : ℚ) + 1)

theorem total_change {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (ht : 10 * (m.divisors.card : ℚ) * (m.divisors.card + 1 : ℚ) ≤
        9 * (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ)) :
    (∑ p ∈ gains m n, loss m n p) < 25/72 := by
  let D : ℚ := n.divisors.card
  let U : ℚ := m.divisors.card
  have hpos : 0 < D := by
    unfold D
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  have h1 : D^4 * ((72/25) * ∑ p ∈ gains m n, loss m n p) < D^4 := by
    rw [mul_sum, mul_sum]
    refine lt_of_le_of_lt (le_trans ?_ (simultaneous hn)) ?_
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show gains m n ⊆ n.primeFactors from filter_subset _ _) (fun p _ _ => by positivity))
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',ha⟩ := mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hp'
      have ha' : (m.factorization p : ℚ) + 1 ≤ n.factorization p := by exact_mod_cast ha
      have hleft : 10 * U * (U+1) * m.factorization p ≤
          9 * D * (D+1) * m.factorization p :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      have hr : 0 ≤ U * (U+1) * (m.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ) := by
        rw [← he]
        exact gap_nonneg hm hpp
      have hh : D^2 * ((n.factorization p + 1 : ℚ) +
          8 * ((n.factorization p : ℚ) - m.factorization p)) ≤ 10 * gap n p := by
        change _ ≤ 10 * (D * (D+1) * (n.factorization p : ℚ) - 4 * ((a n).factorization p : ℚ))
        have hx : 0 ≤ D * (n.factorization p : ℚ) := by positivity
        linear_combination hleft + 10 * hr + (D^2 + 9 * D) * ha' + hx + 9 * hpos.le
      have hs := share_bound D ((n.factorization p : ℚ)+1)
        ((n.factorization p : ℚ) - m.factorization p) (gap n p)
        (by linarith [Nat.cast_nonneg (α := ℚ) (m.factorization p)]) (by linarith) hh
      rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at hs
      exact hs
    · change D^2 * (D^2 - 1) < D^4
      nlinarith [sq_pos_of_pos hpos]
  have h2 := lt_of_mul_lt_mul_left (h1.trans_eq (mul_one (D^4)).symm) (by positivity)
  linarith

private def ratio (m n p : ℕ) : ℚ :=
  ((m.factorization p : ℚ) + 1) / ((n.factorization p : ℚ) + 1)

private lemma prod_count {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ) (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, ((n.factorization p : ℚ) + 1)) = (n.divisors.card : ℚ) := by
  rw [Nat.card_divisors hn]
  push_cast
  symm
  apply prod_subset hs
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [hp]

private lemma prod_lower (m n : ℕ) (s : Finset ℕ) (hs : s ⊆ gains m n) :
    1 - ∑ p ∈ s, loss m n p ≤ ∏ p ∈ s, ratio m n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hg := (mem_filter.mp (hs (mem_insert_self _ _))).2
    have hlt : (m.factorization p : ℚ) < n.factorization p := by exact_mod_cast hg
    have hs' : s ⊆ gains m n := (subset_insert p s).trans hs
    have hsum : 0 ≤ ∑ q ∈ s, loss m n q := by
      apply sum_nonneg
      intro q hq
      have hq' := (mem_filter.mp (hs' hq)).2
      have hq'' : (m.factorization q : ℚ) < n.factorization q := by exact_mod_cast hq'
      exact div_nonneg (sub_nonneg.mpr hq''.le) (by positivity)
    have hpos : 0 ≤ loss m n p := div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
    have hx : 0 ≤ ratio m n p := by unfold ratio; positivity
    have hid : ratio m n p = 1 - loss m n p := by
      unfold ratio loss
      field_simp
      ring
    rw [sum_insert hp, prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs') hx)
    rw [hid]
    nlinarith [mul_nonneg hpos hsum]

private lemma count_ratio {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : 2 ≤ m.factorization p) (hq : n.factorization p ≤ 1)
    (hc : (∑ q ∈ gains m n, loss m n q) < 25/72) :
    47 * (n.divisors.card : ℚ) < 48 * (m.divisors.card : ℚ) := by
  let s := insert p (m.primeFactors ∪ n.primeFactors)
  have hl : insert p (gains m n) ⊆ s := by
    apply insert_subset_insert
    exact (filter_subset _ _).trans subset_union_right
  have hle : (∏ q ∈ insert p (gains m n), ratio m n q) ≤
      ∏ q ∈ s, ratio m n q := by
    apply prod_le_prod_of_subset_of_one_le hl
    · intro q _
      unfold ratio
      positivity
    · intro q _ hq'
      unfold ratio
      apply (one_le_div (by positivity)).mpr
      suffices h : n.factorization q ≤ m.factorization q by gcongr
      by_contra! hb
      have hin : q ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      exact hq' (mem_insert_of_mem (mem_filter.mpr ⟨hin, hb⟩))
  have hnot : p ∉ gains m n := fun h => by
    have h' := (mem_filter.mp h).2
    omega
  have hp' : (2 : ℚ) ≤ m.factorization p := by exact_mod_cast hp
  have hq' : (n.factorization p : ℚ) ≤ 1 := by exact_mod_cast hq
  have hpr : 3/2 ≤ ratio m n p := by
    unfold ratio
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod : 47/72 < ∏ q ∈ gains m n, ratio m n q :=
    lt_of_lt_of_le (by linarith) (prod_lower m n _ (Subset.rfl))
  rw [prod_insert hnot] at hle
  have hr : 47/48 < ∏ q ∈ s, ratio m n q := by
    apply lt_of_lt_of_le _ hle
    nlinarith
  unfold ratio at hr
  rw [prod_div_distrib, prod_count hm s (subset_union_left.trans (subset_insert _ _)),
    prod_count hn s (subset_union_right.trans (subset_insert _ _))] at hr
  have hD : 0 < (n.divisors.card : ℚ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  rw [lt_div_iff₀ hD] at hr
  linarith

private lemma square_transfer {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    (hp : p.Prime) (h : 2 ≤ m.factorization p) : 2 ≤ n.factorization p := by
  by_contra! hnot
  have hq : n.factorization p ≤ 1 := by omega
  have hc := square_cost hm hp h
  rw [he] at hc
  have hg := gap_nonneg hn hp
  unfold gap at hg
  have hq' : (n.factorization p : ℚ) ≤ 1 := by exact_mod_cast hq
  have hu := mul_le_mul_of_nonneg_left hq'
    (show 0 ≤ (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) by positivity)
  have hD : 0 < (n.divisors.card : ℚ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩
  have ht : 10 * (m.divisors.card : ℚ) * (m.divisors.card + 1 : ℚ) ≤
      9 * (n.divisors.card : ℚ) * (n.divisors.card + 1 : ℚ) := by
    linarith [Nat.cast_nonneg (α := ℚ) m.divisors.card]
  have hr := count_ratio hm hn h hq (total_change hm hn he ht)
  have hs := pow_le_pow_left₀ (by positivity) hr.le 2
  nlinarith [sq_pos_of_pos hD]

/-- The output determines exactly which primes divide the input at least twice.
No bound is imposed on the other valuations or the size of the prime support. -/
theorem same_square_support {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (he : a m = a n)
    {p : ℕ} (hp : p.Prime) : 2 ≤ m.factorization p ↔ 2 ≤ n.factorization p :=
  ⟨square_transfer hm hn he hp, square_transfer hn hm he.symm hp⟩

end DivisorRanks
#print axioms DivisorRanks.rankVariance
#print axioms DivisorRanks.coordVariance
#print axioms DivisorRanks.orthogonal
#print axioms DivisorRanks.gap_eq
#print axioms DivisorRanks.simultaneous
#print axioms DivisorRanks.gap_nonneg
#print axioms DivisorRanks.collision_bound
#print axioms DivisorRanks.square_cost
#print axioms DivisorRanks.total_change
#print axioms DivisorRanks.same_square_support

