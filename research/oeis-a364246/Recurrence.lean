import Mathlib.Tactic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Associated

/-!
# OEIS A364246: least novel multiple of a primorial-driven prime product

Source: https://oeis.org/A364246
Credit: Sudharsan Rajendiran

A364246 (offset 1): `a(1) = 1`. Thereafter, `a(n)` is the least novel multiple of either
`prime(k+1)` if `rad(a(n-1)) = A002110(k)` (a primorial), or of the product of all primes
`q < gpf(a(n-1))` with `q ∤ a(n-1)` otherwise. In other words, if the squarefree kernel of `a(n-1)`
is a primorial then `a(n)` is the least novel multiple of the smallest prime not dividing `a(n-1)`.
The entry records the conjecture that the sequence is a permutation of the positive integers,
with primes in natural order. We state both parts as a conjunction: every positive integer occurs,
no value occurs twice, and if primes `p < q` occur as `a(i) = p`, `a(j) = q` then `i < j`.

Conventions: `gpf(x)` is `(Nat.primeFactors x).sup id` (`0` for `x = 1`); `rad(x)` is a primorial
exactly when every prime below `gpf(x)` divides `x` (this includes `rad(1) = 1 = A002110(0)`,
giving `a(2) = 2`). Least novel multiple of `k`: the least positive multiple of `k` not among the
earlier terms. The first `N + 1` terms are the list `tab N`; `a n = (tab n).getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a364246

/-- The greatest prime factor of `x` (`0` if `x ≤ 1`). -/
def gpf (x : ℕ) : ℕ := (Nat.primeFactors x).sup id

/-- The number whose least novel multiple is the next term after `x`. -/
noncomputable def kOf (x : ℕ) : ℕ :=
  if ∀ q ∈ Finset.range (gpf x), q.Prime → q ∣ x then sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
  else ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬ q ∣ x).prod id

/-- The next term after the list `L` of earlier terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ kOf (L.getD (L.length - 1) 0) ∣ m}

/-- The first `N + 1` terms of the sequence. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1]
  | N + 1 => tab N ++ [next (tab N)]

/-- A364246(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

end OMA.S_oeis_a364246

namespace Novel

open OMA.S_oeis_a364246 Finset

lemma exists_missing {x : ℕ} (hx : 0 < x) :
    {p : ℕ | p.Prime ∧ ¬ p ∣ x}.Nonempty := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p,hp,fun hd => (not_lt_of_ge (Nat.le_of_dvd hx hd)) h⟩

lemma base_gt {x : ℕ} (hx : 0 < x) : 1 < kOf x := by
  unfold kOf
  split_ifs with h
  · exact (Nat.sInf_mem (exists_missing hx)).1.one_lt
  · push Not at h
    obtain ⟨p,hp,hq,hn⟩ := h
    let S := (range (gpf x)).filter (fun r => r.Prime ∧ ¬ r ∣ x)
    have hp' : p ∈ S := mem_filter.mpr ⟨hp,hq,hn⟩
    have hpos : 0 < S.prod id :=
      prod_pos fun i hi => (mem_filter.mp hi).2.1.pos
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp'))

/-- Sequence indexed from zero. -/
noncomputable def x (i : ℕ) := (tab i).getD i 0

@[simp] lemma len (i : ℕ) : (tab i).length = i+1 := by
  induction i with
  | zero => simp [tab]
  | succ i ih => simp [tab,ih]

@[simp] lemma first : x 0 = 1 := by simp [x,tab]

lemma succ_eq (i : ℕ) : x (i+1) = OMA.S_oeis_a364246.next (tab i) := by
  unfold x
  rw [tab,List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma at_succ (i : ℕ) : a (i+1) = x i := by
  unfold a
  rw [Nat.add_sub_cancel,tab,List.getD_append _ _ _ _ (by simp)]
  rfl

lemma mem {y i : ℕ} : y ∈ tab i ↔ ∃ j ≤ i, x j = y := by
  induction i with
  | zero => simp [tab,eq_comm]
  | succ i ih =>
    rw [tab,List.mem_append,ih,List.mem_singleton,← succ_eq]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,hj.trans i.le_succ,h⟩
      · exact ⟨_,le_rfl,h.symm⟩
    · rintro ⟨j,hj,h⟩
      rcases hj.eq_or_lt with rfl|hj
      · exact Or.inr h.symm
      · exact Or.inl ⟨j,Nat.le_of_lt_succ hj,h⟩

lemma rule (i : ℕ) :
    x (i+1) = sInf {m : ℕ | 0 < m ∧ m ∉ tab i ∧ kOf (x i) ∣ m} := by
  rw [succ_eq,OMA.S_oeis_a364246.next,len,Nat.add_sub_cancel]
  rfl

lemma step_of_pos {i : ℕ} (hi : 0 < x i) :
    0 < x (i+1) ∧ x (i+1) ∉ tab i ∧ kOf (x i) ∣ x (i+1) := by
  let B := kOf (x i)
  let N := (tab i).toFinset.sup id
  have hlt : N < B * (N+1) :=
    lt_of_lt_of_le N.lt_succ_self (Nat.le_mul_of_pos_left _ (by
      have := base_gt hi
      exact lt_trans Nat.zero_lt_one this))
  rw [rule]
  refine Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ m ∉ tab i ∧ kOf (x i) ∣ m}) ?_
  refine ⟨B * (N+1),by omega,?_,dvd_mul_right B _⟩
  intro ha
  exact (not_le_of_gt hlt) (le_sup (f:=id) (List.mem_toFinset.mpr ha))

lemma pos (i : ℕ) : 0 < x i := by
  induction i with
  | zero => simp
  | succ i ih => exact (step_of_pos ih).1

lemma fresh (i : ℕ) : x (i+1) ∉ tab i := (step_of_pos (pos i)).2.1

lemma base_dvd (i : ℕ) : kOf (x i) ∣ x (i+1) := (step_of_pos (pos i)).2.2

lemma inj : Function.Injective x := by
  have ne (i j : ℕ) (hij : i < j) : x i ≠ x j := by
    cases j with
    | zero => omega
    | succ j => exact fun h => fresh j (mem.mpr ⟨i,by omega,h⟩)
  intro i j h
  exact le_antisymm (le_of_not_gt (fun g => ne j i g h.symm))
    (le_of_not_gt (fun g => ne i j g h))

lemma inj_orig (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  obtain _ | i := i
  · omega
  obtain _ | j := j
  · omega
  rw [at_succ,at_succ] at h
  exact congrArg Nat.succ (inj h)

lemma greedy {i m : ℕ} (hm : 0 < m) (hd : kOf (x i) ∣ m) (hl : m < x (i+1)) :
    ∃ j ≤ i, x j = m := by
  rw [← mem]
  by_contra h
  rw [rule] at hl
  exact (not_le_of_gt hl) (Nat.sInf_le ⟨hm,h,hd⟩)

lemma used {i m : ℕ} (hm : 0 < m) (hd : kOf (x i) ∣ m) (hl : m ≤ x (i+1)) :
    ∃ j ≤ i+1, x j = m := by
  rcases hl.eq_or_lt with h|h
  · exact ⟨_,le_rfl,h.symm⟩
  · obtain ⟨j,hj,hj'⟩ := greedy hm hd h
    exact ⟨j,hj.trans i.le_succ,hj'⟩

/-- A base recurs if it is prescribed arbitrarily far along the sequence. -/
def Recurs (b : ℕ) : Prop := ∀ N, ∃ i : ℕ, N ≤ i ∧ kOf (x i) = b

def Covers (b : ℕ) : Prop := ∀ m : ℕ, 0 < m → b ∣ m → ∃ i, x i = m

lemma recurs_covers {b : ℕ} (h : Recurs b) : Covers b := by
  intro m hm hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))
  obtain ⟨i,hi,hb⟩ := h N
  rw [← hb] at hd
  obtain ⟨j,_,hj⟩ := greedy hm hd (hN (i+1) (by omega))
  exact ⟨j,hj⟩

lemma le_gpf {q t : ℕ} (hq : q.Prime) (ht : 0 < t) (hd : q ∣ t) : q ≤ gpf t :=
  le_sup (f:=id) (hq.mem_primeFactors hd ht.ne')

lemma gpf_le {t r : ℕ} (h : ∀ q : ℕ, q.Prime → q ∣ t → q ≤ r) : gpf t ≤ r := by
  refine Finset.sup_le fun q hq => h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)

lemma unique_gap {p t : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t) (hlt : p < gpf t)
    (h : ∀ q : ℕ, q.Prime → q < gpf t → q ≠ p → q ∣ t) : kOf t = p := by
  have hf : ¬ ∀ q ∈ range (gpf t), Nat.Prime q → q ∣ t :=
    fun H => hpt (H p (mem_range.mpr hlt) hp)
  have he : (range (gpf t)).filter (fun q => Nat.Prime q ∧ ¬ q ∣ t) = {p} := by
    ext q
    rw [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hq,hq',hn⟩
      exact of_not_not fun H => hn (h q hq' hq H)
    · rintro rfl
      exact ⟨hlt,hp,hpt⟩
  rw [kOf,if_neg hf,he,prod_singleton,id_eq]

/-- Give a multiple of b all prime divisors up to a new large prime r,
except p. The next step prescribes exactly p. -/
theorem large_preimage {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (hpb : ¬ p ∣ b) (N : ℕ) :
    ∃ t : ℕ, N < t ∧ b ∣ t ∧ kOf t = p := by
  obtain ⟨r,hr,hr'⟩ := Nat.exists_infinite_primes (N+b+p+1)
  let S := (range (r+1)).filter (fun q => Nat.Prime q ∧ q ≠ p)
  let t := b * S.prod id
  have ht : 0 < t := Nat.mul_pos hb (prod_pos fun q hq => (mem_filter.mp hq).2.1.pos)
  have hmem {q : ℕ} (hq : q.Prime) (hqr : q ≤ r) (hne : q ≠ p) : q ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqr),hq,hne⟩
  have hd {q : ℕ} (hq : q ∈ S) : q ∣ t :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) b
  have hrt : r ∣ t := hd (hmem hr' le_rfl (by omega))
  have hs {q : ℕ} (hq : q.Prime) (hd' : q ∣ S.prod id) : q ∈ S := by
    obtain ⟨s,hss,hqs⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd'
    have h : q = s := (Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp hss).2.1).mp hqs
    rwa [h]
  have hgt : gpf t = r := by
    apply le_antisymm _ (le_gpf hr' ht hrt)
    refine gpf_le fun q hq hh => ?_
    rcases hq.dvd_mul.mp hh with ham|ham
    · exact le_trans (Nat.le_of_dvd hb ham) (by omega)
    · exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hs hq ham)).1)
  have hpt : ¬ p ∣ t := by
    intro h
    exact (mem_filter.mp (hs hp ((hp.dvd_mul.mp h).resolve_left hpb))).2.2 rfl
  refine ⟨t,lt_of_lt_of_le (show N < r by omega) (Nat.le_of_dvd ht hrt),
    dvd_mul_right _ _,unique_gap hp hpt (by omega) ?_⟩
  exact fun q hq hl hn => hd (hmem hq (by omega) hn)

lemma recurs_of_covers {b p : ℕ} (hb : 0 < b) (h : Covers b) (hp : p.Prime)
    (hpb : ¬ p ∣ b) : Recurs p := by
  intro N
  obtain ⟨t,ht,hd,hk⟩ := large_preimage hb hp hpb ((range N).sup x)
  obtain ⟨i,rfl⟩ := h t (by omega) hd
  exact ⟨i,le_of_not_gt fun hi => ht.not_ge (le_sup (f:=x) (mem_range.mpr hi)),hk⟩

theorem propagate {b : ℕ} (hb : Recurs b) {p : ℕ} (hp : p.Prime) : Recurs p := by
  obtain ⟨i,_,he⟩ := hb 0
  have hb' : 0 < b := by rw [← he]; exact lt_trans Nat.zero_lt_one (base_gt (pos i))
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (b+p+1)
  have hqb : ¬ q ∣ b := fun hd => (Nat.not_lt.mpr (Nat.le_of_dvd hb' hd)) (by omega)
  have hr := recurs_of_covers hb' (recurs_covers hb) hq' hqb
  apply recurs_of_covers hq'.pos (recurs_covers hr) hp
  exact fun hd => (ne_of_lt (show p < q by omega)) ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd)

theorem cover_all {b : ℕ} (hb : Recurs b) (m : ℕ) (hm : 1 ≤ m) : ∃ i, x i = m := by
  by_cases h : m = 1
  · exact ⟨0,first.trans h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  exact recurs_covers (propagate hb hp) m hm hd

/-- A permutation occurs precisely when any one divisor recurs. -/
theorem permutation_iff :
    ((∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ↔ ∃ b, Recurs b := by
  constructor
  · rintro ⟨ha,_⟩
    have h : Covers 1 := by
      intro m hm _
      obtain ⟨i,hi,h⟩ := ha m hm
      obtain _ | i := i
      · omega
      rw [at_succ] at h
      exact ⟨i,h⟩
    exact ⟨2,recurs_of_covers one_pos h Nat.prime_two (by decide)⟩
  · rintro ⟨b,hb⟩
    refine ⟨?_,inj_orig⟩
    intro m hm
    obtain ⟨i,hi⟩ := cover_all hb m hm
    exact ⟨i+1,by omega,(at_succ i).trans hi⟩

end Novel

#print axioms Novel.base_gt
#print axioms Novel.succ_eq
#print axioms Novel.at_succ
#print axioms Novel.mem
#print axioms Novel.pos
#print axioms Novel.fresh
#print axioms Novel.base_dvd
#print axioms Novel.inj
#print axioms Novel.inj_orig
#print axioms Novel.greedy
#print axioms Novel.used
#print axioms Novel.recurs_covers
#print axioms Novel.unique_gap
#print axioms Novel.large_preimage
#print axioms Novel.recurs_of_covers
#print axioms Novel.propagate
#print axioms Novel.cover_all
#print axioms Novel.permutation_iff
