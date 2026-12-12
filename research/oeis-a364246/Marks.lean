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

/-- A bounded multiplier could not introduce primes of unbounded size.
If p and q are two primes beyond the multiplier bound, then q can enter
via the primorial rule but cannot be present together with p. -/
theorem bounded_support {M p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hM : M < p) (hlt : p < q)
    (hu : ∀ i : ℕ, x (i+1) ≤ kOf (x i) * M) (i : ℕ) :
    gpf (x i) ≤ q ∧ ¬ (p ∣ x i ∧ q ∣ x i) := by
  induction i with
  | zero =>
    rw [first]
    simp [gpf,hp.not_dvd_one]
  | succ i ih =>
    obtain ⟨m,hm⟩ := base_dvd i
    have hb := lt_trans Nat.zero_lt_one (base_gt (pos i))
    have hmle : m ≤ M := by
      have h := hu i
      rw [hm] at h
      exact Nat.le_of_mul_le_mul_left h hb
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => (pos (i+1)).ne' (by rw [hm,h,mul_zero])
    have hbase : (kOf (x i)).Prime ∧ kOf (x i) ≤ q ∨ gpf (kOf (x i)) < q := by
      unfold kOf
      split_ifs with h
      · left
        refine ⟨(Nat.sInf_mem (exists_missing (pos i))).1,?_⟩
        by_cases hd : p ∣ x i
        · exact Nat.sInf_le ⟨hq,fun hh => ih.2 ⟨hd,hh⟩⟩
        · exact le_trans (Nat.sInf_le ⟨hp,hd⟩) hlt.le
      · right
        have hqpos := hq.pos
        suffices gpf (((range (gpf (x i))).filter
            (fun r => r.Prime ∧ ¬ r ∣ x i)).prod id) ≤ q - 1 by omega
        apply gpf_le
        intro r hr hd
        obtain ⟨s,hs,hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd
        have hes : r = s := (Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp hs).2.1).mp hrs
        have hslt := mem_range.mp (mem_filter.mp hs).1
        omega
    rw [hm]
    constructor
    · apply gpf_le
      intro r hr hd
      rcases hr.dvd_mul.mp hd with hd|hd
      · rcases hbase with ⟨hb',hbq⟩|hg
        · exact ((Nat.prime_dvd_prime_iff_eq hr hb').mp hd).le.trans hbq
        · exact (le_gpf hr hb hd).trans hg.le
      · exact (Nat.le_of_dvd hmpos hd).trans (by omega)
    · rintro ⟨h₁,h₂⟩
      have hb₁ := (hp.dvd_mul.mp h₁).resolve_right (fun hd => by
        have := Nat.le_of_dvd hmpos hd
        omega)
      have hb₂ := (hq.dvd_mul.mp h₂).resolve_right (fun hd => by
        have := Nat.le_of_dvd hmpos hd
        omega)
      rcases hbase with ⟨hb',_⟩|hg
      · exact hlt.ne (((Nat.prime_dvd_prime_iff_eq hp hb').mp hb₁).trans
          ((Nat.prime_dvd_prime_iff_eq hq hb').mp hb₂).symm)
      · exact hg.not_ge (le_gpf hq hb hb₂)

lemma base_bounded {t q : ℕ} (hg : gpf t ≤ q)
    (hmiss : ∃ r ≤ q, Nat.Prime r ∧ ¬ r ∣ t) : kOf t ≤ q.factorial := by
  unfold kOf
  split_ifs with h
  · obtain ⟨r,hreq,hr,hr'⟩ := hmiss
    exact le_trans (Nat.sInf_le ⟨hr,hr'⟩) (hreq.trans (Nat.self_le_factorial q))
  · let S := (range (gpf t)).filter (fun r => r.Prime ∧ ¬ r ∣ t)
    have hd : S.prod id ∣ q.factorial := by
      refine Finset.prod_primes_dvd _ (fun r hr => (mem_filter.mp hr).2.1.prime) ?_
      intro r hr
      obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hr
      exact Nat.dvd_factorial h₂.pos ((mem_range.mp h₁).le.trans hg)
    exact Nat.le_of_dvd (Nat.factorial_pos q) hd

/-- No upper bound on the multiplier is possible. -/
theorem growth (M : ℕ) : ∃ i : ℕ, kOf (x i) * M < x (i+1) := by
  by_contra! hu
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop (q.factorial*M)))
  have hg := bounded_support hp' hq' hp hq hu N
  have hmiss : ∃ r ≤ q, Nat.Prime r ∧ ¬ r ∣ x N := by
    by_cases hd : p ∣ x N
    · exact ⟨q,le_rfl,hq',fun he => hg.2 ⟨hd,he⟩⟩
    · exact ⟨p,by omega,hp',hd⟩
  have hb := base_bounded hg.1 hmiss
  exact (not_le_of_gt (hN (N+1) (by omega))) ((hu N).trans (Nat.mul_le_mul_right M hb))

/-- An initial block of multiples of one common divisor appears in the orbit. -/
def Block (b L : ℕ) : Prop :=
  0 < b ∧ ∀ d : ℕ, 0 < d → d ≤ L → ∃ i, x i = b*d

theorem blocks (L : ℕ) : ∃ b, Block b L := by
  obtain ⟨i,hi⟩ := growth L
  have hb := lt_trans Nat.zero_lt_one (base_gt (pos i))
  refine ⟨_,hb,?_⟩
  intro d hd hl
  obtain ⟨j,_,hj⟩ := greedy (Nat.mul_pos hb hd) (dvd_mul_right _ d)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hi)
  exact ⟨j,hj⟩

lemma base_coprime {t : ℕ} (ht : 0 < t) : Nat.Coprime (kOf t) t := by
  unfold kOf
  split_ifs
  · have hs := Nat.sInf_mem (exists_missing ht)
    exact hs.1.coprime_iff_not_dvd.mpr hs.2
  · apply Nat.coprime_of_dvd
    intro r hr hd hrt
    obtain ⟨s,hs,hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd
    have h : r = s := (Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp hs).2.1).mp hrs
    exact (mem_filter.mp hs).2.2 (h ▸ hrt)

lemma base_rad {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : ∀ q : ℕ, q.Prime → (q ∣ u ↔ q ∣ v)) : kOf u = kOf v := by
  have hs : u.primeFactors = v.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors,hu.ne',hv.ne',ne_eq,not_false_eq_true,and_true]
    exact and_congr_right (h q)
  have hm : (∀ q ∈ range (gpf v), Nat.Prime q → q ∣ u) ↔
      (∀ q ∈ range (gpf v), Nat.Prime q → q ∣ v) :=
    forall_congr' fun q => forall_congr' fun _ => forall_congr' (h q)
  have ht : {q : ℕ | q.Prime ∧ ¬ q ∣ u} = {q : ℕ | q.Prime ∧ ¬ q ∣ v} := by
    ext q
    exact and_congr_right fun hq => not_congr (h q hq)
  have hg : gpf u = gpf v := by rw [gpf,gpf,hs]
  have hf : (range (gpf v)).filter (fun q => Nat.Prime q ∧ ¬ q ∣ u) =
      (range (gpf v)).filter (fun q => Nat.Prime q ∧ ¬ q ∣ v) := by
    apply Finset.filter_congr
    intro q _
    exact and_congr_right fun hq => not_congr (h q hq)
  rw [kOf,kOf,hg,ht,hf]
  exact if_congr hm rfl rfl

lemma equal_base_powers {b M : ℕ} (hb : 0 < b) (hM : 0 < M) (i : ℕ) :
    kOf (b * M^(i+1)) = kOf (b*M) := by
  apply base_rad (by positivity) (by positivity)
  intro q hq
  rw [hq.dvd_mul,hq.dvd_mul]
  exact or_congr Iff.rfl ⟨hq.dvd_of_dvd_pow,fun h => dvd_pow h (Nat.succ_ne_zero _)⟩

lemma block_many {c L : ℕ}
    (h : ∃ u : Fin (L+1) → ℕ, Function.Injective u ∧ ∀ i, kOf (x (u i)) = c) :
    ∃ j, kOf (x j) = c ∧ c * L ≤ x (j+1) := by
  obtain ⟨u,hu,hb⟩ := h
  have hd (i : Fin (L+1)) : c ∣ x (u i + 1) := hb i ▸ base_dvd (u i)
  choose f hf using hd
  have hinj : Function.Injective f := by
    intro i j he
    apply hu
    have h' : x (u i + 1) = x (u j + 1) := by rw [hf i,hf j,he]
    exact Nat.add_right_cancel (inj h')
  by_contra! hn
  have hl (i : Fin (L+1)) : f i < L := by
    have hlt := hn (u i) (hb i)
    rw [hf i] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  let v : Fin (L+1) → Fin L := fun i => ⟨f i,hl i⟩
  have hv : Function.Injective v := fun _ _ he => hinj (congrArg Fin.val he)
  have hcard := Fintype.card_le_of_injective v hv
  simp at hcard

/-- The full list of multiples can be taken with a common divisor coprime
to any prescribed M. The divisor is itself prescribed at some step. -/
theorem coprime_blocks {M : ℕ} (hM : 1 < M) (L : ℕ) :
    ∃ c, Nat.Coprime c M ∧ Block c L ∧
      ∃ i, kOf (x i) = c ∧ c * L ≤ x (i+1) := by
  obtain ⟨b,hb,h⟩ := blocks (M^(L+1))
  have hm : 0 < M := by omega
  let c := kOf (b*M)
  have hc : 0 < c := lt_trans Nat.zero_lt_one (base_gt (Nat.mul_pos hb hm))
  have hcp : Nat.Coprime c M :=
    (base_coprime (Nat.mul_pos hb hm)).of_dvd_right (dvd_mul_left _ _)
  have hh (i : Fin (L+1)) : ∃ j, x j = b * M^(i.val+1) :=
    h _ (pow_pos hm _) (Nat.pow_le_pow_right hm i.isLt)
  choose u hu using hh
  have hbase (i : Fin (L+1)) : kOf (x (u i)) = c := by
    rw [hu]
    exact equal_base_powers hb hm _
  have hinj : Function.Injective u := by
    intro i j he
    have he' := (hu i).symm.trans ((congrArg x he).trans (hu j))
    have hpow := Nat.eq_of_mul_eq_mul_left hb he'
    exact Fin.ext (Nat.add_right_cancel (pow_right_injective₀ hm hM.ne' hpow))
  obtain ⟨i,hi,hi'⟩ := block_many (L:=L) (c:=c) ⟨u,hinj,hbase⟩
  refine ⟨c,hcp,⟨hc,?_⟩,i,hi,hi'⟩
  intro d hd hl
  have hdv : kOf (x i) ∣ c*d := by rw [hi]; exact dvd_mul_right _ _
  obtain ⟨j,_,hj⟩ := used (Nat.mul_pos hc hd) hdv ((Nat.mul_le_mul_left _ hl).trans hi')
  exact ⟨j,hj⟩

/-- The common factor c in a block can be turned into a multiple in any
residue class, with a bound on the additional multiplier independent of c. -/
lemma small_coeff {c M : ℕ} (hc : 0 < c) (hM : 0 < M) (h : Nat.Coprime c M)
    (r : ℕ) : ∃ d < M, c*d ≡ r [MOD M] := by
  let u := Nat.chineseRemainder h 0 r
  have hd := Nat.modEq_zero_iff_dvd.mp u.property.1
  obtain ⟨d,he⟩ := hd
  refine ⟨d,?_,by rw [← he]; exact u.property.2⟩
  have hlt : u.val < c*M := Nat.chineseRemainder_lt_mul h 0 r hc.ne' hM.ne'
  rw [he] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Any residue class contains arbitrarily large starting values for a
full block. The order of occurrence within the block is unrestricted. -/
theorem residue_blocks {M : ℕ} (hM : 0 < M) (r L N : ℕ) :
    ∃ b > N, b ≡ r [MOD M] ∧ Block b L := by
  obtain ⟨c,hc,⟨hc',h⟩,_⟩ := coprime_blocks (show 1 < 2*M by omega) (((N+2)*M)*L)
  have hcM : Nat.Coprime c M := hc.of_dvd_right (dvd_mul_left M 2)
  obtain ⟨u,hu,he⟩ := small_coeff hc' hM hcM r
  let d := u + (N+1)*M
  have hdn : N < d := by
    have := Nat.le_mul_of_pos_right (N+1) hM
    unfold d
    omega
  have hdl : d ≤ (N+2)*M := by
    change u + (N+1)*M ≤ (N+1+1)*M
    rw [Nat.succ_mul (N+1) M]
    omega
  have hb : N < c*d := lt_of_lt_of_le hdn (Nat.le_mul_of_pos_left _ hc')
  refine ⟨c*d,hb,?_,⟨by omega,?_⟩⟩
  · unfold d
    rw [mul_add,← mul_assoc,Nat.add_mul_modulus_modEq_iff]
    exact he
  · intro j hj hl
    rw [mul_assoc]
    exact h (d*j) (Nat.mul_pos (by omega) hj) (Nat.mul_le_mul hdl hl)

/-- Every tail contains a dilate of any prescribed initial interval, with
the dilation in any prescribed arithmetic progression. -/
theorem tail_blocks {M : ℕ} (hM : 0 < M) (r L N : ℕ) :
    ∃ b > N, b ≡ r [MOD M] ∧
      ∀ d : ℕ, 0 < d → d ≤ L → ∃ n > N, a n = b*d := by
  obtain ⟨b,hb,he,_,h⟩ := residue_blocks hM r L (max N ((range N).sup x))
  refine ⟨b,lt_of_le_of_lt (le_max_left _ _) hb,he,?_⟩
  intro d hd hl
  obtain ⟨i,hi⟩ := h d hd hl
  refine ⟨i+1,?_,(at_succ i).trans hi⟩
  have hu : (range N).sup x < x i := by
    rw [hi]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hb) (Nat.le_mul_of_pos_right b hd)
  have hn : N ≤ i := le_of_not_gt fun hlt => hu.not_ge (le_sup (f:=x) (mem_range.mpr hlt))
  omega

/-- A prescribed divisor has already occurred or is chosen immediately. -/
lemma prescribed_seen (i : ℕ) : ∃ j ≤ i+1, x j = kOf (x i) :=
  used (lt_trans Nat.zero_lt_one (base_gt (pos i))) (dvd_refl _)
    (Nat.le_of_dvd (pos (i+1)) (base_dvd i))

lemma base_avoids {t p : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hd : p ∣ t) : ¬ p ∣ kOf t := by
  intro h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hd⟩) (base_coprime ht)

lemma base_has {t p : ℕ} (hp : p.Prime) (h : p < gpf t) (hd : ¬ p ∣ t) :
    p ∣ kOf t := by
  have hfalse : ¬ ∀ q ∈ range (gpf t), Nat.Prime q → q ∣ t :=
    fun H => hd (H p (mem_range.mpr h) hp)
  rw [kOf,if_neg hfalse]
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr h,hp,hd⟩)

lemma base_decrease {t p : ℕ} (hp : p.Prime) (h : p < gpf t) (hd : ¬ p ∣ t) :
    gpf (kOf t) < gpf t := by
  have hfalse : ¬ ∀ q ∈ range (gpf t), Nat.Prime q → q ∣ t :=
    fun H => hd (H p (mem_range.mpr h) hp)
  rw [kOf,if_neg hfalse]
  have hpos : 0 < gpf t := hp.pos.trans h
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hpos Nat.one_pos)
  apply gpf_le
  intro q hq hh
  obtain ⟨s,hs,hqs⟩ := (hq.prime.dvd_finsetProd_iff id).mp hh
  have h₁ : q = s := (Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp hs).2.1).mp hqs
  have h₂ := mem_range.mp (mem_filter.mp hs).1
  omega

def Pattern (r t : ℕ) : Prop :=
  ¬ 2 ∣ t ∧ ¬ r ∣ t ∧ ∀ q : ℕ, q.Prime → q < r → q ≠ 2 → q ∣ t

/-- An odd term divisible by each odd prime below r, but not by r. -/
lemma pattern_exists {r : ℕ} (hr : r.Prime) : ∃ i, Pattern r (x i) := by
  let S := (range r).filter (fun q => Nat.Prime q ∧ q ≠ 2)
  let D := S.prod id
  have hd : 0 < D := prod_pos fun q hq => (mem_filter.mp hq).2.1.pos
  obtain ⟨c,hc,⟨_,hu⟩,_⟩ := coprime_blocks (show 1 < 2*r by have := hr.two_le; omega) D
  obtain ⟨i,hi⟩ := hu D hd le_rfl
  have hn {p : ℕ} (hp : p.Prime) (h : p ∣ 2*r) (he : p ∉ S) : ¬ p ∣ c*D := by
    intro hpc
    rcases hp.dvd_mul.mp hpc with hpc|hpc
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpc,h⟩) hc
    · obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpc
      exact he (((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2.1).mp hpq).symm ▸ hq)
  refine ⟨i,?_⟩
  rw [hi]
  refine ⟨hn Nat.prime_two (dvd_mul_right _ _) (by simp [S]),
    hn hr (dvd_mul_left _ _) (by simp [S]),?_⟩
  intro q hq hqr hqo
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (show q ∈ S from
    mem_filter.mpr ⟨mem_range.mpr hqr,hq,hqo⟩)) _

/-- Two applications of the prescription lower the largest prime factor,
without changing the pattern below the missing prime r. -/
lemma pattern_descend {t r p : ℕ} (ht : 0 < t) (hr : r.Prime)
    (hp : p.Prime) (hp2 : 2 < p) (hpr : p < r) (hs : Pattern r t)
    (hgt : r < gpf t) :
    Pattern r (kOf (kOf t)) ∧ gpf (kOf (kOf t)) < gpf t := by
  have hu := lt_trans Nat.zero_lt_one (base_gt ht)
  have hru := base_has hr hgt hs.2.1
  have hgu := le_gpf hr hu hru
  have hpu := base_avoids ht hp (hs.2.2 p hp hpr hp2.ne')
  have h2u := base_has Nat.prime_two (by omega : 2 < gpf t) hs.1
  refine ⟨⟨base_avoids hu Nat.prime_two h2u,base_avoids hu hr hru,?_⟩,
    lt_trans (base_decrease hp (lt_of_lt_of_le hpr hgu) hpu)
      (base_decrease hr hgt hs.2.1)⟩
  intro q hq hl hn
  exact base_has hq (hl.trans_le hgu) (base_avoids ht hq (hs.2.2 q hq hl hn))

/-- For a large prime p some term at least p prescribes exactly two. -/
theorem prescribed_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ i, p ≤ x i ∧ kOf (x i) = 2 := by
  classical
  obtain ⟨r,hpr,hr⟩ := Nat.exists_infinite_primes (p+1)
  have hh : ∃ g, ∃ i, Pattern r (x i) ∧ gpf (x i) = g := by
    obtain ⟨i,hi⟩ := pattern_exists hr
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨i,hs,hi⟩ := Nat.find_spec hh
  have hg : gpf (x i) ≤ r := by
    by_contra! hgt
    obtain ⟨hs',hlt⟩ := pattern_descend (pos i) hr hp hp2 hpr hs hgt
    obtain ⟨j,_,hj⟩ := prescribed_seen i
    obtain ⟨k,_,hk⟩ := prescribed_seen j
    rw [hj] at hk
    have hm : Nat.find hh ≤ gpf (kOf (kOf (x i))) :=
      Nat.find_min' hh ⟨k,hk.symm ▸ hs',by rw [hk]⟩
    exact hlt.not_ge (hi.le.trans hm)
  have hd := hs.2.2 p hp hpr hp2.ne'
  have hg₂ := le_gpf hp (pos i) hd
  refine ⟨i,Nat.le_of_dvd (pos i) hd,unique_gap Nat.prime_two hs.1 (by omega) ?_⟩
  exact fun q hq hl hn => hs.2.2 q hq (hl.trans_le hg) hn

theorem two_recurs : Recurs 2 := by
  intro N
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes ((range N).sup x + 3)
  obtain ⟨i,hi,he⟩ := prescribed_two hp' (by omega)
  refine ⟨i,?_,he⟩
  by_contra! h
  have hl : x i ≤ (range N).sup x := le_sup (f:=x) (mem_range.mpr h)
  omega

/-- The entire permutation assertion of OEIS A364246. -/
theorem permutation :
    ((∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) :=
  permutation_iff.mpr ⟨2,two_recurs⟩

theorem every_prime_recurs (p : ℕ) (hp : p.Prime) : Recurs p :=
  propagate two_recurs hp

/-- A prescribed divisor contains no repeated prime factor. -/
lemma base_transport {t u v : ℕ} (ht : 0 < t) (hd : kOf t ∣ u)
    (h : ∀ r : ℕ, r.Prime → r ∣ u → r ∣ v) : kOf t ∣ v := by
  unfold kOf at hd ⊢
  split_ifs at hd ⊢
  · exact h _ (Nat.sInf_mem (exists_missing ht)).1 hd
  · apply Finset.prod_primes_dvd
    · exact fun r hr => (mem_filter.mp hr).2.1.prime
    · intro r hr
      exact h r (mem_filter.mp hr).2.1 ((Finset.dvd_prod_of_mem id hr).trans hd)

lemma proper_divisor_seen {j m : ℕ} (hm : 0 < m) (hl : m < x j)
    (hd : ∀ r : ℕ, r.Prime → r ∣ x j → r ∣ m) : ∃ i < j, x i = m := by
  cases j with
  | zero => rw [first] at hl; omega
  | succ j =>
    obtain ⟨i,hi,h⟩ := greedy hm (base_transport (pos j) (base_dvd j) hd) hl
    exact ⟨i,Nat.lt_succ_of_le hi,h⟩

lemma twice_before_four {p j : ℕ} (hp : p.Prime) (hj : x j = 4*p) :
    ∃ i < j, x i = 2*p := by
  have hp0 := hp.pos
  refine proper_divisor_seen (by omega) (by omega) ?_
  intro r hr hd
  rw [hj,hr.dvd_mul] at hd
  rw [hr.dvd_mul]
  rcases hd with hd|hd
  · exact Or.inl (hr.dvd_of_dvd_pow (n:=2) (by simpa using hd))
  · exact Or.inr hd

lemma four_eq_twice {p : ℕ} (hp : p.Prime) : kOf (4*p) = kOf (2*p) := by
  have hp0 := hp.pos
  apply base_rad (by omega) (by omega)
  intro r hr
  rw [hr.dvd_mul,hr.dvd_mul]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun h => hr.dvd_of_dvd_pow (n:=2) (by simpa using h),
    fun h => h.trans (by decide : 2 ∣ 4)⟩

lemma second_multiple {i j b : ℕ} (hij : i < j)
    (hi : kOf (x i) = b) (hj : kOf (x j) = b) :
    ∃ u ≤ j+1, x u = 2*b := by
  have hb : 0 < b := by rw [← hi]; exact lt_trans Nat.zero_lt_one (base_gt (pos i))
  have hu (z : ℕ) (hz : kOf (x z) = b) (hlt : x (z+1) < 2*b) : x (z+1) = b := by
    have hd := base_dvd z
    rw [hz] at hd
    obtain ⟨d,hd⟩ := hd
    have hpos := pos (z+1)
    rw [hd] at hlt hpos
    have hu : d < 2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm b 2]; exact hlt : b*d < b*2)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · simp at hpos
    · simpa using hd
  by_cases h : 2*b ≤ x (j+1)
  · exact used (by omega) (by rw [hj]; exact dvd_mul_left _ _) h
  by_cases h' : 2*b ≤ x (i+1)
  · obtain ⟨u,hu',he⟩ := used (by omega) (by rw [hi]; exact dvd_mul_left _ _) h'
    exact ⟨u,by omega,he⟩
  have he := inj ((hu i hi (by omega)).trans (hu j hj (by omega)).symm)
  omega

lemma after_primorial {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hg : gpf t < p)
    (hd : ∀ r : ℕ, r.Prime → r < p → r ∣ t) : kOf t = p := by
  have he : ∀ r ∈ range (gpf t), Nat.Prime r → r ∣ t :=
    fun r hr hr' => hd r hr' ((mem_range.mp hr).trans hg)
  rw [kOf,if_pos he]
  have hu := Nat.sInf_mem (exists_missing ht)
  refine le_antisymm (Nat.sInf_le ⟨hp,fun h => hg.not_ge (le_gpf hp ht h)⟩) ?_
  exact le_of_not_gt fun h => hu.2 (hd _ hu.1 h)

lemma closes_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    kOf (2*kOf (2*p)) = p := by
  have hg : gpf (2*p) = p := by
    apply le_antisymm _ (le_gpf hp (by omega) (dvd_mul_left _ _))
    refine gpf_le fun r hr hd => ?_
    rcases hr.dvd_mul.mp hd with hd|hd
    · exact le_trans (Nat.le_of_dvd (by decide : 0 < 2) hd) (by omega)
    · exact Nat.le_of_dvd hp.pos hd
  have hn : ¬ 3 ∣ 2*p := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with he|he
    · exact (by decide : ¬ 3 ∣ 2) he
    · exact h3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp he)
  have hl := base_decrease Nat.prime_three (show 3 < gpf (2*p) by omega) hn
  have hb := lt_trans Nat.zero_lt_one (base_gt (show 0 < 2*p by omega))
  apply after_primorial hp (by omega)
  · suffices gpf (2*kOf (2*p)) ≤ p-1 by omega
    refine gpf_le fun r hr hd => ?_
    rcases hr.dvd_mul.mp hd with hd|hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · have := le_gpf hr hb hd
      omega
  · intro r hr hlt
    by_cases he : r = 2
    · rw [he]; exact dvd_mul_right _ _
    refine dvd_mul_of_dvd_right (base_has hr (by omega : r < gpf (2*p)) ?_) _
    intro hd
    rcases hr.dvd_mul.mp hd with hd|hd
    · exact he ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)

theorem prime_by_four {p j : ℕ} (hp : p.Prime) (h3 : 3 < p) (hj : x j = 4*p) :
    ∃ u ≤ j+2, x u = p := by
  obtain ⟨i,hij,hi⟩ := twice_before_four hp hj
  obtain ⟨v,hv,he⟩ := second_multiple (b:=kOf (2*p)) hij (by rw [hi])
    (by rw [hj,four_eq_twice hp])
  obtain ⟨u,hu,hu'⟩ := prescribed_seen v
  rw [he,closes_prime hp h3] at hu'
  exact ⟨u,by omega,hu'⟩

/-- All primes below the cutoff occur in the factorization. -/
def Filled (p t : ℕ) : Prop := ∀ q : ℕ, q.Prime → q < p → q ∣ t

/-- The two complementary patterns with first change at p. -/
def Mark (p t : ℕ) : Prop :=
  (Filled p t ∧ ¬ p ∣ t) ∨ (p ∣ t ∧ ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ t)

lemma mark_step {t p : ℕ} (ht : 0 < t) (hp : p.Prime) (h2 : 2 < p) (h : Mark p t) :
    kOf t = p ∨ (Mark p (kOf t) ∧ gpf (kOf t) < gpf t) := by
  rcases h with ⟨hl,hd⟩|⟨hd,hl⟩
  · by_cases hg : p < gpf t
    · right
      refine ⟨Or.inr ⟨base_has hp hg hd,?_⟩,base_decrease hp hg hd⟩
      exact fun q hq hqp => base_avoids ht hq (hl q hq hqp)
    · left
      have hlt : gpf t < p := by
        suffices gpf t ≤ p-1 by omega
        refine gpf_le fun q hq hqt => ?_
        have := le_gpf hq ht hqt
        have hne : q ≠ p := fun he => hd (he ▸ hqt)
        omega
      exact after_primorial hp ht hlt hl
  · have hg := le_gpf hp ht hd
    right
    refine ⟨Or.inl ⟨?_,base_avoids ht hp hd⟩,
      base_decrease Nat.prime_two (h2.trans_le hg) (hl 2 Nat.prime_two h2)⟩
    exact fun q hq hqp => base_has hq (hqp.trans_le hg) (hl q hq hqp)

/-- A mark cannot disappear from the end of a prefix while the designated
prime is still absent. Minimize the greatest prime factor inside the prefix. -/
theorem mark_before_end {p j : ℕ} (hp : p.Prime) (h2 : 2 < p) (hn : ¬ Mark p (x j))
    (h : ∃ i ≤ j, Mark p (x i)) : ∃ i ≤ j, x i = p := by
  classical
  have hh : ∃ g, ∃ i ≤ j, Mark p (x i) ∧ gpf (x i) = g := by
    obtain ⟨i,hi,he⟩ := h
    exact ⟨_,i,hi,he,rfl⟩
  obtain ⟨i,hi,he,hg⟩ := Nat.find_spec hh
  have hij : i < j := lt_of_le_of_ne hi (fun h => hn (h ▸ he))
  obtain ⟨u,hu,hu'⟩ := prescribed_seen i
  have huj : u ≤ j := by omega
  rcases mark_step (pos i) hp h2 he with h|⟨hm,hl⟩
  · exact ⟨u,huj,hu'.trans h⟩
  · have hb : Nat.find hh ≤ gpf (kOf (x i)) :=
      Nat.find_min' hh ⟨u,huj,hu'.symm ▸ hm,by rw [hu']⟩
    exact (hl.not_ge (hg.le.trans hb)).elim

lemma other_prime_not_marked {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 2 < p) (hq' : 2 < q) (hne : p ≠ q) : ¬ Mark p q := by
  rintro (⟨h,_⟩|⟨h,_⟩)
  · exact hq'.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (h 2 Nat.prime_two hp'))
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

lemma first_missing {t : ℕ} (ht : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ Filled p t ∧ ¬ p ∣ t ∧ p ∣ kOf t := by
  let p := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ t}
  have hp : p.Prime ∧ ¬ p ∣ t := Nat.sInf_mem (exists_missing ht)
  have hmin {q : ℕ} (hq : q.Prime) (h : ¬ q ∣ t) : p ≤ q :=
    Nat.sInf_le (s:={p : ℕ | p.Prime ∧ ¬ p ∣ t}) ⟨hq,h⟩
  have hl : Filled p t := fun q hq hqp => Classical.byContradiction fun hd => hqp.not_ge (hmin hq hd)
  refine ⟨p,hp.1,hl,hp.2,?_⟩
  by_cases he : ∀ r ∈ range (gpf t), Nat.Prime r → r ∣ t
  · rw [kOf,if_pos he]
  · push Not at he
    obtain ⟨r,hr,hr',hd⟩ := he
    exact base_has hp.1 (lt_of_le_of_lt (hmin hr' hd) (mem_range.mp hr)) hp.2

lemma before_prime {i p : ℕ} (hp : p.Prime) (hi : x i = p) :
    ∃ u < i, Filled p (x u) ∧ ¬ p ∣ x u := by
  cases i with
  | zero => rw [first] at hi; exact (hp.ne_one hi.symm).elim
  | succ i =>
    obtain ⟨q,hq,hl,hn,hd⟩ := first_missing (pos i)
    have he := hd.trans (base_dvd i)
    rw [hi] at he
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp he
    exact ⟨i,i.lt_succ_self,hl,hn⟩

lemma at_one : x 1 = 2 := by
  have h : kOf (x 0) = 2 := by
    apply after_primorial Nat.prime_two (pos _)
    · simp [gpf]
    · intro r hr hl
      exact (hl.not_ge hr.two_le).elim
  obtain ⟨i,hi,he⟩ := prescribed_seen 0
  rw [h] at he
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp at he
  · exact he

/-- A term meeting all the small prime constraints up to and including
p must come after one already meeting those strictly below p. -/
def NoSkip : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ j : ℕ, Filled p (x j) → p ∣ x j →
    ∃ i < j, Filled p (x i)

def Ordered : Prop :=
  ∀ i j : ℕ, (x i).Prime → (x j).Prime → x i < x j → i < j

theorem ordered_of_noSkip (H : NoSkip) : Ordered := by
  classical
  intro i j hp hq hlt
  rcases hp.two_le.eq_or_lt with h2|h2
  · have hi : i = 1 := inj (h2.symm.trans at_one.symm)
    have hj₀ : j ≠ 0 := by rintro rfl; rw [first] at hq; exact Nat.not_prime_one hq
    have hj₁ : j ≠ 1 := by rintro rfl; rw [at_one] at hlt; omega
    omega
  obtain ⟨v,hvj,hv,_⟩ := before_prime hq (rfl : x j = x j)
  have hx : ∃ t, Filled (x i) (x t) :=
    ⟨v,fun r hr hl => hv r hr (hl.trans hlt)⟩
  have hmin := Nat.find_spec hx
  have hn : ¬ x i ∣ x (Nat.find hx) := by
    intro hd
    obtain ⟨u,hu,he⟩ := H _ hp h2 _ hmin hd
    exact hu.not_ge (Nat.find_min' hx he)
  have hle : Nat.find hx ≤ v := Nat.find_min' hx (fun r hr hl => hv r hr (hl.trans hlt))
  obtain ⟨u,hu,he⟩ := mark_before_end hp h2
    (other_prime_not_marked hp hq h2 (h2.trans hlt) hlt.ne)
    ⟨Nat.find hx,hle.trans hvj.le,Or.inl ⟨hmin,hn⟩⟩
  have hui := inj he
  exact lt_of_le_of_ne (hui ▸ hu) fun h => hlt.ne (congrArg x h)

theorem noSkip_of_ordered (H : Ordered) : NoSkip := by
  intro p hp h2 j hj hd
  obtain ⟨i,hi⟩ := cover_all two_recurs p hp.pos
  by_cases hij : i ≤ j
  · obtain ⟨u,hu,h,_⟩ := before_prime hp hi
    exact ⟨u,hu.trans_le hij,h⟩
  obtain ⟨q,hq,hl,hn,_⟩ := first_missing (pos j)
  have hpq : p < q := by
    by_contra! hh
    rcases hh.eq_or_lt with rfl|hh
    · exact hn hd
    · exact hn (hj q hq hh)
  have hx : ¬ Mark q (x i) := by
    rw [hi]
    exact other_prime_not_marked hq hp (h2.trans hpq) h2 hpq.ne'
  obtain ⟨u,hu,he⟩ := mark_before_end hq (h2.trans hpq) hx
    ⟨j,by omega,Or.inl ⟨hl,hn⟩⟩
  have hoi := H i u (by rwa [hi]) (by rwa [he]) (by rwa [hi,he])
  omega

theorem order_iff_noSkip :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) ↔
      NoSkip := by
  constructor
  · intro h
    apply noSkip_of_ordered
    intro i j hi hj he
    have := h (i+1) (j+1) (by omega) (by omega) (by rwa [at_succ]) (by rwa [at_succ])
      (by rwa [at_succ,at_succ])
    omega
  · intro h i j hi hj hp hq he
    obtain _ | i := i
    · omega
    obtain _ | j := j
    · omega
    rw [at_succ] at hp hq
    rw [at_succ,at_succ] at he
    exact Nat.succ_lt_succ (ordered_of_noSkip h i j hp hq he)

def Jump (p j : ℕ) : Prop :=
  Filled p (x j) ∧ p ∣ x j ∧ ∀ i < j, ¬ Filled p (x i)

lemma jump_not_small {p j : ℕ} (hp : p.Prime) (h2 : 2 < p) (hj : Jump p j) :
    3 < p := by
  have hn : 1 < j := by
    by_contra! h
    have hd := Nat.le_of_dvd (pos j) hj.2.1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [first] at hd
      omega
    · rw [at_one] at hd
      omega
  by_contra! he
  apply hj.2.2 1 hn
  intro q hq hq'
  have h : q = 2 := by have := hq.two_le; omega
  rw [at_one,h]

lemma jump_before_four {p j : ℕ} (hp : p.Prime) (h2 : 2 < p) (hj : Jump p j) :
    ∀ i < j, x i ≠ 4*p := by
  intro i hi h
  obtain ⟨u,hu,he⟩ := prime_by_four hp (jump_not_small hp h2 hj) h
  obtain ⟨v,hv,hf,hn⟩ := before_prime hp he
  have hl : v < j := by
    have hne : v ≠ j := by rintro rfl; exact hn hj.2.1
    omega
  exact hj.2.2 v hl hf

lemma jump_factor {p i : ℕ} (hp : p.Prime) (hj : Jump p (i+1)) :
    p ∣ kOf (x i) := by
  obtain ⟨m,hm⟩ := base_dvd i
  by_contra hn
  have hdm := hj.2.1
  rw [hm] at hdm
  obtain ⟨d,hd⟩ := (hp.dvd_mul.mp hdm).resolve_left hn
  let y := kOf (x i)*d
  have he : x (i+1) = p*y := by rw [hm,hd]; unfold y; ring
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => (pos (i+1)).ne' (by rw [he,h,mul_zero])
  have hlt : y < x (i+1) := by
    rw [he]
    exact lt_of_eq_of_lt (one_mul y).symm (Nat.mul_lt_mul_of_pos_right hp.one_lt hy)
  obtain ⟨k,hk,hk'⟩ := greedy hy (dvd_mul_right _ d) hlt
  apply hj.2.2 k (Nat.lt_succ_of_le hk)
  intro r hr hl
  rw [hk']
  have hrx := hj.1 r hr hl
  rw [he] at hrx
  exact (hr.dvd_mul.mp hrx).resolve_left fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)

lemma jump_source {p i : ℕ} (hp : p.Prime) (hj : Jump p (i+1)) :
    ¬ p ∣ x i ∧ p < gpf (x i) ∧ ∃ r : ℕ, r.Prime ∧ r < p ∧ r ∣ x i := by
  have hb := jump_factor hp hj
  have hn : ¬ p ∣ x i := fun h => base_avoids (pos i) hp h hb
  have hg : p < gpf (x i) := by
    by_contra! hl
    have hu := hj.2.2 i i.lt_succ_self
    unfold Filled at hu
    push Not at hu
    obtain ⟨r,hr,hlr,hnr⟩ := hu
    unfold kOf at hb
    split_ifs at hb with hh
    · have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.sInf_mem (exists_missing (pos i))).1).mp hb
      have hs : sInf {q : ℕ | Nat.Prime q ∧ ¬ q ∣ x i} ≤ r := Nat.sInf_le ⟨hr,hnr⟩
      exact hlr.not_ge (he.le.trans hs)
    · obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hb
      have he := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2.1).mp hpq
      have hlt := mem_range.mp (mem_filter.mp hq).1
      omega
  refine ⟨hn,hg,?_⟩
  cases i with
  | zero => simp [first,gpf] at hg
  | succ i =>
    obtain ⟨q,hq,hf,_,hd⟩ := first_missing (pos i)
    have hlt : q < p := by
      by_contra! hh
      exact hj.2.2 i (by omega) (fun r hr hl => hf r hr (hl.trans_le hh))
    exact ⟨q,hq,hlt,hd.trans (base_dvd i)⟩

/-- The product of the old prime factors less than the skipped prime. -/
def low (p t : ℕ) : ℕ := ((range p).filter (fun r => r.Prime ∧ r ∣ t)).prod id

lemma low_factor {r p t : ℕ} (hr : r.Prime) (hlt : r < p) (hd : r ∣ t) :
    r ∣ low p t := dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr hlt,hr,hd⟩)

lemma low_pos (p t : ℕ) : 0 < low p t := by
  unfold low
  exact prod_pos (fun r hr => (mem_filter.mp hr).2.1.pos)

lemma jump_exact {p i : ℕ} (hp : p.Prime) (hj : Jump p (i+1)) :
    x (i+1) = kOf (x i) * low p (x i) ∧ 1 < low p (x i) := by
  obtain ⟨_,hg,r,hr,hlt,hd⟩ := jump_source hp hj
  have hb := lt_trans Nat.zero_lt_one (base_gt (pos i))
  have hl := low_pos p (x i)
  refine ⟨?_,hr.one_lt.trans_le (Nat.le_of_dvd hl (low_factor hr hlt hd))⟩
  obtain ⟨m,hm⟩ := base_dvd i
  have hdm : low p (x i) ∣ m := by
    unfold low
    refine Finset.prod_primes_dvd _ (fun r hr => (mem_filter.mp hr).2.1.prime) ?_
    intro q hq
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hq
    have hqx := hj.1 q h₂ (mem_range.mp h₁)
    rw [hm] at hqx
    exact (h₂.dvd_mul.mp hqx).resolve_left (base_avoids (pos i) h₂ h₃)
  have hmp : 0 < m := Nat.pos_of_ne_zero (fun h => (pos (i+1)).ne' (by rw [hm,h,mul_zero]))
  rcases (Nat.le_of_dvd hmp hdm).eq_or_lt with he|he
  · rwa [he]
  have hlt' : kOf (x i) * low p (x i) < x (i+1) := by
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_left he hb
  obtain ⟨j,hj',he'⟩ := greedy (Nat.mul_pos hb hl) (dvd_mul_right _ _) hlt'
  exfalso
  apply hj.2.2 j (by omega)
  intro q hq hqp
  rw [he']
  by_cases hu : q ∣ x i
  · exact dvd_mul_of_dvd_right (low_factor hq hqp hu) _
  · exact dvd_mul_of_dvd_left (base_has hq (hqp.trans hg) hu) _

theorem jump_closed {p i : ℕ} (hp : p.Prime) (hj : Jump p (i+1)) :
    ∀ j ≤ i, ∃ k ≤ i, x k = kOf (x j) := by
  intro j hji
  rcases hji.eq_or_lt with rfl|hji
  · obtain ⟨he,hl⟩ := jump_exact hp hj
    have hb := lt_trans Nat.zero_lt_one (base_gt (pos j))
    exact greedy hb (dvd_refl _) (by rw [he]; exact lt_mul_of_one_lt_right hb hl)
  · obtain ⟨k,hk,he⟩ := prescribed_seen j
    exact ⟨k,hk.trans hji,he⟩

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
#print axioms Novel.bounded_support
#print axioms Novel.base_bounded
#print axioms Novel.growth
#print axioms Novel.blocks
#print axioms Novel.base_coprime
#print axioms Novel.base_rad
#print axioms Novel.equal_base_powers
#print axioms Novel.block_many
#print axioms Novel.coprime_blocks
#print axioms Novel.small_coeff
#print axioms Novel.residue_blocks
#print axioms Novel.tail_blocks
#print axioms Novel.prescribed_seen
#print axioms Novel.base_avoids
#print axioms Novel.base_has
#print axioms Novel.base_decrease
#print axioms Novel.pattern_exists
#print axioms Novel.pattern_descend
#print axioms Novel.prescribed_two
#print axioms Novel.two_recurs
#print axioms Novel.permutation
#print axioms Novel.every_prime_recurs
#print axioms Novel.base_transport
#print axioms Novel.proper_divisor_seen
#print axioms Novel.twice_before_four
#print axioms Novel.four_eq_twice
#print axioms Novel.second_multiple
#print axioms Novel.after_primorial
#print axioms Novel.closes_prime
#print axioms Novel.prime_by_four
#print axioms Novel.mark_step
#print axioms Novel.mark_before_end
#print axioms Novel.other_prime_not_marked
#print axioms Novel.first_missing
#print axioms Novel.before_prime
#print axioms Novel.at_one
#print axioms Novel.ordered_of_noSkip
#print axioms Novel.noSkip_of_ordered
#print axioms Novel.order_iff_noSkip
#print axioms Novel.jump_not_small
#print axioms Novel.jump_before_four
#print axioms Novel.jump_factor
#print axioms Novel.jump_source
#print axioms Novel.low_factor
#print axioms Novel.low_pos
#print axioms Novel.jump_exact
#print axioms Novel.jump_closed
