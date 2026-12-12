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
