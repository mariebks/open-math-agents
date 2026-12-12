import Mathlib.Tactic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Associated

/-!
# A conjectured permutation of the positive integers (OEIS A251604)

Source: https://oeis.org/A251604
Credit: @jarrettbranch

A251604: *a(n) = n if n <= 3, otherwise the smallest number not occurring earlier having at least one common factor with a(n-2)+a(n-1), but none with a(n-1).* It begins `1, 2, 3, 5, 4, 9, 13, 6, 19, 10, …`. The comments: *Conjectured to be a permutation of the positive integers.*

Conventions:
* A common factor means `gcd > 1`; `l.dropLast.getLastD 0` is `a(n-2)`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`: the
  first 3 terms are `1, …, 3`, and afterwards `next l` is the `sInf` of the admissible numbers
  (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a251604

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0 + l.dropLast.getLastD 0) ∧ Nat.Coprime m (l.getLastD 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

end OMA.S_oeis_a251604

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a251604.R1.H1.lean (via LTS Wiki)
namespace OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604

theorem pre_length : ∀ n, (pre n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (pre n ++ [next (pre n)]).length = n + 1
    simp [ih]

theorem pre_zero : pre 0 = [] := rfl

theorem pre_one : pre 1 = [1] := by
  show pre 0 ++ [next (pre 0)] = [1]
  rw [pre_zero]
  simp [next]

theorem pre_two : pre 2 = [1, 2] := by
  show pre 1 ++ [next (pre 1)] = [1, 2]
  rw [pre_one]
  simp [next]

theorem pre_three : pre 3 = [1, 2, 3] := by
  show pre 2 ++ [next (pre 2)] = [1, 2, 3]
  rw [pre_two]
  simp [next]

theorem exists_adm (l : List ℕ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y) :
    ∃ m, 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (x + y) ∧ Nat.Coprime m x := by
  have hs1 : x + y ≠ 1 := by omega
  have hq : (x + y).minFac.Prime := Nat.minFac_prime hs1
  have hqs : (x + y).minFac ∣ x + y := Nat.minFac_dvd _
  have hqx : ¬ (x + y).minFac ∣ x := by
    intro h
    have hqy : (x + y).minFac ∣ y := (Nat.dvd_add_right h).mp hqs
    have hg : (x + y).minFac ∣ Nat.gcd x y := Nat.dvd_gcd h hqy
    rw [Nat.Coprime.gcd_eq_one hc] at hg
    exact hq.one_lt.ne' (Nat.dvd_one.mp hg)
  refine ⟨(x + y).minFac ^ (l.sum + 1), pow_pos hq.pos _, ?_, ?_, ?_⟩
  · intro hm
    have h1 : (x + y).minFac ^ (l.sum + 1) ≤ l.sum := List.le_sum_of_mem hm
    have h2 : l.sum + 1 < (x + y).minFac ^ (l.sum + 1) := Nat.lt_pow_self hq.one_lt
    exact (lt_irrefl _) (lt_of_le_of_lt h1 ((Nat.lt_succ_self _).trans h2))
  · have hqm : (x + y).minFac ∣ (x + y).minFac ^ (l.sum + 1) :=
      dvd_pow_self _ (Nat.succ_ne_zero _)
    have hpos : 0 < Nat.gcd ((x + y).minFac ^ (l.sum + 1)) (x + y) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hqm hqs))
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqx)

theorem next_mem (l : List ℕ) (hlen : 3 ≤ l.length) (hx : 0 < l.getLastD 0)
    (hy : 0 < l.dropLast.getLastD 0)
    (hc : Nat.Coprime (l.getLastD 0) (l.dropLast.getLastD 0)) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getLastD 0 + l.dropLast.getLastD 0) ∧
      Nat.Coprime (next l) (l.getLastD 0) := by
  have hne : ¬ l.length < 3 := by omega
  obtain ⟨m, hm⟩ := exists_adm l _ _ hx hy hc
  have hmem := Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ l ∧
    1 < Nat.gcd m (l.getLastD 0 + l.dropLast.getLastD 0) ∧ Nat.Coprime m (l.getLastD 0)})
    ⟨m, hm⟩
  rw [Set.mem_ofPred_eq] at hmem
  rw [next, if_neg hne]
  exact hmem

theorem pre_inv : ∀ n, 3 ≤ n → 0 < (pre n).getLastD 0 ∧ 0 < (pre n).dropLast.getLastD 0 ∧
    Nat.Coprime ((pre n).getLastD 0) ((pre n).dropLast.getLastD 0) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pre_three]
    refine ⟨by decide, by decide, ?_⟩
    show Nat.Coprime 3 2
    decide
  | succ n hn ih =>
    obtain ⟨hx, hy, hc⟩ := ih
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact hn
    obtain ⟨h1, _, _, h4⟩ := next_mem (pre n) hlen hx hy hc
    show 0 < (pre n ++ [next (pre n)]).getLastD 0 ∧
      0 < (pre n ++ [next (pre n)]).dropLast.getLastD 0 ∧
      Nat.Coprime ((pre n ++ [next (pre n)]).getLastD 0)
        ((pre n ++ [next (pre n)]).dropLast.getLastD 0)
    rw [List.getLastD_concat, List.dropLast_concat]
    exact ⟨h1, hx, h4⟩

end OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604 OMA.Sol_oeis_a251604_R1_H1


namespace Zum
open Finset Filter

lemma fresh : ∀ n, 0 < a n ∧ a n ∉ pre n := by
  show ∀ n, 0 < a n ∧ a n ∉ pre n
  intro n
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · show 0 < next (pre 0) ∧ next (pre 0) ∉ pre 0
      rw [pre_zero]
      simp [next]
    · show 0 < next (pre 1) ∧ next (pre 1) ∉ pre 1
      rw [pre_one]
      simp [next]
    · show 0 < next (pre 2) ∧ next (pre 2) ∉ pre 2
      rw [pre_two]
      simp [next]
  · obtain ⟨hx, hy, hc⟩ := pre_inv n h
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact h
    obtain ⟨h1, h2, _, _⟩ := next_mem (pre n) hlen hx hy hc
    exact ⟨h1, h2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a251604.R1.lean (via LTS Wiki)
theorem mem_pre : ∀ j i, i < j → a i ∈ pre j := by
  intro j
  induction j with
  | zero =>
    intro i hi
    omega
  | succ j ih =>
    intro i hi
    show a i ∈ pre j ++ [next (pre j)]
    rcases Nat.lt_or_ge i j with h | h
    · exact List.mem_append_left _ (ih i h)
    · have hij : i = j := by omega
      rw [hij]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)


lemma pos (n : ℕ) : 0 < a n := (fresh n).1

lemma occurs {j m : ℕ} : m ∈ pre j ↔ ∃ i < j, a i = m := by
  constructor
  · induction j with
    | zero => simp [pre]
    | succ j ih =>
      change m ∈ pre j ++ [a j] → _
      rw [List.mem_append, List.mem_singleton]
      rintro (h|rfl)
      · obtain ⟨i, hi, h⟩ := ih h
        exact ⟨i, hi.trans j.lt_succ_self, h⟩
      · exact ⟨j, j.lt_succ_self, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_pre _ _ hi

lemma inj : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact (fresh j).2 (hij ▸ mem_pre j i h)
  · exact (fresh i).2 (hij.symm ▸ mem_pre i j h)

lemma late (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i :=
  eventually_atTop.1 (inj.nat_tendsto_atTop.eventually (eventually_gt_atTop B))

noncomputable def pair (n : ℕ) := a (n+2) + a (n+1)
def drives (p n : ℕ) := p ∣ pair n ∧ p ∣ a (n+3)
def seen (d : ℕ) := ∃ i, a i = d
def repeats (p : ℕ) := ∀ N, ∃ n ≥ N, p ∣ pair n

lemma first : a 0 = 1 := by simp [a, next, pre_zero]

lemma pair_data (n : ℕ) :
    (pre (n+3)).getLastD 0 = a (n+2) ∧
      (pre (n+3)).dropLast.getLastD 0 = a (n+1) := by
  change (pre (n+2) ++ [a (n+2)]).getLastD 0 = _ ∧
      (pre (n+2) ++ [a (n+2)]).dropLast.getLastD 0 = _
  rw [List.getLastD_concat, List.dropLast_concat]
  exact ⟨rfl, List.getLastD_concat⟩

lemma coprime (n : ℕ) : (a (n+2)).Coprime (a (n+1)) := by
  have h := (pre_inv (n+3) (by omega)).2.2
  rwa [(pair_data n).1, (pair_data n).2] at h

lemma primes (n : ℕ) : ∃ p : ℕ, p.Prime ∧ drives p n := by
  obtain ⟨hx, hy, hc⟩ := pre_inv (n+3) (by omega)
  have h := (next_mem (pre (n+3)) (by rw [pre_length]; omega) hx hy hc).2.2.1
  rw [(pair_data n).1, (pair_data n).2] at h
  change 1 < Nat.gcd (a (n+3)) (pair n) at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.ne'
  exact ⟨p,hp,hd.trans (Nat.gcd_dvd_right ..),hd.trans (Nat.gcd_dvd_left ..)⟩

lemma pair_cop {p n : ℕ} (hp : p.Prime) (hd : p ∣ pair n) :
    p.Coprime (a (n+2)) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have h' : p ∣ a (n+1) := (Nat.dvd_add_right h).mp hd
  exact hp.ne_one (Nat.dvd_one.mp (show p ∣ 1 from (coprime n).gcd_eq_one ▸ Nat.dvd_gcd h h'))

lemma greedy {n p m : ℕ} (hp : p.Prime) (h : p ∣ pair n) (hm : 0 < m)
    (hd : p ∣ m) (hc : m.Coprime (a (n+2))) (hl : m < a (n+3)) :
    ∃ i < n+3, a i = m := by
  rw [← occurs]
  by_contra ha
  rw [a,next,if_neg (by rw [pre_length]; omega), (pair_data n).1, (pair_data n).2] at hl
  have hg : 1 < Nat.gcd m (pair n) :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd h))
  exact hl.not_ge (Nat.sInf_le ⟨hm,ha,hg,hc⟩)

lemma divisor_first {n p m : ℕ} (hp : p.Prime) (h : drives p n)
    (hd : p ∣ m) (hm : m ∣ a (n+3)) (hne : m ≠ a (n+3)) :
    ∃ i < n+3, a i = m :=
  greedy hp h.1 (Nat.pos_of_dvd_of_pos hm (pos _)) hd
    ((coprime (n+1)).of_dvd_left hm) ((Nat.le_of_dvd (pos _) hm).lt_of_ne hne)

lemma seen_prime {p n : ℕ} (hp : p.Prime) (h : drives p n) : seen p := by
  by_cases e : p = a (n+3)
  · exact ⟨_,e.symm⟩
  obtain ⟨i,_,hi⟩ := divisor_first hp h (dvd_refl _) h.2 e
  exact ⟨i,hi⟩

lemma hits {m : ℕ} (hm : 0 < m)
    (h : ∀ N, ∃ n ≥ N, (∃ p : ℕ, p.Prime ∧ p ∣ pair n ∧ p ∣ m) ∧
      m.Coprime (a (n+2))) : seen m := by
  obtain ⟨N,hN⟩ := late m
  obtain ⟨n,hn,⟨p,hp,hs,hd⟩,hc⟩ := h N
  obtain ⟨i,_,hi⟩ := greedy hp hs hm hd hc (hN (n+3) (by omega))
  exact ⟨i,hi⟩

lemma repeat_powers {p : ℕ} (hp : p.Prime) (h : repeats p) (j : ℕ) : seen (p^j) := by
  by_cases hz : j = 0
  · exact ⟨0,by rw [hz,pow_zero,first]⟩
  apply hits (pow_pos hp.pos j)
  intro N
  obtain ⟨n,hn,hs⟩ := h N
  exact ⟨n,hn,⟨p,hp,hs,dvd_pow_self p hz⟩,(pair_cop hp hs).pow_left j⟩

lemma repeat_iff {p : ℕ} (hp : p.Prime) : repeats p ↔ ∀ j : ℕ, seen (p ^ j) := by
  refine ⟨repeat_powers hp, ?_⟩
  intro h N
  let b := (pre (N+3)).sum
  obtain ⟨i,hi⟩ := h (b+1)
  have hi' : N+3 ≤ i := by
    by_contra! hlt
    have hm : a i ≤ b := List.le_sum_of_mem (mem_pre _ _ hlt)
    rw [hi] at hm
    have hpow : b+1 < p^(b+1) := Nat.lt_pow_self hp.one_lt
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at hi hi'
  obtain ⟨q,hq,hqs,hqa⟩ := primes n
  rw [hi] at hqa
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqa)
  exact ⟨n,by omega,this ▸ hqs⟩

/-- A prime may occur as a factor of terms without dividing the sums that produced them. -/
def frequent (q : ℕ) := ∀ N : ℕ, ∃ i ≥ N, q ∣ a i

/-- If q eventually divides no term, every late term is smaller than q times
every prime divisor of the preceding sum. -/
lemma ceiling {q : ℕ} (hq : q.Prime) (hf : ¬ frequent q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℕ, p.Prime → p ∣ pair n → a (n+3) < p*q := by
  unfold frequent at hf
  push Not at hf
  obtain ⟨N,hN⟩ := hf
  let B := (pre N).sum
  obtain ⟨M,hM⟩ := late (B * q^(B+1))
  refine ⟨N+M, fun n hn p hp hs => ?_⟩
  have hc := (pair_cop hp hs).mul_left (hq.coprime_iff_not_dvd.mpr (hN (n+2) (by omega)))
  have small (x : ℕ) (hx : q ∣ x) (hy : seen x) : x ≤ B := by
    obtain ⟨i,rfl⟩ := hy
    have hi : i < N := lt_of_not_ge fun hi => hN i hi hx
    exact List.le_sum_of_mem (mem_pre _ _ hi)
  by_cases h : p*q < a (n+3)
  · obtain ⟨i,_,hi⟩ := greedy hp hs (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q) hc h
    have hB : p*q ≤ B := small _ (dvd_mul_left q p) ⟨i,hi⟩
    have ht : a (n+3) < p*(q^(B+1)) := by
      have hm : B < p*(q^(B+1)) := by
        have h1 : B+1 < q^(B+1) := Nat.lt_pow_self hq.one_lt
        exact (Nat.lt_succ_self _).trans (h1.trans_le (Nat.le_mul_of_pos_left _ hp.pos))
      by_contra! hbad
      have hc' := (pair_cop hp hs).mul_left
        ((hq.coprime_iff_not_dvd.mpr (hN (n+2) (by omega))).pow_left (B+1))
      have hit : seen (p*q^(B+1)) := by
        rcases hbad.eq_or_lt with he|hlt
        · exact ⟨n+3,he.symm⟩
        obtain ⟨j,_,hj⟩ := greedy hp hs (by have := hp.pos; have := hq.pos; positivity)
          (dvd_mul_right ..) hc' hlt
        exact ⟨j,hj⟩
      exact hm.not_ge (small _ (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) hit)
    have hlate := hM (n+3) (by omega)
    have hpb := (Nat.le_mul_of_pos_right p hq.pos).trans hB
    exact False.elim (by
      have ht' := ht.trans_le (Nat.mul_le_mul_right _ hpb)
      omega)
  · exact (le_of_not_gt h).lt_of_ne fun he => hN (n+3) (by omega) (by rw [he]; exact dvd_mul_left q p)


lemma tail_form {q : ℕ} (hq : q.Prime) (hf : ¬ frequent q) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p r : ℕ, p.Prime ∧ B < p ∧ drives p n ∧
      0 < r ∧ r < q ∧ a (n+3) = p*r := by
  obtain ⟨M,hM⟩ := ceiling hq hf
  obtain ⟨L,hL⟩ := late (B*q)
  refine ⟨M+L, fun n hn => ?_⟩
  obtain ⟨p,hp,h⟩ := primes n
  have hlt := hM n (by omega) p hp h.1
  have hgt := hL (n+3) (by omega)
  have hbp : B < p := lt_of_not_ge fun hpe =>
    (hgt.trans hlt).not_ge (Nat.mul_le_mul_right q hpe)
  obtain ⟨r,hr⟩ := h.2
  have hpos := pos (n+3)
  rw [hr] at hlt hpos
  exact ⟨p,r,hp,hbp,h,Nat.pos_of_mul_pos_left hpos,lt_of_not_ge
    (fun hqr => hlt.not_ge (Nat.mul_le_mul_left p hqr)),hr⟩

lemma frequent_initial {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r)
    (h : frequent r) : frequent q := by
  by_contra hf
  obtain ⟨N,hN⟩ := tail_form hq hf r
  obtain ⟨i,hi,hd⟩ := h (N+3)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at hi hd
  obtain ⟨p,k,hp,hp',_,hk,hk',he⟩ := hN n (by omega)
  rw [he] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    omega
  · have := Nat.le_of_dvd hk h
    omega

lemma repeat_all_frequent {p : ℕ} (hp : p.Prime) (h : repeats p)
    (q : ℕ) (hq : q.Prime) : frequent q := by
  by_contra hf
  obtain ⟨N,hN⟩ := ceiling hq hf
  obtain ⟨M,hM⟩ := late (p*q)
  obtain ⟨i,hi,hd⟩ := h (N+M)
  exact (hM (i+3) (by omega)).not_ge (hN i (by omega) p hp hd).le

lemma large_factor (B : ℕ) : ∃ n p : ℕ, B < p ∧ p.Prime ∧ p ∣ a n := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (B+1)
  by_cases hf : frequent q
  · obtain ⟨n,_,hn⟩ := hf 0
    exact ⟨n,q,by omega,hp,hn⟩
  obtain ⟨N,hN⟩ := tail_form hp hf B
  obtain ⟨p,r,hp,hpb,h,_⟩ := hN N le_rfl
  exact ⟨N+3,p,hpb,hp,h.2⟩


lemma even_frequent : frequent 2 := by
  by_contra hf
  refine hf (repeat_all_frequent Nat.prime_two ?_ 2 Nat.prime_two)
  unfold frequent at hf
  push Not at hf
  obtain ⟨M,hM⟩ := hf
  intro N
  have h1 := hM (N+M+1) (by omega)
  have h2 := hM (N+M+2) (by omega)
  exact ⟨N+M, by omega, by unfold pair; omega⟩

/-- Long tails always contain a multiple of 3 or a sum divisible by 2 or 3. -/
lemma exits {N : ℕ} (hodd : ∀ n ≥ N, ¬ 2 ∣ pair n)
    (hthree : ∀ n ≥ N, ¬ 3 ∣ pair n) :
    ∃ i ≥ N, 3 ∣ a i := by
  by_contra! h
  have fixed (i : ℕ) (hi : N+1 ≤ i) : a i % 3 = a (N+1) % 3 := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have he := hthree (i-1) (by omega)
      unfold pair at he
      rw [show i-1+2 = i+1 by omega, show i-1+1 = i by omega] at he
      have hx := h i (by omega)
      have hy := h (i+1) (by omega)
      omega
  obtain ⟨M,hM⟩ := late (2*(pre (N+1)).sum)
  obtain ⟨i,hi,he⟩ := even_frequent (M+N+3)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at hi he
  obtain ⟨d,hd⟩ := he
  obtain ⟨p,hp,hs,ha⟩ := primes n
  have hpd : p ∣ d := by
    rw [hd] at ha
    rcases hp.dvd_mul.mp ha with h2|hd'
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact (hodd n (by omega) (heq ▸ hs)).elim
    · exact hd'
  have hg := hM (n+3) (by omega)
  obtain ⟨j,hj,hj'⟩ := divisor_first hp ⟨hs,ha⟩ hpd
    (by rw [hd]; exact dvd_mul_left ..) (by omega)
  have hjN : N+1 ≤ j := by
    by_contra! hh
    have : a j ≤ (pre (N+1)).sum := List.le_sum_of_mem (mem_pre _ _ hh)
    omega
  have hs1 := fixed j hjN
  have hs2 := fixed (n+3) (by omega)
  have hne := h j (by omega)
  omega

lemma three_frequent : frequent 3 := by
  by_contra hf
  have hx : ¬ repeats 2 := fun h => hf (repeat_all_frequent Nat.prime_two h 3 Nat.prime_three)
  have hy : ¬ repeats 3 := fun h => hf (repeat_all_frequent Nat.prime_three h 3 Nat.prime_three)
  unfold repeats at hx hy
  unfold frequent at hf
  push Not at hx hy hf
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨Z,hZ⟩ := hf
  obtain ⟨i,hi,hd⟩ := exits (N := X+Y+Z)
    (fun n hn => hX n (by omega)) (fun n hn => hY n (by omega))
  exact hZ i (by omega) hd

end Zum
#print axioms Zum.fresh
#print axioms Zum.inj
#print axioms Zum.late
#print axioms Zum.coprime
#print axioms Zum.primes
#print axioms Zum.pair_cop
#print axioms Zum.greedy
#print axioms Zum.divisor_first
#print axioms Zum.seen_prime
#print axioms Zum.hits
#print axioms Zum.repeat_powers
#print axioms Zum.repeat_iff
#print axioms Zum.ceiling
#print axioms Zum.tail_form
#print axioms Zum.frequent_initial
#print axioms Zum.repeat_all_frequent
#print axioms Zum.large_factor
#print axioms Zum.even_frequent
#print axioms Zum.exits
#print axioms Zum.three_frequent
