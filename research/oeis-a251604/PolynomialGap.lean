import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Max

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

namespace Zum
open Finset

def survivors (s : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (Icc 1 t).filter fun k => ∀ p ∈ s, ¬p ∣ k
def weight (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - 1 / (p:ℚ))

lemma survivor_mem {s : Finset ℕ} {t k : ℕ} :
    k ∈ survivors s t ↔ (1 ≤ k ∧ k ≤ t) ∧ ∀ p ∈ s, ¬p ∣ k := by
  simp [survivors]

lemma survivor_split {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, Nat.Prime q) (t : ℕ) :
    (survivors (insert p s) t).card + (survivors s (t / p)).card =
      (survivors s t).card := by
  have hnew : survivors (insert p s) t =
      (survivors s t).filter (fun k => ¬p ∣ k) := by
    ext k
    simp [survivors, and_assoc, and_left_comm, and_comm]
  have hmult : (survivors s (t / p)).card =
      ((survivors s t).filter (fun k => p ∣ k)).card := by
    refine card_bij (fun k _ => k*p) ?_ ?_ ?_
    · intro k hk
      obtain ⟨⟨hk,ht⟩,hn⟩ := survivor_mem.mp hk
      refine mem_filter.mpr ⟨survivor_mem.mpr ⟨⟨Nat.mul_pos hk hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp ht⟩, ?_⟩, dvd_mul_left ..⟩
      intro q hq h
      rcases (hs q hq).dvd_mul.mp h with h|h
      · exact hn q hq h
      · exact hps (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h) ▸ hq)
    · exact fun _ _ _ _ h => mul_right_cancel₀ hp.ne_zero h
    · intro b hb
      obtain ⟨h,⟨k,rfl⟩⟩ := mem_filter.mp hb
      obtain ⟨⟨hk,ht⟩,hn⟩ := survivor_mem.mp h
      refine ⟨k, survivor_mem.mpr ⟨⟨Nat.pos_of_mul_pos_left hk,
        (Nat.le_div_iff_mul_le hp.pos).mpr ((mul_comm ..).trans_le ht)⟩,
        fun q hq hd => hn q hq (dvd_mul_of_dvd_right hd _)⟩,mul_comm ..⟩
  rw [hnew, hmult, add_comm, card_filter_add_card_filter_not]

lemma weight_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    0 ≤ weight s ∧ weight s ≤ 1 := by
  have h1 (p : ℕ) (h : p ∈ s) : 0 ≤ 1 - 1 / (p:ℚ) := by
    have hp : (1:ℚ) ≤ p := by exact_mod_cast (hs p h).one_lt.le
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by linarith))
  exact ⟨Finset.prod_nonneg h1, Finset.prod_le_one h1
    (fun _ _ => sub_le_self _ (by positivity))⟩

lemma weight_lower {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    1 ≤ ((s.card:ℚ)+1) * weight s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | insert p s hm ih =>
    have hn : p ∉ s := fun h => lt_irrefl _ (hm _ h)
    have hp := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hsub : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨(hs' q hq).two_le,hm q hq⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hb : (s.card:ℚ)+2 ≤ p := by
      have := hp.two_le
      exact_mod_cast (show s.card + 2 ≤ p by omega)
    have hp' : (0:ℚ)<p := by have := hp.pos; positivity
    have hf : (s.card:ℚ)+1 ≤ (s.card+1+1:ℚ) * (1-1/p) := by
      field_simp
      linarith
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one,
      show weight (insert p s) = (1-1/p : ℚ)*weight s from Finset.prod_insert hn, ← mul_assoc]
    exact (ih hs').trans (mul_le_mul_of_nonneg_right hf (weight_bounds hs').1)

lemma sieve_error {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) (t : ℕ) :
    |((survivors s t).card:ℚ) - t*weight s| ≤ (2:ℚ)^s.card - 1 := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [survivors, weight]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨h0,h1⟩ := weight_bounds hs'
    have hp' : (0:ℚ)<p := by have := hp.pos; positivity
    have hb : (↑(t/p:ℕ):ℚ) ≤ t/(p:ℚ) := by
      rw [le_div_iff₀ hp']
      exact_mod_cast Nat.div_mul_le_self t p
    have hu : t/(p:ℚ) ≤ ↑(t/p:ℕ)+1 := by
      rw [div_le_iff₀ hp']
      have hh : t ≤ (t/p+1)*p := by
        rw [add_mul,one_mul,mul_comm (t/p)]
        have := Nat.div_add_mod t p
        have := Nat.mod_lt t hp.pos
        omega
      exact_mod_cast hh
    have hcard : ((survivors (insert p s) t).card:ℚ) + (survivors s (t / p)).card =
        (survivors s t).card := by exact_mod_cast survivor_split hp hn hs' t
    have hr : |(t/(p:ℚ) - ↑(t/p:ℕ))*weight s| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb) h0)]
      exact (mul_le_mul_of_nonneg_right (by linarith : t/(p:ℚ) - ↑(t/p:ℕ) ≤ 1) h0).trans
        (by simpa using h1)
    have hw : weight (insert p s) = (1-1/p : ℚ)*weight s := Finset.prod_insert hn
    rw [hw,card_insert_of_notMem hn,pow_succ,abs_le]
    have ht := abs_le.mp (ih hs' t)
    have hd := abs_le.mp (ih hs' (t/p))
    have hrem := abs_le.mp hr
    simp only [div_eq_mul_inv] at hrem ⊢
    constructor <;> linarith only [hcard, ht.1, ht.2, hd.1, hd.2, hrem.1, hrem.2]

lemma sieve {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) (t : ℕ) :
    t ≤ ((survivors s t).card + 2^s.card) * (s.card+1) := by
  have h : (t:ℚ) * weight s ≤ (survivors s t).card + (2:ℚ)^s.card := by
    linarith [(abs_le.mp (sieve_error hs t)).1]
  have ht := mul_le_mul_of_nonneg_left (weight_lower hs) (Nat.cast_nonneg (α:=ℚ) t)
  have hl := mul_le_mul_of_nonneg_right h (show 0 ≤ (s.card:ℚ)+1 by positivity)
  have : (t:ℚ) ≤ ((survivors s t).card+(2:ℚ)^s.card)*(s.card+1) := by linarith
  exact_mod_cast this

end Zum

namespace Zum
open Finset

lemma size_bound {s : Finset ℕ} {p N : ℕ} (hp : 0 < p) (hs : ∀ q ∈ s, Nat.Prime q)
    (hm : ∀ t ⊆ s, p * (∏ q ∈ t, q) ∈ pre N) : 2^s.card ≤ N := by
  let f (t : Finset ℕ) := p * ∏ q ∈ t, q
  have hi : Set.InjOn f ↑s.powerset := by
    intro t ht u hu heq
    have ht' := mem_powerset.mp ht
    have hu' := mem_powerset.mp hu
    have hprod : (∏ q ∈ t, q) = (∏ q ∈ u, q) := mul_left_cancel₀ hp.ne' heq
    have h := congrArg Nat.primeFactors hprod
    rwa [Nat.primeFactors_prod (fun q hq => hs q (ht' hq)),
      Nat.primeFactors_prod (fun q hq => hs q (hu' hq))] at h
  have sub : s.powerset.image f ⊆ (pre N).toFinset := by
    intro m h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (hm t (mem_powerset.mp ht))
  have h := (card_le_card sub).trans (List.toFinset_card_le _)
  rwa [card_image_of_injOn hi, card_powerset, pre_length] at h

lemma thin (n : ℕ) : 2^(a (n+3)).primeFactors.card ≤ 2*(n+4) := by
  obtain ⟨p,hp,h⟩ := primes n
  let s := (a (n+3)).primeFactors
  have hm : p ∈ s := hp.mem_primeFactors h.2 (pos _).ne'
  have hcard := size_bound (s:=s.erase p) (N:=n+4) hp.pos
    (fun q hq => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))
  rw [show (a (n+3)).primeFactors.card = (s.erase p).card + 1 by
    exact (card_erase_add_one hm).symm, pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  apply hcard
  intro t ht
  have hp' : p ∉ t := fun he => notMem_erase _ _ (ht he)
  have hsub : insert p t ⊆ s := insert_subset hm fun _ hq => mem_of_mem_erase (ht hq)
  have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  rw [prod_insert hp'] at hd
  by_cases he : p * (∏ q ∈ t, q) = a (n+3)
  · rw [he]
    exact mem_pre _ _ (by omega)
  obtain ⟨i,hi,hi'⟩ := divisor_first hp h (dvd_mul_right p _) hd he
  exact occurs.mpr ⟨i,by omega,hi'⟩

lemma bound_from_pool {n N b L : ℕ} (hb : 0 < b) (hL : 2^(a (n+2)).primeFactors.card ≤ L)
    (h : ∀ k : ℕ, 0 < k → k.Coprime (a (n+2)) → b*k < a (n+3) → b*k ∈ pre N) :
    a (n+3) ≤ b * ((N+L)*((a (n+2)).primeFactors.card+1)+1) := by
  let s := (a (n+2)).primeFactors
  let t := (N+L)*(s.card+1)+1
  by_contra! ha
  have hsub : (survivors s t).image (b*·) ⊆ (pre N).toFinset := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hk,ht⟩,hs⟩ := survivor_mem.mp hk
    have hc : k.Coprime (a (n+2)) := Nat.coprime_of_dvd fun p hp hd hq =>
      hs p (hp.mem_primeFactors hq (pos _).ne') hd
    exact List.mem_toFinset.mpr (h k hk hc ((Nat.mul_le_mul_left _ ht).trans_lt ha))
  have hcard := (card_le_card hsub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ (mul_right_injective₀ hb.ne'), pre_length] at hcard
  have hest := (sieve (s:=s) (fun _ hq => Nat.prime_of_mem_primeFactors hq) t).trans
    (Nat.mul_le_mul_right (s.card+1) (Nat.add_le_add hcard hL))
  exact (Nat.not_succ_le_self _) hest

/-- A uniform bound on the ratio to every prime of the previous sum. -/
lemma multiplier_bound {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hd : p ∣ pair n) :
    a (n+3) ≤ p * ((3*(n+3))*((a (n+2)).primeFactors.card+1)+1) := by
  have h := thin (n-1)
  rw [show n-1+3=n+2 by omega, show n-1+4=n+3 by omega] at h
  rw [show 3*(n+3) = n+3+2*(n+3) by omega]
  apply bound_from_pool hp.pos h
  intro k hk hc hlt
  exact occurs.mpr (greedy hp hd (Nat.mul_pos hp.pos hk) (dvd_mul_right ..)
    ((pair_cop hp hd).mul_left hc) hlt)
end Zum

namespace Zum
open Finset

def cap (N : ℕ) := 6*(5*N*(Nat.log 2 (4*N)+1)+1)
def clear (N T : ℕ) := ∀ i, N ≤ i → i < T → ¬3 ∣ a i

lemma prior_three {i N T m : ℕ} (hi : i < T) (hc : clear N T) (hm : 3 ∣ m)
    (hs : m ∈ pre i) : m ∈ pre N := by
  obtain ⟨j,hj,rfl⟩ := occurs.mp hs
  exact mem_pre _ _ (lt_of_not_ge fun h => hc j h (hj.trans hi) hm)

/-- With 3 absent, all proper subsets of the auxiliary prime factors except
possibly one give distinct, earlier multiples of 3. -/
lemma thin_local {N T n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n+2) (ht : n+3 < T)
    (hc : clear N T) :
    2^(a (n+3)).primeFactors.card ≤ 4*N := by
  obtain ⟨p,hp,h⟩ := primes n
  let s := (a (n+3)).primeFactors
  have hm : p ∈ s := hp.mem_primeFactors h.2 (pos _).ne'
  by_cases hex : ∃ q ∈ s.erase p, 3 < q
  · obtain ⟨q,hq,hq3⟩ := hex
    let u := (s.erase p).erase q
    have small : 2^u.card ≤ N := by
      have lift : ∀ t ⊆ u, (3*p) * (∏ r ∈ t, r) ∈ pre N := by
        intro t hsub
        have heq : q ∉ t := fun hqt => notMem_erase _ _ (hsub hqt)
        have hep : p ∉ insert q t := by
          have hu : insert q t ⊆ s.erase p := insert_subset hq fun _ ha => mem_of_mem_erase (hsub ha)
          exact fun hpt => notMem_erase _ _ (hu hpt)
        have hd : insert p (insert q t) ⊆ s := insert_subset hm (insert_subset (mem_of_mem_erase hq)
          fun _ ha => mem_of_mem_erase (mem_of_mem_erase (hsub ha)))
        have hdd := (prod_dvd_prod_of_subset _ _ id hd).trans (Nat.prod_primeFactors_dvd _)
        rw [prod_insert hep, prod_insert heq] at hdd
        let b := ∏ r ∈ t, r
        have hle : p*(q*b) ≤ a (n+3) := Nat.le_of_dvd (pos _) hdd
        have hb : 0 < b := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors
          (mem_of_mem_erase (mem_of_mem_erase (hsub hr)))).pos
        have hlt : 3*p*b < a (n+3) := lt_of_lt_of_le (by
          rw [mul_comm 3 p, mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hq3 hb) hp.pos) hle
        have hbc : b.Coprime (a (n+2)) :=
          ((coprime (n+1)).of_dvd_left ((dvd_mul_left b q).trans ((dvd_mul_left _ p).trans hdd)))
        have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (hc _ hn (by omega))
        apply prior_three (i:=n+3) ht hc (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
        exact occurs.mpr (greedy hp h.1 (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hb)
          (dvd_mul_of_dvd_left (dvd_mul_left ..) _) ((hc3.mul_left (pair_cop hp h.1)).mul_left hbc) hlt)
      exact size_bound (Nat.mul_pos (by decide : 0 < 3) hp.pos)
        (fun _ hq => Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))) lift
    have he : (a (n+3)).primeFactors.card = u.card+1+1 := by
      rw [show u.card+1 = (s.erase p).card from card_erase_add_one hq]
      exact (card_erase_add_one hm).symm
    rw [he, pow_succ, pow_succ]
    omega
  · have sub : s.erase p ⊆ {2} := by
      intro q hq
      have hq' : q ∈ (a (n+3)).primeFactors := mem_of_mem_erase hq
      have h3 : q ≠ 3 := fun e => hc _ (by omega) ht (by subst q; exact Nat.dvd_of_mem_primeFactors hq')
      have hu : q ≤ 3 := le_of_not_gt fun h => hex ⟨q,hq,h⟩
      have := (Nat.prime_of_mem_primeFactors hq').two_le
      exact mem_singleton.mpr (by omega)
    have hh := card_le_card sub
    rw [card_singleton] at hh
    have hu : (a (n+3)).primeFactors.card ≤ 2 := by
      rw [show (a (n+3)).primeFactors.card = (s.erase p).card + 1 from (card_erase_add_one hm).symm]
      omega
    have h2 : 2^(a (n+3)).primeFactors.card ≤ 2^2 := Nat.pow_le_pow_right (by decide) hu
    omega

lemma under_cap {N T n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) (ht : n+3 < T)
    (hc : clear N T) (he : 2 ∣ pair n) : a (n+3) ≤ cap N := by
  have hthin := thin_local (n:=n-1) hN (by omega) (by omega) hc
  rw [show n-1+3 = n+2 by omega] at hthin
  have hb : a (n+3) ≤ 6 * ((N+4*N)*((a (n+2)).primeFactors.card+1)+1) := by
    apply bound_from_pool (by decide) hthin
    intro k hk hcop hlt
    have hc2 := pair_cop Nat.prime_two he
    have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (hc (n+2) (by omega) (by omega))
    apply prior_three ht hc (dvd_mul_of_dvd_left (by decide) _)
    have h6 : Nat.Coprime 6 (a (n+2)) := hc2.mul_left hc3
    exact occurs.mpr (greedy Nat.prime_two he (by omega) (dvd_mul_of_dvd_left (by decide) _)
      (h6.mul_left hcop) hlt)
  unfold cap
  apply hb.trans
  rw [show N+4*N = 5*N by omega]
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hthin
  gcongr

lemma log_bound {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hd : p ∣ pair n) :
    a (n+3) ≤ p * ((3*(n+3))*(Nat.log 2 (2*(n+3))+1)+1) := by
  have h := thin (n-1)
  rw [show n-1+3 = n+2 by omega, show n-1+4 = n+3 by omega] at h
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  apply (multiplier_bound hp hn hd).trans
  gcongr

def quiet (N T : ℕ) := ∀ n, N ≤ n+1 → n+2 < T → ¬3 ∣ pair n
noncomputable def pool (N : ℕ) := (Icc 1 (cap N)) ∪ (range N).image (fun j => 2*a j)

lemma same_sign {N T : ℕ} (hN : 1 ≤ N) (hc : clear N T) (hq : quiet N T)
    (i : ℕ) (hi : N ≤ i) (ht : i < T) : a i % 3 = a N % 3 := by
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have he := hq (i-1) (by omega) (by omega)
    unfold pair at he
    rw [show i-1+2 = i+1 by omega, show i-1+1 = i by omega] at he
    have hx := hc i hi (by omega)
    have hy := hc (i+1) (by omega) ht
    have := ih (by omega)
    omega

lemma even_pool {N T i : ℕ} (hN : 1 ≤ N) (hc : clear N T) (hq : quiet N T)
    (hi : N+3 ≤ i) (ht : i < T) (he : 2 ∣ a i) : a i ∈ pool N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at hi ht he ⊢
  by_cases h2 : 2 ∣ pair n
  · exact mem_union_left _ (mem_Icc.mpr ⟨pos _,under_cap hN (by omega) ht hc h2⟩)
  obtain ⟨d,hd⟩ := he
  obtain ⟨p,hp,hs,ha⟩ := primes n
  have hpd : p ∣ d := by
    rw [hd] at ha
    rcases hp.dvd_mul.mp ha with h|h
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      exact (h2 (heq ▸ hs)).elim
    · exact h
  have hg := pos (n+3)
  obtain ⟨j,hj,hj'⟩ := divisor_first hp ⟨hs,ha⟩ hpd
    (by rw [hd]; exact dvd_mul_left ..) (by omega)
  have hjN : j < N := by
    by_contra! hbad
    have hs1 := same_sign hN hc hq j hbad (by omega)
    have hs2 := same_sign hN hc hq (n+3) (by omega) ht
    have hne := hc _ hbad (hj.trans ht)
    omega
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr hjN,by rw [hj',hd]⟩)

lemma triple {N T n : ℕ} (hN : 1 ≤ N) (hc : clear N T) (hq : quiet N T)
    (hn : N+2 ≤ n) (ht : n+3 < T) :
    ∃ i, n < i ∧ i ≤ n+3 ∧ a i ∈ pool N := by
  by_cases h1 : 2 ∣ a (n+1)
  · exact ⟨n+1,by omega,by omega,even_pool hN hc hq (by omega) (by omega) h1⟩
  by_cases h2 : 2 ∣ a (n+2)
  · exact ⟨n+2,by omega,by omega,even_pool hN hc hq (by omega) (by omega) h2⟩
  have he : 2 ∣ pair n := by unfold pair; omega
  exact ⟨n+3,by omega,le_rfl,mem_union_left _ (mem_Icc.mpr
    ⟨pos _,under_cap hN (by omega) ht hc he⟩)⟩

lemma short_quiet {N T : ℕ} (hN : 1 ≤ N) (hc : clear N T) (hq : quiet N T) :
    T ≤ N+5 + 3*(cap N+N) := by
  classical
  by_contra! h
  let M := cap N+N+1
  have hstep : ∀ k : ℕ, ∃ i : ℕ, k < M →
      N+2+3*k < i ∧ i ≤ N+2+3*k+3 ∧ a i ∈ pool N := by
    intro k
    by_cases hkm : k < M
    · obtain ⟨i,hi⟩ := triple (n:=N+2+3*k) hN hc hq (by omega) (by unfold M at hkm; omega)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hk => (hkm hk).elim⟩
  choose f hf using hstep
  have hcard : (range M).card ≤ (pool N).card := by
    apply card_le_card_of_injOn (fun k => a (f k))
    · exact fun k hk => (hf k (mem_range.mp hk)).2.2
    · intro i hi j hj heq
      have := inj (show a (f i) = a (f j) from heq)
      have hi' := hf i (mem_range.mp hi)
      have hj' := hf j (mem_range.mp hj)
      omega
  have hlim : (pool N).card ≤ cap N+N := by
    apply (card_union_le ..).trans
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.add_le_add_left (card_image_le.trans (card_range N).le) _
  rw [card_range] at hcard
  exact Nat.not_succ_le_self _ (hcard.trans hlim)

theorem short_interval (N : ℕ) (hN : 1 ≤ N) :
    ∃ i ≥ N, i ≤ N+5+3*(cap N+N) ∧ (3 ∣ a i ∨ 3 ∣ a i + a (i+1)) := by
  by_contra! h
  let T := N+5+3*(cap N+N)+1
  have hc : clear N T := by
    intro i hi ht
    exact (h i hi (by unfold T at ht; omega)).1
  have hq : quiet N T := by
    intro n hn ht
    unfold pair
    rw [add_comm]
    exact (h (n+1) hn (by unfold T at ht; omega)).2
  exact Nat.not_succ_le_self _ (short_quiet hN hc hq)


lemma cap_pos (N : ℕ) : 6 ≤ cap N := by unfold cap; omega

lemma local_step {N T n p : ℕ} (hN : 1 ≤ N) (hc : clear N T)
    (hn : N ≤ n) (ht : n+3 < T) (hp : p.Prime) (hd : p ∣ pair n) :
    a (n+3) ≤ cap N * p := by
  have hthin := thin_local (n:=n-1) hN (by omega) (by omega) hc
  rw [show n-1+3 = n+2 by omega] at hthin
  have hb : a (n+3) ≤ 3*p * ((N+4*N)*((a (n+2)).primeFactors.card+1)+1) := by
    apply bound_from_pool (Nat.mul_pos (by decide) hp.pos) hthin
    intro k hk hcop hlt
    have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (hc (n+2) (by omega) (by omega))
    apply prior_three ht hc (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
    exact occurs.mpr (greedy hp hd (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hk)
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _) ((hc3.mul_left (pair_cop hp hd)).mul_left hcop) hlt)
  unfold cap
  apply hb.trans
  rw [show N+4*N = 5*N by omega,mul_right_comm 3 p]
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hthin
  gcongr
  norm_num

lemma first_three (i : ℕ) (hi : i < 3) : a i ≤ 3 := by
  have h := mem_pre _ _ hi
  rw [pre_three] at h
  simp at h
  omega

lemma step_bound {N T n : ℕ} (hN : 3 ≤ N) (hc : clear N T) (ht : n+3 < T) :
    a (n+3) ≤ cap N * (a (n+2)+a (n+1)) := by
  obtain ⟨p,hp,hd,_⟩ := primes n
  have hm := Nat.le_of_dvd (show 0 < pair n from Nat.add_pos_left (pos _) _) hd
  change a (n+3) ≤ cap N * pair n
  apply le_trans _ (Nat.mul_le_mul_left _ hm)
  by_cases hn : N ≤ n
  · exact local_step (by omega) hc hn ht hp hd
  have hthin : 2^(a (n+2)).primeFactors.card ≤ 4*N := by
    by_cases h : 1 ≤ n
    · have he := thin (n-1)
      rw [show n-1+3 = n+2 by omega] at he
      omega
    · have he := mem_pre 3 (n+2) (by omega)
      rw [pre_three] at he
      simp at he
      have hpow : ∀ i : ℕ, i = 1 ∨ i = 2 ∨ i = 3 → 2^i.primeFactors.card ≤ 4 := by
        intro i h
        rcases h with rfl|rfl|rfl <;> norm_num [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      have := hpow _ he
      omega
  have hb : a (n+3) ≤ p * ((n+3+4*N)*((a (n+2)).primeFactors.card+1)+1) := by
    apply bound_from_pool hp.pos hthin
    intro k hk hcop hlt
    exact occurs.mpr (greedy hp hd (Nat.mul_pos hp.pos hk) (dvd_mul_right ..)
      ((pair_cop hp hd).mul_left hcop) hlt)
  apply hb.trans
  rw [mul_comm p]
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hthin
  have he : n+3+4*N ≤ 6*(5*N) := by omega
  unfold cap
  rw [mul_add 6 _ 1, ← mul_assoc 6 _ _]
  gcongr
  norm_num

noncomputable def outputs (T : ℕ) := (range T).image a
noncomputable def oldMultiples (N : ℕ) :=
  ((range N) ×ˢ (range (cap N+1))).image (fun z => a z.1 / 3 * z.2)
noncomputable def smallFollowers (N T : ℕ) := ((range T).filter fun i => a i ≤ 3*cap N)
noncomputable def rare (N T : ℕ) :=
  outputs (N+3) ∪ oldMultiples N ∪
    (smallFollowers N T).image (fun i => a (i-1)) ∪ {a (T-1)}
noncomputable def exceptions (N T : ℕ) := rare N T ∪ (rare N T).image (2*·)
def budget (N : ℕ) := 2*(N+3+N*(cap N+1)+3*cap N+1)

lemma budget_bound (N T : ℕ) : (exceptions N T).card ≤ budget N := by
  have hout : (outputs (N+3)).card ≤ N+3 := card_image_le.trans (card_range _).le
  have hold : (oldMultiples N).card ≤ N*(cap N+1) := by
    unfold oldMultiples
    apply card_image_le.trans
    rw [card_product,card_range,card_range]
  have hf : (smallFollowers N T).card ≤ 3*cap N := by
    have sub : (smallFollowers N T).image a ⊆ Icc 1 (3*cap N) := by
      intro m hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_Icc.mpr ⟨pos _, (mem_filter.mp hi).2⟩
    have hh := card_le_card sub
    rwa [card_image_of_injective _ inj,Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hr : (rare N T).card ≤ N+3+N*(cap N+1)+3*cap N+1 := by
    unfold rare
    exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hout hold))
        (card_image_le.trans hf))) (card_singleton _).le)
  unfold budget exceptions
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add hr (card_image_le.trans hr))

lemma not_rare {N T i : ℕ} (hN : 3 ≤ N) (ht : i < T) (hc : clear N T)
    (h : a i ∉ rare N T) :
    N+3 ≤ i ∧ ((a i).Prime ∨ ∃ j < i, (a j).Prime ∧ a i = 2*a j) := by
  have hi : N+3 ≤ i := by
    by_contra! hb
    exact h (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨i,mem_range.mpr hb,rfl⟩))))
  refine ⟨hi,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at h ht hi ⊢
  obtain ⟨p,hp,hd⟩ := primes n
  obtain ⟨r,hr⟩ := hd.2
  have hp0 := hp.pos
  have hr0 := Nat.pos_of_mul_pos_left (hr ▸ pos (n+3) : 0 < p*r)
  have hrC := local_step (by omega) hc (by omega : N ≤ n) ht hp hd.1
  rw [hr,mul_comm (cap N)] at hrC
  have hr' := Nat.le_of_mul_le_mul_left hrC hp0
  by_cases hle : r ≤ 2
  · rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · left
      rwa [hr,mul_one]
    obtain ⟨j,hj,hj'⟩ := divisor_first hp hd (dvd_refl _) hd.2 (by omega)
    exact Or.inr ⟨j,hj,by rwa [hj'],by rw [hj',hr,mul_comm]⟩
  have h3 : r ≠ 3 := by
    intro he
    apply hc (n+3) (by omega) ht
    rw [hr,he]
    exact dvd_mul_left ..
  have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (hc (n+2) (by omega) (by omega))
  have hh : p*3 < a (n+3) := hr.symm ▸ Nat.mul_lt_mul_of_pos_left (by omega : 3 < r) hp0
  obtain ⟨j,hj,hj'⟩ := greedy hp hd.1 (by omega) (dvd_mul_right ..)
    ((pair_cop hp hd.1).mul_left hc3) hh
  have hjN : j < N := lt_of_not_ge fun hjN => hc j hjN (hj.trans ht) (by rw [hj']; exact dvd_mul_left ..)
  apply False.elim
  apply h
  refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
  exact mem_image.mpr ⟨(j,r),mem_product.mpr ⟨mem_range.mpr hjN,mem_range.mpr (by simpa using hr')⟩,
    by simp [hj',hr]⟩


lemma square_cost {N T i : ℕ} (hN : 3 ≤ N) (ht : i < T) (hc : clear N T)
    (h : a i ∉ rare N T) (hp : (a i).Prime) :
    ∃ j < i, (i = j+1 ∨ i = j+2) ∧ (a i)^2 ≤ 2*cap N*a j := by
  have hi := (not_rare hN ht hc h).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [add_comm 3 n] at h ht hi hp ⊢
  have hnext : n+4 < T := by
    by_contra! he
    apply h
    exact mem_union_right _ (mem_singleton.mpr (congrArg a (by omega)))
  obtain ⟨p,hp',hs,hd⟩ := primes n
  rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd] at hs
  obtain ⟨k,hk⟩ := hs
  have hK : k ≠ 1 := by
    intro he
    rw [he,mul_one] at hk
    have hx := hc (n+1) (by omega) (by omega)
    have hy := hc (n+2) (by omega) (by omega)
    have hz := hc (n+3) (by omega) ht
    have hn : 3 ∣ pair (n+1) := by
      unfold pair at hk
      change 3 ∣ a (n+3) + a (n+2)
      rcases (show a (n+1) % 3 = 1 ∨ a (n+1) % 3 = 2 by omega) with h1|h1 <;>
        rcases (show a (n+2) % 3 = 1 ∨ a (n+2) % 3 = 2 by omega) with h2|h2 <;> omega
    have hsmall := local_step (by omega) hc (by omega : N ≤ n+1) hnext Nat.prime_three hn
    apply h
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨n+4,?_,rfl⟩))
    change a (n+4) ≤ cap N * 3 at hsmall
    exact mem_filter.mpr ⟨mem_range.mpr hnext, by omega⟩
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hK
  have hdq : q ∣ pair n := by rw [hk]; exact dvd_mul_of_dvd_right hqk _
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left
    (show 0 < a (n+3)*k by rw [← hk]; exact Nat.add_pos_left (pos _) _)
  have hb := (local_step (by omega) hc (by omega : N ≤ n) ht hq hdq).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hkpos hqk))
  have hsquare : (a (n+3))^2 ≤ cap N * pair n := by
    rw [hk, ← mul_assoc, mul_comm (cap N) (a _), mul_assoc, pow_two]
    exact Nat.mul_le_mul_left _ hb
  rcases le_total (a (n+1)) (a (n+2)) with hle|hle
  · exact ⟨n+2,by omega, Or.inl rfl,hsquare.trans (by unfold pair; nlinarith)⟩
  · exact ⟨n+1,by omega, Or.inr rfl,hsquare.trans (by unfold pair; nlinarith)⟩

def scale (N : ℕ) := 8*cap N
noncomputable def neighbors (i : ℕ) : Finset ℕ :=
  {a (i+1), a (i+2), 2*a (i+1), 2*a (i+2)}

lemma parent {N T i : ℕ} (hN : 3 ≤ N) (ht : i < T) (hc : clear N T)
    (h : a i ∉ exceptions N T) :
    ∃ j < i, a i ∈ neighbors j ∧ (a i)^2 ≤ scale N * a j := by
  have hx : a i ∉ rare N T := fun he => h (mem_union_left _ he)
  rcases (not_rare hN ht hc hx).2 with hp|⟨k,hki,hp,hik⟩
  · obtain ⟨j,hj,hpos,hb⟩ := square_cost hN ht hc hx hp
    refine ⟨j,hj,?_,hb.trans ?_⟩
    · rcases hpos with he|he <;> simp [neighbors,he]
    · unfold scale
      gcongr
      norm_num
  · have hk : a k ∉ rare N T := by
      intro he
      exact h (mem_union_right _ (mem_image.mpr ⟨a k,he,hik.symm⟩))
    obtain ⟨j,hj,hpos,hb⟩ := square_cost hN (hki.trans ht) hc hk hp
    refine ⟨j,hj.trans hki,?_,?_⟩
    · rcases hpos with he|he <;> simp [neighbors,hik,he]
    · rw [hik,mul_pow]
      unfold scale
      nlinarith only [hb]

noncomputable def high (T b : ℕ) := (range T).filter fun i => b < a i

lemma descend {N T u : ℕ} (hN : 3 ≤ N) (hc : clear N T) :
    (high T (scale N * u)).card ≤
      budget N + 4 * (high T (scale N * u^2)).card := by
  let X := high T (scale N*u^2)
  have sub : (high T (scale N*u)).image a ⊆ exceptions N T ∪ X.biUnion neighbors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases he : a i ∈ exceptions N T
    · exact mem_union_left _ he
    obtain ⟨hit,hv⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hr,hs⟩ := parent hN (mem_range.mp hit) hc he
    apply mem_union_right
    have hh : scale N * u^2 < a j := by
      by_contra! hsmall
      have hlu := hs.trans (Nat.mul_le_mul_left _ hsmall)
      exact (Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)).not_ge
        (hlu.trans_eq (by ring))
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr (hj.trans (mem_range.mp hit)),hh⟩,hr⟩
  have hb : (X.biUnion neighbors).card ≤ 4*X.card := by
    apply card_biUnion_le.trans
    rw [mul_comm]
    have hcard (i : ℕ) (hi : i ∈ X) : (neighbors i).card ≤ 4 := by
      unfold neighbors
      have h1 := card_insert_le (a (i+1)) ({a (i+2),2*a (i+1),2*a (i+2)} : Finset ℕ)
      have h2 := card_insert_le (a (i+2)) ({2*a (i+1),2*a (i+2)} : Finset ℕ)
      have h3 := card_insert_le (2*a (i+1)) ({2*a (i+2)} : Finset ℕ)
      simp only [card_singleton] at h3
      omega
    simpa using sum_le_sum hcard
  have h := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (budget_bound N T) hb))
  rwa [card_image_of_injective _ inj] at h


noncomputable def usedCost (N T i : ℕ) :=
  ((range i).filter fun j => a j ∈ exceptions N T).card

lemma cost_le (N T i : ℕ) : usedCost N T i ≤ budget N := by
  let s := (range i).filter fun j => a j ∈ exceptions N T
  have hs : s.image a ⊆ exceptions N T := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2
  have h := (card_le_card hs).trans (budget_bound N T)
  rw [card_image_of_injective _ inj] at h
  exact h

lemma cost_record {N T : ℕ} (hN : 3 ≤ N) (hc : clear N T) (i : ℕ) (hi : i ≤ T) :
    ∀ j < i, a j ≤ scale N * (2*cap N)^usedCost N T i := by
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    specialize ih (by omega)
    have hp := cap_pos N
    let R := scale N * (2*cap N)^usedCost N T i
    have hr : scale N ≤ R := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hm : usedCost N T i ≤ usedCost N T (i+1) :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have hlim : R ≤ scale N * (2*cap N)^usedCost N T (i+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm)
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|heq
    · exact (ih j hji).trans hlim
    subst j
    by_cases hl : i < 3
    · exact (first_three i hl).trans ((show 3 ≤ scale N by unfold scale; omega).trans
        (hr.trans hlim))
    by_cases he : a i ∈ exceptions N T
    · have heq : usedCost N T (i+1) = usedCost N T i + 1 := by
        unfold usedCost
        rw [range_add_one,filter_insert,if_pos he,card_insert_of_notMem]
        simp
      rw [heq,pow_succ,← mul_assoc]
      change a i ≤ R * (2*cap N)
      have hs := step_bound (n:=i-3) hN hc (by omega)
      rw [show i-3+3=i by omega] at hs
      have h1 : a (i-3+2) ≤ R := ih _ (by omega)
      have h2 : a (i-3+1) ≤ R := ih _ (by omega)
      exact hs.trans (by nlinarith)
    obtain ⟨k,hk,_,hle⟩ := parent hN (by omega : i < T) hc he
    apply le_trans _ hlim
    by_contra! hgt
    have hl' : a k ≤ R := ih k hk
    exact (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).not_ge
      (hle.trans (by rw [pow_two]; exact Nat.mul_le_mul hr hl'))

lemma max_bound {N T : ℕ} (hN : 3 ≤ N) (hc : clear N T) (i : ℕ) (hi : i < T) :
    a i ≤ scale N * (2*cap N)^budget N :=
  (cost_record hN hc T le_rfl i hi).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := cap_pos N; omega) (cost_le ..)))

lemma iterate_high {N T : ℕ} (hN : 3 ≤ N) (hc : clear N T) (d u : ℕ) :
    (high T (scale N*u)).card + budget N ≤
      4^d * ((high T (scale N*(u^(2^d)))).card + budget N) := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    have hstep := descend (u:=u) hN hc
    have hmid : (high T (scale N*u)).card + budget N ≤
        4*((high T (scale N*u^2)).card + budget N) := by omega
    apply hmid.trans
    have ht := Nat.mul_le_mul_left 4 (ih (u^2))
    rw [← pow_mul, ← pow_succ', ← mul_assoc 4, ← pow_succ'] at ht
    exact ht

/-- A polynomial bound on the length of an interval with no multiple of 3. -/
def horizon (N : ℕ) := scale N * (2*cap N) + (2*budget N)^2 * budget N

lemma polynomial_gap {N T : ℕ} (hN : 3 ≤ N) (hc : clear N T) : T ≤ horizon N := by
  let d := Nat.log 2 (budget N) + 1
  have hk : 0 < budget N := by unfold budget; omega
  have hpow : budget N ≤ 2^d :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (budget N)).le
  have hupper : 4^d ≤ (2*budget N)^2 := by
    have he : 4^d = (2^d)^2 := by rw [← pow_mul,mul_comm d, pow_mul]; rfl
    rw [he]
    exact Nat.pow_le_pow_left ((pow_succ' 2 (Nat.log 2 (budget N))).trans_le
      (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hk.ne'))) 2
  have hempty : high T (scale N*((2*cap N)^(2^d))) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact hl.not_ge ((max_bound hN hc i (mem_range.mp hi)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := cap_pos N; omega) hpow)))
  have hbig := iterate_high hN hc d (2*cap N)
  rw [hempty,card_empty,zero_add] at hbig
  have hhi := hbig.trans (Nat.mul_le_mul_right _ hupper)
  let b := scale N * (2*cap N)
  have hlo : ((range T).filter (fun i => ¬ b < a i)).card ≤ b := by
    have hsub : ((range T).filter (fun i => ¬ b < a i)).image a ⊆ Icc 1 b := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨pos _,le_of_not_gt (mem_filter.mp hj).2⟩
    have h := card_le_card hsub
    rwa [card_image_of_injective _ inj,Nat.card_Icc,Nat.add_sub_cancel] at h
  have he : (high T b).card + ((range T).filter (fun i => ¬ b < a i)).card = T :=
    (card_filter_add_card_filter_not (s:=range T) (fun i => b < a i)).trans (card_range _)
  change T ≤ b + (2*budget N)^2 * budget N
  change (high T b).card + budget N ≤ (2*budget N)^2 * budget N at hhi
  omega

theorem multiple_three_by (N : ℕ) (hN : 3 ≤ N) :
    ∃ i ≥ N, i ≤ horizon N ∧ 3 ∣ a i := by
  by_contra! h
  have hc : clear N (horizon N + 1) := fun i hi ht => h i hi (by omega)
  exact Nat.not_succ_le_self _ (polynomial_gap hN hc)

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
#print axioms Zum.survivor_split
#print axioms Zum.weight_lower
#print axioms Zum.sieve_error
#print axioms Zum.sieve
#print axioms Zum.size_bound
#print axioms Zum.thin
#print axioms Zum.bound_from_pool
#print axioms Zum.multiplier_bound

#print axioms Zum.thin_local
#print axioms Zum.under_cap
#print axioms Zum.log_bound
#print axioms Zum.same_sign
#print axioms Zum.even_pool
#print axioms Zum.triple
#print axioms Zum.short_quiet
#print axioms Zum.short_interval
#print axioms Zum.local_step
#print axioms Zum.step_bound
#print axioms Zum.budget_bound
#print axioms Zum.not_rare
#print axioms Zum.square_cost
#print axioms Zum.parent
#print axioms Zum.descend
#print axioms Zum.cost_le
#print axioms Zum.cost_record
#print axioms Zum.max_bound
#print axioms Zum.iterate_high
#print axioms Zum.polynomial_gap
#print axioms Zum.multiple_three_by
