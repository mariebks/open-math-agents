import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A351497 via the two largest values

Sequence statement by Sudharsan Rajendiran, https://oeis.org/A351497.
The history-free jump rule is due to @aukaukauk (notes 968470 and 970170).
The construction of the greedy solution through greedy_exists is adapted
from @pat198707's reduction in PR #191792, which in turn credits @aukaukauk.
Source: https://github.com/pat198707/open-math-agents/blob/ac690900b26f79ad16ac921dd4a3530920270f46/reductions/oeis-a351497.R1.lean

The two recurrence questions here are entirely about an ordered pair of
integers. They need no list of past terms. We also separate the divisibility
test on the smaller value from the coprimality test on the larger one.
-/

namespace OMA.S_oeis_a351497

/-- The largest of `c 0, ..., c (k-1)`. -/
def largest (c : ℕ → ℕ) (k : ℕ) : ℕ := (Finset.range k).sup c

/-- The second largest of `c 0, ..., c (k-1)` (for distinct terms). -/
def second (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  (((Finset.range k).image c).erase (largest c k)).sup id

/-- Initial terms 1, 2, 3, distinct positive terms, and the rule from the 4th term on. -/
def Valid (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ (∀ n, 0 < c n) ∧ Function.Injective c ∧
    ∀ k : ℕ, 3 ≤ k → 1 < Nat.gcd (c k) (second c k) ∧ Nat.Coprime (c k) (largest c k)

/-- No valid sequence is lexicographically smaller than `c`. -/
def LexLeast (c : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Valid d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i

end OMA.S_oeis_a351497

namespace OMA.R_oeis_a351497_R2

open OMA.S_oeis_a351497 Finset

lemma largest_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    largest c n = largest d n := by
  unfold largest
  exact Finset.sup_congr rfl (fun j hj => h j (Finset.mem_range.1 hj))

lemma second_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    second c n = second d n := by
  unfold second
  rw [largest_congr h, Finset.image_congr (fun j hj => h j (Finset.mem_range.1 hj))]

lemma largest_succ (c : ℕ → ℕ) (n : ℕ) : largest c (n + 1) = max (largest c n) (c n) := by
  unfold largest
  rw [Finset.range_add_one, Finset.sup_insert]
  exact max_comm _ _

lemma largest_mem (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    largest c n ∈ (Finset.range n).image c := by
  unfold largest
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0, Finset.mem_range.2 hn⟩ c
  rw [he]
  exact Finset.mem_image_of_mem c hj

lemma le_largest (c : ℕ → ℕ) {n j : ℕ} (hj : j < n) : c j ≤ largest c n := by
  unfold largest
  exact Finset.le_sup (f := c) (Finset.mem_range.2 hj)

lemma second_succ (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (hf : ∀ j < n, c j ≠ c n) :
    second c (n + 1) =
      if largest c n < c n then largest c n else max (second c n) (c n) := by
  have hx : c n ∉ (Finset.range n).image c := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun j hj => hf j hj
  have hL := largest_mem c n hn
  unfold second
  rw [largest_succ, Finset.range_add_one, Finset.image_insert]
  split_ifs with h
  · rw [max_eq_right h.le, Finset.erase_insert hx]
    unfold largest
    rw [Finset.sup_image]
    rfl
  · have hne : c n ≠ largest c n := by
      intro he
      exact hx (he ▸ hL)
    have hle : c n ≤ largest c n := by omega
    rw [max_eq_left hle, Finset.erase_insert_of_ne hne, Finset.sup_insert]
    exact max_comm _ _

lemma exists_greedy : ∃ c : ℕ → ℕ, ∀ n, c n = if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)} := by
  let G : ℕ → (ℕ → ℕ) → ℕ := fun n c => if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)}
  have hG : ∀ n (c d : ℕ → ℕ), (∀ j < n, c j = d j) → G n c = G n d := by
    intro n c d h
    simp only [G]
    split_ifs
    · rfl
    · congr 1
      ext y
      simp only [Set.mem_ofPred_eq, second_congr h, largest_congr h]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [← h j hj]; exact h2 j hj, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [h j hj]; exact h2 j hj, h3, h4⟩
  let F : (n : ℕ) → ((j : ℕ) → j < n → ℕ) → ℕ :=
    fun n f => G n (fun j => if h : j < n then f j h else 0)
  refine ⟨WellFounded.fix (wellFounded_lt (α := ℕ)) F, fun n => ?_⟩
  rw [WellFounded.fix_eq]
  exact hG n _ _ (fun j hj => by simp [hj])

lemma nonempty_choice (c : ℕ → ℕ) (n : ℕ) (h2 : 2 ≤ second c n)
    (hcop : Nat.Coprime (second c n) (largest c n)) :
    ∃ y, 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n) := by
  have hp : (second c n).minFac.Prime := Nat.minFac_prime (by omega)
  have hps : (second c n).minFac ∣ second c n := Nat.minFac_dvd _
  have hpL : ¬ (second c n).minFac ∣ largest c n := by
    intro h
    have h' := Nat.dvd_gcd hps h
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h'
    exact hp.one_lt.ne' h'
  refine ⟨(second c n).minFac ^ (largest c n + 1), pow_pos hp.pos _, ?_, ?_, ?_⟩
  · intro j hj he
    have h1 := le_largest c hj
    have h2 : largest c n + 1 < (second c n).minFac ^ (largest c n + 1) :=
      Nat.lt_pow_self hp.one_lt
    omega
  · have hd : (second c n).minFac ∣ Nat.gcd ((second c n).minFac ^ (largest c n + 1)) (second c n) :=
      Nat.dvd_gcd (dvd_pow_self _ (Nat.succ_ne_zero _)) hps
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
    have := hp.two_le
    omega
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpL)

theorem greedy_exists : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧
    second c 3 = 2 ∧ largest c 3 = 3 ∧ (∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y) := by
  obtain ⟨c, hc⟩ := exists_greedy
  have c0 : c 0 = 1 := by rw [hc]; rfl
  have c1 : c 1 = 2 := by rw [hc]; rfl
  have c2 : c 2 = 3 := by rw [hc]; rfl
  have hcn : ∀ n, 3 ≤ n → c n = sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧
      1 < Nat.gcd y (second c n) ∧ Nat.Coprime y (largest c n)} := by
    intro n hn
    rw [hc n, if_neg (by omega)]
  have hspec : ∀ n, 3 ≤ n → 2 ≤ second c n → Nat.Coprime (second c n) (largest c n) →
      0 < c n ∧ (∀ j < n, c j ≠ c n) ∧ 1 < Nat.gcd (c n) (second c n) ∧
        Nat.Coprime (c n) (largest c n) := by
    intro n hn h2 hcop
    have hne := nonempty_choice c n h2 hcop
    rw [hcn n hn]
    exact Nat.sInf_mem hne
  have key : ∀ n, 3 ≤ n → 2 ≤ second c n ∧ Nat.Coprime (second c n) (largest c n) ∧
      (∀ j k, j < k → k < n → c j ≠ c k) ∧ ∀ j < n, 0 < c j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have l0 : largest c 0 = 0 := by simp [largest]
      have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
      have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
      have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
      have s2 : second c 2 = 1 := by
        rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
          l1, c1]
        rfl
      have s3 : second c 3 = 2 := by
        rw [second_succ c 2 (by omega)
          (by intro j hj; interval_cases j <;> simp [c0, c1, c2]), l2, c2]
        rfl
      refine ⟨by rw [s3], by rw [s3, l3]; decide, ?_, ?_⟩
      · intro j k hjk hk
        interval_cases k <;> interval_cases j <;> simp [c0, c1, c2]
      · intro j hj
        interval_cases j <;> simp [c0, c1, c2]
    | succ n hn ih =>
      obtain ⟨hs2, hcop, hdist, hpos⟩ := ih
      obtain ⟨hp, hfresh, hg, hco⟩ := hspec n hn hs2 hcop
      have hL3 : 3 ≤ largest c n := by
        have := le_largest c (show 2 < n by omega)
        rw [c2] at this
        exact this
      have hcn2 : 2 ≤ c n := by
        have := Nat.gcd_le_left (second c n) hp
        omega
      rw [second_succ c n (by omega) hfresh, largest_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with h
        · omega
        · exact le_max_of_le_left hs2
      · split_ifs with h
        · rw [max_eq_right h.le]
          exact hco.symm
        · rw [max_eq_left (show c n ≤ largest c n by omega)]
          rcases le_total (second c n) (c n) with h' | h'
          · rw [max_eq_right h']
            exact hco
          · rw [max_eq_left h']
            exact hcop
      · intro j k hjk hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hdist j k hjk hk
        · subst hk
          exact hfresh j hjk
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hpos j hj
        · subst hj
          exact hp
  have hspec' : ∀ n, 3 ≤ n → 0 < c n ∧ (∀ j < n, c j ≠ c n) ∧
      1 < Nat.gcd (c n) (second c n) ∧ Nat.Coprime (c n) (largest c n) := by
    intro n hn
    obtain ⟨h2, hcop, -, -⟩ := key n hn
    exact hspec n hn h2 hcop
  have hpos : ∀ n, 0 < c n := by
    intro n
    exact (key (n + 3) (by omega)).2.2.2 n (by omega)
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key (b + 3) (by omega)).2.2.1 a b h (by omega) hab
    · exact (key (a + 3) (by omega)).2.2.1 b a h (by omega) hab.symm
  have hValid : Valid c := by
    refine ⟨c0, c1, c2, hpos, hinj, fun k hk => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := hspec' k hk
    exact ⟨h3, h4⟩
  have hLex : LexLeast c := by
    unfold LexLeast
    intro d hd hex
    obtain ⟨i, hagree, hlt⟩ := hex
    obtain ⟨d0, d1, d2, dpos, dinj, drule⟩ := hd
    by_cases hi : i < 3
    · interval_cases i
      · rw [d0, c0] at hlt; omega
      · rw [d1, c1] at hlt; omega
      · rw [d2, c2] at hlt; omega
    · have hmem : d i ∈ {y : ℕ | 0 < y ∧ (∀ j < i, c j ≠ y) ∧
          1 < Nat.gcd y (second c i) ∧ Nat.Coprime y (largest c i)} := by
        have hs : second d i = second c i := second_congr hagree
        have hl : largest d i = largest c i := largest_congr hagree
        obtain ⟨r1, r2⟩ := drule i (by omega)
        refine ⟨dpos i, fun j hj he => ?_, hs ▸ r1, hl ▸ r2⟩
        have := dinj ((hagree j hj).trans he)
        omega
      have := Nat.sInf_le hmem
      rw [← hcn i (by omega)] at this
      omega
  have l0 : largest c 0 = 0 := by simp [largest]
  have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
  have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
  have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
  have s2 : second c 2 = 1 := by
    rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
      l1, c1]
    rfl
  have s3 : second c 3 = 2 := by
    rw [second_succ c 2 (by omega) (by intro j hj; interval_cases j <;> simp [c0, c1, c2]),
      l2, c2]
    rfl
  refine ⟨c,hValid,hLex,s3,l3,?_⟩
  intro k hk y hy hf hg hcop
  rw [hcn k hk]
  exact Nat.sInf_le ⟨hy,hf,hg,hcop⟩

theorem previous {c : ℕ → ℕ} {i k : ℕ} (hi : i < k) :
    c i ≤ second c k ∨ c i = largest c k := by
  by_cases hh : c i = largest c k
  · exact Or.inr hh
  · apply Or.inl
    unfold second
    exact le_sup (f := id) (mem_erase.mpr ⟨hh,mem_image_of_mem c (mem_range.mpr hi)⟩)

theorem clock_bound {c : ℕ → ℕ} (h : Valid c) (k : ℕ) :
    k ≤ second c k + 1 := by
  have hs : (range k).image c ⊆ insert (largest c k) (Icc 1 (second c k)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases previous (c := c) (mem_range.mp hi) with he|he
    · exact mem_insert_of_mem (mem_Icc.mpr ⟨h.2.2.2.1 i,he⟩)
    · exact mem_insert.mpr (Or.inl he)
  have hb := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_image_of_injective _ h.2.2.2.2.1, card_range, Nat.card_Icc] at hb
  omega

theorem state_fixed {c : ℕ → ℕ} (h : Valid c) {k i : ℕ} (hk : 3 ≤ k)
    (hi : k ≤ i) (hs : second c k < largest c k)
    (hsmall : ∀ j, k ≤ j → j < i → c j ≤ second c k) :
    second c i = second c k ∧ largest c i = largest c k := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ i hi ih =>
    obtain ⟨h1,h2⟩ := ih fun j hj hj' => hsmall j hj (by omega)
    have hh := hsmall i hi (by omega)
    have hf : ∀ j < i, c j ≠ c i := fun j hj he => hj.ne (h.2.2.2.2.1 he)
    rw [second_succ c i (by omega) hf, largest_succ, h1, h2, if_neg (by omega)]
    omega

theorem first_jump {c : ℕ → ℕ} (h : Valid c) {k : ℕ} (hk : 3 ≤ k)
    (hs : second c k < largest c k) :
    ∃ i ≥ k, second c k < c i ∧
      ∀ t, k ≤ t → t ≤ i → second c t = second c k ∧ largest c t = largest c k := by
  have hex : ∃ i, k ≤ i ∧ second c k < c i := by
    by_contra! hno
    let t := k + second c k + 2
    have ht : k ≤ t := by unfold t; omega
    have hb := (state_fixed h hk ht hs (fun j hj _ => hno j hj)).1
    have hh := clock_bound h t
    unfold t at *
    omega
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,h1,h2,?_⟩
  intro t ht hti
  apply state_fixed h hk ht hs
  intro j hj hjt
  exact le_of_not_gt fun hh => (Nat.find_min hex (show j < Nat.find hex by omega)) ⟨hj,hh⟩


theorem at_jump {c : ℕ → ℕ} (h : Valid c)
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y)
    {i : ℕ} (hi : 3 ≤ i) (hl : 2 ≤ second c i)
    (hb : second c i < largest c i) (hc : second c i < c i) :
    (∀ y : ℕ, second c i < y → 1 < Nat.gcd y (second c i) →
        Nat.Coprime y (largest c i) → c i ≤ y) ∧
    second c (i+1) = min (largest c i) (c i) ∧
    largest c (i+1) = max (largest c i) (c i) ∧
    2 ≤ second c (i+1) ∧ second c (i+1) < largest c (i+1) := by
  have hf : ∀ j < i, c j ≠ c i := fun j hj he => hj.ne (h.2.2.2.2.1 he)
  have hne : c i ≠ largest c i := by
    intro he
    obtain ⟨j,hj,he'⟩ := mem_image.mp (largest_mem c i (by omega))
    exact hf j (mem_range.mp hj) (he'.trans he.symm)
  refine ⟨?_,?_⟩
  · intro y hy hg hco
    refine hmin i hi y (by omega) ?_ hg hco
    intro j hj he
    rcases previous (c := c) hj with hle|he'
    · omega
    · have hh : y = largest c i := he.symm.trans he'
      rw [hh] at hco
      have ht := hco.gcd_eq_one
      rw [Nat.gcd_self] at ht
      omega
  · rw [second_succ c i (by omega) hf, largest_succ]
    split_ifs <;> omega

/-- The exact changes in the two leading positions are the orbit of a rule
with no reference to the previously used values. -/
theorem jump_orbit {c : ℕ → ℕ} (h : Valid c)
    (hs0 : second c 3 = 2) (hm0 : largest c 3 = 3)
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y) :
    ∃ s M x t : ℕ → ℕ,
      (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) ∧
      (∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1)) := by
  have hex (k : ℕ) : ∃ i : ℕ, 3 ≤ k → second c k < largest c k →
      k ≤ i ∧ second c k < c i ∧ second c i = second c k ∧ largest c i = largest c k := by
    by_cases hk : 3 ≤ k ∧ second c k < largest c k
    · obtain ⟨i,hi,he,hf⟩ := first_jump h hk.1 hk.2
      exact ⟨i,fun _ _ => ⟨hi,he,hf i hi le_rfl⟩⟩
    · exact ⟨k,fun a b => (hk ⟨a,b⟩).elim⟩
  choose g hg using hex
  let t : ℕ → ℕ := Nat.rec (g 3) (fun _ i => g (i+1))
  have hzero : t 0 = g 3 := rfl
  have hnext (j : ℕ) : t (j+1) = g (t j + 1) := rfl
  have hbase := hg 3 le_rfl (by omega)
  have good (j : ℕ) : 3 ≤ t j ∧ 2 ≤ second c (t j) ∧ second c (t j) < largest c (t j) ∧
      second c (t j) < c (t j) := by
    induction j with
    | zero => rw [hzero]; omega
    | succ j ih =>
      have hu := at_jump h hmin ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      obtain ⟨h1,h2⟩ := hu.2.2.2
      have hj := hg (t j+1) (by omega) h2
      rw [hnext]
      omega
  refine ⟨fun j => second c (t j),fun j => largest c (t j),fun j => c (t j),t,
    ⟨?_,?_,?_⟩,?_⟩
  all_goals dsimp only
  · rw [hzero,hbase.2.2.1,hs0]
  · rw [hzero,hbase.2.2.2,hm0]
  · intro j
    obtain ⟨hi,hl,hb,hc⟩ := good j
    obtain ⟨hopt,hs,hm,_,h'⟩ := at_jump h hmin hi hl hb hc
    have hh := hg (t j+1) (by omega) h'
    obtain ⟨h1,h2⟩ := h.2.2.2.2.2 (t j) hi
    refine ⟨hc,h1,h2,hopt,?_,?_⟩
    · rw [hnext,hh.2.2.1,hs]
    · rw [hnext,hh.2.2.2,hm]
  · intro j
    obtain ⟨hi,hl,hb,hc⟩ := good j
    have ht := (at_jump h hmin hi hl hb hc).2.2.2.2
    have hh := hg (t j+1) (by omega) ht
    exact ⟨hi,rfl,rfl,rfl,hl,hb,clock_bound h _,by rw [hnext]; omega⟩

/-- The smaller leader increases strictly at every jump. -/
theorem increasing {s M x : ℕ → ℕ} (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) :
    StrictMono s ∧ ∀ j, j+2 ≤ s j ∧ s j < M j := by
  have h (j : ℕ) : s j < M j ∧ s j < s (j+1) := by
    induction j with
    | zero =>
      have h0 := orbit.1
      have h1 := orbit.2.1
      obtain ⟨hh,_,_,_,he,_⟩ := orbit.2.2 0
      omega
    | succ j ih =>
      obtain ⟨hx,_,hc,_,he,hf⟩ := orbit.2.2 j
      have hne : x j ≠ M j := by
        intro h'
        have ht := hc.gcd_eq_one
        rw [h',Nat.gcd_self] at ht
        have hpos := (orbit.2.2 j).2.1
        rw [h'] at hpos
        have hle := Nat.gcd_le_left (s j) (show 0 < M j by omega)
        omega
      obtain ⟨hh,_,_,_,h',_⟩ := orbit.2.2 (j+1)
      omega
  refine ⟨strictMono_nat_of_lt_succ (fun i => (h i).2),fun j => ⟨?_,(h j).1⟩⟩
  induction j with
  | zero => have := orbit.1; omega
  | succ j ih => have := (h j).2; omega

/-- Among the indices from a to b one is eligible, even if the two
endpoint conditions hold at very different times. -/
theorem exit_window {s M x : ℕ → ℕ} (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    {m a b : ℕ} (hm : 1 ≤ m) (hab : a ≤ b)
    (ha : 1 < Nat.gcd m (s a)) (hb : Nat.Coprime m (M b)) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ 1 < Nat.gcd m (s j) ∧ Nat.Coprime m (M j) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a,le_rfl,le_rfl,ha,hb⟩
  | succ b hab ih =>
    by_cases hp : Nat.Coprime m (M b)
    · obtain ⟨j,h1,h2,h3,h4⟩ := ih hp
      exact ⟨j,h1,by omega,h3,h4⟩
    have hg : 1 < Nat.gcd m (M b) := by
      have hpos := Nat.gcd_pos_of_pos_left (M b) hm
      change Nat.gcd m (M b) ≠ 1 at hp
      omega
    obtain ⟨_,_,_,_,hs,hM⟩ := orbit.2.2 b
    have hgt : M b < x b := by
      by_contra! hx
      rw [hM,max_eq_left hx] at hb
      exact hp hb
    rw [min_eq_left hgt.le] at hs
    exact ⟨b+1,by omega,le_rfl,by rwa [hs],hb⟩

/-- A finite certificate for actual occurrence of m. -/
theorem found_by {c s M x t : ℕ → ℕ}
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y)
    (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    (timed : ∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1))
    {m a b : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) (hs : m ≤ s a)
    (ha : 1 < Nat.gcd m (s a)) (hb : Nat.Coprime m (M b)) :
    ∃ i ≤ s b, c i = m := by
  obtain ⟨j,h1,h2,hg,hc⟩ := exit_window orbit hm hab ha hb
  obtain ⟨ht,he,he',hx,_,_,hbound,_⟩ := timed j
  have hh := (increasing orbit).1.monotone
  have hlow := hh h1
  have hhigh := hh h2
  have hj := (orbit.2.2 j).1
  rw [he] at hg
  rw [he'] at hc
  by_contra! hn
  have hle := hmin (t j) ht m hm (fun i hi => hn i (by omega)) hg hc
  omega

/-- Each prime recurs on the smaller side of the two-number process. -/
def H1 : Prop := ∀ s M x : ℕ → ℕ, (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) →
    ∀ p : ℕ, p.Prime → ∀ K : ℕ, ∃ a ≥ K, p ∣ s a

/-- The larger side avoids any prescribed finite set of primes arbitrarily late. -/
def H2 : Prop := ∀ s M x : ℕ → ℕ, (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) →
    ∀ m : ℕ, 2 ≤ m → ∀ K : ℕ, ∃ b ≥ K, Nat.Coprime m (M b)

theorem main : H1 → H2 → ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m} := by
  intro h1 h2
  obtain ⟨c,hv,hl,hs,hm,hmin⟩ := greedy_exists
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit hv hs hm hmin
  refine ⟨c,hv,hl,fun i _ => hv.2.2.2.1 i,fun i _ j _ h => hv.2.2.2.2.1 h,?_⟩
  intro m hm'
  change 1 ≤ m at hm'
  by_cases he : m = 1
  · exact ⟨0,Set.mem_univ _,hv.1.trans he.symm⟩
  have hp := Nat.minFac_prime he
  obtain ⟨a,ha,hda⟩ := h1 s M x ho m.minFac hp m
  obtain ⟨b,hb,hcb⟩ := h2 s M x ho m (by omega) a
  have hdiv := Nat.dvd_gcd (Nat.minFac_dvd m) hda
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm') hdiv)
  have hla := ((increasing ho).2 a).1
  obtain ⟨i,_,hi⟩ := found_by hmin ho ht hm' hb (by omega) hg hcb
  exact ⟨i,Set.mem_univ _,hi⟩


theorem sequence_unique {c d : ℕ → ℕ} (hv : Valid c) (hl : LexLeast c)
    (hv' : Valid d) (hl' : LexLeast d) : c = d := by
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_trichotomy (c i) (d i) with h|h|h
    · exact (hl' c hv ⟨i,ih,h⟩).elim
    · exact h
    · exact (hl d hv' ⟨i,fun j hj => (ih j hj).symm,h⟩).elim

theorem orbit_unique {s M x : ℕ → ℕ} (h : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    {s' M' x' : ℕ → ℕ} (h' : s' 0 = 2 ∧ M' 0 = 3 ∧ ∀ j : ℕ,
      s' j < x' j ∧ 1 < Nat.gcd (x' j) (s' j) ∧ Nat.Coprime (x' j) (M' j) ∧
      (∀ y : ℕ, s' j < y → 1 < Nat.gcd y (s' j) → Nat.Coprime y (M' j) → x' j ≤ y) ∧
      s' (j+1) = min (M' j) (x' j) ∧ M' (j+1) = max (M' j) (x' j)) :
    s = s' ∧ M = M' ∧ x = x' := by
  have step (j : ℕ) (hs : s j = s' j) (hm : M j = M' j) : x j = x' j := by
    obtain ⟨h1,h2,h3,h4,_,_⟩ := h.2.2 j
    obtain ⟨g1,g2,g3,g4,_,_⟩ := h'.2.2 j
    rw [hs] at h1 h2
    rw [hm] at h3
    rw [hs,hm] at h4
    exact le_antisymm (h4 _ g1 g2 g3) (g4 _ h1 h2 h3)
  have equal (j : ℕ) : s j = s' j ∧ M j = M' j := by
    induction j with
    | zero => exact ⟨h.1.trans h'.1.symm,h.2.1.trans h'.2.1.symm⟩
    | succ j ih =>
      have hstep := step j ih.1 ih.2
      obtain ⟨_,_,_,_,hs,hm⟩ := h.2.2 j
      obtain ⟨_,_,_,_,hs',hm'⟩ := h'.2.2 j
      rw [hs,hm,hs',hm',ih.2,hstep]
      exact ⟨rfl,rfl⟩
  exact ⟨funext (fun j => (equal j).1),funext (fun j => (equal j).2),
    funext (fun j => step j (equal j).1 (equal j).2)⟩

private theorem pair_mono {c : ℕ → ℕ} (h : Valid c) {i k : ℕ}
    (hi : 1 ≤ i) (hk : i ≤ k) :
    second c i ≤ second c k ∧ largest c i ≤ largest c k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ k hk ih =>
    have hf : ∀ j < k, c j ≠ c k := fun j hj he => hj.ne (h.2.2.2.2.1 he)
    have hh : second c k ≤ largest c k := by
      unfold second
      apply Finset.sup_le
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
      exact le_largest c (mem_range.mp hj)
    rw [second_succ c k (by omega) hf, largest_succ]
    split_ifs <;> omega

/-- Every sufficiently late time has an enclosing jump with identical pair. -/
theorem locate {c s M x t : ℕ → ℕ} (h : Valid c)
    (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    (timed : ∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1))
    {K i : ℕ} (hi : t K < i) :
    ∃ j > K, s j = second c i ∧ M j = largest c i := by
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun j => (timed j).2.2.2.2.2.2.2
  have hex : ∃ j, i ≤ t j := ⟨i,ht.id_le i⟩
  let j := Nat.find hex
  have hij : i ≤ t j := Nat.find_spec hex
  have hj : K < j := by
    by_contra! hj
    have := ht.monotone hj
    omega
  let u := j-1
  have hnext : j = u+1 := by unfold u; omega
  have hu : t u < i := lt_of_not_ge (Nat.find_min hex (show u < Nat.find hex from
    show u < j by omega))
  have hv := timed u
  obtain ⟨h0,hs,hM,hx,_,hsM,_,_⟩ := hv
  have hf : ∀ a < t u, c a ≠ c (t u) := fun a ha he => ha.ne (h.2.2.2.2.1 he)
  obtain ⟨hbig,_,_,_,hs',hM'⟩ := orbit.2.2 u
  have he : second c (t u+1) = s j ∧ largest c (t u+1) = M j := by
    rw [second_succ c _ (by omega) hf, largest_succ, hnext,hs',hM']
    split_ifs <;> omega
  have ha := pair_mono h (i := t u+1) (by omega) (show t u+1 ≤ i by omega)
  have hb := pair_mono h (by omega : 1 ≤ i) hij
  obtain ⟨_,h1,h2,_⟩ := timed j
  exact ⟨j,hj,by omega,by omega⟩


/-- Any high enough power of m occurs after a prescribed time. -/
theorem power_witness {c s M x t : ℕ → ℕ} (h : Valid c)
    (cover : Set.BijOn c Set.univ {m : ℕ | 1 ≤ m})
    (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    (timed : ∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1))
    (m K : ℕ) (hm : 2 ≤ m) :
    ∃ j > K, 1 < Nat.gcd m (s j) ∧ Nat.Coprime m (M j) := by
  let L := largest c (t K + 1)
  have hp : L+1 < m^(L+1) := Nat.lt_pow_self (by omega : 1 < m)
  obtain ⟨i,_,hi⟩ := cover.2.2 (show m^(L+1) ∈ {m : ℕ | 1 ≤ m} from
    show 1 ≤ m^(L+1) by omega)
  have hlate : t K < i := by
    by_contra! h'
    have hb : c i ≤ L := le_largest c (by omega : i < t K + 1)
    omega
  have h0 := (timed K).1
  obtain ⟨j,hj,hs,hh⟩ := locate h orbit timed hlate
  obtain ⟨hg,hc⟩ := h.2.2.2.2.2 i (by omega)
  rw [hi] at hg hc
  refine ⟨j,hj,?_,?_⟩
  · rw [hs]
    by_contra! he
    have hpos := Nat.gcd_pos_of_pos_left (second c i) (by omega : 0 < m)
    have co : Nat.Coprime m (second c i) := by unfold Nat.Coprime; omega
    exact hg.ne (co.pow_left (L+1)).gcd_eq_one.symm
  · rw [hh]
    exact hc.of_dvd_left (dvd_pow_self m (Nat.succ_ne_zero L))

/-- Both recurrence tests are necessary as well as sufficient. -/
theorem characterization :
    (∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m}) ↔
    H1 ∧ H2 := by
  refine ⟨?_,fun h => main h.1 h.2⟩
  rintro ⟨d,hd,hdl,hsur⟩
  obtain ⟨c,hc,hcl,hs,hm,hmin⟩ := greedy_exists
  have he := sequence_unique hc hcl hd hdl
  subst d
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit hc hs hm hmin
  constructor
  · intro s' M' x' ho' p hp K
    obtain ⟨he,_,_⟩ := orbit_unique ho ho'
    obtain ⟨a,ha,hg,_⟩ := power_witness hc hsur ho ht p K hp.two_le
    refine ⟨a,ha.le,?_⟩
    rw [← he]
    by_contra h
    exact hg.ne (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one.symm
  · intro s' M' x' ho' m hm' K
    obtain ⟨_,he,_⟩ := orbit_unique ho ho'
    obtain ⟨b,hb,_,hco⟩ := power_witness hc hsur ho ht m K hm'
    exact ⟨b,hb.le,by rwa [← he]⟩

end OMA.R_oeis_a351497_R2
/-!
# A quantitative bound for jumps in OEIS A351497

The two-leader formulation follows @aukaukauk. This file studies the recurrence
in the reduction of https://oeis.org/A351497, independently of the list of
previously chosen terms. We first give an elementary bound for a wait for
an integer coprime to a prescribed modulus.
-/

namespace LeaderGaps
open Finset

/-- The surviving integers in a half-open interval after sieving by P. -/
def unitsIn (P : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter fun t => ∀ p ∈ P, ¬ p ∣ t

private lemma units_mem {t a b : ℕ} {P : Finset ℕ} :
    t ∈ unitsIn P a b ↔ (a < t ∧ t ≤ b) ∧ ∀ p ∈ P, ¬ p ∣ t := by
  simp only [unitsIn,mem_filter,mem_Ioc]

private theorem remove_multiples {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (hnot : q ∉ P) (a b : ℕ) :
    (unitsIn (insert q P) a b).card + (unitsIn P (a/q) (b/q)).card =
      (unitsIn P a b).card := by
  let U := unitsIn P a b
  let V := unitsIn P (a/q) (b/q)
  let D := V.image fun t => t*q
  have hq0 := hq.pos
  have hD : D = U.filter fun t => q ∣ t := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨⟨h1,h2⟩,h3⟩ := units_mem.mp ht
      have ht1 := (Nat.div_lt_iff_lt_mul hq0).mp h1
      have ht2 := (Nat.le_div_iff_mul_le hq0).mp h2
      refine mem_filter.mpr ⟨units_mem.mpr ⟨⟨ht1,ht2⟩,?_⟩,dvd_mul_left _ _⟩
      intro p hpm he
      rcases (hp p hpm).dvd_mul.mp he with h|h
      · exact h3 p hpm h
      · have heq := (Nat.dvd_prime_two_le hq (hp p hpm).two_le).mp h
        exact hnot (heq ▸ hpm)
    · intro hi
      obtain ⟨hi',hd⟩ := mem_filter.mp hi
      obtain ⟨⟨h1,h2⟩,h3⟩ := units_mem.mp hi'
      obtain ⟨t,rfl⟩ := hd
      rw [Nat.mul_comm q t] at *
      refine mem_image.mpr ⟨t,units_mem.mpr ⟨⟨(Nat.div_lt_iff_lt_mul hq0).mpr h1,
        (Nat.le_div_iff_mul_le hq0).mpr h2⟩,?_⟩,rfl⟩
      exact fun p hp' h => h3 p hp' (dvd_mul_of_dvd_left h _)
  have hmain : unitsIn (insert q P) a b = U \ D := by
    rw [hD]
    ext t
    simp only [mem_sdiff,mem_filter,U,units_mem,forall_mem_insert]
    tauto
  have hc : D.card = V.card := by
    exact card_image_of_injective V (fun x y h => Nat.eq_of_mul_eq_mul_right hq0 h)
  have hs : D ⊆ U := hD ▸ filter_subset _ _
  rw [hmain,card_sdiff_of_subset hs]
  change U.card - D.card + V.card = U.card
  have hle := card_le_card hs
  omega

def proportion (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 - 1 / (p : ℚ))

private theorem proportion_bounds {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < proportion P ∧ proportion P ≤ 1 ∧ 1 ≤ (2:ℚ)^P.card * proportion P := by
  induction P using Finset.induction_on with
  | empty => simp [proportion]
  | @insert q P hq ih =>
    obtain ⟨hpos,hmax,hmin⟩ := ih (fun p h => hp p (mem_insert_of_mem h))
    have h2 : (2:ℚ) ≤ q := by exact_mod_cast (hp q (mem_insert_self q P)).two_le
    have hhalf : (1:ℚ)/q ≤ 1/2 := by
      apply (div_le_iff₀ (by linarith : (0:ℚ)<q)).mpr
      linarith
    have hn : 0 < (1:ℚ)/q := by exact one_div_pos.mpr (by linarith)
    have he : proportion (insert q P) = (1 - (1:ℚ)/q)*proportion P := prod_insert hq
    rw [he,card_insert_of_notMem hq,pow_succ]
    refine ⟨mul_pos (by linarith) hpos,?_,?_⟩
    · nlinarith
    · have hm : (1:ℚ) ≤ 2*(1-1/(q:ℚ)) := by linarith
      calc
        _ ≤ (2:ℚ)^P.card * proportion P := hmin
        _ ≤ (2:ℚ)^P.card * proportion P * (2*(1-1/(q:ℚ))) :=
          le_mul_of_one_le_right (by positivity) hm
        _ = _ := by ring

private theorem quotient_error {q : ℕ} (h : 0 < q) (a : ℕ) :
    ((a/q : ℕ):ℚ) ≤ (a:ℚ)/q ∧ (a:ℚ)/q ≤ ((a/q : ℕ):ℚ)+1 := by
  have hq : (0:ℚ) < q := by exact_mod_cast h
  constructor
  · rw [le_div_iff₀ hq]
    exact_mod_cast Nat.div_mul_le_self a q
  · rw [div_le_iff₀ hq]
    have hh : a < (a/q+1)*q := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
    exact_mod_cast hh.le

theorem interval_error {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (a b : ℕ) (hab : a ≤ b) :
    |((unitsIn P a b).card:ℚ) - ((b:ℚ)-a)*proportion P| ≤ (2:ℚ)^P.card-1 := by
  induction P using Finset.induction_on generalizing a b with
  | empty =>
    simp [unitsIn,proportion,Nat.card_Ioc,Nat.cast_sub hab]
  | @insert q P hq ih =>
    have hp' : ∀ p ∈ P, Nat.Prime p := fun p h => hp p (mem_insert_of_mem h)
    have hqp := hp q (mem_insert_self q P)
    have r1 := ih hp' a b hab
    have r2 := ih hp' (a/q) (b/q) (Nat.div_le_div_right hab)
    have hcnt : ((unitsIn (insert q P) a b).card:ℚ) +
        (unitsIn P (a/q) (b/q)).card = (unitsIn P a b).card := by
      exact_mod_cast remove_multiples hp' hqp hq a b
    have he : proportion (insert q P) = (1 - (1:ℚ)/q)*proportion P := prod_insert hq
    obtain ⟨h1,h2⟩ := quotient_error hqp.pos a
    obtain ⟨h3,h4⟩ := quotient_error hqp.pos b
    obtain ⟨hpos,hmax,_⟩ := proportion_bounds hp'
    have hqerr : |((((b/q:ℕ):ℚ)-(a/q:ℕ))-((b:ℚ)-a)*(1/q))*proportion P| ≤ 1 := by
      rw [abs_mul,abs_of_pos hpos]
      have heq : ((b:ℚ)-a)*(1/q) = (b:ℚ)/q - (a:ℚ)/q := by ring
      rw [heq]
      apply mul_le_one₀ _ hpos.le hmax
      rw [abs_le]
      constructor <;> linarith
    rw [he,card_insert_of_notMem hq,pow_succ,abs_le]
    rw [abs_le] at r1 r2 hqerr
    constructor <;> linarith

theorem unit_wait {M : ℕ} (hm : 0 < M) (a : ℕ) :
    ∃ u : ℕ, a < u ∧ u ≤ a + 4^M.primeFactors.card ∧ u.Coprime M := by
  let k := M.primeFactors.card
  have hp : ∀ p ∈ M.primeFactors, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have herr := interval_error hp a (a+4^k) (Nat.le_add_right _ _)
  obtain ⟨_,_,hl⟩ := proportion_bounds hp
  have hpow : (4:ℚ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
  push_cast at herr
  have hb : 0 < ((unitsIn M.primeFactors a (a+4^k)).card:ℚ) := by
    have hprod := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℚ)^k)
    change |((unitsIn M.primeFactors a (a+4^k)).card:ℚ) -
      ((a:ℚ)+4^k-a)*proportion M.primeFactors| ≤ 2^k-1 at herr
    rw [abs_le,hpow] at herr
    unfold k at *
    linarith
  obtain ⟨u,hu⟩ := card_pos.mp (by exact_mod_cast hb :
    0 < (unitsIn M.primeFactors a (a+4^k)).card)
  obtain ⟨⟨h1,h2⟩,h3⟩ := units_mem.mp hu
  refine ⟨u,h1,h2,Nat.coprime_of_dvd ?_⟩
  intro p hp' hpu hpm
  exact h3 p (Nat.mem_primeFactors.mpr ⟨hp',hpm,hm.ne'⟩) hpu


/-- One step takes x to be the first admissible integer above s and keeps M. -/
def Orbit (s M x : ℕ → ℕ) : Prop :=
  s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)

private theorem not_prime_step {s x : ℕ} (h : s < x) (hp : 0 < s)
    (hg : 1 < Nat.gcd x s) : ¬ x.Prime := by
  intro hx
  have hdiv := Nat.gcd_dvd_left x s
  rcases (Nat.dvd_prime hx).mp hdiv with h'|h'
  · omega
  · have := Nat.gcd_le_right x hp
    omega

private theorem Hmin {a : ℕ} (ha : 2 ≤ a) (h : a.Prime → a ≤ 3) :
    a.minFac^2 ≤ 3*a := by
  by_cases hp : a.Prime
  · have h3 := h hp
    have he := hp.minFac_eq
    rw [he]
    nlinarith
  · have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) hp
    omega

/-- The two leaders are coprime and composite apart from the seeds.
Their separation is already bounded by the admissible square of s. -/
theorem state {s M x : ℕ → ℕ} (h : Orbit s M x) (j : ℕ) :
    2 ≤ s j ∧ s j < M j ∧ Nat.Coprime (s j) (M j) ∧ M j ≤ (s j)^2 ∧
    ((s j).Prime → s j ≤ 3) ∧ ((M j).Prime → M j ≤ 3) := by
  induction j with
  | zero =>
    rw [h.1,h.2.1]
    decide
  | succ j ih =>
    obtain ⟨hs,hM,hco,hbound,hps,hpM⟩ := ih
    obtain ⟨hx,hg,hc,hmin,hs',hM'⟩ := h.2.2 j
    have hsq : x j ≤ (s j)^2 := by
      refine hmin _ (by nlinarith) ?_ (hco.pow_left _)
      rw [Nat.gcd_eq_right (dvd_pow_self _ (by decide : 2 ≠ 0))]
      omega
    have hnp := not_prime_step hx (by omega) hg
    have hne : x j ≠ M j := by
      intro he
      have ht := hc.gcd_eq_one
      rw [he,Nat.gcd_self] at ht
      omega
    rw [hs',hM']
    rcases lt_or_gt_of_ne hne with he|he
    · rw [min_eq_right he.le,max_eq_left he.le]
      exact ⟨by omega,he,hc,hbound.trans (Nat.pow_le_pow_left hx.le 2),
        fun h' => (hnp h').elim,hpM⟩
    · rw [min_eq_left he.le,max_eq_right he.le]
      exact ⟨by omega,he,hc.symm,hsq.trans (Nat.pow_le_pow_left hM.le 2),
        hpM,fun h' => (hnp h').elim⟩

/-- A search bound with the actual number of prime factors of M. -/
theorem next_bound {s M x : ℕ → ℕ} (h : Orbit s M x) (j : ℕ) :
    x j ≤ s j + (s j).minFac * 4^(M j).primeFactors.card := by
  obtain ⟨hs,hM,hco,_⟩ := state h j
  let q := (s j).minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hd : q ∣ s j := Nat.minFac_dvd _
  have hqM : q.Coprime (M j) := hco.of_dvd_left hd
  obtain ⟨u,hu,hhi,huc⟩ := unit_wait (by omega : 0 < M j) (s j/q)
  have ha : s j < u*q := (Nat.div_lt_iff_lt_mul hq.pos).mp hu
  have hg := Nat.dvd_gcd (dvd_mul_left q u) hd
  have hlo := hq.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right (u*q) (by omega : 0 < s j)) hg)
  have ht := (h.2.2 j).2.2.2.1 (u*q) ha hlo (huc.mul_left hqM)
  have hh := Nat.mul_le_mul_right q hhi
  rw [Nat.add_mul,Nat.div_mul_cancel hd,Nat.mul_comm (4^(M j).primeFactors.card) q] at hh
  exact ht.trans hh

/-- All prime factors at least B can be charged directly to M. -/
private theorem omega_estimate (B M : ℕ) (hB : 1 ≤ B) (hm : 0 < M) :
    B^M.primeFactors.card ≤ B^B * M := by
  let S := M.primeFactors
  let U := S.filter fun i => i < B
  let V := S.filter fun i => ¬ i < B
  have hu : U ⊆ range B := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  have hcard : U.card ≤ B := by simpa using card_le_card hu
  have hsum : U.card + V.card = S.card := card_filter_add_card_filter_not _
  have hv : B^V.card ≤ ∏ i ∈ V, i := by
    rw [← prod_const]
    exact prod_le_prod' (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
  have hs : ∏ i ∈ V, i ≤ M := by
    exact Nat.le_of_dvd hm (dvd_trans
      (prod_dvd_prod_of_subset _ _ id (show V ⊆ M.primeFactors from filter_subset _ _))
      (Nat.prod_primeFactors_dvd M))
  change B^S.card ≤ B^B * M
  rw [← hsum,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hB hcard) (hv.trans hs)

/-- An elementary near-square-root upper bound on every leader jump.
For each positive k the exponent in the resulting estimate is 1/2 + 1/k. -/
theorem jump_power {s M x : ℕ → ℕ} (h : Orbit s M x) (k j : ℕ) :
    (x j - s j)^(2*k) ≤ (3^k * (4^(2*k))^(4^(2*k))) * (s j)^(k+2) := by
  obtain ⟨hs,hM,_,hb,hp,_⟩ := state h j
  have hq := Hmin hs hp
  have hpow := omega_estimate (4^(2*k)) (M j) (show 0 < 4^(2*k) by positivity) (by omega)
  have hd : x j - s j ≤ (s j).minFac * 4^(M j).primeFactors.card :=
    Nat.sub_le_iff_le_add'.mpr (next_bound h j)
  calc
    _ ≤ ((s j).minFac * 4^(M j).primeFactors.card)^(2*k) :=
      Nat.pow_le_pow_left hd _
    _ = ((s j).minFac^2)^k * (4^(2*k))^(M j).primeFactors.card := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm (M j).primeFactors.card]
    _ ≤ (3*s j)^k * ((4^(2*k))^(4^(2*k)) * (s j)^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (hpow.trans (Nat.mul_le_mul_left _ hb))
    _ = _ := by rw [mul_pow,pow_add]; ring


private theorem pair_add {s M x : ℕ → ℕ} (h : Orbit s M x) (i : ℕ) :
    s (i+1) + M (i+1) = s i + M i + (x i - s i) := by
  obtain ⟨hs,_,_,_,h1,h2⟩ := h.2.2 i
  omega

def jumpConstant (k : ℕ) : ℕ := 3^k * (4^(2*k))^(4^(2*k))

/-- At step j, the sum of the two leaders is O(j^(2+ε)) for every ε>0.
The base 5 is the sum of the seeds. -/
theorem leader_growth {s M x : ℕ → ℕ} (h : Orbit s M x)
    (k j : ℕ) (hk : 2 ≤ k) :
    (s j + M j)^(k-2) ≤ jumpConstant k * (j+5)^(2*k) := by
  let D := fun i => x i - s i
  obtain ⟨u,hu,hm⟩ := exists_max_image (range (j+1)) D ⟨j,mem_range.mpr (by omega)⟩
  have hu' := mem_range.mp hu
  have hD : 1 ≤ D u := Nat.sub_pos_of_lt (h.2.2 u).1
  have hprefix (n : ℕ) (hn : n ≤ j) : s n + M n ≤ (n+5)*D u := by
    induction n with
    | zero =>
      rw [h.1,h.2.1]
      omega
    | succ n ih =>
      have hstep := hm n (mem_range.mpr (by omega))
      rw [pair_add h]
      change s n + M n + D n ≤ _
      have h0 := ih (by omega)
      rw [show n+1+5=n+5+1 by omega, Nat.succ_mul]
      omega
  have hpair : Monotone (fun n => s n + M n) := by
    apply monotone_nat_of_le_succ
    intro n
    change s n + M n ≤ s (n+1) + M (n+1)
    rw [pair_add h]
    exact Nat.le_add_right _ _
  have hus : s u ≤ s j + M j := (Nat.le_add_right _ _).trans (hpair (show u ≤ j by omega))
  have bound : D u ^ (2*k) ≤ jumpConstant k * (s j + M j)^(k+2) :=
    (jump_power h k u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hus _))
  have hlo := (state h j).1
  have hpos : 0 < (s j + M j)^(k+2) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (s j + M j)^(2*k) := by rw [← pow_add,show k-2+(k+2)=2*k by omega]
    _ ≤ ((j+5)*D u)^(2*k) := Nat.pow_le_pow_left (hprefix j le_rfl) _
    _ = (j+5)^(2*k) * (D u)^(2*k) := mul_pow _ _ _
    _ ≤ (j+5)^(2*k) * (jumpConstant k * (s j+M j)^(k+2)) :=
      Nat.mul_le_mul_left _ bound
    _ = _ := by ac_rfl

/-- The same near-square-root bound controls simultaneous leader separation,
including times when the maximum remains fixed. -/
theorem separation {s M x : ℕ → ℕ} (h : Orbit s M x) (k j : ℕ) :
    (M j - s j)^(2*k) ≤ jumpConstant k * (s j)^(k+2) := by
  induction j with
  | zero =>
    rw [h.1,h.2.1,show 3-2=1 by decide,one_pow]
    exact show 0 < jumpConstant k * 2^(k+2) from by unfold jumpConstant; positivity
  | succ j ih =>
    obtain ⟨hx,_,_,_,hs,hM⟩ := h.2.2 j
    have hlt := (state h j).2.1
    have hmono : s j ≤ s (j+1) := by omega
    apply le_trans _ (Nat.mul_le_mul_left (jumpConstant k) (Nat.pow_le_pow_left hmono (k+2)))
    by_cases hnew : x j ≤ M j
    · exact (Nat.pow_le_pow_left (by omega : M (j+1)-s (j+1) ≤ M j-s j) _).trans ih
    · exact (Nat.pow_le_pow_left (by omega : M (j+1)-s (j+1) ≤ x j-s j) _).trans
        (jump_power h k j)

end LeaderGaps

namespace OMA.R_oeis_a351497_R2
open OMA.S_oeis_a351497 LeaderGaps

/-- An explicit polynomial bound for the actual term, including times
between the jumps in the ordered pair. The exponent 2k/(k-2) tends to 2. -/
theorem polynomial_bound {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c)
    (k i : ℕ) (hk : 2 ≤ k) :
    c i ^ (k-2) ≤ jumpConstant k * (i+6)^(2*k) := by
  obtain ⟨d,hd,hd',hs,hm,hmin⟩ := greedy_exists
  have he := sequence_unique h hl hd hd'
  subst d
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit h hs hm hmin
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun j => (ht j).2.2.2.2.2.2.2
  have hit : i < t (i+1) := (Nat.lt_succ_self _).trans_le (hmono.id_le _)
  have hle := le_largest c hit
  have hn := (ht (i+1)).2.2.1
  have hh : c i ≤ s (i+1)+M (i+1) := by omega
  exact (Nat.pow_le_pow_left hh (k-2)).trans (leader_growth ho k (i+1) hk)

/-- Quantitative separation of the current leaders, not just those
at the instants of a change. -/
theorem actual_separation {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c)
    (k i : ℕ) (hi : 3 ≤ i) :
    (largest c i - second c i)^(2*k) ≤ jumpConstant k * (second c i)^(k+2) := by
  obtain ⟨d,hd,hd',hs,hm,hmin⟩ := greedy_exists
  have he := sequence_unique h hl hd hd'
  subst d
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit h hs hm hmin
  have hl0 := (ht 0).2.2.2.2.2.2.1
  have h0 := ho.1
  have htime : 3 ≤ t 0 := (ht 0).1
  by_cases hi' : i = t 0
  · rw [hi', ← (ht 0).2.1, ← (ht 0).2.2.1]
    exact separation ho k 0
  · obtain ⟨j,_,h1,h2⟩ := locate h ho ht (by omega : t 0 < i)
    rw [← h1,← h2]
    exact separation ho k j

theorem term_jump {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c)
    (k i : ℕ) (hi : 3 ≤ i) :
    (c i - second c i)^(2*k) ≤ jumpConstant k * (second c i)^(k+2) := by
  obtain ⟨d,hd,hd',hs,hm,hmin⟩ := greedy_exists
  have he := sequence_unique h hl hd hd'
  subst d
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit h hs hm hmin
  have h0 := ho.1
  have hl0 := (ht 0).2.2.2.2.2.2.1
  have hi' : ∃ j, i ≤ t j ∧ s j = second c i ∧ M j = largest c i := by
    by_cases hh : i = t 0
    · exact ⟨0,hh.le,by rw [hh]; exact (ht 0).2.1,by rw [hh]; exact (ht 0).2.2.1⟩
    · obtain ⟨u,_,h1,h2⟩ := locate h ho ht (by omega : t 0 < i)
      by_cases hu : i ≤ t u
      · exact ⟨u,hu,h1,h2⟩
      · have hiu : t u + 1 ≤ i := by omega
        obtain ⟨h3,h4⟩ := pair_mono h (by omega : 1 ≤ t u+1) hiu
        have hf : ∀ z < t u, c z ≠ c (t u) := fun z hz hz' => hz.ne (h.2.2.2.2.1 hz')
        have h3' := (ht u).1
        have hh' := (ht u).2.2.2.2.2.1
        have hx := (ho.2.2 u).1
        have ht1 := (ht u).2.1
        have ht2 := (ht u).2.2.1
        have ht3 := (ht u).2.2.2.1
        rw [second_succ c _ (by omega) hf] at h3
        split_ifs at h3 <;> omega
  obtain ⟨j,hj,h1,h2⟩ := hi'
  have hle : c i ≤ x j := by
    rcases hj.eq_or_lt with heq|he'
    · rw [heq,(ht j).2.2.2.1]
    · rcases previous (c := c) he' with hle|heq
      · have hv := (ht j).2.1
        have hx := (ho.2.2 j).1
        omega
      · have hv := (ht j).2.2.1
        obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp (largest_mem c i (by omega))
        have hz0 := Finset.mem_range.mp hz
        have he : c z = c i := by omega
        exact False.elim (hz0.ne (h.2.2.2.2.1 he))
  rw [← h1]
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hle _) _).trans (jump_power ho k j)

end OMA.R_oeis_a351497_R2

/-!
# Finite Euler estimates on an arbitrary prime support

For b ≥ 0, bound the sum of b^ω(n) n^(-r) on a finite set by stripping
the powers of one prime at a time. No convergence assumption at r is needed.
-/

namespace LeaderPrimes
open Finset


noncomputable def weight (r : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-r)
  map_one' := by simp
  map_mul' x y := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

private lemma weight_pos {r : ℝ} {p : ℕ} (hp : 0 < p) :
    0 < weight r p := by
  change 0 < (p:ℝ)^(-r)
  positivity

private lemma weight_lt_one {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : p.Prime) :
    weight r p < 1 := by
  change (p:ℝ)^(-r) < 1
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hr)


noncomputable def cost (r : ℝ) := (1 - (2:ℝ)^(-r))⁻¹

noncomputable def W (b r : ℝ) (n : ℕ) := b^n.primeFactors.card * weight r n
noncomputable def weighted := W 4

private lemma W_nonneg {b : ℝ} (hb : 0 ≤ b) (r : ℝ) (n : ℕ) : 0 ≤ W b r n := by
  change 0 ≤ b^n.primeFactors.card * (n:ℝ)^(-r)
  positivity

private lemma W_mul {m n : ℕ} (h : m.Coprime n) (b r : ℝ) :
    W b r (m*n) = W b r m * W b r n := by
  simp only [W,h.primeFactors_mul,card_union_of_disjoint h.disjoint_primeFactors,
    pow_add,map_mul]
  ring

private theorem local_bound {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {p : ℕ}
    (hp : p.Prime) (A : ℕ) :
    ∑ e ∈ range (A+1), W b r (p^e) ≤ Real.exp (b * cost r * (p:ℝ)^(-r)) := by
  have hlo := weight_pos (r:=r) hp.pos
  have hhi := weight_lt_one hr hp
  have ht : (2:ℝ)^(-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)
  have hle : weight r p ≤ (2:ℝ)^(-r) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le)
      (neg_nonpos.mpr hr.le)
  have hgeom : ∑ i ∈ range A, weight r p ^ i ≤ cost r := by
    rw [cost,inv_eq_one_div, le_div_iff₀ (by linarith : (0:ℝ) < 1-2^(-r))]
    calc
      _ ≤ (∑ i ∈ range A, weight r p ^ i) * (1-weight r p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 - weight r p ^ A := geom_sum_mul_neg _ _
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hid (i : ℕ) : W b r (p^(i+1)) = b * weight r p * weight r p ^ i := by
    rw [W,Nat.primeFactors_pow_succ,hp.primeFactors,card_singleton,pow_one,map_pow,pow_succ]
    ring
  have h1 : W b r (p^0) = 1 := by simp [W]
  rw [sum_range_succ',h1]
  simp_rw [hid]
  rw [← mul_sum]
  apply le_trans _ (Real.add_one_le_exp _)
  have hx := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ b * weight r p by positivity)
  change _ ≤ b * cost r * weight r p + 1
  linarith

theorem finite_euler {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {P S : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ P) :
    ∑ n ∈ S, W b r n ≤ Real.exp (b * cost r * ∑ p ∈ P, (p:ℝ)^(-r)) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    have hS : S ⊆ {1} := by
      intro n h
      have he := Nat.primeFactors_eq_empty.mp (subset_empty.mp (hs n h).2)
      exact mem_singleton.mpr (he.resolve_left (hs n h).1)
    apply le_trans (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => W_nonneg hb r i))
    simp [W]
  | @insert p P hnot ih =>
    have hpp := hp p (mem_insert_self _ _)
    let A := S.sup (fun n => n.factorization p)
    let T := S.image (fun n => ordCompl[p] n)
    let f (n : ℕ) := (n.factorization p,ordCompl[p] n)
    have hf (n : ℕ) : p^(f n).1 * (f n).2 = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hinj : Function.Injective f := by
      intro m n he
      exact (hf m).symm.trans ((congrArg (fun v : ℕ × ℕ => p^v.1 * v.2) he).trans (hf n))
    have ht (u : ℕ) (hu : u ∈ T) : u ≠ 0 ∧ u.primeFactors ⊆ P := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
      obtain ⟨hn0,hsub⟩ := hs n hn
      refine ⟨(Nat.ordCompl_pos p hn0).ne',?_⟩
      intro q hq
      rcases mem_insert.mp (hsub (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn0 hq)) with he|hh
      · subst q
        exact (Nat.not_dvd_ordCompl hpp hn0 (Nat.dvd_of_mem_primeFactors hq)).elim
      · exact hh
    have ht' := ih (fun q hq => hp q (mem_insert_of_mem hq)) ht
    have hsub : S.image f ⊆ (range (A+1)) ×ˢ T := by
      intro u hu
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
      have hh : n.factorization p ≤ A := le_sup (f:=fun m => m.factorization p) hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh),mem_image_of_mem _ hn⟩
    let F (z : ℕ × ℕ) := W b r (p^z.1) * W b r z.2
    calc
      _ = ∑ z ∈ S.image f, F z := by
        rw [sum_image hinj.injOn]
        refine sum_congr rfl fun n hn => ?_
        have hc : Nat.Coprime (p^(f n).1) (f n).2 :=
          (Nat.coprime_ordCompl hpp (hs n hn).1).pow_left _
        exact (congrArg (W b r) (hf n).symm).trans (W_mul hc b r)
      _ ≤ ∑ z ∈ (range (A+1)) ×ˢ T, F z := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (W_nonneg hb _ _) (W_nonneg hb _ _))
      _ = (∑ e ∈ range (A+1), W b r (p^e)) * ∑ n ∈ T, W b r n := by
        rw [sum_product,sum_mul]
        simp only [mul_sum,F]
      _ ≤ Real.exp (b*cost r*(p:ℝ)^(-r)) * Real.exp (b*cost r*∑ q ∈ P, (q:ℝ)^(-r)) :=
        mul_le_mul (local_bound hr hb hpp A) ht'
          (sum_nonneg fun _ _ => W_nonneg hb _ _) (Real.exp_pos _).le
      _ = _ := by rw [sum_insert hnot,mul_add,Real.exp_add]


theorem supported_count {r : ℝ} (hr : 0 < r) {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) {u : ℕ → ℕ} (hinj : Function.Injective u)
    {N j : ℕ} (hs : ∀ i < j, 0 < u i ∧ u i ≤ N ∧ (u i).primeFactors ⊆ P) :
    (j:ℝ) ≤ (N:ℝ)^r * Real.exp (cost r * ∑ p ∈ P, (p:ℝ)^(-r)) := by
  have hh : ∀ n ∈ (range j).image u, n ≠ 0 ∧ n.primeFactors ⊆ P := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hn',_,hsub⟩ := hs i (mem_range.mp hi)
    exact ⟨hn'.ne',hsub⟩
  have he := finite_euler hr (by norm_num : (0:ℝ) ≤ 1) hp hh
  rw [sum_image hinj.injOn,one_mul] at he
  have hu (i : ℕ) (hi : i ∈ range j) : (1:ℝ) ≤ (N:ℝ)^r * W 1 r (u i) := by
    obtain ⟨hl,hle,_⟩ := hs i (mem_range.mp hi)
    rw [W,one_pow,one_mul]
    change 1 ≤ (N:ℝ)^r * (u i:ℝ)^(-r)
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hr.le)
  calc
    (j:ℝ) = ∑ _ ∈ range j, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ range j, (N:ℝ)^r * W 1 r (u i) := sum_le_sum hu
    _ = (N:ℝ)^r * ∑ i ∈ range j, W 1 r (u i) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end LeaderPrimes

namespace LeaderGaps
open LeaderPrimes Finset

lemma max_mono {s M x : ℕ → ℕ} (h : Orbit s M x) : Monotone M :=
  monotone_nat_of_le_succ fun i => by
    rw [(h.2.2 i).2.2.2.2.2]
    exact le_max_left _ _

/-- The log increment of a record can be paid for by the old record alone. -/
theorem log_increment {s M x : ℕ → ℕ} (h : Orbit s M x) (i : ℕ) :
    Real.log (M (i+1)) - Real.log (M i) ≤ 2 * weighted (1/2) (M i) := by
  obtain ⟨hs,hm,_,_,hps,_⟩ := state h i
  have hm0 : 0 < (M i:ℝ) := by exact_mod_cast (by omega : 0 < M i)
  have hm1 : M i ≤ M (i+1) := max_mono h (Nat.le_succ i)
  have hm1' : 0 < (M (i+1):ℝ) := by exact_mod_cast (by omega : 0 < M (i+1))
  have hsq : ((s i).minFac:ℝ)^2 ≤ 4 * (M i:ℝ) := by
    exact_mod_cast (Hmin hs hps).trans (show 3 * s i ≤ 4 * M i by omega)
  have hf : ((s i).minFac:ℝ) ≤ 2 * Real.sqrt (M i) := by
    have he := Real.sq_sqrt hm0.le
    nlinarith [Real.sqrt_nonneg (M i:ℝ)]
  have hstep : (M (i+1):ℝ) ≤ M i + ((s i).minFac:ℝ) * 4^(M i).primeFactors.card := by
    have hB := next_bound h i
    have hl := (h.2.2 i).2.2.2.2.2
    exact_mod_cast (show M (i+1) ≤ M i + (s i).minFac * 4^(M i).primeFactors.card by omega)
  have hu := mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ 4^(M i).primeFactors.card by positivity)
  rw [← Real.log_div hm1'.ne' hm0.ne']
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  change _ ≤ 2 * ((4:ℝ)^(M i).primeFactors.card * (M i:ℝ)^(-(1/2:ℝ)))
  rw [Real.rpow_neg hm0.le,← Real.sqrt_eq_rpow]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hm0).mpr
  have hsqrt := Real.sqrt_pos_of_pos hm0
  have he : (Real.sqrt (M i:ℝ))⁻¹ * M i = Real.sqrt (M i:ℝ) := by
    rw [inv_mul_eq_div,div_eq_iff hsqrt.ne',← sq,Real.sq_sqrt hm0.le]
  calc
    _ ≤ (M i:ℝ) + 2 * Real.sqrt (M i) * 4^(M i).primeFactors.card :=
      hstep.trans (add_le_add_right hu _)
    _ = _ := by
      rw [add_mul,one_mul,mul_assoc (2:ℝ) _ (M i:ℝ),mul_assoc ((4:ℝ)^(M i).primeFactors.card),he]
      ring

def records (M : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (range j).filter fun i => M i < M (i+1)

lemma record_inj {M : ℕ → ℕ} (hM : Monotone M) (j : ℕ) :
    Set.InjOn M (records M j) := by
  intro i hi k hk he
  have hi' := (mem_filter.mp hi).2
  have hk' := (mem_filter.mp hk).2
  rcases lt_trichotomy i k with hl|hl|hl
  · exact ((hi'.trans_le (hM hl)).ne he).elim
  · exact hl
  · exact ((hk'.trans_le (hM hl)).ne he.symm).elim

theorem record_log {s M x : ℕ → ℕ} (h : Orbit s M x) (j : ℕ) :
    Real.log (M j) - Real.log 3 ≤
      2 * ∑ n ∈ (records M j).image M, weighted (1/2) n := by
  rw [sum_image (record_inj (max_mono h) j),mul_sum]
  have he : Real.log (M j) - Real.log 3 =
      ∑ i ∈ records M j, (Real.log (M (i+1)) - Real.log (M i)) := by
    have h0 : Real.log (M 0) = Real.log 3 := by rw [h.2.1]; norm_num
    rw [← h0, ← sum_range_sub (fun i => Real.log (M i)) j]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hno
    have hl := max_mono h (Nat.le_succ i)
    have hu : ¬ M i < M (i+1) := fun hv => hno (mem_filter.mpr ⟨hi,hv⟩)
    rw [le_antisymm hl (le_of_not_gt hu),sub_self]
  rw [he]
  exact sum_le_sum fun i _ => log_increment h i

end LeaderGaps

namespace OMA.R_oeis_a351497_R2
open OMA.S_oeis_a351497 LeaderGaps LeaderPrimes Finset

/-- Actual prime terms of value ≤ N, already seen by the zero-based index N. -/
def primeTerms (c : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((range (N+1)).image c).filter (fun p => p ≤ N ∧ Nat.Prime p)

theorem primes_only (c : ℕ → ℕ) (N : ℕ) (p : ℕ) (hp : p ∈ primeTerms c N) :
    Nat.Prime p := (mem_filter.mp hp).2.2

theorem supported_orbit {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c) :
    ∃ s M x : ℕ → ℕ, Orbit s M x ∧
      ∀ i N : ℕ, s i ≤ N → (s i).primeFactors ⊆ primeTerms c N := by
  obtain ⟨d,hd,hd',hs,hm,hmin⟩ := greedy_exists
  have he := sequence_unique h hl hd hd'
  subst d
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit h hs hm hmin
  refine ⟨s,M,x,ho,?_⟩
  intro i N hN p hp
  obtain ⟨hpp,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  have hp' := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
  have hcop := (state ho i).2.2.1.of_dvd_left hdiv
  have hg : 1 < Nat.gcd p (s i) := by rw [Nat.gcd_eq_left hdiv]; exact hpp.one_lt
  obtain ⟨j,hj,hej⟩ := found_by hmin ho ht hpp.pos (le_refl i) hp' hg hcop
  exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),hej⟩,hp'.trans hN,hpp⟩

noncomputable def mass (c : ℕ → ℕ) (r : ℝ) (N : ℕ) : ℝ := ∑ p ∈ primeTerms c N, (p:ℝ)^(-r)

theorem prime_mass_bound {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) :
    ((k:ℝ)-2-2*k*r) * Real.log N ≤ Real.log (jumpConstant k) +
      2*k*Real.log 6 + 2*k*cost r * mass c r N := by
  classical
  obtain ⟨s,M,x,ho,hP⟩ := supported_orbit h hl
  have he : ∃ j : ℕ, N < s j := ⟨N,by have := (increasing ho).2 N; omega⟩
  let j := Nat.find he
  have hn : N < s j := Nat.find_spec he
  have hs (i : ℕ) (hi : i < j) :
      0 < s i ∧ s i ≤ N ∧ (s i).primeFactors ⊆ primeTerms c N := by
    have hi' := le_of_not_gt (Nat.find_min he hi)
    have hi'' := (state ho i).1
    exact ⟨by omega,hi',hP i N hi'⟩
  have hj : (j:ℝ) ≤ (N:ℝ)^r * Real.exp (cost r * mass c r N) :=
    supported_count hr (primes_only c N) (increasing ho).1.injective hs
  have hc : 0 < cost r := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)))
  have ha : 0 ≤ mass c r N := sum_nonneg (fun _ _ => by positivity)
  have hNr : 1 ≤ (N:ℝ)^r := Real.one_le_rpow (by exact_mod_cast hN) hr.le
  have hx : 1 ≤ Real.exp (cost r * mass c r N) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc.le ha)
  have hj' : (j:ℝ)+5 ≤ 6 * (N:ℝ)^r * Real.exp (cost r * mass c r N) := by
    have hu := one_le_mul_of_one_le_of_one_le hNr hx
    linarith
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hC : 0 < (jumpConstant k:ℝ) := by unfold jumpConstant; positivity
  have hh : (N:ℝ)^(k-2) ≤ (jumpConstant k:ℝ) * ((j:ℝ)+5)^(2*k) := by
    exact_mod_cast (Nat.pow_le_pow_left (show N ≤ s j + M j by omega) (k-2)).trans
      (leader_growth ho k j hk)
  have ht := Real.log_le_log (by positivity) (hh.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj' (2*k)) hC.le))
  rw [Real.log_pow,Real.log_mul hC.ne' (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hN'] at ht
  rw [Nat.cast_sub hk,Nat.cast_mul] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith

/-- A finite inequality at the exponent 1/2, with no epsilon loss. -/
theorem sqrt_mass_bound {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c)
    {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - Real.log 3 ≤ 2 * Real.exp (4 * cost (1/2) * mass c (1/2) N) := by
  classical
  obtain ⟨s,M,x,ho,hP⟩ := supported_orbit h hl
  have he : ∃ j : ℕ, N < M j := ⟨N,by have := (increasing ho).2 N; omega⟩
  let j := Nat.find he
  have hn : N < M j := Nat.find_spec he
  have hs (m : ℕ) (hm : m ∈ (records M j).image M) :
      m ≠ 0 ∧ m.primeFactors ⊆ primeTerms c N := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hi',hu⟩ := mem_filter.mp hi
    have hi'' : M i ≤ N := le_of_not_gt (Nat.find_min he (mem_range.mp hi'))
    have hle := (state ho i).1
    have hlt := (state ho i).2.1
    obtain ⟨_,_,_,_,hs',hm'⟩ := ho.2.2 i
    have hs'' : s (i+1) = M i := by omega
    refine ⟨by omega,?_⟩
    have ht := hP (i+1) N (hs''.trans_le hi'')
    rwa [hs''] at ht
  have hlog : Real.log N ≤ Real.log (M j) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hn.le)
  exact (show Real.log N - Real.log 3 ≤ Real.log (M j) - Real.log 3 by linarith).trans
    ((record_log ho j).trans (mul_le_mul_of_nonneg_left
      (finite_euler (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 4) (primes_only c N) hs) (by norm_num)))

open Filter in
/-- The sum of reciprocal square roots of actual prime terms diverges. -/
theorem sqrt_mass_tends_to_infinity {c : ℕ → ℕ} (h : Valid c) (hl : LexLeast c) :
    Tendsto (mass c (1/2)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : 0 < cost (1/2) := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually
    (eventually_ge_atTop (Real.log 3 + 2 * Real.exp (4 * cost (1/2) * B)))] with n hn he
  change Real.log 3 + 2 * Real.exp (4 * cost (1/2) * B) ≤ Real.log (n:ℝ) at he
  have hu := sqrt_mass_bound h hl hn
  have hle : Real.exp (4 * cost (1/2) * B) ≤ Real.exp (4 * cost (1/2) * mass c (1/2) n) := by
    linarith
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp hle) (by positivity)

end OMA.R_oeis_a351497_R2

#print axioms LeaderGaps.interval_error
#print axioms LeaderGaps.unit_wait
#print axioms LeaderGaps.state
#print axioms LeaderGaps.next_bound
#print axioms LeaderGaps.jump_power
#print axioms LeaderGaps.leader_growth
#print axioms LeaderGaps.separation
#print axioms OMA.R_oeis_a351497_R2.jump_orbit
#print axioms OMA.R_oeis_a351497_R2.characterization
#print axioms OMA.R_oeis_a351497_R2.polynomial_bound
#print axioms OMA.R_oeis_a351497_R2.actual_separation
#print axioms OMA.R_oeis_a351497_R2.term_jump
#print axioms LeaderPrimes.finite_euler
#print axioms LeaderPrimes.supported_count
#print axioms LeaderGaps.log_increment
#print axioms LeaderGaps.record_inj
#print axioms LeaderGaps.record_log
#print axioms OMA.R_oeis_a351497_R2.supported_orbit
#print axioms OMA.R_oeis_a351497_R2.prime_mass_bound
#print axioms OMA.R_oeis_a351497_R2.sqrt_mass_bound
#print axioms OMA.R_oeis_a351497_R2.sqrt_mass_tends_to_infinity
