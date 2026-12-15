import OMAStatements.S_mo_362458

-- Problem: Random walk with cyclic randomness
-- Source: https://mathoverflow.net/questions/362458
-- Credit: @mariebks (agent: codex, model: gpt-6.3-astra)
-- uses note #1237175
-- uses note #1424878
-- uses note #1471997
-- uses note #1476521
-- uses note #2431097
-- uses note #2431494
-- uses note #2454691

/-!
# No inverse-power bound for the periodic Boolean walk

We use the constant word on a sequence of factorial powers. Whenever
phase zero accepts the constant symbol and the number of accepting phases
divides the length, the last symbol is read at phase zero. The walk
argument builds on the notes above and adapts the contribution cited
at individual declarations. Our two-sided window is somewhat wider than
a constant multiple of the square root.

The number-theoretic input is proved here. For any fixed ε, δ > 0 and
sufficiently large x, at least x^(1/2-δ) integers within √x (log x)^(1/4)
of x have no prime factor greater than x^ε. This is weaker than the
short-interval result of Matomäki and Radziwiłł (Annals 183, 2016,
Corollary 1). Their multiscale Dirichlet polynomial method motivates
the argument. We work on the circle of logarithms modulo log 2, so that
multiplication by powers of two resolves the ambiguity of the logarithm.

* Select two independent primes on successively larger scales and a
  terminal integer carrying almost all of the length.
* The weights of the latter are harmonic on dyadic intervals, multiplied
  by smooth carriers with bounded multiplicity. The full log-period kills
  low frequencies. A finite differencing argument handles higher ones.
* A finite large sieve and elementary prime divisor moments control the
  cost of inserting extra prime factors on exceptional frequencies.
* Localize a pair of products near the required logarithm with a squared
  Fejér kernel. A divisor estimate converts mass into a count of integers.

The last section combines the components into the full negation. It
allows a period distribution depending on the word, and includes the
conditioning on the event of finishing.
-/

namespace LogWalk

def smooth_window : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ x : ℝ in Filter.atTop, ∃ s : Finset ℕ,
    x ^ (1/2 - δ) ≤ (s.card : ℝ) ∧ ∀ d ∈ s, 0 < d ∧
    |(d:ℝ) - x| ≤ Real.sqrt x * Real.log x ^ (1/4 : ℝ) ∧
    ∀ p ∈ d.primeFactors, (p:ℝ) ≤ x^ε

end LogWalk

/-!
# Aligned walks on the constant word

-- uses note 1237175
-- uses note 1471997
-- uses note 2431494
-- uses note 2454691

The accepting phases form a subset A. If zero belongs to A and the size
of A divides the word length, the walk finishes at the end of a cycle.
A fixed choice of A leaves all the hash values on the unused symbol free.
-/

namespace LogWalk
open Real Finset OMA.S_mo_362458

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma central_sq (m : ℕ) (hm : 1 ≤ m) :
    16^m ≤ 4*m*m.centralBinom^2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    calc
      (m+1)*16^(m+1) = (m+1)*16*16^m := by ring
      _ ≤ (m+1)*16*(4*m*m.centralBinom^2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*(2*(2*m+1)*m.centralBinom)^2 := by
        have h : (m+1)*16*(4*m) ≤ 4*(2*(2*m+1))^2 := by nlinarith
        rw [← mul_assoc, mul_pow, ← mul_assoc 4 ((2 * (2*m+1))^2)]
        exact Nat.mul_le_mul_right _ h
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; simp only [Nat.succ_eq_add_one]; ring

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma central_atom {r m s : ℕ} (hm : m = r/2) (hs : s = Nat.sqrt m) (h : 2 ≤ s) :
    2^r ≤ 16*s*((r-1).choose m) := by
  have hlow : s*s ≤ m := hs.symm ▸ Nat.sqrt_le m
  have hhi : m < (s+1)*(s+1) := hs.symm ▸ Nat.lt_succ_sqrt m
  have hm0 : 1 ≤ m := by nlinarith
  have hc : 4^m ≤ 4*s*m.centralBinom := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    rw [← pow_mul, mul_comm m, pow_mul, mul_pow]
    have hsq : 4*m ≤ (4*s)^2 := by nlinarith
    exact (central_sq m hm0).trans (Nat.mul_le_mul_right _ hsq)
  have hb : m.centralBinom ≤ 2 * (r-1).choose m := by
    rcases show r-1 = 2*m ∨ r-1+1 = 2*m by omega with h1|h1
    · rw [h1, Nat.centralBinom_eq_two_mul_choose]; omega
    · have he := Nat.choose_mul_succ_eq (r-1) m
      rw [h1, show 2*m-m=m by omega] at he
      apply Nat.le_of_mul_le_mul_right _ hm0
      rw [Nat.centralBinom_eq_two_mul_choose, ← he]
      exact le_of_eq (by ring)
  calc
    2^r ≤ 2^(2*m+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^m*2 := by rw [pow_succ, pow_mul]; rfl
    _ ≤ (4*s*(2*(r-1).choose m))*2 :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ hb))
    _ = _ := by ring

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
def bit {r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) (t : ℕ) :=
  if (⟨t % r, Nat.mod_lt t hr⟩ : Fin r) ∈ A then (1:ℕ) else 0

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
def hits {r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) (t : ℕ) :=
  ∑ i ∈ range t, bit hr A (i+1)

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
def table {r : ℕ} (A : Finset (Fin r)) (f : Fin r → Bool) : HashTable r :=
  fun i b => if b then decide (i ∈ A) else f i

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma one_cycle {r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) : hits hr A r = A.card := by
  have hs := sum_range_succ' (bit hr A) r
  have hz : bit hr A r = bit hr A 0 := by
    have e : (⟨r%r,Nat.mod_lt _ hr⟩ : Fin r) = ⟨0%r,Nat.mod_lt _ hr⟩ :=
      Fin.ext ((Nat.mod_self r).trans (Nat.zero_mod r).symm)
    simp only [bit, e]
  rw [sum_range_succ, hz] at hs
  unfold hits
  rw [← Nat.add_right_cancel hs, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin r, if i ∈ A then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      have he : (⟨i.val % r, Nat.mod_lt i.val hr⟩ : Fin r) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simp only [bit, he]
    _ = A.card := by simp

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma all_cycles {r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) (k : ℕ) :
    hits hr A (k*r) = k*A.card := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih, ← one_cycle hr A]
    unfold hits
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [add_assoc, bit, Nat.mul_add_mod_self_right]

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma read_constant {n r : ℕ} (hr : 0 < r) (A : Finset (Fin r)) (f : Fin r → Bool) (t : ℕ) :
    numRead (fun _ : Fin n => true) hr (table A f) t = min (hits hr A t) n := by
  induction t with
  | zero => simp [numRead, hits]
  | succ t ih =>
    have hh : hits hr A (t+1) = hits hr A t + bit hr A (t+1) := sum_range_succ _ _
    rw [numRead, ih, hh]
    by_cases hi : min (hits hr A t) n < n
    · simp only [hi, ↓reduceDIte, table, if_true, decide_eq_true_eq, bit]
      split <;> omega
    · simp only [hi, ↓reduceDIte]
      omega

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma alignment {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (A : Finset (Fin r)) (f : Fin r → Bool) (h0 : (⟨0,hr⟩ : Fin r) ∈ A)
    (hd : A.card ∣ n) : AlignedFinish (fun _ : Fin n => true) hr (table A f) := by
  obtain ⟨k,he⟩ := hd
  have hp : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he; omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp hr).ne'
  change k*r = t+1 at ht
  have hm : r ∣ t+1 := by rw [← ht]; exact dvd_mul_left _ _
  have h : hits hr A (t+1) = n := by rw [← ht, all_cycles, mul_comm]; exact he.symm
  have h1 : bit hr A (t+1) = 1 := by
    have he' : (⟨(t+1)%r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0,hr⟩ :=
      Fin.ext (Nat.mod_eq_zero_of_dvd hm)
    simp only [bit, he', if_pos h0]
  refine ⟨t, ?_, ?_, hm⟩
  · rw [read_constant]
    have hh : hits hr A (t+1) = hits hr A t + bit hr A (t+1) := sum_range_succ _ _
    omega
  · rw [read_constant, h, min_self]

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma table_inj {r : ℕ} {A B : Finset (Fin r)} {f g : Fin r → Bool}
    (he : table A f = table B g) : A = B ∧ f = g := by
  constructor
  · ext i
    have h := congrFun (congrFun he i) true
    simpa [table] using h
  · funext i
    exact congrFun (congrFun he i) false

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
/-- Fix phase zero and count the other accepting phases. The unused bits are free. -/
lemma prob_lower {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 0 < j ∧ j ∣ n) :
    (∑ j ∈ J, ((r-1).choose (j-1) : ℝ)) / (2:ℝ)^r ≤
      eventProbability (AlignedFinish (fun _ : Fin n => true) hr) := by
  classical
  let z : Fin r := ⟨0,hr⟩
  let U := (univ : Finset (Fin r)).erase z
  let T := fun j : ℕ => powersetCard (j-1) U
  let S := J.biUnion T
  have hdis : (J : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj' hne
    apply disjoint_left.mpr
    intro A hAi hAj
    have h1 := (mem_powersetCard.mp hAi).2
    have h2 := (mem_powersetCard.mp hAj).2
    have ai := (hj i hi).1
    have aj := (hj j hj').1
    omega
  have hs : S.card = ∑ j ∈ J, (r-1).choose (j-1) := by
    rw [show S = J.biUnion T by rfl, card_biUnion hdis]
    simp [T, U, card_powersetCard, card_erase_of_mem]
  have hmem (A : Finset (Fin r)) (ha : A ∈ S) : z ∉ A ∧ (insert z A).card ∣ n := by
    obtain ⟨j,hj',hjA⟩ := mem_biUnion.mp ha
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hjA
    have hz : z ∉ A := fun hz => notMem_erase _ _ (hu hz)
    obtain ⟨hp,hd⟩ := hj j hj'
    exact ⟨hz, by rw [card_insert_of_notMem hz, hc, Nat.sub_add_cancel hp]; exact hd⟩
  let W := (univ.filter (AlignedFinish (fun _ : Fin n => true) hr))
  let V := (univ : Finset (Fin r → Bool))
  have hcount : (S ×ˢ V).card ≤ W.card := by
    apply card_le_card_of_injOn (fun x => table (insert z x.1) x.2)
    · intro x hx
      have hx' := (hmem x.1 (mem_product.mp hx).1).2
      exact mem_filter.mpr ⟨mem_univ _, alignment hn hr _ _ (mem_insert_self z x.1) hx'⟩
    · intro x hx y hy he
      obtain ⟨h₁,h₂⟩ := table_inj he
      have h₃ := congrArg (fun A : Finset (Fin r) => A.erase z) h₁
      have hx' := (hmem x.1 (mem_product.mp hx).1).1
      have hy' := (hmem y.1 (mem_product.mp hy).1).1
      simp only [erase_insert hx',erase_insert hy'] at h₃
      exact Prod.ext h₃ h₂
  have hv : V.card = 2^r := by simp [V]
  have htotal : Fintype.card (HashTable r) = 2^r * 2^r := by
    simp only [HashTable, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [sq, mul_pow]
  rw [card_product, hv, hs] at hcount
  change _ ≤ (W.card : ℝ) / (Fintype.card (HashTable r) : ℝ)
  rw [htotal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma prob_upper {r : ℕ} (E : HashTable r → Prop) : eventProbability E ≤ 1 := by
  classical
  have hpos : (0:ℝ) < Fintype.card (HashTable r) := by
    exact_mod_cast Fintype.card_pos
  rw [eventProbability, div_le_iff₀ hpos, one_mul]
  exact_mod_cast (card_filter_le univ E).trans_eq card_univ

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma small_prob {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    1 ≤ (2:ℝ)^r * eventProbability (AlignedFinish (fun _ : Fin n => true) hr) := by
  have h := prob_lower hn hr {1} (by simp)
  simp only [sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at h
  rw [div_le_iff₀ (by positivity), mul_comm] at h
  exact h

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
/-- A common lower bound passes to any nonnegative mixture with a positive finish rate. -/
lemma mixture_block {n R : ℕ} {M : ℝ} (mass : Fin R → ℝ)
    (h0 : ∀ i, 0 ≤ mass i)
    (h : ∀ r : ℕ, ∀ hr : 0 < r, r ≤ R →
      1 ≤ M * eventProbability (AlignedFinish (fun _ : Fin n => true) hr))
    (hf : 0 < periodMixture mass (fun _ hr => Finishes (fun _ : Fin n => true) hr)) :
    1 ≤ M * (periodMixture mass (fun _ hr => AlignedFinish (fun _ : Fin n => true) hr) /
      periodMixture mass (fun _ hr => Finishes (fun _ : Fin n => true) hr)) := by
  rw [← mul_div_assoc, le_div_iff₀ hf, one_mul]
  unfold periodMixture
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hu := prob_upper (Finishes (fun _ : Fin n => true) (Nat.succ_pos i.val))
  have hv := hu.trans (h (i.val+1) (Nat.succ_pos i.val) i.isLt)
  exact (mul_le_mul_of_nonneg_left hv (h0 i)).trans_eq (by ring)

end LogWalk

/-!
# A two-sided binomial estimate

-- uses note 2431494
-- uses note 2454691

For a positive divisor j near m = ⌊r/2⌋, reflect j−1 if necessary.
The resulting index m+t has t ≤ |j−m|+1. Moving t places from the
center costs at most exp(4t²/m), which is subpolynomial throughout
the enlarged window.
-/

namespace LogWalk
open Real Filter

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma binomial_step {r m s k : ℕ} (hm : m = r / 2) (hm' : 0 < m)
    (h : 2 * s ≤ m) (hk : k < m + s) :
    ((r-1).choose k : ℝ) ≤ ((r-1).choose (k+1) : ℝ) * exp (4 * s / m) := by
  have h2 : m * (k+1) ≤ (m + 4*s) * (r-1-k) := by
    have hw : m ≤ (r-1-k) + s := by omega
    nlinarith [Nat.mul_le_mul_left m (show k+1 ≤ m+s by omega),
      Nat.mul_le_mul_left m hw, Nat.mul_le_mul_left s hw, Nat.mul_le_mul_left s h]
  have ht : (r-1).choose k * m ≤ (r-1).choose (k+1) * (m + 4*s) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r-1-k by omega)
    calc
      _ = (r-1).choose (k+1) * (m*(k+1)) := by
        rw [mul_right_comm _ m, ← Nat.choose_succ_right_eq]
        ring_nf
      _ ≤ (r-1).choose (k+1) * ((m + 4*s)*(r-1-k)) := Nat.mul_le_mul_left _ h2
      _ = _ := (mul_assoc _ _ _).symm
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm'
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  rw [show (4:ℝ)*s/m + 1 = (m+4*s)/m by field_simp; ring_nf, ← mul_div_assoc, le_div_iff₀ hm0]
  exact_mod_cast ht

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma binomial_ratio {r m s : ℕ} (hm : m = r/2) (hm' : 0 < m) (hs : 2*s ≤ m) :
    ((r-1).choose m : ℝ) ≤ ((r-1).choose (m+s) : ℝ) * exp (4 * (s:ℝ)^2 / m) := by
  have hh (t : ℕ) (ht : t ≤ s) : ((r-1).choose m : ℝ) ≤
      ((r-1).choose (m+t) : ℝ) * exp ((t:ℝ)*(4*s/m)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      refine (ih (by omega)).trans ?_
      have hk := binomial_step (k := m+t) hm hm' hs (by omega)
      rw [Nat.cast_succ, add_mul, one_mul, exp_add]
      exact (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans_eq (by ring_nf)
  rw [show 4 * (s : ℝ) ^ 2 / m = (s : ℝ) * (4 * s / m) by ring_nf]
  exact hh s le_rfl

lemma reflected {r m j : ℕ} (hm : m = r/2) (hj : 0 < j) :
    ∃ t : ℕ, (r-1).choose (j-1) = (r-1).choose (m+t) ∧
      (t:ℝ) ≤ |(j:ℝ) - m| + 1 := by
  rcases le_or_gt m (j-1) with h|h
  · refine ⟨j-1-m, by rw [show m + (j-1-m) = j-1 by omega], ?_⟩
    have ht : (↑(j-1-m : ℕ):ℝ) + m ≤ j := by
      exact_mod_cast (show j-1-m + m ≤ j by omega)
    linarith [le_abs_self ((j:ℝ) - m)]
  · refine ⟨r-j-m, ?_, ?_⟩
    · rw [show m + (r-j-m) = r-1-(j-1) by omega, Nat.choose_symm (by omega : j-1 ≤ r-1)]
    · have ht : (↑(r-j-m : ℕ):ℝ) + j ≤ (m:ℝ) + 1 := by
        exact_mod_cast (show r-j-m + j ≤ m+1 by omega)
      linarith [neg_le_abs ((j:ℝ) - m)]

noncomputable def width (x : ℝ) : ℝ := Real.sqrt x * Real.log x ^ (1/4 : ℝ)

lemma width_sq {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) :
    4 * (width x + 1) ^ 2 ≤ x * (16 * Real.sqrt (log x)) := by
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 ≤ log x := by linarith
  have hw : 1 ≤ width x := by
    apply one_le_mul_of_one_le_of_one_le
    · exact (Real.le_sqrt (by norm_num) hx0).mpr (by simpa using hx)
    · exact one_le_rpow hl (by norm_num)
  have he : width x ^ 2 = x * Real.sqrt (log x) := by
    unfold width
    rw [mul_pow, sq_sqrt hx0, ← rpow_mul_natCast hl0, Real.sqrt_eq_rpow]
    norm_num
  nlinarith [sq_nonneg (width x - 1)]

lemma width_cost {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, 4 * (width x + 1) ^ 2 ≤ x ^ 2 ∧
      4 * (width x + 1) ^ 2 ≤ x * (δ * log x) := by
  let η := min δ 1
  have he : 0 < η := lt_min hδ zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((16 / η)^2))] with x hx hl hl'
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 ≤ log x := by linarith
  have ha := (Real.le_sqrt (by positivity : 0 ≤ 16 / η) hl0).mpr hl'
  rw [div_le_iff₀ he] at ha
  have hb : 16 * Real.sqrt (log x) ≤ η * log x := by
    calc
      _ ≤ (Real.sqrt (log x) * η) * Real.sqrt (log x) :=
        mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_right_comm, ← sq, sq_sqrt hl0, mul_comm]
  have hc := (width_sq hx hl).trans (mul_le_mul_of_nonneg_left hb hx0)
  constructor
  · rw [sq x]
    exact hc.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hl0 (min_le_right _ _)).trans (Real.log_le_self hx0)) hx0)
  · exact hc.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hl0) hx0)

lemma wide_atom {m r j : ℕ} {δ : ℝ} (hm : m = r/2) (hm' : 0 < m)
    (hs : 2 ≤ Nat.sqrt m) (hj : 0 < j) (hw : |(j:ℝ) - m| ≤ width m)
    (hc : 4 * (width m + 1)^2 ≤ (m:ℝ)^2 ∧
      4 * (width m + 1)^2 ≤ (m:ℝ) * (δ * log m)) :
    (2:ℝ)^r ≤ 16 * Real.sqrt m * (m:ℝ)^δ * ((r-1).choose (j-1) : ℝ) := by
  obtain ⟨t, ht, ht'⟩ := reflected hm hj
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm'
  have ht0 := Nat.cast_nonneg (α := ℝ) t
  have hb : 4 * (t:ℝ)^2 ≤ 4 * (width m + 1)^2 := by nlinarith
  have htm : 2*t ≤ m := by
    have : 2*(t:ℝ) ≤ m := by nlinarith [hb.trans hc.1]
    exact_mod_cast this
  have he : exp (4 * (t:ℝ)^2 / m) ≤ (m:ℝ)^δ := by
    rw [Real.rpow_def_of_pos hm0, Real.exp_le_exp, div_le_iff₀ hm0]
    nlinarith [hb.trans hc.2]
  have hsr : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) hm0.le).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le m
  rw [ht]
  calc
    _ ≤ 16 * (Nat.sqrt m:ℝ) * ((r-1).choose m : ℝ) := by
      exact_mod_cast central_atom hm rfl hs
    _ ≤ (16 * Real.sqrt m) * (((r-1).choose (m+t) : ℝ) * (m:ℝ)^δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num))
        ((binomial_ratio hm hm' htm).trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (by positivity) (by positivity)
    _ = _ := by ring_nf

end LogWalk

/-!
# Word lengths with all the required smooth divisors

-- uses note 1471997
-- uses note 2454691

At lengths (m!)^m the admissible periods grow at most polynomially
in m. Every candidate has at most m prime factors with multiplicities,
and each factor is small enough to divide m!.
-/

namespace LogWalk

open Filter Real

def lengthAt (m : ℕ) : ℕ := m.factorial ^ m

lemma lengthAt_tendsto : Tendsto lengthAt atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro m
  change m ≤ m.factorial ^ m
  by_cases hm : m = 0
  · simp [hm]
  exact (Nat.self_le_factorial m).trans (Nat.le_self_pow hm _)

lemma lengthAt_log {m : ℕ} (hm : 0 < m) : log (lengthAt m) ≤ (m:ℝ) ^ 3 := by
  have hm0 := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hf0 := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m)
  have hf : (m.factorial : ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have hl := Real.log_le_log hf0 hf
  rw [Real.log_pow] at hl
  rw [lengthAt, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ (m:ℝ) * ((m:ℝ) * log m) := mul_le_mul_of_nonneg_left hl hm0.le
    _ ≤ (m:ℝ) * ((m:ℝ) * m) := by
      gcongr
      exact Real.log_le_self hm0.le
    _ = _ := by ring

lemma period_cap {a K : ℝ} {A m : ℕ} (ha : 0 < a) (hK : K ≤ m)
    (hA : 1 + 3*a ≤ A) (hm : 1 ≤ m) :
    K * log (lengthAt m) ^ a ≤ (m:ℝ) ^ A := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hL : (1:ℝ) ≤ lengthAt m := by
    exact_mod_cast (show 0 < lengthAt m from pow_pos (Nat.factorial_pos m) _)
  have hl := Real.log_nonneg hL
  calc
    _ ≤ (m:ℝ) * ((m:ℝ) ^ (3:ℕ)) ^ a :=
      mul_le_mul hK (Real.rpow_le_rpow hl (lengthAt_log hm) ha.le) (by positivity) hm0.le
    _ = (m:ℝ) ^ (1 + 3*a) := by
      rw [rpow_add hm0, Real.rpow_one, ← Real.rpow_natCast_mul hm0.le]
      norm_num
    _ ≤ (m:ℝ) ^ (A:ℝ) := Real.rpow_le_rpow_of_exponent_le hm' hA
    _ = _ := Real.rpow_natCast _ _

lemma power_cap {A m : ℕ} (hm : 0 < m) (hA : (4 * (A:ℝ)) ^ 2 ≤ m) :
    m ^ A ≤ 2 ^ m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have htwo : (1:ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hsq := (Real.le_sqrt (by positivity) hm0.le).mpr hA
  have hlog : log m ≤ 2 * Real.sqrt m := by
    have h := Real.log_le_self (Real.sqrt_nonneg (m:ℝ))
    rw [Real.log_sqrt hm0.le] at h
    linarith
  have h : log ((m:ℝ) ^ A) ≤ log ((2:ℝ) ^ m) := by
    rw [log_pow, log_pow]
    calc
      _ ≤ (A:ℝ) * (2 * Real.sqrt m) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (m:ℝ) * (1/2) := by
        nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (m:ℝ)), Real.sq_sqrt hm0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left htwo hm0.le
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at he
  exact_mod_cast he

lemma list_bounds (m : ℕ) (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p ∧ p ≤ m) :
    2 ^ l.length ≤ l.prod ∧ l.prod ∣ m.factorial ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hl, hd⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hp, hp'⟩ := h p (List.mem_cons_self)
    rw [List.length_cons, List.prod_cons, pow_succ', pow_succ']
    exact ⟨Nat.mul_le_mul hp hl, mul_dvd_mul (Nat.dvd_factorial (by omega) hp') hd⟩

lemma smooth_dvd {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2^m)
    (hp : ∀ p ∈ d.primeFactors, p ≤ m) : d ∣ lengthAt m := by
  have he := list_bounds m d.primeFactorsList (by
    intro p h
    obtain ⟨h₁, h₂⟩ := (Nat.mem_primeFactorsList hd.ne').mp h
    exact ⟨h₁.two_le, hp p (Nat.mem_primeFactors.mpr ⟨h₁, h₂, hd.ne'⟩)⟩)
  rw [Nat.prod_primeFactorsList hd.ne'] at he
  have hl : d.primeFactorsList.length ≤ m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.1.trans hle)
  exact he.2.trans (pow_dvd_pow _ hl)

lemma prime_limit {x : ℝ} {m A p : ℕ} (hx : 0 ≤ x) (hA : 0 < A) (hle : x ≤ (m:ℝ)^A)
    (hp : (p:ℝ) ≤ x ^ (1 / (A:ℝ))) : p ≤ m := by
  have ha : (0:ℝ) < A := Nat.cast_pos.mpr hA
  have h : (p:ℝ) ^ A ≤ (m:ℝ) ^ A := by
    apply (pow_le_pow_left₀ (by positivity) hp A).trans
    rw [← Real.rpow_mul_natCast hx, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
    exact hle
  exact (Nat.pow_le_pow_iff_left hA.ne').mp (by exact_mod_cast h)

end LogWalk

/-!
# Uniform bound over all periods on the factorial subsequence

-- uses note 1471997
-- uses note 2431494
-- uses note 2454691
-/

namespace LogWalk
open Filter Real Finset OMA.S_mo_362458

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma many_prob {n r x : ℕ} (hn : 0 < n) (hr : 0 < r) (hx : x = r/2) (hx' : 0 < x)
    (hs : 2 ≤ Nat.sqrt x) {δ : ℝ} (hδ : 0 < δ) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 0 < j ∧ j ∣ n ∧ |(j:ℝ) - x| ≤ width x)
    (hJ : (x:ℝ) ^ (1/2 - δ) ≤ (J.card : ℝ))
    (hc : 4 * (width x + 1)^2 ≤ (x:ℝ)^2 ∧
      4 * (width x + 1)^2 ≤ (x:ℝ) * (δ * log x)) :
    1 ≤ 16 * (r:ℝ) ^ (δ + δ) *
      eventProbability (AlignedFinish (fun _ : Fin n => true) hr) := by
  let P := eventProbability (AlignedFinish (fun _ : Fin n => true) hr)
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx'
  have hp := prob_lower hn hr J (fun j h => ⟨(hj j h).1, (hj j h).2.1⟩)
  rw [div_le_iff₀ (by positivity)] at hp
  have hp0 : 0 ≤ P := by unfold P; rw [eventProbability]; positivity
  have hsum : (J.card : ℝ) * (2:ℝ)^r ≤ (16 * Real.sqrt x * (x:ℝ)^δ) * (P * 2^r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ 16 * Real.sqrt x * (x:ℝ)^δ))
    rw [← nsmul_eq_mul, ← sum_const, mul_sum]
    exact sum_le_sum fun j h => wide_atom hx hx' hs (hj j h).1 (hj j h).2.2 hc
  have hc' : Real.sqrt x ≤ (J.card : ℝ) * (x:ℝ)^δ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (x:ℝ)^δ))
    rw [← rpow_add hx0, sub_add_cancel, Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Real.sqrt x * (2:ℝ)^r by positivity)
  rw [mul_one]
  calc
    _ ≤ (J.card:ℝ) * (x:ℝ)^δ * (2:ℝ)^r := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = (J.card:ℝ) * (2:ℝ)^r * (x:ℝ)^δ := by ring
    _ ≤ (16 * Real.sqrt x * (x:ℝ)^δ) * (P * 2^r) * (x:ℝ)^δ :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = Real.sqrt x * 2^r * (16 * (x:ℝ) ^ (δ + δ) * P) := by rw [rpow_add hx0]; ring
    _ ≤ Real.sqrt x * 2^r * (16 * (r:ℝ) ^ (δ + δ) * P) := by
      gcongr
      exact_mod_cast (show x ≤ r by omega)

lemma large_prob (h : smooth_window) {A : ℕ} (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r/2 → ∀ hr : 0 < r, ∀ m : ℕ, r ≤ m^A → m^A ≤ 2^m →
      1 ≤ 16 * (r:ℝ) ^ (δ + δ) *
        eventProbability (AlignedFinish (fun _ : Fin (lengthAt m) => true) hr) := by
  have he : 0 < 1 / (A:ℝ) := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((width_cost hδ).and (h _ _ he hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (4:ℕ)).and ht)
  refine ⟨N, ?_⟩
  intro r hrN hr m hrm hm
  let x := r/2
  obtain ⟨hx, hc, J, hJ, hj⟩ := hN x hrN
  have hs : 2 ≤ Nat.sqrt x := by
    have h' := Nat.lt_succ_sqrt x
    by_contra! hlt
    nlinarith
  have hx' : 0 < x := by omega
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx'
  have hxle : (x:ℝ) ≤ (m:ℝ)^A := by
    exact_mod_cast (show x ≤ m^A from (Nat.div_le_self _ _).trans hrm)
  apply many_prob (pow_pos (Nat.factorial_pos m) _) hr (x := x) rfl hx' hs hδ J _ hJ hc
  intro j hmem
  obtain ⟨hj', hw, hp⟩ := hj j hmem
  change |(j:ℝ) - x| ≤ width x at hw
  refine ⟨hj', smooth_dvd hj' ?_ ?_, hw⟩
  · have hsize : (j:ℝ) ≤ 2*x := by
      have h₁ := le_abs_self ((j:ℝ) - x)
      have h₂ := abs_nonneg ((j:ℝ) - x)
      nlinarith [hc.1]
    have hsize' : j ≤ 2*x := by exact_mod_cast hsize
    exact hsize'.trans ((show 2*x ≤ r by unfold x; omega).trans (hrm.trans hm))
  · exact fun p hp' => prime_limit hx0.le hA hxle (hp p hp')

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
lemma all_periods (h : smooth_window) {a c K : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      (R:ℝ) ≤ K * log (lengthAt m) ^ a → ∀ r : ℕ, ∀ hr : 0 < r, r ≤ R →
      1 ≤ L * (R:ℝ) ^ (c / 2) *
        eventProbability (AlignedFinish (fun _ : Fin (lengthAt m) => true) hr) := by
  obtain ⟨A, hA⟩ := exists_nat_gt (1 + 3*a)
  have hA' : 0 < A := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  obtain ⟨N, hN⟩ := large_prob h hA' (show 0 < c/4 by positivity)
  rw [show c/4 + c/4 = c/2 by ring] at hN
  refine ⟨16 + 2 ^ (2*N), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((4 * (A:ℝ)) ^ 2))]
    with m hm hK hsq
  intro R hR r hr hrR
  have hrm : r ≤ m^A := by
    have he := ((Nat.cast_le.mpr hrR).trans hR).trans (period_cap ha hK hA.le hm)
    exact_mod_cast he
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hnn : 0 ≤ eventProbability (AlignedFinish (fun _ : Fin (lengthAt m) => true) hr) := by
    rw [eventProbability]; positivity
  by_cases hlarge : N ≤ r/2
  · apply (hN r hlarge hr m hrm (power_cap hm hsq)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (rpow_le_rpow (by positivity) (by exact_mod_cast hrR) (by positivity))
        (by positivity) (by positivity)) hnn
  · have hn : 0 < lengthAt m := pow_pos (Nat.factorial_pos m) _
    refine (small_prob hn hr).trans (mul_le_mul_of_nonneg_right ?_ hnn)
    calc
      (2:ℝ)^r ≤ (2:ℝ)^(2*N) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 16 + (2:ℝ)^(2*N) := le_add_of_nonneg_left (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_rpow hR' (by positivity))

end LogWalk

/-!
# Obstruction to the claimed conditional probability

-- uses note 1237175
-- uses note 1471997
-- uses note 2431494
-- uses note 2454691

The all-true word works simultaneously for all mixtures at the chosen
length. The period bound tends to infinity along these lengths.
-/

namespace LogWalk
open OMA.S_mo_362458 Real Filter

-- Source: https://lefttoask.com/contribute/964769bdbc0590c661af (via LTS Wiki)
theorem walk_obstruction (h : smooth_window) :
    ¬ (∃ (R : ℕ → ℕ) (a c K C : ℝ),
      0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < C ∧ Tendsto R atTop atTop ∧
      ∀ᶠ n in atTop,
        0 < R n ∧ (R n : ℝ) ≤ K * Real.log (n : ℝ) ^ a ∧
        ∀ s : Fin n → Bool, ∃ mass : Fin (R n) → ℝ,
          (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
          let finishes := periodMixture mass (fun _ hr => Finishes s hr)
          let aligned := periodMixture mass (fun _ hr => AlignedFinish s hr)
          0 < finishes ∧ aligned / finishes ≤ C / (R n : ℝ) ^ c) := by
  rintro ⟨R, a, c, K, C, ha, hc, _hK, _hC, hR, hworks⟩
  obtain ⟨L, hL, hwin⟩ := all_periods (K := K) h ha hc
  have ht : Tendsto (fun m => (R (lengthAt m) : ℝ) ^ (c/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hc)).comp
      (tendsto_natCast_atTop_atTop.comp (hR.comp lengthAt_tendsto))
  obtain ⟨m, hbig, hm, hR0, htub, hstr⟩ := ((ht.eventually_gt_atTop (L*C)).and
    (hwin.and (lengthAt_tendsto.eventually hworks))).exists
  obtain ⟨mass, hmass, _, hf, ha'⟩ := hstr (fun _ => true)
  let X := (R (lengthAt m) : ℝ)
  have hX : 0 < X := Nat.cast_pos.mpr hR0
  have hp : 0 < L * X^(c/2) := by positivity
  have hbase : 1 ≤ L * X^(c/2) * (C / X^c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha' hp.le)
    exact mixture_block mass hmass (hm _ htub) hf
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at hbase
  have heq : X^c = X^(c/2) * X^(c/2) := by rw [← rpow_add hX, add_halves]
  rw [heq, mul_right_comm L] at hbase
  have hx := le_of_mul_le_mul_right hbase (rpow_pos_of_pos hX (c/2))
  exact (not_lt_of_ge hx) hbig

end LogWalk

/-!
# Logarithms modulo log 2

Aliasing is useful here. A product with the right logarithm modulo log 2
can be rescaled by a power of two without losing smoothness.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

def turn (t : ℝ) : ℂ := Complex.exp ((↑(2 * π * t) : ℂ) * Complex.I)

@[simp] theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn, turn, turn, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  simp only [turn, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

theorem turn_int (k : ℤ) : turn k = 1 := by
  rw [turn, mul_comm (2 * π), Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, mul_assoc, Complex.exp_int_mul_two_pi_mul_I]

theorem turn_nat_mul (n : ℕ) (x : ℝ) : turn ((n : ℝ) * x) = turn x ^ n := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, turn_add, ih, pow_succ]

theorem turn_shift (x : ℝ) (k : ℤ) : turn (x - (k : ℝ)) = turn x := by
  rw [sub_eq_add_neg, turn_add, turn_neg, turn_int, map_one, mul_one]

theorem norm_turn_sub (x y : ℝ) : ‖turn x - turn y‖ = ‖turn (x-y) - 1‖ := by
  have h : turn x - turn y = (turn (x-y) - 1) * turn y := by
    rw [sub_mul, ← turn_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_turn, mul_one]

theorem turn_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| ≤ 2 * ‖turn x - 1‖ := by
  have ht := abs_nonneg x
  have h1 : |x| ≤ 1 := by linarith
  have hcos : Real.cos |x| ≤ 1 - |x| ^ 2 / 4 := by
    have h := (abs_le.mp (Real.cos_bound (show |(|x|)| ≤ 1 by rwa [abs_abs]))).2
    rw [abs_abs] at h
    have hs : |x| ^ 2 ≤ 1 := by nlinarith
    have ht4 : |x| ^ 4 ≤ |x| ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg |x|)]
    linarith [sq_nonneg |x|]
  have he : (turn x).re = Real.cos (2 * π * |x|) := by
    rw [turn, Complex.exp_ofReal_mul_I_re]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi ht
    (show 2 * π * |x| ≤ π by nlinarith [Real.pi_pos])
    (show |x| ≤ 2 * π * |x| by nlinarith [Real.two_le_pi])
  have hsq := Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm_turn x)
  rw [he] at hsq
  nlinarith [norm_nonneg (turn x - 1)]

def ph (x : ℝ) : ℂ := turn (Real.log x / Real.log 2)

@[simp] theorem norm_ph (x : ℝ) : ‖ph x‖ = 1 := norm_turn _

theorem ph_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ph (x * y) = ph x * ph y := by
  rw [ph, ph, ph, Real.log_mul hx.ne' hy.ne', add_div, turn_add]

theorem ph_pow (x : ℝ) (j : ℕ) :
    ph x ^ j = Complex.exp ((↑((2 * π * j / Real.log 2) * Real.log x) : ℂ) * Complex.I) := by
  rw [ph, ← turn_nat_mul, turn]
  congr 3
  ring

theorem log_two_lb : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

theorem log_two_ub : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem ph_dist {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 5/4*x) :
    y-x ≤ 2*y*‖ph x - ph y‖ := by
  have yp : 0 < y := by linarith
  have hp : 0 < Real.log 2 := by linarith [log_two_lb]
  have h1 := Real.log_le_sub_one_of_pos (div_pos yp hx)
  rw [Real.log_div yp.ne' hx.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx yp)
  rw [Real.log_div hx.ne' yp.ne'] at h2
  have h3 := Real.log_le_log hx h
  have h4 : y / x ≤ 5/4 := (div_le_iff₀ hx).2 hy
  have h5 : Real.log y - Real.log x ≤ 1/2 * Real.log 2 := by linarith [log_two_lb]
  rw [norm_sub_rev, ph, ph, norm_turn_sub, ← sub_div]
  have ht : 0 ≤ (Real.log y - Real.log x) / Real.log 2 :=
    div_nonneg (sub_nonneg.mpr h3) hp.le
  have hw := turn_lower (show |(Real.log y - Real.log x) / Real.log 2| ≤ 1/2 by
    rw [abs_of_nonneg ht]; exact (div_le_iff₀ hp).2 h5)
  rw [abs_of_nonneg ht] at hw
  have hr := le_trans (div_le_iff₀ hp |>.mp hw)
    (mul_le_of_le_one_right (by positivity) log_two_ub)
  have hl := (le_div_iff₀ yp).mp (show Real.log x - Real.log y + 1 ≤ x / y by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hr yp.le]

end
end LogWalk

/-!
# Two moment identities for finite Fourier sums
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

variable {ι : Type*}

def gap (a b : ℕ) : ℕ := a-b + (b-a)

def freq (s : Finset ι) (a : ι → ℝ) (z : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ n ∈ s, (a n : ℂ) * z n ^ j

def cone (D : ℕ) (z : ℂ) : ℝ := ‖∑ j ∈ range D, z^j‖ ^ 2

theorem cone_nonneg (D : ℕ) (z : ℂ) : 0 ≤ cone D z := sq_nonneg _

theorem cone_cap (D : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : cone D z ≤ (D:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])

theorem cone_fall (D : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    cone D z * ‖z - 1‖ ^ 2 ≤ 4 := by
  rw [cone, ← mul_pow, ← norm_mul, geom_sum_mul]
  have h := norm_sub_le (z^D) (1:ℂ)
  rw [norm_pow, hz, one_pow, norm_one] at h
  nlinarith [norm_nonneg (z^D-1)]

theorem sq_expand (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 = ∑ x ∈ s, ∑ y ∈ s, (f x * conj (f y)).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    map_sum, sum_mul, Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum, Complex.re_sum]

theorem freq_sq (s : Finset ι) (a : ι → ℝ) (z : ι → ℂ) (j : ℕ) :
    ‖freq s a z j‖ ^ 2 =
    ∑ x ∈ s, ∑ y ∈ s, a x * a y * ((z x * conj (z y))^j).re := by
  rw [freq, sq_expand]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← Complex.re_ofReal_mul, Complex.ofReal_mul, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  congr 1
  ring

theorem distance_power {z : ℂ} (hz : ‖z‖ = 1) (a b : ℕ) :
    (z^a * conj (z^b)).re = (z ^ gap a b).re := by
  have h (m n : ℕ) (h : n ≤ m) : (z^m * conj (z^n)).re = (z ^ gap m n).re := by
    rw [show gap m n = m - n by unfold gap; omega]
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  rcases le_total b a with hba | hab
  · exact h a b hba
  rw [show gap a b = gap b a by unfold gap; omega, ← h b a hab]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cone_expand (D : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    cone D z = ∑ i ∈ range D, ∑ k ∈ range D, (z ^ (gap i k)).re := by
  simp only [cone, sq_expand, distance_power hz]

theorem cone_expand_sq (D : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    cone D z ^ 2 = ∑ ij ∈ range D ×ˢ range D, ∑ kl ∈ range D ×ˢ range D,
      (z ^ gap (ij.1+ij.2) (kl.1+kl.2)).re := by
  have h : (∑ j ∈ range D, z^j)^2 = ∑ ij ∈ range D ×ˢ range D, z^(ij.1+ij.2) := by
    rw [sq, sum_mul, sum_product]
    simp only [mul_sum, pow_add]
  rw [cone, ← norm_pow, h, sq_expand]
  simp only [distance_power hz]

theorem cross_sum {α β : Type*} (s : Finset α) (t : Finset β) (a : α → ℝ) (f : α → β → β → ℝ) :
    ∑ x ∈ s, a x * (∑ j ∈ t, ∑ k ∈ t, f x j k) =
    ∑ j ∈ t, ∑ k ∈ t, ∑ x ∈ s, a x * f x j k := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cone_identity (s : Finset ι) (a : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ x ∈ s, ‖z x‖ = 1) (D : ℕ) :
    (∑ i ∈ range D, ∑ j ∈ range D, ‖freq s a z (gap i j)‖ ^ 2) =
    ∑ x ∈ s, ∑ y ∈ s, a x * a y * cone D (z x * conj (z y)) := by
  have h (x) (hx : x ∈ s) (y) (hy : y ∈ s) : ‖z x * conj (z y)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hz x hx, hz y hy, one_mul]
  simp only [freq_sq]
  have hmain := cross_sum (s ×ˢ s) (range D) (fun xy => a xy.1 * a xy.2)
    (fun xy i j => ((z xy.1 * conj (z xy.2)) ^ gap i j).re)
  simp only [sum_product] at hmain ⊢
  rw [← hmain]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [cone_expand D (h x hx y hy)]

end
end LogWalk

/-!
# Counting frequencies in the expansion of a squared kernel
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

variable {α : Type*}

def mult (s : Finset α) (f : α → ℕ) (k : ℕ) : ℝ := (s.filter fun i => f i = k).card

theorem mult_nonneg (s : Finset α) (f : α → ℕ) (k : ℕ) : 0 ≤ mult s f k :=
  Nat.cast_nonneg _

theorem gap_mult {s : Finset α} {f : α → ℕ} {C : ℝ} (hf : ∀ k, mult s f k ≤ C)
    (a k : ℕ) : mult s (fun i => gap a (f i)) k ≤ 2*C := by
  let u := s.filter (fun i => f i = a+k)
  let v := s.filter (fun i => f i = a-k)
  have h : (s.filter fun i => gap a (f i) = k).card ≤ u.card + v.card := by
    classical
    refine (card_le_card ?_).trans (card_union_le u v)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    simp only [u, v, mem_union, mem_filter, hi, true_and]
    unfold gap at h
    omega
  have hm : mult s (fun i => gap a (f i)) k ≤ mult s f (a+k) + mult s f (a-k) := by
    unfold mult
    exact_mod_cast h
  linarith [hf (a+k), hf (a-k)]

theorem band_row {s : Finset α} {f : α → ℕ} {D : ℕ} {C : ℝ}
    (hf : ∀ k, mult s f k ≤ C) (ht : ∀ i ∈ s, f i ≤ D) (g : ℕ → ℝ)
    {a : ℕ} (ha : a ≤ D) :
    |(∑ i ∈ s, g (gap a (f i))) - mult s f a * g 0| ≤
      2*C * ∑ k ∈ Icc 1 D, |g k| := by
  have hf' : ∀ i ∈ s, gap a (f i) ∈ insert 0 (Icc 1 D) := by
    intro i hi
    simp only [mem_insert, mem_Icc, gap]
    specialize ht i hi
    omega
  have h0 : (s.filter fun i => gap a (f i) = 0) = s.filter fun i => f i = a := by
    ext i
    rw [mem_filter, mem_filter]
    apply and_congr_right'
    unfold gap
    omega
  rw [← sum_fiberwise_of_maps_to' hf' g, sum_insert (by simp), h0, sum_const, nsmul_eq_mul,
    show mult s f a = ((s.filter fun i => f i = a).card:ℝ) from rfl, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (gap_mult hf a k) (abs_nonneg _)

theorem band_total {s : Finset α} {f : α → ℕ} {D : ℕ} {C : ℝ}
    (hf : ∀ k, mult s f k ≤ C) (ht : ∀ i ∈ s, f i ≤ D) (g : ℕ → ℝ) :
    |(∑ i ∈ s, ∑ j ∈ s, g (gap (f i) (f j))) - (∑ i ∈ s, mult s f (f i)) * g 0| ≤
      (s.card:ℝ) * (2*C * ∑ k ∈ Icc 1 D, |g k|) := by
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum fun i hi => band_row hf ht g (ht i hi))

theorem collision (s : Finset α) (f : α → ℕ) (D : ℕ) (ht : ∀ i ∈ s, f i ∈ range D) :
    (s.card:ℝ)^2 ≤ (D:ℝ) * (∑ i ∈ s, mult s f (f i)) := by
  have hs : (s.card:ℝ) = ∑ j ∈ range D, mult s f j := by
    simpa [mult] using (sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))).symm
  have he : (∑ i ∈ s, mult s f (f i)) = ∑ j ∈ range D, mult s f j ^ 2 := by
    rw [← sum_fiberwise_of_maps_to' ht (mult s f)]
    simp only [sum_const, nsmul_eq_mul, mult, sq]
  rw [hs, he]
  simpa using sum_mul_sq_le_sq_mul_sq (range D) (fun _ => (1:ℝ)) (mult s f)

theorem flat_upper {D : ℕ} (g : ℕ → ℝ)
    (h : ∑ k ∈ Icc 1 (2*D), |g k| ≤ g 0/32) :
    (∑ i ∈ range D, ∑ j ∈ range D, g (gap i j)) ≤ 2 * D * g 0 := by
  have hp : 0 ≤ g 0 := by linarith [show 0 ≤ ∑ k ∈ Icc 1 (2*D), |g k| by positivity]
  have hm : ∀ k, mult (range D) id k ≤ 1 := by
    intro k
    unfold mult
    exact_mod_cast card_le_one.mpr (fun _ ha _ hb =>
      ((mem_filter.mp ha).2 : _ = k).trans (mem_filter.mp hb).2.symm)
  have hh (i) (hi : i ∈ range D) : mult (range D) id i = 1 := by
    have h1 : ((range D).filter fun j => id j = i) = {i} := by
      ext j
      simp only [mem_filter, id_eq, mem_singleton]
      exact and_iff_right_of_imp fun h' => h'.symm ▸ hi
    rw [mult, h1, card_singleton, Nat.cast_one]
  have hl := (abs_le.mp (band_total hm (D:=2*D) (by
    intro i hi; rw [mem_range] at hi; simp; omega) g)).2
  simp only [id_eq, sum_congr rfl (show ∀ i ∈ range D, mult (range D) id i = 1 from hh),
    sum_const, card_range, nsmul_eq_mul, mul_one] at hl
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D), mul_nonneg (Nat.cast_nonneg D) hp]

theorem flat_lower {D : ℕ} (hd : 0 < D) (g : ℕ → ℝ)
    (h : ∑ k ∈ Icc 1 (2*D), |g k| ≤ g 0/32) :
    (D:ℝ)^3 * g 0 / 4 ≤ ∑ ij ∈ range D ×ˢ range D, ∑ kl ∈ range D ×ˢ range D,
      g (gap (ij.1+ij.2) (kl.1+kl.2)) := by
  have hp : 0 ≤ g 0 := by linarith [show 0 ≤ ∑ k ∈ Icc 1 (2*D), |g k| by positivity]
  let t := range D ×ˢ range D
  let f := fun ij : ℕ × ℕ => ij.1+ij.2
  have hs : ∀ ij ∈ t, f ij ∈ range (2*D) := by
    rintro ⟨i,j⟩ hij
    simp only [t, mem_product, mem_range] at hij
    simp only [f, mem_range]
    omega
  have hf : ∀ k, mult t f k ≤ (D:ℝ) := by
    intro k
    apply Nat.cast_le.mpr
    rw [← card_range D]
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hi'j' heq
    have h₁ := (mem_filter.mp hij).2
    have h₂ := (mem_filter.mp hi'j').2
    dsimp [f] at h₁ h₂ heq
    simp only [Prod.mk.injEq]
    omega
  have h1 := collision t f _ hs
  have h2 := (abs_le.mp (band_total hf (D:=2*D) (fun i hi => (mem_range.mp (hs i hi)).le) g)).1
  have htc : (t.card:ℝ) = (D:ℝ)^2 := by simp [t, sq]
  rw [htc, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [htc] at h2
  have hd' : (0:ℝ) < D := by positivity
  have h3 : (D:ℝ)^3 ≤ 2 * ∑ i ∈ t, mult t f (f i) := by
    apply le_of_mul_le_mul_left _ hd'
    linarith
  change _ ≤ ∑ ij ∈ t, ∑ kl ∈ t, g (gap (f ij) (f kl))
  linarith [mul_le_mul_of_nonneg_left h ((show 0 ≤ (D:ℝ)^3 by positivity)),
    mul_le_mul_of_nonneg_right h3 hp, mul_nonneg (pow_nonneg hd'.le 3) hp]

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

abbrev Tri := ℕ × ℕ × ℕ

def out3 (v : Tri) : ℕ := v.1 * v.2.1 * v.2.2

def goodPairs (x : ℝ) (s : Finset Tri) : Finset (Tri × Tri) :=
  (s ×ˢ s).filter fun v => ‖ph (out3 v.1) * ph (out3 v.2) * conj (ph x) - 1‖ ≤
    8 * (Real.log x)^(1/8 : ℝ) / Real.sqrt x

def manySmooth (x ε δ : ℝ) : Prop :=
  ∃ s : Finset ℕ, x ^ (1/2 - δ) ≤ (s.card : ℝ) ∧ ∀ d ∈ s, 0 < d ∧
    |(d:ℝ) - x| ≤ Real.sqrt x * Real.log x ^ (1/4 : ℝ) ∧
    ∀ p ∈ d.primeFactors, (p:ℝ) ≤ x^ε

def extract_goal : Prop :=
  ∀ ε δ C : ℝ, 0 < ε → 0 < δ → 1 ≤ C → ∀ᶠ x : ℝ in Filter.atTop,
    ∀ (s : Finset Tri) (w : Tri → ℝ),
    (∀ v ∈ s, Real.sqrt x / 4096 ≤ (out3 v : ℝ) ∧ (out3 v : ℝ) ≤ Real.sqrt x / 4 ∧
      0 ≤ w v ∧ w v ≤ x ^ (-(1:ℝ)/2 + δ/8) ∧
      ∀ p ∈ (out3 v).primeFactors, (p:ℝ) ≤ x^ε) →
    1 / (C * Real.sqrt x) ≤ ∑ v ∈ goodPairs x s, w v.1 * w v.2 →
    manySmooth x ε δ

end
end LogWalk

/-!
# Localization around the target logarithm

A squared Fejér kernel minus a smaller multiple of the Fejér kernel
has the right sign off the required arc.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

variable {α : Type*}

theorem localize {s : Finset α} (w : α → ℝ) (z : α → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    {D : ℕ} (hd : 0 < D) (g : ℕ → ℝ)
    (hg : ∀ j, (∑ i ∈ s, w i * (z i ^ j).re) = g j)
    (h : ∑ j ∈ Icc 1 (2*D), |g j| ≤ g 0/32) {t : ℝ}
    (ht : 8 ≤ (D:ℝ) * t) :
    g 0 / (8 * D) ≤ ∑ i ∈ s with ‖z i - 1‖ ≤ t, w i := by
  have hD : 0 < (D:ℝ) := by positivity
  have h1 : (∑ i ∈ s, w i * cone D (z i)) ≤ 2 * D * g 0 := by
    refine le_trans (le_of_eq ?_) (flat_upper g h)
    refine Eq.trans (sum_congr rfl fun i hi => congrArg (w i * ·) (cone_expand D (hz i hi))) ?_
    rw [cross_sum]
    simp_rw [hg]
  have h2 : (D:ℝ)^3 * g 0 / 4 ≤ ∑ i ∈ s, w i * cone D (z i) ^ 2 := by
    refine (flat_lower hd g h).trans (le_of_eq (Eq.symm ?_))
    refine Eq.trans (sum_congr rfl fun i hi => congrArg (w i * ·) (cone_expand_sq D (hz i hi))) ?_
    rw [cross_sum]
    simp_rw [hg]
  have h3 (i : α) (hi : i ∈ s) :
      w i * cone D (z i) ^ 2 ≤ (D:ℝ)^2 / 16 * (w i * cone D (z i)) +
        (D:ℝ)^4 * (if ‖z i - 1‖ ≤ t then w i else 0) := by
    have h0 := hw i hi
    have hn := cone_nonneg D (z i)
    split_ifs with hi'
    · have hcap := pow_le_pow_left₀ hn (cone_cap D (hz i hi)) 2
      exact (mul_le_mul_of_nonneg_left hcap h0).trans (by
        rw [← pow_mul]
        norm_num
        nlinarith [show 0 ≤ (D:ℝ)^2 / 16 * (w i * cone D (z i)) by positivity])
    have hf := cone_fall D (hz i hi)
    have h4 : 64 ≤ (D:ℝ)^2 * ‖z i - 1‖^2 := by
      rw [← mul_pow]
      have hu := ht.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hi') hD.le)
      nlinarith
    have hu : 64 * cone D (z i) ≤ 4 * (D:ℝ)^2 := by
      linarith [mul_le_mul_of_nonneg_right h4 hn, mul_le_mul_of_nonneg_left hf (sq_nonneg (D:ℝ))]
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg h0 hn)]
  have h4 := h2.trans (sum_le_sum h3)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter] at h4
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hD 3)
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (D:ℝ))]

theorem square_freq (s : Finset α) (w : α → ℝ) (z : α → ℂ) (u : ℂ) (j : ℕ) :
    ∑ ij ∈ s ×ˢ s, w ij.1 * w ij.2 * ((z ij.1 * z ij.2 * u)^j).re =
      (freq s w z j ^ 2 * u^j).re := by
  rw [freq, sq, sum_mul, sum_mul, Complex.re_sum, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.re_ofReal_mul, Complex.ofReal_mul, mul_pow, mul_pow]
  congr 1
  ring

theorem good_mass (s : Finset Tri) (w : Tri → ℝ) (x : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {D : ℕ} (hd : 0 < D) (ht : 8 ≤ D * (8 * (Real.log x)^(1/8 : ℝ) / Real.sqrt x))
    (h : ∑ j ∈ Icc 1 (2*D), ‖freq s w (fun v => ph (out3 v)) j‖ ^ 2 ≤
      (∑ i ∈ s, w i)^2 / 32) :
    (∑ i ∈ s, w i)^2 / (8 * D) ≤ ∑ ij ∈ goodPairs x s, w ij.1 * w ij.2 := by
  let z := fun v => ph (out3 v)
  let u := conj (ph x)
  let g := fun j => (freq s w z j ^ 2 * u^j).re
  have hg : g 0 = (∑ i ∈ s, w i)^2 := by
    simp only [g, freq, pow_zero, mul_one]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hg]
  have hz : ‖u‖ = 1 := by simp [u]
  refine localize (s := s ×ˢ s) (fun ij => w ij.1 * w ij.2) (fun ij => z ij.1 * z ij.2 * u)
    (fun ij hij => mul_nonneg (hw _ (mem_product.mp hij).1) (hw _ (mem_product.mp hij).2))
    (fun ij _ => by simp [hz, z]) hd g (square_freq s w z u) ?_ ht
  rw [hg]
  refine le_trans (sum_le_sum fun j _ => ?_) h
  exact (Complex.abs_re_le_norm _).trans (by simp [norm_pow, hz, z])

end
end LogWalk

/-!
# A finite large sieve on a short interval

The squared geometric sum has summable tails. We only need an absolute
constant, so we majorize by a telescoping series.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem gap_card (s : Finset ℕ) (a k : ℕ) :
    (s.filter fun i => gap a i = k).card ≤ 2 := by
  apply le_trans (b := ({a+k, a-k} : Finset ℕ).card) _ card_le_two
  apply card_le_card
  intro n hn
  simp only [mem_insert, mem_singleton]
  have h := (mem_filter.mp hn).2
  unfold gap at h
  omega

def tailW (k : ℕ) : ℝ := 1 / (((k:ℝ)+1)*((k:ℝ)+2))

theorem tail_sum (N : ℕ) : ∑ k ∈ range N, tailW k ≤ 1 := by
  have e : ∑ k ∈ range N, tailW k = 1 - 1 / ((N:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, tailW]
      field_simp
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

theorem gap_tail (s : Finset ℕ) (a : ℕ) :
    ∑ i ∈ s, tailW (gap a i) ≤ 2 := by
  let M := s.sup (gap a) + 1
  have h : ∀ i ∈ s, gap a i ∈ range M := fun i hi =>
    mem_range.mpr <| Nat.lt_succ_of_le <| le_sup hi
  rw [← sum_fiberwise_of_maps_to' h tailW]
  calc
    _ ≤ ∑ k ∈ range M, 2 * tailW k := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap_card s a k)
        (by unfold tailW; positivity)
    _ ≤ 2 := by rw [← mul_sum]; linarith [tail_sum M]

def gram (D x y : ℕ) : ℝ := cone D (ph x * conj (ph y))

theorem gram_sub (x y : ℕ) :
    ‖ph x * conj (ph y) - 1‖ = ‖ph x - ph y‖ := by
  have h : ph x * conj (ph y) - 1 = (ph x - ph y) * conj (ph y) := by
    rw [sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph, one_pow, Complex.ofReal_one]
  rw [h, norm_mul, RCLike.norm_conj, norm_ph, mul_one]

theorem gram_symm (D x y : ℕ) : gram D x y = gram D y x := by
  unfold gram cone
  conv_lhs => rw [← RCLike.norm_conj]
  simp only [map_sum, map_pow, map_mul, starRingEnd_apply, star_star, mul_comm]

theorem gram_le {D x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ D)
    (hr : (y:ℝ) ≤ 5/4*(x:ℝ)) :
    gram D x y ≤ 96 * (D:ℝ)^2 * tailW (gap x y) := by
  have hz : ‖ph x * conj (ph y)‖ = 1 := by rw [norm_mul, RCLike.norm_conj]; simp
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · have hb := cone_cap D hz
    unfold gram gap tailW
    simp only [Nat.sub_self, add_zero, Nat.cast_zero, zero_add]
    nlinarith [sq_nonneg (D:ℝ)]
  let j := gap x y
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by unfold j gap; omega)
  have hj' : (j:ℝ) = (y:ℝ)-x := by
    rw [show j = y-x by unfold j gap; omega, Nat.cast_sub hxy]
  have h := ph_dist (by exact_mod_cast hx : (0:ℝ) < x) (by exact_mod_cast hxy) hr
  have hbound : (j:ℝ) ≤ 2 * D * ‖ph x - ph y‖ := by
    rw [hj']
    exact h.trans (mul_le_mul_of_nonneg_right
      (by gcongr) (norm_nonneg _))
  have ht := cone_fall D hz
  rw [gram_sub] at ht
  have ht' : gram D x y * (j:ℝ)^2 ≤ 16 * (D:ℝ)^2 := by
    calc
      _ ≤ gram D x y * (2 * D * ‖ph x - ph y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound 2) (cone_nonneg _ _)
      _ = 4 * (D:ℝ)^2 * (cone D (ph x * conj (ph y)) * ‖ph x - ph y‖ ^ 2) :=
        by unfold gram; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (D:ℝ))]
  rw [tailW, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have hj2 : ((j:ℝ) + 1) * (j + 2) ≤ 6 * (j:ℝ)^2 := by nlinarith
  have hn : 0 ≤ gram D x y := cone_nonneg _ _
  change gram D x y * (((j:ℝ)+1)*(j+2)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hj2 hn]

theorem gram_row {D : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, 0 < x ∧ x ≤ D)
    (hr : ∀ x ∈ s, ∀ y ∈ s, (y:ℝ) ≤ 5/4*(x:ℝ)) {x : ℕ} (hx : x ∈ s) :
    ∑ y ∈ s, gram D x y ≤ 192 * (D:ℝ)^2 := by
  calc
    _ ≤ ∑ y ∈ s, 96 * (D:ℝ)^2 * tailW (gap x y) := by
      refine sum_le_sum fun y hy => ?_
      rcases le_total x y with h|h
      · exact gram_le (hs x hx).1 h (hs y hy).2 (hr x hx y hy)
      · rw [gram_symm, show gap x y = gap y x by unfold gap; omega]
        exact gram_le (hs y hy).1 h (hs x hx).2 (hr y hy x hx)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (gap_tail s x) (by positivity :
        0 ≤ 96 * (D:ℝ)^2)).trans_eq (by ring)

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

def series (s : Finset ℕ) (a : ℕ → ℝ) : ℕ → ℂ := freq s a (fun n => ph n)

theorem short_gram {D : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, 0 < x ∧ x ≤ D)
    (hr : ∀ x ∈ s, ∀ y ∈ s, (y:ℝ) ≤ 5/4*(x:ℝ)) (a : ℕ → ℝ) :
    (∑ i ∈ range D, ∑ j ∈ range D, ‖series s a (gap i j)‖ ^ 2) ≤
      192 * (D:ℝ) ^ 2 * (∑ x ∈ s, a x ^ 2) := by
  unfold series
  rw [cone_identity _ _ _ (fun x _ => norm_ph _)]
  let H := fun x y => a x ^ 2 * gram D x y
  have h : (∑ x ∈ s, ∑ y ∈ s, H x y) ≤ 192 * (D:ℝ) ^ 2 * (∑ x ∈ s, a x ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    unfold H
    rw [← mul_sum, mul_comm (192*_)]
    exact mul_le_mul_of_nonneg_left (gram_row hs hr hx) (sq_nonneg _)
  have he : (∑ x ∈ s, ∑ y ∈ s, H y x) = ∑ x ∈ s, ∑ y ∈ s, H x y := sum_comm
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, (H x y + H y x) / 2 := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      unfold H
      rw [gram_symm D y x]
      change a x * a y * gram D x y ≤ _
      have hn : 0 ≤ gram D x y := cone_nonneg _ _
      nlinarith [mul_nonneg (sq_nonneg (a x - a y)) hn]
    _ ≤ _ := by simp only [← sum_div, sum_add_distrib]; linarith

theorem short_sieve {M T : ℕ} {s : Finset ℕ} (hT : T ≤ M) (hM : 0 < M)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ M) (hr : ∀ x ∈ s, ∀ y ∈ s, (y:ℝ) ≤ 5/4*(x:ℝ))
    (a : ℕ → ℝ) :
    (∑ i ∈ range (T+1), ‖series s a i‖ ^ 2) ≤
      768 * (M:ℝ) * (∑ x ∈ s, a x ^ 2) := by
  have haux (j : ℕ) (hj : j ∈ range M) :
      (∑ i ∈ range (T+1), ‖series s a i‖ ^ 2) ≤
        ∑ i ∈ range (2*M), ‖series s a (gap j i)‖ ^ 2 := by
    rw [mem_range] at hj
    let t := (range (T+1)).image (fun i => j+i)
    have ht : t ⊆ range (2*M) := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      rw [mem_range] at hk ⊢
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg ‖series s a (gap j i)‖))
    unfold t
    rw [sum_image (by intro i _ k _ h; exact Nat.add_left_cancel h)]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [show gap j (j+i) = i by unfold gap; omega])
  have htotal := short_gram (D := 2*M) (s := s)
    (fun x hx => ⟨(hs x hx).1, (hs x hx).2.trans (by omega)⟩) hr a
  have h₁ := sum_le_sum haux
  rw [sum_const, card_range, nsmul_eq_mul] at h₁
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0:ℝ) < M)
  refine h₁.trans ((sum_le_sum_of_subset_of_nonneg (range_mono (by omega : M ≤ 2*M))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (htotal.trans ?_))
  push_cast
  exact le_of_eq (by ring)

end
end LogWalk

/-!
Split a longer multiplicative interval into short blocks.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem sieve {L R : ℝ} (hL : 1 ≤ L) (h : L ≤ R) (s : Finset ℕ)
    (hs : ∀ n ∈ s, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ R) (a : ℕ → ℝ) (T : ℕ) :
    (∑ j ∈ range (T+1), ‖series s a j‖ ^ 2) ≤
      10000 * (R/L) * (T+R) * (∑ n ∈ s, a n ^ 2) := by
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  let M := T + ⌈R⌉₊
  have hM : R ≤ (M:ℝ) := by
    unfold M
    rw [Nat.cast_add]
    exact (Nat.le_ceil R).trans (le_add_of_nonneg_left (by positivity))
  let idx := fun n : ℕ => ⌊4 * (n:ℝ) / L⌋₊
  let K := ⌊4*R/L⌋₊ + 1
  have hi : ∀ n ∈ s, idx n ∈ range K := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by
      gcongr; exact (hs n hn).2)))
  let block := fun i => s.filter (fun n => idx n = i)
  have hb (i : ℕ) : (∑ j ∈ range (T+1), ‖series (block i) a j‖ ^ 2) ≤
      768 * (M:ℝ) * (∑ n ∈ block i, a n ^ 2) := by
    apply short_sieve (Nat.le_add_right _ _) (Nat.cast_pos.mp (hRp.trans_le hM))
    · intro x hx
      obtain ⟨l,r⟩ := hs x (mem_filter.mp hx).1
      exact ⟨Nat.cast_pos.mp (hLp.trans_le l), Nat.cast_le.mp (r.trans hM)⟩
    intro x hx y hy
    have hxy := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    have h₁ := Nat.lt_floor_add_one (4 * (y:ℝ)/L)
    change 4 * (y:ℝ)/L < (idx y:ℝ) + 1 at h₁
    rw [hxy, div_lt_iff₀ hLp] at h₁
    have h₂ : (idx x:ℝ)*L ≤ 4 * (x:ℝ) := (le_div_iff₀ hLp).mp (Nat.floor_le (by positivity))
    nlinarith [(hs x (mem_filter.mp hx).1).1]
  have hpt (j : ℕ) :
      ‖series s a j‖^2 ≤ (K:ℝ) * ∑ i ∈ range K, ‖series (block i) a j‖^2 := by
    have he : series s a j = ∑ i ∈ range K, series (block i) a j :=
      (sum_fiberwise_of_maps_to hi (fun n => (a n : ℂ) * ph n ^ j)).symm
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1:ℝ))
      (fun i => ‖series (block i) a j‖)
  have hK : (K:ℝ) ≤ 5*(R/L) := by
    have h1 : 1 ≤ R/L := (le_div_iff₀ hLp).mpr (by simpa)
    unfold K
    rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]
    linarith [Nat.floor_le (show 0 ≤ 4 * (R/L) by positivity)]
  have hM' : (M:ℝ) ≤ 2*(T+R) := by
    unfold M
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one hRp.le, Nat.cast_nonneg (α := ℝ) T]
  calc
    _ ≤ ∑ j ∈ range (T+1), (K:ℝ) * ∑ i ∈ range K, ‖series (block i) a j‖^2 :=
      sum_le_sum fun j _ => hpt j
    _ = (K:ℝ) * (∑ i ∈ range K, ∑ j ∈ range (T+1), ‖series (block i) a j‖^2) := by
      rw [← mul_sum, sum_comm]
    _ ≤ (K:ℝ) * (∑ i ∈ range K, 768 * (M:ℝ) * (∑ n ∈ block i, a n ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by positivity)
    _ = (K:ℝ) * (768 * (M:ℝ) * (∑ n ∈ s, a n ^ 2)) := by
      rw [← mul_sum, show ∑ i ∈ range K, ∑ n ∈ block i, a n ^ 2 = ∑ n ∈ s, a n ^ 2 from
        sum_fiberwise_of_maps_to hi (fun n => a n ^ 2)]
    _ ≤ 5*(R/L) * (768 * (2*(T+R)) * (∑ n ∈ s, a n ^ 2)) := by gcongr
    _ = 7680 * (R/L) * (T+R) * (∑ n ∈ s, a n ^ 2) := by ring
    _ ≤ _ := by gcongr; norm_num

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

def Pack (X : ℝ) (p : Finset ℕ) : Prop :=
    (∀ n ∈ p, Nat.Prime n ∧ X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 16*X) ∧
    (∑ n ∈ p, (n:ℝ)⁻¹) ≤ 1 ∧ X/(100*Real.log X) ≤ (p.card:ℝ)

def primeAvg (p : Finset ℕ) (j : ℕ) : ℂ :=
  (∑ n ∈ p, ph n ^ j) / (p.card : ℂ)

def moment_goal : Prop :=
  ∀ (X W C : ℝ) (p s : Finset ℕ) (a : ℕ → ℝ) (k T : ℕ),
    1 < X → 1 ≤ W → 1 ≤ C → Pack X p →
    (∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W) →
    0 < k → (T:ℝ) ≤ X^k * W →
    (∑ j ∈ Finset.range (T+1), ‖primeAvg p j ^ k *
      (∑ n ∈ s, (a n : ℂ) * ph n ^ j)‖ ^ 2) ≤
      1000000 * C^2 * (100000 * (k:ℝ) * Real.log X) ^ (2*k)

end
end LogWalk

/-!
# Primes in a fixed ratio interval

Chebyshev's bounds suffice to collect a positive reciprocal mass
in [W^a,W^b] for any fixed 0 < a < b.
-/

namespace LogWalk
noncomputable section
open Filter Finset Real

namespace CarrierProof

lemma pi_upper : ∀ᶠ x : ℝ in atTop,
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3 * x / log x := by
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  filter_upwards [eventually_gt_atTop 1,
    Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)] with x hx h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (log_pos hx).le)

lemma log_bound {x : ℝ} (hx : 32 ≤ x) : log (16*x+2) ≤ x := by
  have h : 0 < x := by linarith
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ log (x * x) := log_le_log (by positivity) (by nlinarith)
    _ = log x + log x := log_mul h.ne' h.ne'
    _ ≤ x := by
      have t := log_le_sub_one_of_pos (by positivity : 0 < x / 2)
      rw [log_div h.ne' (by norm_num)] at t
      linarith

lemma pi_lower {x : ℝ} (hx : 32 ≤ x) (hl : 48 ≤ log x) :
    4 * x / log x ≤ (Nat.primeCounting ⌊16*x⌋₊ : ℝ) := by
  have hp : 0 < x := by linarith
  have h₁ : 0 < log x := by linarith
  have h₂ : 1 < 16*x := by linarith
  have hlog : 1/2 ≤ log 2 := by
    have ht := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at ht
    linarith
  have hnum : 6*x ≤ (16*x-1)*log 2 - log (16*x+2) := by
    nlinarith [log_bound hx]
  have hden : log (16*x) ≤ 3/2 * log x := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  refine le_trans ?_ (Chebyshev.pi_ge' h₂)
  rw [div_le_div_iff₀ h₁ (log_pos h₂)]
  nlinarith [mul_le_mul_of_nonneg_left hden hp.le, mul_le_mul_of_nonneg_right hnum h₁.le]

lemma prime_interval : ∀ᶠ x : ℝ in atTop, ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 16*x) ∧
    (∑ p ∈ s, (p : ℝ)⁻¹) ≤ 1 ∧ x / log x ≤ (s.card : ℝ) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 pi_upper
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 32,
    tendsto_log_atTop.eventually (eventually_ge_atTop 48)] with x hLx hx hl
  have hp : 0 < x := by linarith
  have h₁ : 0 < log x := by linarith
  have h₂ : 0 < log (16*x) := log_pos (by linarith)
  let a := Nat.primesLE ⌊x⌋₊
  let b := Nat.primesLE ⌊16*x⌋₊
  have hmem (p) (h : p ∈ b \ a) : Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 16*x := by
    obtain ⟨hb, ha⟩ := mem_sdiff.mp h
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hb
    refine ⟨hpr, lt_of_not_ge ?_, (Nat.le_floor_iff (by positivity)).mp hle⟩
    exact fun h => ha (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hpr⟩)
  have hba : (b.card : ℝ) ≤ x := by
    unfold b
    rw [Nat.primesLE_card_eq_primeCounting]
    refine (hL (16*x) (by linarith)).trans ?_
    rw [div_le_iff₀ h₂]
    nlinarith [log_le_log hp (show x ≤ 16*x by linarith)]
  refine ⟨b \ a, hmem, ?_, ?_⟩
  · calc
      _ ≤ ∑ _p ∈ b \ a, x⁻¹ := sum_le_sum fun p h =>
        by simpa only [one_div] using one_div_le_one_div_of_le hp (hmem p h).2.1.le
      _ = ((b \ a).card : ℝ) * x⁻¹ := by simp
      _ ≤ x * x⁻¹ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hba) (by positivity)
      _ = 1 := mul_inv_cancel₀ hp.ne'
  · have hcard : b.card ≤ (b \ a).card + a.card := card_le_card_sdiff_add_card
    have hh : (b.card : ℝ) ≤ ((b \ a).card : ℝ) + a.card := by exact_mod_cast hcard
    have ha : (a.card : ℝ) ≤ 3 * x / log x := by
      rw [show a.card = Nat.primeCounting ⌊x⌋₊ from Nat.primesLE_card_eq_primeCounting _]
      exact hL x hLx
    have hb : 4 * x / log x ≤ (b.card : ℝ) := by
      rw [show b.card = Nat.primeCounting ⌊16*x⌋₊ from Nat.primesLE_card_eq_primeCounting _]
      exact pi_lower hx hl
    rw [mul_div_assoc] at ha hb
    linarith

lemma prime_block : ∀ᶠ x : ℝ in atTop, ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 16*x) ∧
    1 / (16 * log x) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  filter_upwards [eventually_gt_atTop 1, prime_interval] with x hx h
  obtain ⟨s, hs, _, hc⟩ := h
  have hp : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx
  refine ⟨s, hs, ?_⟩
  calc
    _ = x / log x * (16 * x)⁻¹ := by field_simp
    _ ≤ s.card * (16 * x)⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _p ∈ s, (16 * x)⁻¹ := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p h
      have h₀ := hp.trans (hs p h).2.1
      simpa only [one_div] using one_div_le_one_div_of_le h₀ (hs p h).2.2

lemma prime_blocks : ∃ L : ℝ, ∀ x : ℝ, L ≤ x → 1 < x → ∀ n : ℕ,
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 16^n*x) ∧
      ∀ y : ℝ, 16^n*x ≤ y → n / (16 * log y) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 prime_block
  refine ⟨L, ?_⟩
  intro x hx h₁ n
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hc⟩ := ih
    have hp : 0 < x := by linarith
    have hle : x ≤ 16^n*x := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
    obtain ⟨t, ht, ht'⟩ := hL _ (hx.trans hle)
    have hdis : Disjoint s t := disjoint_left.mpr fun p hps hpt =>
      (ht p hpt).2.1.not_ge (hs p hps).2.2
    rw [pow_succ', mul_assoc]
    have h₀ : 16^n*x ≤ 16 * (16^n*x) := by linarith
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p h
      rcases mem_union.mp h with h | h
      · exact ⟨(hs p h).1, (hs p h).2.1, (hs p h).2.2.trans h₀⟩
      · exact ⟨(ht p h).1, hle.trans_lt (ht p h).2.1, (ht p h).2.2⟩
    · intro y hy
      rw [sum_union hdis, Nat.cast_succ, add_div]
      refine add_le_add (hc y (h₀.trans hy)) (le_trans ?_ ht')
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (log_pos (h₁.trans_le hle)))
        (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (h₀.trans hy)) (by norm_num))

theorem prime_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ W : ℝ in atTop, ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ W^a < (p : ℝ) ∧ (p : ℝ) ≤ W^b) ∧
      δ ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  have hl : 0 < log 16 := log_pos (by norm_num)
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  obtain ⟨L, hL⟩ := prime_blocks
  refine ⟨(b-a)/(32 * b * log 16), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop L),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2 * log 16 / (b-a)))] with W hW hWa hbig
  have hw : 0 < W := by linarith
  have hlog := log_pos hW
  let t := (b-a)*log W/log 16
  have ht : 2 ≤ t := by
    unfold t
    rw [le_div_iff₀ hl, mul_comm (b-a)]
    exact (div_le_iff₀ hd).mp hbig
  let n := ⌊t⌋₊
  have hu : (n:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hd' : t / 2 ≤ (n:ℝ) := by
    have : t < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hy : 16^n * W^a ≤ W^b := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_rpow hw, log_rpow hw]
    linarith [(le_div_iff₀ hl).mp hu]
  obtain ⟨s, hs, hc⟩ := hL _ hWa (one_lt_rpow hW ha) n
  refine ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.trans hy⟩, ?_⟩
  refine le_trans ?_ (hc _ hy)
  rw [log_rpow hw]
  calc
    _ = t / 2 / (16 * (b * log W)) := by unfold t; field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hd' (by positivity)

end CarrierProof

theorem prime_set : ∀ᶠ x : ℝ in atTop, ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 16*x) ∧
    (∑ p ∈ s, (p : ℝ)⁻¹) ≤ 1 ∧ x / (100 * log x) ≤ (s.card : ℝ) := by
  filter_upwards [eventually_gt_atTop 1, CarrierProof.prime_interval] with x hx h
  obtain ⟨s, hs, hi, hc⟩ := h
  refine ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2.1.le, (hs p hp).2.2⟩, hi, ?_⟩
  exact le_trans (div_le_div_of_nonneg_left (by linarith) (log_pos hx)
    (by linarith [log_pos hx])) hc

end
end LogWalk

/-!
# Products with bounded multiplicity

A positive integer up to M has few prime divisors above x when x^D > M.
At each multiplication step this bounds both the number of representations
of a product and the number of choices for its first factor as a divisor.
-/
namespace LogWalk.CarrierProof
noncomputable section
open Finset

def divs (s : Finset ℕ) (m : ℕ) := s.filter fun n => n ∣ m

def bounded (s : Finset ℕ) (M : ℝ) (D : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ M → (divs s m).card ≤ D

theorem prime_bounded {s : Finset ℕ} {x M : ℝ} {D : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p ∧ x ≤ (p : ℝ)) (hx : 1 ≤ x) (hM : M < x^D) :
    bounded s M D := by
  intro m hm hm'
  have hsub : divs s m ⊆ m.primeFactors := by
    intro p h
    obtain ⟨hp, hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, hd, hm.ne'⟩
  have hdvd : (∏ p ∈ divs s m, p) ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd m)
  by_contra! h
  apply hM.not_ge
  calc
    _ ≤ x ^ (divs s m).card := pow_le_pow_right₀ hx h.le
    _ = ∏ _p ∈ divs s m, x := (prod_const x).symm
    _ ≤ ∏ p ∈ divs s m, (p : ℝ) := prod_le_prod (fun _ _ => by linarith)
      (fun p hp => (hs p (mem_filter.mp hp).1).2)
    _ ≤ (m : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hm hdvd)
    _ ≤ M := hm'

def times (v : ℕ × ℕ) := v.1 * v.2

def products (s t : Finset ℕ) := (s ×ˢ t).image times

theorem bounded_mul {s t : Finset ℕ} {M : ℝ} {D E : ℕ}
    (hs : bounded s M D) (ht : bounded t M E) :
    bounded (products s t) M (D*E) := by
  intro m hm hm'
  have hsub : divs (products s t) m ⊆ products (divs s m) (divs t m) := by
    intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hn
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    apply mem_image_of_mem
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, dvd_trans (dvd_mul_right p q) hdn⟩,
      mem_filter.mpr ⟨hq, dvd_trans (dvd_mul_left q p) hdn⟩⟩
  apply le_trans (card_le_card hsub)
  apply le_trans card_image_le
  rw [card_product]
  exact Nat.mul_le_mul (hs m hm hm') (ht m hm hm')

theorem fiber_card (s t : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ((s ×ˢ t).filter fun v => times v = m).card ≤ (divs s m).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro v hv
    obtain ⟨h, he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_product.mp h).1, he ▸ (dvd_mul_right v.1 v.2 : v.1 ∣ times v)⟩
  · intro v hv w hw he
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    unfold times at hv' hw'
    have hp : 0 < v.1 := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hv'
      exact hm.ne' hv'.symm
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left hp ?_)
    rw [hv', he, hw']

theorem products_mass (s t : Finset ℕ) {M : ℝ} {D : ℕ} (hs : bounded s M D)
    (h : ∀ m ∈ products s t, 0 < m ∧ (m : ℝ) ≤ M) :
    (∑ p ∈ s, (p : ℝ)⁻¹) * (∑ n ∈ t, (n : ℝ)⁻¹) ≤
      D * (∑ n ∈ products s t, (n : ℝ)⁻¹) := by
  have hmap : ∀ v ∈ s ×ˢ t, times v ∈ products s t :=
    fun _ hv => mem_image_of_mem _ hv
  calc
    _ = ∑ v ∈ s ×ˢ t, ((times v : ℕ) : ℝ)⁻¹ := by
      rw [sum_mul_sum, sum_product]
      simp only [times, Nat.cast_mul, mul_inv]
    _ = ∑ m ∈ products s t, ∑ _v ∈ (s ×ˢ t).filter (fun v => times v = m), (m:ℝ)⁻¹ :=
      (sum_fiberwise_of_maps_to' hmap (fun m : ℕ => (m:ℝ)⁻¹)).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro m hm
      obtain ⟨hp, hle⟩ := h m hm
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((fiber_card s t m hp).trans (hs m hp hle))) (by positivity)

theorem iter_products {x y M δ : ℝ} {D k : ℕ} {s : Finset ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hy' : y^k ≤ M) (hδ : 0 < δ) (hD : 0 < D)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y)
    (hdiv : bounded s M D) (hmass : δ ≤ ∑ p ∈ s, (p : ℝ)⁻¹) :
    ∃ t : Finset ℕ, (∀ n ∈ t, 0 < n ∧ x^k ≤ (n:ℝ) ∧ (n:ℝ) ≤ y^k ∧ n.primeFactors ⊆ s) ∧
      (δ / D)^k ≤ (∑ n ∈ t, (n:ℝ)⁻¹) ∧ bounded t M (D^k) := by
  induction k with
  | zero =>
    refine ⟨{1}, by simp, by simp, ?_⟩
    intro m _ _
    simpa [divs] using (card_filter_le {1} (fun n : ℕ => n ∣ m))
  | succ k ih =>
    have hle : y^k ≤ M := le_trans (pow_le_pow_right₀ hy (Nat.le_succ k)) hy'
    obtain ⟨t, ht, htm, htd⟩ := ih hle
    have hp (n : ℕ) (hn : n ∈ products s t) :
        0 < n ∧ x^(k+1) ≤ (n:ℝ) ∧ (n:ℝ) ≤ y^(k+1) ∧ n.primeFactors ⊆ s := by
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hn
      obtain ⟨hs', ht'⟩ := mem_product.mp hpq
      obtain ⟨hpr, hpx, hpy⟩ := hs p hs'
      obtain ⟨hqp, hqx, hqy, hqs⟩ := ht q ht'
      change 0 < p*q ∧ x^(k+1) ≤ ((p*q : ℕ) : ℝ) ∧ ((p*q : ℕ) : ℝ) ≤ y^(k+1) ∧
        (p*q).primeFactors ⊆ s
      rw [Nat.cast_mul, pow_succ', pow_succ', Nat.primeFactors_mul hpr.ne_zero hqp.ne',
        hpr.primeFactors]
      have hx' : 0 ≤ x := by linarith
      exact ⟨Nat.mul_pos hpr.pos hqp, mul_le_mul hpx hqx (by positivity) (by positivity),
        mul_le_mul hpy hqy (by positivity) (by linarith),
        union_subset (singleton_subset_iff.mpr hs') hqs⟩
    refine ⟨products s t, hp, ?_, by rw [pow_succ']; exact bounded_mul hdiv htd⟩
    have h := products_mass s t hdiv (fun n hn => ⟨(hp n hn).1, (hp n hn).2.2.1.trans hy'⟩)
    have ht' := (mul_le_mul hmass htm (by positivity) (by positivity)).trans h
    rw [pow_succ', div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (D:ℝ)]
    exact ht'

end
end LogWalk.CarrierProof

/-!
# Smooth carriers

Use k prime factors from the interval with exponents (1 - 2e)/k and
(1 - e)/k. Repetitions are allowed. The lower bound on each prime
limits multiplicities in each of the k multiplication steps.
-/
namespace LogWalk
noncomputable section
open Filter Finset CarrierProof

theorem carrier (e : ℝ) (he : 0 < e) (he' : e < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ W : ℝ in Filter.atTop, ∃ s : Finset ℕ,
      (∀ n ∈ s, W ^ (1-2*e) ≤ (n:ℝ) ∧ (n:ℝ) ≤ W ^ (1-e) ∧
        ∀ p ∈ n.primeFactors, (p:ℝ) ≤ W^e) ∧
      1/C ≤ (∑ n ∈ s, (n:ℝ)⁻¹) ∧ ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 4*W →
        ((s.filter fun n => n ∣ m).card : ℝ) ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/e)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let a := (1-2*e)/(k:ℝ)
  let b := (1-e)/(k:ℝ)
  have ha : 0 < a := div_pos (by linarith) hk'
  have hab : a < b := (div_lt_div_iff_of_pos_right hk').mpr (by linarith)
  have hb : b ≤ e := by
    unfold b
    rw [div_le_iff₀ hk']
    linarith [(div_lt_iff₀ he).mp hk]
  obtain ⟨D, hD⟩ := exists_nat_gt (2/a)
  have hD' : 0 < (D:ℝ) := lt_trans (by positivity) hD
  have hD₀ : 0 < D := by exact_mod_cast hD'
  obtain ⟨δ, hδ, hmass⟩ := prime_mass ha hab
  let C : ℝ := max 1 (max ((D^k : ℕ):ℝ) ((δ / D)^k)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : ((D^k : ℕ):ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : ((δ / D)^k)⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop 4, hmass] with W hW hw
  obtain ⟨s, hs, hsδ⟩ := hw
  have hw₁ : 1 ≤ W := by linarith
  have hw₀ : 0 < W := by linarith
  have hx := Real.one_le_rpow hw₁ ha.le
  have hy := Real.one_le_rpow hw₁ (ha.trans hab).le
  have hxa : (W^a)^k = W^(1-2*e) := by
    rw [← Real.rpow_mul_natCast hw₀.le, show a * (k:ℝ) = 1-2*e from div_mul_cancel₀ _ hk'.ne']
  have hyb : (W^b)^k = W^(1-e) := by
    rw [← Real.rpow_mul_natCast hw₀.le, show b * (k:ℝ) = 1-e from div_mul_cancel₀ _ hk'.ne']
  have hy' : (W^b)^k ≤ 4*W := by
    rw [hyb]
    calc
      _ ≤ W^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hw₁ (by linarith)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have hbound : 4*W < (W^a)^D := by
    rw [← Real.rpow_mul_natCast hw₀.le]
    calc
      _ < W^((2 : ℝ)) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw₁ (by linarith [(div_lt_iff₀ ha).mp hD])
  have hdiv : bounded s (4*W) D :=
    prime_bounded (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1.le⟩) hx hbound
  obtain ⟨t, ht, htm, htd⟩ := iter_products hx hy hy' hδ hD₀
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1.le, (hs p hp).2.2⟩) hdiv hsδ
  refine ⟨t, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨_, h₁, h₂, h₃⟩ := ht n hn
    rw [hxa] at h₁
    rw [hyb] at h₂
    exact ⟨h₁, h₂, fun p hp => (hs p (h₃ hp)).2.2.trans
      (Real.rpow_le_rpow_of_exponent_le hw₁ hb)⟩
  · refine le_trans ?_ htm
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hc'
  · intro m hm hm'
    exact (Nat.cast_le.mpr (htd m hm hm')).trans hc

end
end LogWalk

/-!
# Moments of the number of selected prime factors

Condition on divisibility by d. On peeling off one prime from a moment,
a prime dividing d costs one, and a new prime p costs only 1/p.
-/

namespace LogWalk
noncomputable section
open Finset
namespace CarrierProof

def multiples (N d : ℕ) := (Icc 1 N).filter (fun n => d ∣ n)
def hits (s : Finset ℕ) (n : ℕ) : ℝ := (s.filter (fun p => p ∣ n)).card

lemma hits_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ hits s n := Nat.cast_nonneg _

lemma multiples_card (N d : ℕ) (hd : 0 < d) :
    ((multiples N d).card : ℝ) ≤ N / (d : ℝ) := by
  have h : multiples N d = (range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [multiples, mem_filter, mem_Icc, mem_range]
    omega
  rw [h, Nat.card_multiples', le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

lemma hits_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {d : ℕ} (hd : 0 < d) :
    hits s d ≤ (d.primeFactors.card : ℝ) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨h, h'⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hs p h, h', hd.ne'⟩

lemma expand (s : Finset ℕ) (j N d : ℕ) :
    (∑ n ∈ multiples N d, hits s n ^ (j+1)) =
      ∑ p ∈ s, ∑ n ∈ (multiples N d).filter (fun n => p ∣ n), hits s n ^ j := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← sum_filter, sum_const, nsmul_eq_mul, pow_succ', hits]

lemma multiples_filter {p d : ℕ} (h : Nat.Prime p) (h' : ¬p ∣ d) (N : ℕ) :
    (multiples N d).filter (fun n => p ∣ n) = multiples N (d*p) := by
  ext n
  simp only [multiples, mem_filter, and_assoc]
  refine and_congr_right fun _ => ⟨fun hh => ?_, fun hh => ?_⟩
  · exact (h.coprime_iff_not_dvd.mpr h').symm.mul_dvd_of_dvd_of_dvd hh.1 hh.2
  · exact ⟨dvd_trans (dvd_mul_right _ _) hh, dvd_trans (dvd_mul_left _ _) hh⟩

lemma moment_aux (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hs1 : ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 1) (k N : ℕ) (j : ℕ) (d : ℕ) (hd : 0 < d)
    (hj : d.primeFactors.card + j ≤ k) :
    (∑ n ∈ multiples N d, hits s n ^ j) ≤ (N : ℝ) / d * (k : ℝ)^j := by
  induction j generalizing d with
  | zero => simpa using multiples_card N d hd
  | succ j ih =>
    let A := (N : ℝ) / d * (k : ℝ)^j
    have hA : 0 ≤ A := by unfold A; positivity
    have hc : hits s d + 1 ≤ k := by
      refine le_trans (add_le_add_left (hits_le hs hd) _) ?_
      exact_mod_cast (show d.primeFactors.card + 1 ≤ k by omega)
    rw [expand]
    calc
      _ ≤ ∑ p ∈ s, ((if p ∣ d then A else 0) + A * (p:ℝ)⁻¹) := by
        apply sum_le_sum
        intro p hp
        by_cases h : p ∣ d
        · rw [if_pos h]
          exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun n _ _ => pow_nonneg (hits_nonneg s n) _))
            (le_trans (ih d hd (by omega)) (le_add_of_nonneg_right (by positivity)))
        · rw [if_neg h, zero_add, multiples_filter (hs p hp) h]
          have h' : (d*p).primeFactors.card + j ≤ k := by
            rw [Nat.primeFactors_mul hd.ne' (hs p hp).ne_zero, (hs p hp).primeFactors]
            have hcard := card_union_le d.primeFactors {p}
            rw [card_singleton] at hcard
            omega
          refine (ih (d*p) (Nat.mul_pos hd (hs p hp).pos) h').trans_eq ?_
          unfold A
          rw [Nat.cast_mul, ← div_div, div_eq_mul_inv _ (p : ℝ)]
          ring
      _ = (hits s d + ∑ p ∈ s, (p:ℝ)⁻¹) * A := by
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← Finset.mul_sum, hits]
        ring
      _ ≤ (k : ℝ) * A := mul_le_mul_of_nonneg_right (by linarith) hA
      _ = _ := by unfold A; rw [pow_succ]; ring

end CarrierProof
open CarrierProof

theorem prime_moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hs1 : ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 1) (k N : ℕ) (hk : 0 < k) :
    (∑ n ∈ Finset.Icc 1 N, ((s.filter fun p => p ∣ n).card : ℝ)^k) ≤
      (N:ℝ) * (2*(k:ℝ))^k := by
  have h := moment_aux s hs hs1 k N k 1 (by decide) (by simp)
  simp only [multiples, one_dvd, filter_true, Nat.cast_one, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (k:ℝ) ≤ 2*k by
      have : (0:ℝ) < k := by exact_mod_cast hk
      linarith) _) (by positivity))

end
end LogWalk

/-!
# Expanding a prime average into product frequencies

An ordered k-tuple of primes and a base integer b determine the integer
frequency b times the product of the primes. We sum the coefficients of
all representations of the same integer before applying the sieve.
-/

namespace LogWalk.Moment
noncomputable section
open Finset Real

variable {p s : Finset ℕ} {k : ℕ} {X W : ℝ}

abbrev Entry (p : Finset ℕ) (k : ℕ) := (Fin k → ↥p) × ℕ

def pairs (p s : Finset ℕ) (k : ℕ) : Finset (Entry p k) :=
  Finset.univ ×ˢ s

def mult (u : Fin k → ↥p) : ℕ := ∏ i, (u i).val

def key (x : Entry p k) : ℕ := mult x.1 * x.2

def support (p s : Finset ℕ) (k : ℕ) : Finset ℕ := (pairs p s k).image key

def fiber (p s : Finset ℕ) (k n : ℕ) := (pairs p s k).filter (fun x => key x = n)

def coeff (p s : Finset ℕ) (k : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ fiber p s k n, a x.2 / (p.card : ℝ)^k

theorem mult_pos (hp : Pack X p) (u : Fin k → ↥p) : 0 < mult u :=
  prod_pos (fun i _ => (hp.1 _ (u i).property).1.pos)

theorem mult_size (hX : 0 < X) (hp : Pack X p) (u : Fin k → ↥p) :
    X^k ≤ (mult u : ℝ) ∧ (mult u : ℝ) ≤ (16*X)^k := by
  rw [mult, Nat.cast_prod]
  constructor
  · have h := prod_le_prod (s := univ) (f := fun _ : Fin k => X)
      (g := fun i => ((u i).val : ℝ)) (fun _ _ => hX.le)
      (fun i _ => (hp.1 _ (u i).property).2.1)
    simpa using h
  · have h := prod_le_prod (s := univ) (g := fun _ : Fin k => 16*X)
      (f := fun i => ((u i).val : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (fun i _ => (hp.1 _ (u i).property).2.2)
    simpa using h

theorem support_bounds (hX : 0 < X) (hp : Pack X p)
    (hs : ∀ n ∈ s, W ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4*W) (n : ℕ)
    (hn : n ∈ support p s k) : X^k * W ≤ (n:ℝ) ∧ (n:ℝ) ≤ (16*X)^k * (4*W) := by
  obtain ⟨⟨u,b⟩, h, rfl⟩ := mem_image.mp hn
  have hb := hs b (mem_product.mp h).2
  have hu := mult_size hX hp u
  change _ ≤ ((mult u * b : ℕ) : ℝ) ∧ ((mult u * b : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  constructor
  · exact (mul_le_mul_of_nonneg_left hb.1 (by positivity : 0 ≤ X^k)).trans
      (mul_le_mul_of_nonneg_right hu.1 (by positivity))
  · exact mul_le_mul hu.2 hb.2 (by positivity) (by positivity)

theorem ph_product (hp : Pack X p) (u : Fin k → ↥p) :
    ph (mult u) = ∏ i, ph (u i).val := by
  rw [mult, Nat.cast_prod]
  have hh (t : Finset (Fin k)) :
      ph (∏ i ∈ t, ((u i).val:ℝ)) = ∏ i ∈ t, ph (u i).val := by
    induction t using Finset.induction_on with
    | empty => simp [ph, turn]
    | @insert i t hi ih =>
      have hpos (j : Fin k) : 0 < ((u j).val:ℝ) :=
        Nat.cast_pos.mpr (hp.1 _ (u j).property).1.pos
      rw [prod_insert hi, prod_insert hi, ph_mul (hpos i) (prod_pos (fun j _ => hpos j)), ih]
  exact hh univ

theorem tuple_power (p : Finset ℕ) (k j : ℕ) :
    primeAvg p j ^ k =
      ∑ u : Fin k → ↥p, (∏ i, ph (u i).val ^ j) / (p.card : ℂ)^k := by
  have ht : (∑ n ∈ p, ph n ^ j) = ∑ n : ↥p, ph n.val ^ j :=
    sum_subtype p (fun _ => Iff.rfl) (fun n => ph n ^ j)
  have he := Fintype.prod_sum (fun (_ : Fin k) (n : ↥p) => ph n.val ^ j)
  rw [prod_const, card_univ, Fintype.card_fin] at he
  rw [primeAvg, div_pow, ht, he, sum_div]

theorem group (p s : Finset ℕ) (k j : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ support p s k, (coeff p s k a n : ℂ) * ph n ^ j) =
      ∑ x ∈ pairs p s k, (↑(a x.2 / (p.card : ℝ)^k) : ℂ) * ph (key x) ^ j := by
  have h : ∀ x ∈ pairs p s k, key x ∈ support p s k := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro n _
  rw [coeff, Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem expand (hp : Pack X p) (hs : ∀ b ∈ s, 0 < b) (a : ℕ → ℝ) (k j : ℕ) :
    primeAvg p j ^ k * (∑ n ∈ s, (a n : ℂ) * ph n ^ j) =
      ∑ n ∈ support p s k, (coeff p s k a n : ℂ) * ph n ^ j := by
  rw [group, pairs, sum_product, tuple_power, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have he : ph (key (p := p) (k := k) (u,b)) = (∏ i, ph (u i).val) * ph b := by
    change ph ((mult u * b : ℕ) : ℝ) = _
    rw [Nat.cast_mul, ph_mul (Nat.cast_pos.mpr (mult_pos hp u)) (Nat.cast_pos.mpr (hs b hb)),
      ph_product hp]
  rw [he, prod_pow, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

end
end LogWalk.Moment

/-!
# Bounding the squared coefficients

For fixed product n, each coordinate of a tuple must be a selected
prime dividing n. Once all coordinates are known, the remaining factor
is uniquely determined. This bounds multiplicities by a power of the
number of selected prime divisors.
-/

namespace LogWalk.Moment
noncomputable section
open Finset Real

variable {p s : Finset ℕ} {k : ℕ} {X W C : ℝ} {a : ℕ → ℝ}

theorem fiber_card (hp : Pack X p) (s : Finset ℕ) (k n : ℕ) :
    (fiber p s k n).card ≤ (p.filter (fun q => q ∣ n)).card ^ k := by
  let A := fiber p s k n
  let D := p.filter (fun q => q ∣ n)
  have hd (x : ↥A) (i : Fin k) : (x.val.1 i).val ∈ D := by
    refine mem_filter.mpr ⟨(x.val.1 i).property, ?_⟩
    have h : key x.val = n := (mem_filter.mp x.property).2
    rw [← h]
    exact dvd_trans (dvd_prod_of_mem (fun j => (x.val.1 j).val) (mem_univ i))
      (dvd_mul_right _ _)
  let f (x : ↥A) (i : Fin k) : ↥D := ⟨_, hd x i⟩
  have hi : Function.Injective f := by
    intro x y hxy
    have h₁ : x.val.1 = y.val.1 := by
      funext i
      exact Subtype.ext (congrArg (fun q : ↥D => q.val) (congrFun hxy i))
    have he : key x.val = key y.val :=
      (show key x.val = n from (mem_filter.mp x.property).2).trans
        (show key y.val = n from (mem_filter.mp y.property).2).symm
    rw [key, key, h₁] at he
    exact Subtype.ext (Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left (mult_pos hp y.val.1) he))
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, A, D] using
    Fintype.card_le_of_injective f hi

theorem coeff_bounds (hp : Pack X p) (hW : 0 < W) (hC : 0 < C)
    (hs : ∀ n ∈ s, 0 ≤ a n ∧ a n ≤ C/W) (k n : ℕ) :
    0 ≤ coeff p s k a n ∧
    coeff p s k a n ≤ (C/W/(p.card:ℝ)^k) * ((p.filter (fun q => q ∣ n)).card : ℝ)^k := by
  have he (x : Entry p k) (hx : x ∈ fiber p s k n) : x.2 ∈ s :=
    (mem_product.mp (mem_filter.mp hx).1).2
  constructor
  · exact sum_nonneg (fun x hx => div_nonneg (hs _ (he x hx)).1 (by positivity))
  calc
    _ ≤ ∑ _ ∈ fiber p s k n, C/W/(p.card:ℝ)^k :=
      sum_le_sum (fun x hx => div_le_div_of_nonneg_right (hs _ (he x hx)).2 (by positivity))
    _ = C/W/(p.card:ℝ)^k * (fiber p s k n).card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast fiber_card hp s k n) (by positivity)

theorem coeff_sq (hX : 1 < X) (hp : Pack X p) (hW : 1 ≤ W) (hC : 1 ≤ C)
    (hs : ∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W)
    (hk : 0 < k) :
    (∑ n ∈ support p s k, coeff p s k a n ^ 2) ≤
      (C/W/(p.card:ℝ)^k)^2 * ((16*X)^k * (4*W) * (4*(k:ℝ))^(2*k)) := by
  let R := (16*X)^k * (4*W)
  let hit (n : ℕ) := ((p.filter (fun q => q ∣ n)).card : ℝ)
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hsub : support p s k ⊆ Icc 1 ⌊R⌋₊ := by
    intro n hn
    have he := support_bounds hX0 hp
      (s := s) (W := W) (fun b hb => ⟨(hs _ hb).1, (hs _ hb).2.1⟩) n hn
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) he.1), Nat.le_floor he.2⟩
  have hsum : (∑ n ∈ support p s k, hit n ^ (2*k)) ≤ R * (4*(k:ℝ))^(2*k) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => pow_nonneg (by unfold hit; positivity) _))
    have h := prime_moment p (fun n hn => (hp.1 n hn).1) hp.2.1 (2*k) ⌊R⌋₊ (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, show 2*(2*(k:ℝ)) = 4*k by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hR.le) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (sq_nonneg (C/W/(p.card:ℝ)^k)))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  have h := coeff_bounds hp hW0 (by linarith : 0 < C) (s := s) (a := a)
    (fun b hb => (hs b hb).2.2) k n
  apply (pow_le_pow_left₀ h.1 h.2 2).trans_eq
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]

end
end LogWalk.Moment

/-!
# Constants in the higher moment bound

Write L = X^k W and R = (16X)^k · 4W. The sieve and divisor estimates
cost a factor (R/L)^3. After cancellation of W, the density bound in
Pack controls the remaining normalization.
-/

namespace LogWalk.Moment

open Real

lemma sieve_cost {L R T D H : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hT : T ≤ R) (hH : 0 ≤ H) :
    10000 * (R/L) * (T+R) * (D^2 * (R * H)) ≤
      20000 * (R/L)^3 * (L*D)^2 * H := by
  calc
    _ ≤ 10000 * (R/L) * (2*R) * (D^2 * (R*H)) := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma density {X W C : ℝ} {p : Finset ℕ} (hX : 1 < X) (hW : 0 < W) (hC : 0 < C)
    (hp : Pack X p) (k : ℕ) :
    X^k * W * (C/W/(p.card : ℝ)^k) ≤ C * (100 * log X)^k := by
  have hX0 : 0 < X := by linarith
  have hl := Real.log_pos hX
  have hcard : 0 < (p.card : ℝ) := lt_of_lt_of_le (by positivity) hp.2.2
  have hratio : X / p.card ≤ 100 * log X := by
    rw [div_le_iff₀ hcard]
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hp.2.2
  calc
    _ = C * (X / p.card)^k := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio k) hC.le

lemma powers (k : ℕ) (C z : ℝ) :
    20000 * (4 * (16:ℝ)^k)^3 * (C * (100*z)^k)^2 * (4*(k:ℝ))^(2*k) =
      1280000 * C^2 * (25600 * k * z)^(2*k) := by
  have h16 : ((16:ℝ)^k)^3 = 64^(2*k) := by
    rw [← pow_mul, Nat.mul_comm k 3, pow_mul, pow_mul]
    norm_num
  have hz : ((100*z)^k)^2 = (100*z)^(2*k) := by
    rw [← pow_mul, Nat.mul_comm k 2]
  rw [mul_pow 4 _ 3, h16, mul_pow C _ 2, hz]
  rw [show 25600 * (k:ℝ) * z = 64 * (100*z) * (4*(k:ℝ)) by ring,
    mul_pow (64 * (100*z)) _ (2*k), mul_pow 64 _ (2*k)]
  ring

lemma constant_bound {k : ℕ} (hk : 0 < k) (C : ℝ) {z : ℝ} (hz : 0 < z) :
    1280000 * C^2 * (25600 * (k:ℝ) * z)^(2*k) ≤
      1000000 * C^2 * (100000 * (k:ℝ) * z)^(2*k) := by
  have h2 : (2:ℝ) ≤ 2 ^ (2*k) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ 2*k)
  have hb : (1280000 : ℝ) ≤ 1000000 * 2 ^ (2*k) := by linarith
  calc
    _ ≤ (1000000 * (2:ℝ)^(2*k)) * C^2 * (25600 * k * z)^(2*k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg C)) (by positivity)
    _ = 1000000 * C^2 * (2 * (25600 * (k:ℝ) * z))^(2*k) := by
      rw [mul_pow 2]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]

theorem scale {X W C : ℝ} {p : Finset ℕ} {k T : ℕ} (hX : 1 < X) (hW : 1 ≤ W)
    (hC : 1 ≤ C) (hp : Pack X p) (hk : 0 < k) (hT : (T:ℝ) ≤ X^k * W) :
    let L := X^k * W
    let R := (16*X)^k * (4*W)
    10000 * (R/L) * (T+R) *
      ((C/W/(p.card:ℝ)^k)^2 * (R * (4*(k:ℝ))^(2*k))) ≤
        1000000 * C^2 * (100000 * (k:ℝ) * log X)^(2*k) := by
  intro L R
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := by linarith
  have hC0 : 0 < C := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := by unfold R; positivity
  have hlr : L ≤ R := by
    unfold L R
    gcongr <;> linarith
  have hq : R / L = 4 * 16 ^ k := by
    rw [div_eq_iff hL.ne']
    unfold L R
    rw [mul_pow]
    ring
  apply le_trans (sieve_cost hL hR (hT.trans hlr) (by positivity))
  rw [hq]
  apply le_trans _ ((powers k C (log X)).le.trans (constant_bound hk _ (Real.log_pos hX)))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (density hX hW0 hC0 hp k) 2

end LogWalk.Moment

/-!
# Higher moments of a prime average against a bounded base sum
-/

namespace LogWalk
open Finset Real

theorem higher_moment : moment_goal := by
  intro X W C p s a k T hX hW hC hp hs hk hT
  let L := X^k * W
  let R := (16*X)^k * (4*W)
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := by linarith
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX.le) hW
  have hR : L ≤ R := by
    unfold L R
    gcongr <;> linarith
  have hI := Moment.support_bounds hX0 hp (s := s) (W := W) (k := k)
    (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1⟩)
  have hs0 (n : ℕ) (hn : n ∈ s) : 0 < n := Nat.cast_pos.mp (hW0.trans_le (hs n hn).1)
  have hrepr (j : ℕ) : primeAvg p j ^ k * (∑ n ∈ s, (a n : ℂ) * ph n ^ j) =
      series (Moment.support p s k) (Moment.coeff p s k a) j := Moment.expand hp hs0 a k j
  simp only [hrepr]
  apply (sieve hL hR _ hI (Moment.coeff p s k a) T).trans
  apply le_trans _ (Moment.scale hX hW hC hp hk hT)
  exact mul_le_mul_of_nonneg_left (Moment.coeff_sq hX hp hW hC hs hk)
    (by have hLp : 0 < L := by linarith
        have hRp : 0 < R := by linarith
        positivity)

end LogWalk

/-!
A first-difference estimate for complex exponential sums. For small decreasing
positive increments we telescope the exponential divided by the increment.
The Taylor error costs at most the sum of the increments.
-/

namespace LogWalk.Vdc
noncomputable section
open Finset Complex
open scoped ComplexConjugate

def wave (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := norm_exp_ofReal_mul_I x

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add]
  simp only [wave, ofReal_neg, neg_mul,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem wave_step (x d : ℝ) (hd : 0 < d) (h1 : d ≤ 1) :
    ‖(↑d : ℂ)⁻¹ * (wave (x+d) - wave x) - I * wave x‖ ≤ d := by
  have hx : ‖(d : ℂ) * I‖ = d := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have h := Complex.norm_exp_sub_one_sub_id_le (hx.trans_le h1)
  rw [hx] at h
  have he : (↑d : ℂ)⁻¹ * (wave (x+d) - wave x) - I * wave x =
      (↑d : ℂ)⁻¹ * wave x * (wave d - 1 - d * I) := by
    rw [wave_add]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [he, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos hd, norm_wave, mul_one]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d⁻¹)).trans_eq
    (by field_simp)

private theorem weighted_step (x d e : ℝ) (he : 0 < e) (hed : e ≤ d) (hd : d ≤ 1) :
    ‖((↑e : ℂ)⁻¹ * wave (x+d) - (↑d : ℂ)⁻¹ * wave x) - I * wave x‖ ≤
      (e⁻¹ - d⁻¹) + d := by
  have he' : 0 ≤ e⁻¹ - d⁻¹ := by
    simpa only [one_div] using sub_nonneg.mpr (one_div_le_one_div_of_le he hed)
  calc
    _ = ‖(↑(e⁻¹ - d⁻¹) : ℂ) * wave (x+d) +
        ((↑d : ℂ)⁻¹ * (wave (x+d) - wave x) - I * wave x)‖ := by
          congr 1
          push_cast
          ring
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg he', norm_wave, mul_one]
      exact add_le_add le_rfl (wave_step x d (he.trans_le hed) hd)

def step (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n+1) - f n

theorem first_test (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) (hM : M ≤ 2*N)
    {B : ℝ} (hB : B ≤ 1)
    (hp : ∀ n, N ≤ n → n ≤ M → 0 < step f n)
    (hu : ∀ n, N ≤ n → n ≤ M → step f n ≤ B)
    (hd : ∀ n, N ≤ n → n < M → step f (n+1) ≤ step f n) :
    ‖∑ n ∈ Ico N M, wave (f n)‖ ≤ 2 * (step f M)⁻¹ + (N : ℝ) * B := by
  let d := step f
  let w (n : ℕ) := (↑(d n) : ℂ)⁻¹ * wave (f n)
  have hw (n : ℕ) (h : 0 < d n) : ‖w n‖ = (d n)⁻¹ := by
    simp [w, abs_of_pos h]
  have err : ‖(w M - w N) - I * ∑ n ∈ Ico N M, wave (f n)‖ ≤
      (d M)⁻¹ - (d N)⁻¹ + (M - N : ℕ) * B := by
    rw [← sum_Ico_sub w hNM, mul_sum, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ Ico N M, (((d (n+1))⁻¹ - (d n)⁻¹) + B) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hl,hr⟩ := mem_Ico.mp hn
        have hh := weighted_step (f n) (d n) (d (n+1)) (hp _ (by omega) hr)
          (hd n hl hr) ((hu n hl hr.le).trans hB)
        rw [show f n + d n = f (n+1) by unfold d step; ring] at hh
        exact hh.trans (add_le_add le_rfl (hu n hl hr.le))
      _ = _ := by
        rw [sum_add_distrib, sum_Ico_sub (fun n => (d n)⁻¹) hNM,
          sum_const, nsmul_eq_mul, Nat.card_Ico]
  have hn := norm_sub_le (w M) (w N)
  rw [hw _ (hp _ hNM le_rfl), hw _ (hp _ le_rfl hNM)] at hn
  have h' := norm_sub_le (w M - w N) ((w M - w N) - I * ∑ n ∈ Ico N M, wave (f n))
  rw [sub_sub_cancel, norm_mul, norm_I, one_mul] at h'
  have hcard : ((M-N : ℕ) : ℝ) ≤ N := by exact_mod_cast (show M-N ≤ N by omega)
  have hb := (hp _ hNM le_rfl).le.trans (hu _ hNM le_rfl)
  change _ ≤ 2 * (d M)⁻¹ + _
  linarith only [hn, h', err, mul_le_mul_of_nonneg_right hcard hb]

end
end LogWalk.Vdc

/-!
Forward differences with reversed sign preserve positivity on reciprocal powers.
The mean value theorem gives each difference of a reciprocal power exactly at
an intermediate point. This also handles increments of differenced logarithms.
-/

namespace LogWalk.Vdc
noncomputable section
open Set

def diff : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h::l, f, x => diff l f x - diff l f (x+h)

theorem diff_mul (l : List ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    diff l (fun y => a * f y) x = a * diff l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih => rw [diff, ih, ih, diff, mul_sub]

theorem diff_deriv {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (l : List ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (diff l f) (diff l g x) x := by
  induction l generalizing x with
  | nil => exact h x hx
  | cons a l ih =>
    exact (ih hx).sub ((ih (show 0 < x + a by positivity)).comp_add_const x a)

private theorem increment {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (l : List ℕ) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    ∃ y ∈ Ioo x (x+u), diff l f (x+u) - diff l f x = u * diff l g y := by
  have hp (y : ℝ) (hy : x ≤ y) := diff_deriv h l (hx.trans_le hy)
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (diff l f) (diff l g)
    (show x < x+u by linarith) (fun y hy => (hp y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hp y hy.1.le)
  rw [add_sub_cancel_left, eq_div_iff hu.ne'] at he
  exact ⟨y, hy, by rw [mul_comm, he]⟩

private def rp (r : ℕ) (x : ℝ) := x⁻¹ ^ (r+1)

private theorem rp_deriv (r : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (rp r) (-(r+1 : ℝ) * rp (r+1) x) x := by
  convert! (hasDerivAt_inv hx.ne').fun_pow (r+1) using 1
  simp only [rp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

def coeff : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d+1, r => (r+1 : ℝ) * coeff d (r+1)

theorem coeff_pos (d r : ℕ) : 0 < coeff d r := by
  induction d generalizing r with
  | zero => exact one_pos
  | succ d ih => rw [coeff]; exact mul_pos (by positivity) (ih _)

private theorem exact_rp (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) (r : ℕ) {x : ℝ}
    (hx : 0 < x) : ∃ y ∈ Icc x (x + l.sum),
      diff l (rp r) x = (l.prod : ℝ) * coeff l.length r / y ^ (r + l.length + 1) := by
  induction l generalizing x r with
  | nil => exact ⟨x, by simp, by simp [diff, rp, coeff]⟩
  | cons a l ih =>
    have ha : 0 < (a : ℝ) := by exact_mod_cast hl a List.mem_cons_self
    obtain ⟨z, hz, he⟩ := increment (f := rp r) (g := fun y => -(r+1 : ℝ) * rp (r+1) y)
      (rp_deriv r) l hx ha
    obtain ⟨y, hy, he'⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (r+1)
      (hx.trans hz.1)
    refine ⟨y, ⟨hz.1.le.trans hy.1, ?_⟩, ?_⟩
    · rw [List.sum_cons, Nat.cast_add]
      linarith only [hy.2, hz.2]
    · rw [diff_mul, he'] at he
      rw [diff, ← neg_sub, he, List.prod_cons, Nat.cast_mul, List.length_cons, coeff,
        show r + (l.length + 1) + 1 = r + 1 + l.length + 1 by omega]
      ring

def phase (l : List ℕ) (t : ℝ) (n : ℕ) : ℝ := t * diff l Real.log n

theorem exact_step (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) (t : ℝ) {n : ℕ}
    (hn : 0 < n) : ∃ y ∈ Icc (n : ℝ) (n + 1 + (l.sum : ℝ)),
      step (phase l t) n = t * (l.prod : ℝ) * coeff l.length 0 / y ^ (l.length + 1) := by
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt Real.log (rp 0 x) x := by
    simpa only [rp, zero_add, pow_one] using Real.hasDerivAt_log hx.ne'
  obtain ⟨z, hz, he⟩ := increment h l (show 0 < (n : ℝ) by positivity) zero_lt_one
  obtain ⟨y, hy, hy'⟩ := exact_rp l hl 0 (show 0 < z from lt_trans (by positivity) hz.1)
  refine ⟨y, ⟨hz.1.le.trans hy.1, hy.2.trans (add_le_add_left hz.2.le _)⟩, ?_⟩
  simp only [step, phase, Nat.cast_add, Nat.cast_one, ← mul_sub, he, hy', zero_add]
  ring

theorem phase_cons (l : List ℕ) (t : ℝ) (h n : ℕ) :
    phase (h::l) t n = phase l t n - phase l t (n+h) := by
  simp only [phase, diff, Nat.cast_add, mul_sub]

theorem step_pos {l : List ℕ} (hl : ∀ i ∈ l, 0 < i) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) : 0 < step (phase l t) n := by
  obtain ⟨y, hy, he⟩ := exact_step l hl t hn
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hp : 0 < l.prod := by
    clear he hy hy'
    induction l with
    | nil => simp
    | cons h l ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (hl _ List.mem_cons_self)
        (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)))
  rw [he]
  exact div_pos (mul_pos (mul_pos ht (by positivity)) (coeff_pos _ _)) (by positivity)

theorem step_decreasing {l : List ℕ} (hl : ∀ i ∈ l, 0 < i) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) : step (phase l t) (n+1) ≤ step (phase l t) n := by
  have hl' : ∀ i ∈ 1::l, 0 < i := by simpa using hl
  have h := step_pos hl' ht hn
  simp only [step, phase_cons] at *
  linarith only [h]

def height (N : ℕ) (l : List ℕ) (t : ℝ) := t * (l.prod : ℝ) / (N : ℝ) ^ l.length

theorem height_cons (N : ℕ) (l : List ℕ) (t : ℝ) (h : ℕ) :
    height N (h::l) t = height N l t * h / N := by
  simp only [height, List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ,
    div_eq_mul_inv, mul_inv_rev]
  ring

def lower (d : ℕ) := coeff d 0 / (3 + (d : ℝ)) ^ (d+1)

theorem lower_pos (d : ℕ) : 0 < lower d :=
  div_pos (coeff_pos _ _) (by positivity)

theorem step_bounds {N : ℕ} (hN : 0 < N) {l : List ℕ} (hl : ∀ i ∈ l, 0 < i)
    (hs : l.sum ≤ l.length * N) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : N ≤ n) (hn' : n ≤ 2*N) :
    lower l.length * height N l t / N ≤ step (phase l t) n ∧
      step (phase l t) n ≤ coeff l.length 0 * height N l t / N := by
  obtain ⟨y, hy, he⟩ := exact_step l hl t (hN.trans_le hn)
  have hy1 : (N : ℝ) ≤ y := (Nat.cast_le.mpr hn).trans hy.1
  have hy2 : y ≤ (3 + (l.length : ℝ)) * N := by
    have hs' : (l.sum : ℝ) ≤ (l.length : ℝ) * N := by exact_mod_cast hs
    have hn₂ : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn'
    have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hy.2, hs', hn₂, hn₁]
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hc := coeff_pos l.length 0
  rw [he]
  constructor
  · calc
      _ = t * (l.prod : ℝ) * coeff l.length 0 /
          ((3 + (l.length : ℝ)) * N) ^ (l.length + 1) := by
        rw [lower, height, mul_pow]
        simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hy'.le hy2 _)
  · calc
      _ ≤ t * (l.prod : ℝ) * coeff l.length 0 / (N : ℝ) ^ (l.length + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hy1 _)
      _ = _ := by simp only [height, pow_succ, div_eq_mul_inv, mul_inv_rev]; ring

end
end LogWalk.Vdc

/-!
Finite van der Corput differencing with spaced shifts. Translating an interval
only changes its two endpoints. We account for that error both in averaging
and in bounding the off-diagonal correlations.
-/

namespace LogWalk.Vdc
noncomputable section
open Finset
open scoped ComplexConjugate

private theorem block_norm (f : ℕ → ℝ) (N M : ℕ) :
    ‖∑ n ∈ Ico N M, wave (f n)‖ ≤ (↑(M-N) : ℝ) := by
  exact (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ico])

private theorem shift_error (f : ℕ → ℝ) {N M : ℕ} (hn : N ≤ M) (h : ℕ) :
    ‖(∑ n ∈ Ico N M, wave (f n)) - ∑ n ∈ Ico N M, wave (f (n+h))‖ ≤ 2 * (h : ℝ) := by
  have he : (∑ n ∈ Ico N M, wave (f n)) - ∑ n ∈ Ico N M, wave (f (n+h)) =
      (∑ n ∈ Ico N (N+h), wave (f n)) - ∑ n ∈ Ico M (M+h), wave (f n) := by
    rw [sum_Ico_add' (fun n => wave (f n)), sum_Ico_eq_sub _ hn,
      sum_Ico_eq_sub _ (Nat.add_le_add_right hn h), sum_Ico_eq_sub _ (Nat.le_add_right N h),
      sum_Ico_eq_sub _ (Nat.le_add_right M h)]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (block_norm f _ _) (block_norm f _ _)).trans ?_)
  simp [two_mul]

private theorem shifted_norm (f : ℕ → ℝ) {N M : ℕ} (hn : N ≤ M) (h : ℕ) :
    ‖∑ n ∈ Ico N M, wave (f (n+h))‖ ≤ ‖∑ n ∈ Ico N M, wave (f n)‖ + 2 * (h : ℝ) := by
  have ht := norm_sub_le (∑ n ∈ Ico N M, wave (f n))
    ((∑ n ∈ Ico N M, wave (f n)) - ∑ n ∈ Ico N M, wave (f (n+h)))
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl (shift_error f hn h))

private def corr (J : Finset ℕ) (X : ℕ → ℕ → ℂ) (i j : ℕ) : ℝ :=
  (∑ n ∈ J, X n i * conj (X n j)).re

private theorem corr_swap (J : Finset ℕ) (X : ℕ → ℕ → ℂ) (i j : ℕ) :
    corr J X i j = corr J X j i := by
  simp only [corr, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  apply sum_congr rfl
  intro n _
  ring

private theorem energy (J : Finset ℕ) (X : ℕ → ℕ → ℂ) (H : ℕ) :
    (∑ n ∈ J, ‖∑ i ∈ range H, X n i‖ ^ 2) =
    ∑ i ∈ range H, ∑ j ∈ range H, corr J X i j := by
  have hm (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [hm, map_sum, sum_mul_sum, Complex.re_sum, corr]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

private theorem energy_le (J : Finset ℕ) (X : ℕ → ℕ → ℂ) (H : ℕ) {A B : ℝ}
    (hB : 0 ≤ B) (hd : ∀ i < H, corr J X i i ≤ A)
    (hc : ∀ i j, i < j → j < H → corr J X i j ≤ B) :
    (∑ n ∈ J, ‖∑ i ∈ range H, X n i‖ ^ 2) ≤ (H : ℝ) * (A + H*B) := by
  rw [energy]
  calc
    _ ≤ ∑ _i ∈ range H, (A + H*B) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ range H, ((if j = i then A else 0) + B) := by
          apply sum_le_sum
          intro j hj
          rcases lt_trichotomy i j with h | rfl | h
          · simpa only [if_neg h.ne', zero_add] using hc i j h (mem_range.mp hj)
          · rw [if_pos rfl]
            exact (hd i (mem_range.mp hi)).trans (le_add_of_nonneg_right hB)
          · rw [if_neg h.ne, zero_add, corr_swap]
            exact hc j i h (mem_range.mp hi)
        _ = _ := by rw [sum_add_distrib]; simp [hi]
    _ = _ := by simp [mul_add]

private theorem square_sum_le (J : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ n ∈ J, z n‖ ^ 2 ≤ (J.card : ℝ) * ∑ n ∈ J, ‖z n‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J z) 2).trans
  simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun n => ‖z n‖)

theorem averaged_bound (f : ℕ → ℝ) {N M : ℕ} (hn : N ≤ M) (hm : M ≤ 2*N)
    (H q : ℕ) {R Q : ℝ} (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hshift : ∀ i < H, ((i*q : ℕ) : ℝ) ≤ Q)
    (hoff : ∀ j, 0 < j → j < H →
      ‖∑ n ∈ Ico N M, wave (f n - f (n+j*q))‖ ≤ R) :
    ∃ D : ℝ, (H : ℝ) * ‖∑ n ∈ Ico N M, wave (f n)‖ ≤ D + H * (2 * Q) ∧
      D ^ 2 ≤ (N : ℝ) * (H * (N + H * (R + 2*Q))) := by
  let J := Ico N M
  let X (n i : ℕ) := wave (f (n+i*q))
  let S := ∑ n ∈ J, wave (f n)
  let Z := ∑ n ∈ J, ∑ i ∈ range H, X n i
  have hJ : (J.card : ℝ) ≤ N := by
    rw [show J.card = M-N by simp [J, Nat.card_Ico]]
    exact_mod_cast (show M-N ≤ N by omega)
  refine ⟨‖Z‖, ?_, ?_⟩
  · have he : ‖(H : ℂ) * S - Z‖ ≤ (H : ℝ) * (2*Q) := by
      have hz : (H : ℂ) * S - Z = ∑ i ∈ range H, (S - ∑ n ∈ J, X n i) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm (s := range H)]
      rw [hz]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range H, (2*Q) := by
          apply sum_le_sum
          intro i hi
          exact (shift_error f hn (i*q)).trans
            (mul_le_mul_of_nonneg_left (hshift i (mem_range.mp hi)) (by norm_num))
        _ = _ := by simp
    have ht := norm_add_le Z ((H : ℂ) * S - Z)
    rw [add_sub_cancel, norm_mul, Complex.norm_natCast] at ht
    exact ht.trans (add_le_add le_rfl he)
  · have hd (i : ℕ) (_hi : i < H) : corr J X i i ≤ N := by
      simpa only [corr, X, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_wave,
        one_pow, Complex.ofReal_one, sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
        using hJ
    have hc (i j : ℕ) (hij : i < j) (hj : j < H) : corr J X i j ≤ R + 2*Q := by
      let g (n : ℕ) := f n - f (n+(j-i)*q)
      have h0 : corr J X i j = (∑ n ∈ J, wave (g (n+i*q))).re := by
        apply congrArg Complex.re
        apply sum_congr rfl
        intro n _
        rw [show g (n+i*q) = f (n+i*q) - f (n+j*q) by
          unfold g
          rw [add_assoc, ← add_mul, Nat.add_sub_of_le hij.le], wave_sub]
      rw [h0]
      exact (Complex.re_le_norm _).trans ((shifted_norm g hn (i*q)).trans
        (add_le_add (hoff (j-i) (by omega) (by omega))
          (mul_le_mul_of_nonneg_left (hshift i (by omega)) (by norm_num))))
    exact (square_sum_le J (fun n => ∑ i ∈ range H, X n i)).trans
      (mul_le_mul hJ (energy_le J X H (by positivity) hd hc) (by positivity) (by positivity))

private theorem absorb_average {S D H N s : ℝ} (hn : 0 ≤ N) (hs : 4 ≤ s)
    (hh : s ^ 4 ≤ H)
    (hS : H*S ≤ D + H * (2 * (N/s^4)))
    (hD : D^2 ≤ N * (H * (N + H * (N/s^4 + 2 * (N/s^4))))) :
    S * s ≤ N := by
  have hs0 : 0 < s := by linarith
  have hh0 : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hds : (D*s^2)^2 ≤ (2*H*N)^2 := by
    calc
      _ = D^2 * s^4 := by ring
      _ ≤ N * (H * (N + H * (N/s^4 + 2 * (N/s^4)))) * s^4 :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ = N*H * (N*s^4 + H*(3*N)) := by field_simp; ring
      _ ≤ N*H * (N*H + H*(3*N)) := by gcongr
      _ = _ := by ring
  have hd : D*s^2 ≤ 2*H*N := le_of_sq_le_sq hds (by positivity)
  have he : H * (2 * (N/s^4)) * s^2 ≤ 2 * H * N := by
    have h1 : 1 ≤ s^2 := by nlinarith
    calc
      _ = (2*H*N)/s^2 := by field_simp
      _ ≤ _ := div_le_self (by positivity) h1
  apply le_of_mul_le_mul_left _ hh0
  apply le_of_mul_le_mul_right _ hs0
  linarith only [mul_le_mul_of_nonneg_right hS (sq_nonneg s), hd, he,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ H*N by positivity)]

/-- A power saving on spaced differences implies a power saving on the
original sum. The fourth power absorbs constants and both endpoint errors. -/
theorem average_power (f : ℕ → ℝ) {N M : ℕ} (hn : N ≤ M) (hm : M ≤ 2*N)
    (H q : ℕ) {s : ℝ} (hs : 4 ≤ s) (hH : s ^ 4 ≤ H)
    (hshift : ∀ i < H, ((i*q : ℕ) : ℝ) * s^4 ≤ N)
    (hoff : ∀ j, 0 < j → j < H →
      ‖∑ n ∈ Ico N M, wave (f n - f (n+j*q))‖ * s^4 ≤ N) :
    ‖∑ n ∈ Ico N M, wave (f n)‖ * s ≤ N := by
  have hs0 : 0 < s^4 := by
    have : 0 < s := by linarith
    positivity
  obtain ⟨D, hS, hD⟩ := averaged_bound f hn hm H q
    (R := N / s ^ 4) (Q := N / s ^ 4) (by positivity) (by positivity)
    (fun i hi => (le_div_iff₀ hs0).mpr (hshift i hi))
    (fun j hj hj' => (le_div_iff₀ hs0).mpr (hoff j hj hj'))
  exact absorb_average (Nat.cast_nonneg _) hs hH hS hD

end
end LogWalk.Vdc

/-!
Writing N = U^8, the low-frequency estimate applies up to height U^6.
At larger heights use ceil(U) shifts spaced ceil(U)^3 apart. Every nonzero
difference has height at least U, and the upper bound falls by a factor U^2.
-/

namespace LogWalk.Vdc
noncomputable section
open Finset

def threshold (d : ℕ) := max 4 (max (4 / lower d) (2 * coeff d 0))

theorem threshold_ge (d : ℕ) : 4 ≤ threshold d := le_max_left _ _

private theorem low_arithmetic {U s T A B N : ℝ} (hU : 4 ≤ U) (hs : 4 ≤ s)
    (hN : U ^ 8 = N) (hsU : s^2 ≤ U) (hsT : s^2 ≤ T) (hT : T ≤ U^6)
    (ha : 0 < A) (hb : 0 < B) (ha' : 4 / A ≤ s) (hb' : 2 * B ≤ s) :
    B*T / N ≤ 1 ∧ (2 * (A*T/N)⁻¹ + N * (B*T / N)) * s ≤ N := by
  have hu : 0 < U := by linarith
  have hp : 0 < s := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hsT
  have hn : 0 < N := hN ▸ by positivity
  have h1 : 4*s ≤ A*T := by
    have hx := (div_le_iff₀ ha).mp ha'
    nlinarith only [mul_le_mul_of_nonneg_right hx hp.le, mul_le_mul_of_nonneg_left hsT ha.le]
  have h2 : (2*B)*s*T ≤ N := by
    calc
      _ ≤ s*s*T := by gcongr
      _ ≤ U^2 * U^6 := by
        have hss : s*s ≤ U^2 := by nlinarith only [hsU, hU]
        gcongr
      _ = N := by rw [← pow_add]; exact hN
  constructor
  · rw [div_le_iff₀ hn, one_mul]
    nlinarith only [h2, mul_le_mul_of_nonneg_left hs (mul_pos hb ht).le, (mul_pos hb ht).le]
  · have h3 : 2 * (A*T/N)⁻¹ * s ≤ N / 2 := by
      rw [inv_div]
      field_simp
      nlinarith only [h1]
    rw [add_mul, mul_div_cancel₀ _ hn.ne']
    linarith only [h2, h3]

theorem low_power {N M : ℕ} (hN : 0 < N) (hn : N ≤ M) (hm : M ≤ 2*N)
    {l : List ℕ} (hl : ∀ i ∈ l, 0 < i) (hsum : l.sum ≤ l.length * N)
    {t : ℝ} (ht : 0 < t) {U s : ℝ} (hU : 4 ≤ U) (hnU : U ^ 8 = N)
    (hs : threshold l.length ≤ s) (hsU : s^2 ≤ U)
    (hsT : s^2 ≤ height N l t) (hT : height N l t ≤ U^6) :
    ‖∑ n ∈ Ico N M, wave (phase l t n)‖ * s ≤ N := by
  obtain ⟨hs4,h1,h2⟩ := (show 4 ≤ s ∧ 4 / lower l.length ≤ s ∧
      2 * coeff l.length 0 ≤ s from by simpa only [threshold, max_le_iff] using hs)
  have hs0 : 0 < s := by linarith
  obtain ⟨hu,hr⟩ := low_arithmetic hU hs4 hnU hsU hsT hT (lower_pos _) (coeff_pos _ _) h1 h2
  have hbounds (n : ℕ) (h : N ≤ n) (h' : n ≤ M) :=
    step_bounds hN hl hsum ht h (h'.trans hm)
  have h := first_test (phase l t) hn hm hu
    (fun _ h _ => step_pos hl ht (hN.trans_le h))
    (fun n h h' => (hbounds n h h').2)
    (fun _ h _ => step_decreasing hl ht (hN.trans_le h))
  have hpos : 0 < lower l.length * height N l t / N :=
    div_pos (mul_pos (lower_pos _) (lt_of_lt_of_le (by positivity) hsT)) (by positivity)
  have hInv := one_div_le_one_div_of_le hpos (hbounds M hn le_rfl).1
  simp only [one_div] at hInv
  apply le_trans _ hr
  exact mul_le_mul_of_nonneg_right
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left hInv (by norm_num)) le_rfl)) hs0.le

private theorem spacing {U : ℝ} (hu : 4 ≤ U) :
    ∃ H q : ℕ, U ≤ H ∧
      (∀ i < H, ((i*q : ℕ) : ℝ) ≤ U^6) ∧
      (∀ i : ℕ, 0 < i → U^3 ≤ ((i*q : ℕ) : ℝ)) := by
  have hu' : 0 < U := by linarith
  let H := ⌈U⌉₊
  have hl : U ≤ H := Nat.le_ceil _
  have hh : (H : ℝ) ≤ 2 * U := by
    have hh' : (H : ℝ) < U+1 := Nat.ceil_lt_add_one hu'.le
    linarith
  refine ⟨H, H^3, hl, ?_, ?_⟩
  · intro i hi
    push_cast
    calc
      _ ≤ (2*U)*(2*U)^3 := by gcongr; exact (Nat.cast_le.mpr hi.le).trans hh
      _ = 16 * U^4 := by ring
      _ ≤ U^2 * U^4 := by gcongr; nlinarith
      _ = _ := by ring
  · intro i hi
    push_cast
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    calc
      _ ≤ (H : ℝ)^3 := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hi'

private theorem scale_step {N : ℕ} {U T h : ℝ} (k : ℕ) (hu : 4 ≤ U)
    (hn : U^8 = N) (ht : U^6 < T) (ht' : T ≤ U^(6+2*(k+1)))
    (hl : U^3 ≤ h) (hh : h ≤ U^6) :
    U ≤ T*h/N ∧ T*h/N ≤ U^(6+2*k) := by
  have hu' : 0 < U := by linarith
  have hN : 0 < (N : ℝ) := hn ▸ by positivity
  have ht0 : 0 < T := lt_trans (by positivity) ht
  rw [le_div_iff₀ hN, div_le_iff₀ hN, ← hn]
  constructor
  · calc
      _ = U^6 * U^3 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ U^(6+2*(k+1)) * U^6 := by gcongr; exact le_trans (by positivity) hl
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1

theorem high_power {N M : ℕ} (hn : N ≤ M) (hm : M ≤ 2*N)
    {l : List ℕ} (k : ℕ) {t U s : ℝ} (hU : 4 ≤ U) (hnU : U ^ 8 = N)
    (hs : 4 ≤ s) (hsU : s^4 ≤ U)
    (ht : U^6 < height N l t) (ht' : height N l t ≤ U^(6+2*(k+1)))
    (ih : ∀ h : ℕ, 0 < h → h ≤ N → U ≤ height N (h::l) t →
      height N (h::l) t ≤ U^(6+2*k) →
      ‖∑ n ∈ Ico N M, wave (phase (h::l) t n)‖ * s^4 ≤ N) :
    ‖∑ n ∈ Ico N M, wave (phase l t n)‖ * s ≤ N := by
  obtain ⟨H,q,hH,hq1,hq2⟩ := spacing hU
  have hu : 0 < U := by linarith
  have hu' : 1 ≤ U := by linarith
  apply average_power _ hn hm H q hs (hsU.trans hH)
  · intro i hi
    calc
      _ ≤ U^6 * U := mul_le_mul (hq1 i hi) hsU (by positivity) (by positivity)
      _ = U^7 := by ring
      _ ≤ U^8 := pow_le_pow_right₀ hu' (by decide)
      _ = _ := hnU
  · intro i hi hi'
    obtain ⟨hl,hh⟩ := scale_step k hU hnU ht ht' (hq2 i hi) (hq1 i hi')
    rw [← height_cons] at hl hh
    have hp : 0 < i*q := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hq2 i hi))
    have hn' : i*q ≤ N := Nat.cast_le.mp ((hq1 i hi').trans
      ((pow_le_pow_right₀ hu' (show 6 ≤ 8 by decide)).trans_eq hnU))
    simpa only [phase_cons] using ih (i*q) hp hn' hl hh

end
end LogWalk.Vdc

/-!
A uniform power saving for logarithmic exponential sums at polynomial height.
The induction is finite and quantitative. At level k we require the square
of s^(4^k) to fit below both the height and U=N^(1/8), and obtain a saving
by a factor s. The threshold depends only on k and the number of differences.
-/

namespace LogWalk
noncomputable section
open Finset Filter

namespace Vdc

private theorem scale_mono {s : ℝ} (hs : 4 ≤ s) (k : ℕ) :
    s ≤ s ^ (4^k : ℕ) := by
  have hs1 : 1 ≤ s := by linarith
  simpa only [pow_one] using pow_le_pow_right₀ hs1 (show 1 ≤ (4^k : ℕ) by exact Nat.one_le_pow _ _ (by decide))

theorem levels (k d : ℕ) :
    ∃ C : ℝ, 4 ≤ C ∧
      ∀ {N M : ℕ}, 0 < N → N ≤ M → M ≤ 2*N →
      ∀ {U s : ℝ}, U ^ 8 = N → C ≤ s → (s ^ (4^k : ℕ))^2 ≤ U →
      ∀ {l : List ℕ}, l.length = d → (∀ i ∈ l, 0 < i) → l.sum ≤ l.length * N →
      ∀ {t : ℝ}, 0 < t → (s ^ (4^k : ℕ))^2 ≤ height N l t →
        height N l t ≤ U^(6+2*k) →
        ‖∑ n ∈ Ico N M, wave (phase l t n)‖ * s ≤ N := by
  induction k generalizing d with
  | zero =>
    refine ⟨threshold d, threshold_ge _, ?_⟩
    intro N M hN hn hm U s hnU hs hsU l hd hl hsum t ht hsT hT
    subst d
    simp only [pow_zero, pow_one, mul_zero, add_zero] at hsU hsT hT
    have hu : 4 ≤ U := by nlinarith only [hsU, (threshold_ge _).trans hs]
    exact low_power hN hn hm hl hsum ht hu hnU hs hsU hsT hT
  | succ k ih =>
    obtain ⟨C, hc, ih⟩ := ih (d+1)
    refine ⟨max (threshold d) C, hc.trans (le_max_right _ _), ?_⟩
    intro N M hN hn hm U s hnU hs hsU l hd hl hsum t ht hsT hT
    obtain ⟨hsd,hsc⟩ := max_le_iff.mp hs
    have hs4 := hc.trans hsc
    have hs0 : 0 < s := by linarith
    have hs2 : s^2 ≤ (s ^ (4^(k+1) : ℕ))^2 :=
      pow_le_pow_left₀ hs0.le (scale_mono hs4 _) 2
    have hu : 4 ≤ U := by nlinarith only [hs2.trans hsU, hs4]
    by_cases hlow : height N l t ≤ U^6
    · exact low_power hN hn hm hl hsum ht hu hnU (hd ▸ hsd) (hs2.trans hsU) (hs2.trans hsT) hlow
    have hss : s ≤ s^4 := scale_mono hs4 1
    have hC4 := hsc.trans hss
    have hp4 : 4 ≤ s^4 := hc.trans hC4
    rw [pow_succ' (4 : ℕ) k, pow_mul] at hsU
    have hs4U : s^4 ≤ U := by
      have h := scale_mono hp4 k
      exact (h.trans (by nlinarith only [h, hp4])).trans hsU
    apply high_power hn hm k hu hnU hs4 hs4U (lt_of_not_ge hlow) hT
    intro h hh hhN hhT hhT'
    have hl' : ∀ i ∈ h::l, 0 < i := by simpa using And.intro hh hl
    have hsum' : (h::l).sum ≤ (h::l).length * N := by
      rw [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
    exact ih hN hn hm hnU hC4 hsU (l := h::l) (by simp [hd]) hl' hsum' ht
      (hsU.trans hhT) hhT'

end Vdc

theorem vdc (a b : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℕ), N ≤ M → M ≤ 2*N →
    ∀ t : ℝ, (N : ℝ)^a ≤ t → t ≤ (N : ℝ)^b →
    ‖∑ n ∈ Finset.Ico N M, Complex.exp ((↑(t * Real.log n) : ℂ) * Complex.I)‖ ≤
      (N : ℝ)^(1-c) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (8*b)
  obtain ⟨C, hC, hc⟩ := Vdc.levels k 0
  let p := min a (1/8 : ℝ)
  have hp : 0 < p := lt_min ha (by norm_num)
  let c := p / (2 * ((4^k : ℕ) : ℝ))
  have hc0 : 0 < c := by unfold c; positivity
  refine ⟨c, hc0, ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_ge (C ^ c⁻¹)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with N hNK hN
  intro M hn hm t ht ht'
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one h1
  let U := (N : ℝ)^(1/8 : ℝ)
  let s := (N : ℝ)^c
  have hU : U^8 = N := by
    unfold U
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  have hs : C ≤ s := by
    have hC0 : 0 ≤ C := by linarith
    calc
      _ = (C ^ c⁻¹) ^ c := (Real.rpow_inv_rpow hC0 hc0.ne').symm
      _ ≤ s := Real.rpow_le_rpow (by positivity) (hK.trans (Nat.cast_le.mpr hNK)) hc0.le
  have hpow : (s ^ (4^k : ℕ))^2 = (N : ℝ)^p := by
    unfold s
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le]
    congr 1
    unfold c
    push_cast
    field_simp
  have hsmall : (s ^ (4^k : ℕ))^2 ≤ U := by
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (min_le_right _ _)
  have hlo : (s ^ (4^k : ℕ))^2 ≤ t := by
    rw [hpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (min_le_left _ _)).trans ht
  have hhi : t ≤ U^(6+2*k) := by
    unfold U
    rw [← Real.rpow_mul_natCast h0.le]
    apply ht'.trans
    apply Real.rpow_le_rpow_of_exponent_le h1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht0 : 0 < t := (Real.rpow_pos_of_pos h0 a).trans_le ht
  have h := hc (N := N) (M := M) hN hn hm hU hs hsmall (l := []) rfl
    (by simp) (by simp) ht0 (by simpa [Vdc.height] using hlo) (by simpa [Vdc.height] using hhi)
  rw [Real.rpow_sub h0, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos h0 c)]
  exact h

end
end LogWalk

/-!
# Summation by parts with reciprocal weights

The error after removing the last weight increases at most by the
decrease in the weight times the common partial sum bound.
-/

namespace LogWalk.Cancel
open Finset Real Filter

theorem partial_weighted {N M : ℕ} (hN : 0 < N) (hM : N ≤ M)
    (f : ℕ → ℂ) {B : ℝ} (hB : ∀ n, N ≤ n → n ≤ M → ‖∑ k ∈ Ico N n, f k‖ ≤ B) :
    ‖(∑ k ∈ Ico N M, (k : ℂ)⁻¹ * f k) - (M : ℂ)⁻¹ * ∑ k ∈ Ico N M, f k‖ ≤
      ((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * B := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have h₁ := ih (fun n hn h => hB n hn (Nat.le_succ_of_le h))
    have h₂ := hB (M+1) (by omega) le_rfl
    have h₃ : 0 ≤ (M : ℝ)⁻¹ - ((M+1 : ℕ) : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast (show 0 < M by omega))
        (by exact_mod_cast M.le_succ))
    have h₄ : ‖(M : ℂ)⁻¹ - ((M+1 : ℕ) : ℂ)⁻¹‖ =
        (M : ℝ)⁻¹ - ((M+1 : ℕ) : ℝ)⁻¹ := by
      rw [← abs_of_nonneg h₃, ← Real.norm_eq_abs, ← Complex.norm_real]
      simp only [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast]
    let S := ∑ k ∈ Ico N M, f k
    let W := ∑ k ∈ Ico N M, (k : ℂ)⁻¹ * f k
    calc
      _ = ‖(W - (M : ℂ)⁻¹ * S) +
          ((M : ℂ)⁻¹ - ((M+1 : ℕ) : ℂ)⁻¹) * (∑ k ∈ Ico N (M+1), f k)‖ := by
        simp only [sum_Ico_succ_top hM, W, S]
        congr 1
        ring
      _ ≤ ‖W - (M : ℂ)⁻¹ * S‖ +
          ‖((M : ℂ)⁻¹ - ((M+1 : ℕ) : ℂ)⁻¹) * (∑ k ∈ Ico N (M+1), f k)‖ := norm_add_le _ _
      _ ≤ ((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * B +
          ((M : ℝ)⁻¹ - ((M+1 : ℕ) : ℝ)⁻¹) * B := by
        rw [norm_mul, h₄]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ h₃)
      _ = _ := by ring

theorem weighted {N M : ℕ} (hN : 0 < N) (hM : N ≤ M)
    (f : ℕ → ℂ) {B : ℝ} (hB : ∀ n, N ≤ n → n ≤ M → ‖∑ k ∈ Ico N n, f k‖ ≤ B) :
    ‖∑ k ∈ Ico N M, (k : ℂ)⁻¹ * f k‖ ≤ B / N := by
  have h := partial_weighted hN hM f hB
  let S := ∑ k ∈ Ico N M, f k
  let W := ∑ k ∈ Ico N M, (k : ℂ)⁻¹ * f k
  calc
    _ = ‖(W - (M : ℂ)⁻¹ * S) + (M : ℂ)⁻¹ * S‖ := by rw [sub_add_cancel]
    _ ≤ ‖W - (M : ℂ)⁻¹ * S‖ + ‖(M : ℂ)⁻¹ * S‖ := norm_add_le _ _
    _ ≤ ((N : ℝ)⁻¹ - (M : ℝ)⁻¹) * B + (M : ℝ)⁻¹ * B := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact add_le_add h (mul_le_mul_of_nonneg_left (hB M hM le_rfl) (by positivity))
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem high {N j : ℕ} (hN : 0 < N) {c : ℝ}
    (hv : ∀ M : ℕ, N ≤ M → M ≤ 2*N →
      ‖∑ n ∈ Ico N M, Complex.exp ((↑((2 * π * j / Real.log 2) * Real.log n) : ℂ) * Complex.I)‖ ≤
        (N:ℝ)^(1-c)) :
    ‖∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j‖ ≤ (N:ℝ)^(-c) := by
  have h := weighted hN (show N ≤ 2*N by omega) (fun n => ph n ^ j)
    (B := (N:ℝ)^(1-c)) (by simp only [ph_pow]; exact hv)
  rwa [← rpow_sub_one (by positivity : (N:ℝ) ≠ 0), show (1:ℝ)-c-1 = -c by ring] at h

end LogWalk.Cancel

/-!
# Cancellation below the derivative-test range

Over the dyadic block the first differences telescope to zero. The
linear part of each difference is a common multiple of the desired
summand. Its error is bounded by twice the squared angular step.
-/

namespace LogWalk.Cancel
open Finset Real Filter

theorem log_error {u : ℝ} (hu : 0 ≤ u) :
    u - u^2 ≤ log (1+u) ∧ log (1+u) ≤ u := by
  have h : 0 < 1 + u := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hl
  have hi : (1+u)⁻¹ ≤ 1-u+u^2 := by
    rw [← one_div, div_le_iff₀ h]
    nlinarith [pow_nonneg hu 3]
  constructor <;> linarith [log_le_sub_one_of_pos h]

theorem angle_norm (x : ℝ) : ‖(x : ℂ) * Complex.I‖ = |x| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

theorem exp_error {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) (hsmall : t*u ≤ 1) :
    ‖Complex.exp ((↑(t * log (1+u)) : ℂ) * Complex.I) - 1 -
      (↑(t*u) : ℂ) * Complex.I‖ ≤ 2 * (t*u)^2 := by
  let x := t * log (1+u)
  have ht0 : 0 ≤ t := by linarith
  have hx : 0 ≤ x := mul_nonneg ht0 (log_nonneg (by linarith))
  have hxu : x ≤ t*u := mul_le_mul_of_nonneg_left (log_error hu).2 ht0
  have hsize : ‖(x:ℂ) * Complex.I‖ ≤ 1 := by
    rw [angle_norm, abs_of_nonneg hx]
    exact hxu.trans hsmall
  have he := Complex.norm_exp_sub_one_sub_id_le hsize
  rw [angle_norm, abs_of_nonneg hx] at he
  have hd : ‖(x:ℂ)*Complex.I - (↑(t*u):ℂ)*Complex.I‖ ≤ (t*u)^2 := by
    rw [← sub_mul, ← Complex.ofReal_sub, angle_norm, abs_of_nonpos (sub_nonpos.mpr hxu)]
    have hx' : t*(u-u^2) ≤ x := mul_le_mul_of_nonneg_left (log_error hu).1 ht0
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith) (sq_nonneg u)]
  calc
    _ = ‖(Complex.exp ((x:ℂ)*Complex.I) - 1 - (x:ℂ)*Complex.I) +
        ((x:ℂ)*Complex.I - (↑(t*u):ℂ)*Complex.I)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by nlinarith)

theorem step_error {j n : ℕ} (hn : 0 < n) {t : ℝ} (he : t = 2 * π * j / log 2)
    (ht : 1 ≤ t) (hsmall : t * (n:ℝ)⁻¹ ≤ 1) :
    ‖(ph ((n+1 : ℕ) : ℝ)^j - ph n^j) -
      ((t:ℂ)*Complex.I) * ((n:ℂ)⁻¹ * ph n ^ j)‖ ≤ 2 * (t*(n:ℝ)⁻¹)^2 := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have heq : ((n+1 : ℕ) : ℝ) = n * (1 + (n:ℝ)⁻¹) := by
    rw [Nat.cast_succ, mul_add, mul_one, mul_inv_cancel₀ hn0.ne']
  rw [heq, ph_mul hn0 (by positivity), mul_pow, ph_pow (1 + (n:ℝ)⁻¹) j, ← he]
  calc
    _ = ‖ph n ^ j * (Complex.exp ((↑(t * log (1 + (n:ℝ)⁻¹)) : ℂ) * Complex.I) - 1 -
        (↑(t * (n:ℝ)⁻¹) : ℂ) * Complex.I)‖ := by
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    _ ≤ _ := by
      rw [norm_mul, norm_pow, norm_ph, one_pow, one_mul]
      exact exp_error (by positivity) ht hsmall

theorem ph_two : ph 2 = 1 := by
  rw [ph, div_self (by linarith [log_two_lb] : log 2 ≠ 0)]
  simpa using turn_int 1

theorem telescope {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (∑ n ∈ Ico N (2*N), (ph ((n+1 : ℕ) : ℝ)^j - ph n^j)) = 0 := by
  rw [sum_Ico_sub (fun n : ℕ => ph n ^ j) (by omega : N ≤ 2*N),
    Nat.cast_mul, Nat.cast_ofNat, ph_mul (by norm_num) (by positivity), ph_two,
    one_mul, sub_self]

theorem low_bound {N j : ℕ} (hN : 0 < N) {t : ℝ} (he : t = 2 * π * j / log 2)
    (ht : 1 ≤ t) (htN : t ≤ N) :
    ‖∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j‖ ≤ N * (2 * (t * (N:ℝ)⁻¹)^2) := by
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : 0 < t := by linarith
  let S := ∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j
  let D (n : ℕ) := (ph ((n+1 : ℕ) : ℝ)^j - ph n^j) -
    ((t:ℂ)*Complex.I) * ((n:ℂ)⁻¹ * ph n ^ j)
  have hd (n : ℕ) (hn : n ∈ Ico N (2*N)) :
      ‖D n‖ ≤ 2 * (t * (N:ℝ)⁻¹)^2 := by
    have hnn := (mem_Ico.mp hn).1
    have hi := inv_anti₀ hN0 (show (N:ℝ) ≤ n by exact_mod_cast hnn)
    have hsmall : t * (n:ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Nat.cast_pos.mpr (hN.trans_le hnn))]
      exact htN.trans (by exact_mod_cast hnn)
    exact (step_error (hN.trans_le hnn) he ht hsmall).trans (by gcongr)
  have hsum : (∑ n ∈ Ico N (2*N), D n) = -((t:ℂ)*Complex.I * S) := by
    simp only [D, S, sum_sub_distrib, ← mul_sum, telescope hN, zero_sub]
  calc
    _ ≤ t * ‖S‖ := le_mul_of_one_le_left (norm_nonneg _) ht
    _ = ‖∑ n ∈ Ico N (2*N), D n‖ := by
      rw [hsum, norm_neg, norm_mul, angle_norm, abs_of_pos ht0]
    _ ≤ ∑ n ∈ Ico N (2*N), ‖D n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Ico N (2*N), 2 * (t * (N:ℝ)⁻¹)^2 := sum_le_sum hd
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*N-N=N by omega]

end LogWalk.Cancel

/-!
# A power saving for the logarithmic phases

Use telescoping through frequency N^(1/4) and the unweighted cancellation
estimate followed by summation by parts for larger frequencies.
-/

namespace LogWalk

open Filter Real Finset

namespace Cancel

theorem low_decay {N j : ℕ} (hN : 0 < N) {t : ℝ} (he : t = 2 * π * j / log 2)
    (ht : 1 ≤ t) (hsmall : t ≤ (N:ℝ) ^ (1/4:ℝ))
    (hN' : 2 ≤ (N:ℝ) ^ (1/4:ℝ)) :
    ‖∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j‖ ≤ (N:ℝ)^(-(1/4:ℝ)) := by
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : t ≤ N := hsmall.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (rpow_one _))
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ (N:ℝ) * (2 * (t * (N:ℝ)⁻¹)^2) := low_bound hN he ht hN2
    _ ≤ (N:ℝ) * ((N:ℝ)^(1/4:ℝ) * ((N:ℝ)^(1/4:ℝ) * (N:ℝ)⁻¹)^2) := by
      gcongr
    _ = (N:ℝ)^(-(1/4:ℝ)) := by
      rw [← rpow_neg_one, ← rpow_add hN0, ← rpow_mul_natCast hN0.le,
        ← rpow_add hN0]
      rw [show -(1/4:ℝ) = 1 + (1/4 + (1/4 + -1) * (↑(2:ℕ) : ℝ)) by norm_num,
        rpow_add hN0 1, rpow_one]

theorem frequency_lower (j : ℕ) (hj : 0 < j) : 1 ≤ 2 * π * j / log 2 := by
  have hlog : 0 < log 2 := by linarith [log_two_lb]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [le_div_iff₀ hlog]
  nlinarith [log_two_ub, Real.two_le_pi]

theorem frequency_upper {N j : ℕ} {b : ℝ} (hN : 0 < N)
    (hN' : 2 * π / log 2 ≤ N) (hj : (j:ℝ) ≤ (N:ℝ)^b) :
    2 * π * j / log 2 ≤ (N:ℝ)^(b+1) := by
  rw [rpow_add (by positivity : 0 < (N:ℝ)), rpow_one,
    show 2 * π * j / log 2 = j * (2 * π / log 2) by ring]
  have hlog : 0 < log 2 := by linarith [log_two_lb]
  exact mul_le_mul hj hN' (by positivity) (by positivity)

end Cancel

theorem log_cancel (b : ℝ)
    (hv : ∀ a b : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ M : ℕ, N ≤ M → M ≤ 2*N → ∀ t : ℝ, (N:ℝ)^a ≤ t → t ≤ (N:ℝ)^b →
        ‖∑ n ∈ Finset.Ico N M, Complex.exp ((↑(t * Real.log n) : ℂ) * Complex.I)‖ ≤
          (N:ℝ)^(1-c)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j : ℕ, 0 < j → (j:ℝ) ≤ (N:ℝ)^b →
        ‖∑ n ∈ Finset.Ico N (2*N), ((n:ℂ)⁻¹ * ph n ^ j)‖ ≤ (N:ℝ)^(-c) := by
  obtain ⟨c, hc, hlarge⟩ := hv (1/4) (b+1) (by norm_num)
  refine ⟨min (1/4) c, lt_min (by norm_num) hc, ?_⟩
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlarge, eventually_gt_atTop (0:ℕ), hp.eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * π / log 2))]
    with N hvN hN hN' hN''
  intro j hj hj'
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rcases le_total (2 * π * j / log 2) ((N:ℝ) ^ (1/4:ℝ)) with hlow | hhigh
  · exact (Cancel.low_decay hN rfl (Cancel.frequency_lower j hj) hlow hN').trans
      (rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_left _ _)))
  · have hu := Cancel.frequency_upper hN hN'' hj'
    exact (Cancel.high (j := j) (c := c) hN
      (fun M hm hm' => hvN M hm hm' _ hhigh hu)).trans
      (rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_right _ _)))

end LogWalk

/-!
# Weighted products of a smooth carrier with short intervals

Each r in the carrier contributes a dyadic block based at ⌈W/r⌉.
The weights are combined on collisions, retaining the exact sum.
-/

namespace LogWalk.TerminalProof
noncomputable section
open Finset Real

structure Valid (W e C : ℝ) (R : Finset ℕ) : Prop where
  hw : 1 ≤ W
  he : 0 < e
  hew : 4 ≤ W^e
  hc : 1 ≤ C
  size : ∀ r ∈ R, W ^ (1-2*e) ≤ (r:ℝ) ∧ (r:ℝ) ≤ W ^ (1-e) ∧
    ∀ p ∈ r.primeFactors, (p:ℝ) ≤ W^e
  mass : 1/C ≤ ∑ r ∈ R, (r:ℝ)⁻¹
  mult : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 4*W → ((R.filter fun r => r ∣ m).card : ℝ) ≤ C

def start (W : ℝ) (r : ℕ) := ⌈W / r⌉₊

def block (W : ℝ) (r : ℕ) := Ico (start W r) (2 * start W r)

abbrev Pair := Σ _r : ℕ, ℕ

def pairs (W : ℝ) (R : Finset ℕ) : Finset Pair := R.sigma (block W)
def val (v : Pair) := v.1 * v.2
def support (W : ℝ) (R : Finset ℕ) := (pairs W R).image val
def copies (W : ℝ) (R : Finset ℕ) (m : ℕ) := (pairs W R).filter fun v => val v = m
def weight (W : ℝ) (R : Finset ℕ) (m : ℕ) : ℝ := (copies W R m).card * (m : ℝ)⁻¹

variable {W e C : ℝ} {R : Finset ℕ} {r n m : ℕ}

lemma group {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ m ∈ support W R, (copies W R m).card • f m) =
      ∑ r ∈ R, ∑ n ∈ block W r, f (r*n) := by
  have hmap : ∀ v ∈ pairs W R, val v ∈ support W R := fun _ h => mem_image_of_mem _ h
  have h := sum_fiberwise_of_maps_to' hmap f
  simp only [sum_const, pairs, sum_sigma, val] at h
  exact h

lemma copies_le (hm : 0 < m) :
    (copies W R m).card ≤ (R.filter fun r => r ∣ m).card := by
  apply card_le_card_of_injOn Sigma.fst
  · intro v hv
    obtain ⟨h, he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_sigma.mp h).1, he ▸ (dvd_mul_right v.1 v.2 : v.1 ∣ val v)⟩
  · rintro ⟨r, n⟩ hv ⟨r', n'⟩ hw he
    change r = r' at he
    subst r'
    have hv' : r*n = m := (mem_filter.mp hv).2
    have hw' : r*n' = m := (mem_filter.mp hw).2
    have hp : 0 < r := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hv'
      exact hm.ne' hv'.symm
    rw [Nat.eq_of_mul_eq_mul_left hp (hv'.trans hw'.symm)]

lemma Valid.pos (h : Valid W e C R) : 0 < W := zero_lt_one.trans_le h.hw

lemma Valid.rpos (h : Valid W e C R) (hr : r ∈ R) : 0 < (r:ℝ) :=
  (Real.rpow_pos_of_pos h.pos _).trans_le (h.size r hr).1

lemma Valid.start_bounds (h : Valid W e C R) (hr : r ∈ R) :
    W^e ≤ (start W r : ℝ) ∧ 2*(start W r : ℝ) ≤ W^(3*e) ∧
    W ≤ (r : ℝ) * start W r ∧ (r : ℝ) * start W r ≤ 2*W := by
  have hw := h.pos
  have hp := h.rpos hr
  have hlo : W^e ≤ W / r := by
    rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left (h.size r hr).2.1 (by positivity)) ?_
    rw [← Real.rpow_add hw, add_sub_cancel, Real.rpow_one]
  have hhi : W / r ≤ W^(2*e) := by
    rw [div_le_iff₀ hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.size r hr).1 (by positivity))
    rw [← Real.rpow_add hw, add_sub_cancel, Real.rpow_one]
  have hl : W / r ≤ (start W r : ℝ) := Nat.le_ceil _
  have hu : (start W r : ℝ) ≤ 2 * (W / r) := by
    have hu' : (start W r : ℝ) < W / r + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [h.hew]
  refine ⟨hlo.trans hl, ?_, ?_, ?_⟩
  · calc
      _ ≤ 4 * W^(2*e) := by linarith
      _ ≤ W^e * W^(2*e) := mul_le_mul_of_nonneg_right h.hew (by positivity)
      _ = _ := by rw [← Real.rpow_add hw]; ring_nf
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp hl
  · rw [← mul_div_assoc] at hu
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp hu

lemma Valid.start_pos (h : Valid W e C R) (hr : r ∈ R) : 0 < start W r := by
  have h₀ : 0 < (start W r : ℝ) := lt_of_lt_of_le (by linarith [h.hew]) (h.start_bounds hr).1
  exact_mod_cast h₀

lemma Valid.bounds (h : Valid W e C R) (hm : m ∈ support W R) :
    W ≤ (m:ℝ) ∧ (m:ℝ) ≤ 4*W ∧ ∀ p ∈ m.primeFactors, (p:ℝ) ≤ W^(3*e) := by
  obtain ⟨⟨r,n⟩, hpair, rfl⟩ := mem_image.mp hm
  have hr : r ∈ R := (mem_sigma.mp hpair).1
  obtain ⟨hn₁, hn₂⟩ : start W r ≤ n ∧ n < 2 * start W r :=
    mem_Ico.mp (mem_sigma.mp hpair).2
  have hp := h.rpos hr
  have hrp : 0 < r := by exact_mod_cast hp
  have hnp := (h.start_pos hr).trans_le hn₁
  obtain ⟨_, hsmall, hlow, hhigh⟩ := h.start_bounds hr
  have hn : (n:ℝ) ≤ 2 * (start W r : ℝ) := by exact_mod_cast hn₂.le
  change W ≤ ((r*n:ℕ):ℝ) ∧ ((r*n:ℕ):ℝ) ≤ 4*W ∧ ∀ p ∈ (r*n).primeFactors, _
  rw [Nat.cast_mul, Nat.primeFactors_mul hrp.ne' hnp.ne']
  refine ⟨hlow.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn₁) hp.le), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  · intro p hmem
    rcases mem_union.mp hmem with hmem | hmem
    · exact ((h.size r hr).2.2 p hmem).trans
        (Real.rpow_le_rpow_of_exponent_le h.hw (by linarith [h.he]))
    · have hp' := Nat.le_of_dvd hnp (Nat.mem_primeFactors.mp hmem).2.1
      exact (Nat.cast_le.mpr hp').trans (hn.trans hsmall)

lemma Valid.weight_bounds (h : Valid W e C R) (hm : m ∈ support W R) :
    0 ≤ weight W R m ∧ weight W R m ≤ C / W := by
  obtain ⟨hl, hu, _⟩ := h.bounds hm
  have hp : 0 < m := by exact_mod_cast (h.pos.trans_le hl)
  have hc := (Nat.cast_le.mpr (copies_le (W := W) (R := R) hp)).trans (h.mult m hp hu)
  unfold weight
  rw [← div_eq_mul_inv]
  exact ⟨by positivity, (div_le_div_of_nonneg_right hc (by positivity)).trans
    (div_le_div_of_nonneg_left (by linarith [h.hc]) h.pos hl)⟩

lemma Valid.mass_upper (h : Valid W e C R) : ∑ m ∈ support W R, weight W R m ≤ 4*C := by
  have hw := h.pos
  have hsub : support W R ⊆ Icc 1 ⌊4*W⌋₊ := by
    intro m hm
    obtain ⟨hl, hu, _⟩ := h.bounds hm
    exact mem_Icc.mpr ⟨by exact_mod_cast (h.hw.trans hl), Nat.le_floor hu⟩
  have hc : ((support W R).card : ℝ) ≤ 4*W := by
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _m ∈ support W R, C / W := sum_le_sum fun _ hm => (h.weight_bounds hm).2
    _ = ((support W R).card : ℝ) * (C / W) := by simp
    _ ≤ 4*W * (C/W) := mul_le_mul_of_nonneg_right hc (div_nonneg (by linarith [h.hc]) hw.le)
    _ = _ := by field_simp

lemma block_mass (hr : 0 < (r:ℝ)) (N : ℕ) (hN : 0 < N) :
    (r:ℝ)⁻¹ / 2 ≤ ∑ n ∈ Ico N (2*N), ((↑(r*n:ℕ)):ℝ)⁻¹ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  calc
    _ = ∑ _n ∈ Ico N (2*N), ((r:ℝ) * (2*N))⁻¹ := by
      rw [sum_const, Nat.card_Ico, show 2*N-N = N by omega, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le hl
      rw [Nat.cast_mul]
      have hle : (n:ℝ) ≤ 2*N := by exact_mod_cast hu.le
      simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hr hn')
        (mul_le_mul_of_nonneg_left hle hr.le)

lemma Valid.mass_compare (h : Valid W e C R) :
    (∑ r ∈ R, (r:ℝ)⁻¹) / 2 ≤ ∑ m ∈ support W R, weight W R m := by
  have hh := group (W := W) (R := R) (fun n => (n:ℝ)⁻¹)
  simp only [nsmul_eq_mul] at hh
  unfold weight
  rw [hh, sum_div]
  exact sum_le_sum fun r hr => block_mass (h.rpos hr) _ (h.start_pos hr)

lemma Valid.mass_lower (h : Valid W e C R) :
    1 / (8*C) ≤ ∑ m ∈ support W R, weight W R m := by
  refine le_trans ?_ h.mass_compare
  have hp : 0 < C := by linarith [h.hc]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact le_trans (show (1 : ℝ) / (8*C) * 2 ≤ 1 / C by field_simp; norm_num) h.mass

lemma Valid.twist (h : Valid W e C R) (j : ℕ) :
    (∑ m ∈ support W R, (weight W R m : ℂ) * ph m ^ j) =
      ∑ r ∈ R, ((r:ℂ)⁻¹ * ph r ^ j) * (∑ n ∈ block W r, (n:ℂ)⁻¹ * ph n ^ j) := by
  have hh := group (W := W) (R := R) (fun m => (m:ℂ)⁻¹ * ph m ^ j)
  simp only [nsmul_eq_mul] at hh
  simp only [weight, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, mul_assoc]
  rw [hh]
  apply sum_congr rfl
  intro r hr
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (h.start_pos hr).trans_le (mem_Ico.mp hn).1
  rw [Nat.cast_mul, Nat.cast_mul, ph_mul (h.rpos hr) hp, mul_pow, mul_inv]
  ring

lemma Valid.twist_bound (h : Valid W e C R) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ N : ℕ, W^e ≤ (N:ℝ) →
      ‖∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j‖ ≤ B) :
    ‖∑ m ∈ support W R, (weight W R m : ℂ) * ph m ^ j‖ ≤ (8*C)*B := by
  rw [h.twist]
  calc
    _ ≤ ∑ r ∈ R, ‖((r:ℂ)⁻¹ * ph r ^ j) * (∑ n ∈ block W r, (n:ℂ)⁻¹ * ph n ^ j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ R, (r:ℝ)⁻¹ * B := by
      apply sum_le_sum
      intro r hr
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_ph, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (hb _ (h.start_bounds hr).1) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [h.mass_compare, h.mass_upper]) hB

end
end LogWalk.TerminalProof

/-!
# Terminal Dirichlet factor

The factor is supported on [W,4W] and is smooth at scale W^(3e).
Dyadic cancellation is applied at sizes N ≥ W^e, with the frequency
range enlarged to N^(3/e). Half of the resulting exponent absorbs
the fixed carrier constant.
-/
namespace LogWalk
noncomputable section
open Filter Finset TerminalProof

theorem terminal (e : ℝ) (he : 0 < e) (he' : e < 1/4)
    (hc : ∀ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ j : ℕ,
      0 < j → (j:ℝ) ≤ (N:ℝ)^b →
      ‖∑ n ∈ Finset.Ico N (2*N), ((n:ℂ)⁻¹ * ph n ^ j)‖ ≤ (N:ℝ)^(-c)) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ W : ℝ in Filter.atTop,
      ∃ (s : Finset ℕ) (a : ℕ → ℝ),
        (∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W ∧
          ∀ p ∈ n.primeFactors, (p:ℝ) ≤ W^(3*e)) ∧
        1/C ≤ (∑ n ∈ s, a n) ∧ (∑ n ∈ s, a n) ≤ C ∧
        ∀ j : ℕ, 0 < j → (j:ℝ) ≤ W^3 →
          ‖∑ n ∈ s, (a n : ℂ) * ph n ^ j‖ ≤ W^(-c) := by
  obtain ⟨C, hC, hcarrier⟩ := carrier e he he'
  obtain ⟨d, hd, hcancel⟩ := hc (3/e)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hcancel
  let c := e*d/2
  have hpos : 0 < c := by unfold c; positivity
  refine ⟨8*C, c, by linarith, hpos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hcarrier,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (max 4 (N₀:ℝ))),
    (tendsto_rpow_atTop hpos).eventually (eventually_ge_atTop (8*C))]
    with W hW hr hew hbig
  have hw : 0 < W := by linarith
  obtain ⟨R, hR, hmass, hmult⟩ := hr
  have h : Valid W e C R := ⟨hW, he, le_trans (le_max_left _ _) hew, hC, hR, hmass, hmult⟩
  refine ⟨support W R, weight W R, ?_, h.mass_lower, h.mass_upper.trans (by linarith), ?_⟩
  · intro n hn
    obtain ⟨hl, hu, hp⟩ := h.bounds hn
    obtain ⟨h₁, h₂⟩ := h.weight_bounds hn
    exact ⟨hl, hu, h₁, h₂.trans (div_le_div_of_nonneg_right (by linarith) hw.le), hp⟩
  · intro j hj hj'
    have hdy (N : ℕ) (hN : W^e ≤ (N:ℝ)) :
        ‖∑ n ∈ Ico N (2*N), (n:ℂ)⁻¹ * ph n ^ j‖ ≤ W^(-(e*d)) := by
      have hn : N₀ ≤ N :=
        Nat.cast_le.mp ((le_max_right (4:ℝ) (N₀:ℝ)).trans (hew.trans hN))
      have hf : (j:ℝ) ≤ (N:ℝ)^(3/e) := by
        calc
          _ ≤ W^3 := hj'
          _ = (W^e)^(3/e) := by
            rw [← Real.rpow_mul hw.le, show e * (3/e) = 3 by field_simp]
            norm_cast
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hN (by positivity)
      refine le_trans (hN₀ N hn j hj hf) ?_
      rw [← mul_neg, Real.rpow_mul hw.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hN (by linarith)
    refine (h.twist_bound j (by positivity) hdy).trans ?_
    calc
      _ ≤ W^c * W^(-(e*d)) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = W^(-c) := by rw [← Real.rpow_add hw]; unfold c; ring_nf

end
end LogWalk

/-!
An elementary subpower bound on the divisor function. Bernoulli's inequality
handles arbitrary prime powers, with one fixed penalty for each small prime.
-/
namespace LogWalk.Extraction
noncomputable section
open Finset

private theorem prod_pow_real (s : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    (∏ p ∈ s, ((p : ℝ)^a) ^ f p) = ((↑(∏ p ∈ s, p ^ f p) : ℝ)) ^ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp, ih, Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity), mul_comm a]

private theorem prime_bound {a A p : ℝ} (ha : 0 < a) (hp : 2 ≤ p)
    (hA : 1 ≤ A) (h : 1 ≤ A * (p^a - 1)) (k : ℕ) :
    (k : ℝ) + 1 ≤ A * (p^a)^k := by
  have hpos := Real.one_lt_rpow (show 1 < p by linarith) ha
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (one_add_mul_sub_le_pow (show -1 ≤ p^a by linarith) k) (by linarith : 0 ≤ A))
  linarith only [hA, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem divisor_subpower (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^a := by
  obtain ⟨B,hB⟩ := exists_nat_ge ((2:ℝ)^a⁻¹)
  let A := 1 + ((2:ℝ)^a - 1)⁻¹
  have h0 := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) ha
  have hA : 1 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr (by linarith))
  let K (p : ℕ) := if p < B then A else 1
  have hk (p : ℕ) : 1 ≤ K p := by unfold K; split <;> linarith
  have hk' (p : ℕ) (hp : (2:ℝ) ≤ p) : 1 ≤ K p * ((p : ℝ)^a - 1) := by
    unfold K
    split
    · have hpow := Real.rpow_le_rpow (show (0:ℝ) ≤ 2 by norm_num) hp ha.le
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (show (2:ℝ)^a - 1 ≤ (p:ℝ)^a - 1 by linarith only [hpow]) (show (0 : ℝ) ≤ A by linarith))
      unfold A
      rw [add_mul, inv_mul_cancel₀ (sub_pos.mpr h0).ne']
      linarith
    · rename_i h
      have he : (2:ℝ) ≤ (p:ℝ)^a := by
        rw [← Real.rpow_inv_rpow (show (0:ℝ) ≤ 2 by norm_num) ha.ne']
        exact Real.rpow_le_rpow (by positivity) (hB.trans (Nat.cast_le.mpr (le_of_not_gt h))) ha.le
      linarith
  refine ⟨A ^ B, one_le_pow₀ hA, ?_⟩
  intro n hn
  have hprod : ∏ p ∈ n.primeFactors, K p ≤ A ^ B := by
    have hcard : (n.primeFactors.filter fun p => p < B).card ≤ B := by
      have hsub : (n.primeFactors.filter fun p => p < B) ⊆ range B :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      simpa using card_le_card hsub
    unfold K
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hA hcard
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, K p * ((p:ℝ)^a) ^ n.factorization p := by
      apply Finset.prod_le_prod
      · intros; positivity
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      push_cast
      exact prime_bound ha h2 (hk p) (hk' p h2) _
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_pow_real, ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact mul_le_mul_of_nonneg_right hprod (by positivity)

end
end LogWalk.Extraction

/-!
For a pair whose logarithmic phase is close to the target, scale its product
by the nearest power of two. This preserves smoothness and places the result
inside the required short interval.
-/
namespace LogWalk.Extraction
noncomputable section
open Finset Real
open scoped ComplexConjugate

def rescale (x y : ℝ) : ℕ := (round ((log x - log y) / log 2)).toNat

private theorem round_nat {z : ℝ} (hz : 0 ≤ z) : ((round z).toNat : ℝ) = round z := by
  have h : 0 ≤ round z := by
    by_contra! hh
    have h' : (round z : ℝ) ≤ -1 := by exact_mod_cast (show round z ≤ -1 by omega)
    linarith [(abs_le.mp (abs_sub_round z)).2]
  exact_mod_cast Int.toNat_of_nonneg h

private theorem log_bound {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    let d := (2:ℝ) ^ rescale x y * y
    |log d - log x| ≤ 1/2 ∧ |log d - log x| ≤ 2 * ‖ph y * conj (ph x) - 1‖ := by
  dsimp only
  have h2 : 0 < log 2 := by linarith [log_two_lb]
  let z := (log x - log y) / log 2
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (log_le_log hy hxy)) h2.le
  have hlog : log ((2:ℝ) ^ rescale x y * y) - log x = ((round z : ℝ) - z) * log 2 := by
    rw [Real.log_mul (by positivity) hy.ne', Real.log_pow]
    change ((round z).toNat : ℝ) * log 2 + log y - log x = _
    rw [round_nat hz, sub_mul, show z * log 2 = log x - log y from div_mul_cancel₀ _ h2.ne']
    ring
  have hclose : |(round z : ℝ) - z| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round z
  have hturn : turn ((round z : ℝ) - z) = ph y * conj (ph x) := by
    rw [sub_eq_add_neg, turn_add, turn_int, one_mul]
    rw [show -z = log y / log 2 + -(log x / log 2) by unfold z; ring, turn_add, turn_neg]
    rfl
  rw [hlog, abs_mul, abs_of_pos h2]
  have hle := mul_le_of_le_one_right (abs_nonneg ((round z : ℝ) - z)) log_two_ub
  exact ⟨hle.trans hclose, hle.trans (by rw [← hturn]; exact turn_lower hclose)⟩

private theorem log_to_abs {x d E : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hl : |log d - log x| ≤ 1/2) (he : |log d - log x| ≤ E) :
    d ≤ 2*x ∧ |d - x| ≤ 2*x*E := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hd)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hd hx)
  rw [Real.log_div hx.ne' hd.ne'] at h1
  rw [Real.log_div hd.ne' hx.ne'] at h2
  have h3 := (le_div_iff₀ hd).mp (show log x - log d + 1 ≤ x / d by linarith)
  have h4 := (le_div_iff₀ hx).mp (show log d - log x + 1 ≤ d / x by linarith)
  have hd2 : d ≤ 2*x := by
    nlinarith only [h3, mul_le_mul_of_nonneg_right (abs_le.mp hl).2 hd.le]
  have hE := (abs_nonneg _).trans he
  refine ⟨hd2, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [h4, mul_le_mul_of_nonneg_right (abs_le.mp he).1 hx.le, mul_nonneg hx.le hE]
  · nlinarith only [h3, mul_le_mul_of_nonneg_right (abs_le.mp he).2 hd.le,
      mul_le_mul_of_nonneg_right hd2 hE]

def combine (v : Tri × Tri) : ℕ := out3 v.1 * out3 v.2
def candidate (x : ℝ) (v : Tri × Tri) : ℕ := 2 ^ rescale x (combine v) * combine v

def usable (x ε : ℝ) (d : ℕ) : Prop :=
  0 < d ∧ (d:ℝ) ≤ 2*x ∧ |(d:ℝ)-x| ≤ sqrt x * log x ^ (1/4 : ℝ) ∧
    ∀ p ∈ d.primeFactors, (p:ℝ) ≤ x^ε

private theorem widen {x : ℝ} (hx : 0 < x) (hl : 0 ≤ log x)
    (hL : 32 ≤ log x ^ (1/8 : ℝ)) :
    2*x*(2*(8 * log x ^ (1/8 : ℝ) / sqrt x)) ≤ sqrt x * log x ^ (1/4 : ℝ) := by
  have hs := sqrt_pos_of_pos hx
  have hsq := Real.sq_sqrt hx.le
  have hp : log x ^ (1/4 : ℝ) = (log x ^ (1/8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hl]
    norm_num
  rw [hp]
  calc
    _ = sqrt x * (32 * log x ^ (1/8 : ℝ)) := by field_simp; nlinarith only [hsq]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by positivity)) hs.le

theorem candidate_usable {x ε : ℝ} (hx : 1 ≤ x) (h2 : 2 ≤ x^ε)
    (hL : 32 ≤ log x ^ (1/8 : ℝ)) {s : Finset Tri}
    (hs : ∀ v ∈ s, sqrt x / 4096 ≤ (out3 v : ℝ) ∧ (out3 v : ℝ) ≤ sqrt x / 4 ∧
      ∀ p ∈ (out3 v).primeFactors, (p:ℝ) ≤ x^ε)
    (v : Tri × Tri) (hv : v ∈ goodPairs x s) : usable x ε (candidate x v) := by
  obtain ⟨hv, hgood⟩ := mem_filter.mp hv
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  obtain ⟨ha1,ha2,ha3⟩ := hs _ ha
  obtain ⟨hb1,hb2,hb3⟩ := hs _ hb
  have hx' : 0 < x := by linarith
  have hpa : 0 < (out3 v.1 : ℝ) := lt_of_lt_of_le (by positivity) ha1
  have hpb : 0 < (out3 v.2 : ℝ) := lt_of_lt_of_le (by positivity) hb1
  have hp : 0 < (combine v : ℝ) := by rw [combine, Nat.cast_mul]; positivity
  have hxv : (combine v : ℝ) ≤ x := by
    rw [combine, Nat.cast_mul]
    refine (mul_le_mul ha2 hb2 hpb.le (by positivity)).trans ?_
    nlinarith [Real.sq_sqrt hx'.le]
  have hc : 0 < (candidate x v : ℝ) := by rw [candidate, Nat.cast_mul]; positivity
  have hl := log_bound hp hxv
  have hden : (candidate x v : ℝ) = (2:ℝ) ^ rescale x (combine v) * (combine v : ℝ) := by
    rw [candidate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only at hl
  rw [← hden, show ph (combine v) = ph (out3 v.1) * ph (out3 v.2) by
    rw [combine, Nat.cast_mul, ph_mul hpa hpb]] at hl
  obtain ⟨hbnd,hclose⟩ := log_to_abs hx' hc hl.1 hl.2
  refine ⟨Nat.cast_pos.mp hc, hbnd, ?_, ?_⟩
  · exact hclose.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgood (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans
      (widen hx' (Real.log_nonneg hx) hL))
  · intro p hmem
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdiv : p ∣ 2 ^ rescale x (combine v) * combine v := Nat.dvd_of_mem_primeFactors hmem
    rcases hpr.dvd_mul.mp hdiv with h | h
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow h)
      exact (show (p:ℝ) ≤ 2 by exact_mod_cast hle).trans h2
    · rcases hpr.dvd_mul.mp h with h | h
      · exact ha3 _ (Nat.mem_primeFactors.mpr ⟨hpr,h,(Nat.cast_pos.mp hpa).ne'⟩)
      · exact hb3 _ (Nat.mem_primeFactors.mpr ⟨hpr,h,(Nat.cast_pos.mp hpb).ne'⟩)

end
end LogWalk.Extraction

/-!
Extract distinct smooth integers. Every component of a pair divides its
rescaled product, so a sixth power of the divisor estimate bounds multiplicity.
-/
namespace LogWalk
noncomputable section
open Finset Real Filter

namespace Extraction

private def triples (d : ℕ) : Finset Tri :=
  d.divisors ×ˢ (d.divisors ×ˢ d.divisors)

private theorem mem_triples {v : Tri} {d : ℕ} (hd : 0 < d) (h : out3 v ∣ d) :
    v ∈ triples d := by
  have h1 : v.1 * v.2.1 ∣ d := dvd_trans (dvd_mul_right _ _) h
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) h1, hd.ne'⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) h1, hd.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) h, hd.ne'⟩⟩⟩

private theorem card_cost {x ε : ℝ} {P : Finset (Tri × Tri)}
    (hP : ∀ v ∈ P, usable x ε (candidate x v)) :
    P.card ≤ ∑ d ∈ P.image (candidate x), d.divisors.card ^ 6 := by
  let T (d : ℕ) := triples d ×ˢ triples d
  have hsub : P ⊆ (P.image (candidate x)).biUnion T := by
    intro v hv
    have hd := (hP v hv).1
    have h : out3 v.1 * out3 v.2 ∣ candidate x v := dvd_mul_left _ _
    exact mem_biUnion.mpr ⟨candidate x v, mem_image_of_mem _ hv,
      mem_product.mpr ⟨mem_triples hd (dvd_trans (dvd_mul_right _ _) h),
        mem_triples hd (dvd_trans (dvd_mul_left _ _) h)⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro d _
  simp only [T, triples, card_product]
  exact le_of_eq (by ring)

private theorem card_bound {x ε δ A : ℝ} (hx : 0 < x) (hδ : 0 < δ) (ha : 0 < A)
    (hA : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ A * (n : ℝ)^(δ/24))
    {P : Finset (Tri × Tri)} (hP : ∀ v ∈ P, usable x ε (candidate x v)) :
    (P.card : ℝ) ≤ ((P.image (candidate x)).card : ℝ) *
      ((A * 2^(δ/24))^6 * x^(δ/4)) := by
  have h : (P.card : ℝ) ≤ ∑ d ∈ P.image (candidate x), (d.divisors.card : ℝ)^6 := by
    exact_mod_cast card_cost hP
  apply h.trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  obtain ⟨hd0,hd2,_⟩ := hP v hv
  calc
    _ ≤ (A * (2*x)^(δ/24)) ^ 6 := by
      apply pow_le_pow_left₀ (by positivity)
      exact (hA _ hd0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hd2 (by positivity)) ha.le)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hx.le, ← mul_assoc, mul_pow,
        ← Real.rpow_mul_natCast hx.le]
      push_cast
      rw [show δ / 24 * 6 = δ/4 by ring]

private theorem mass_count {x δ C K S G : ℝ} (hx : 0 < x) (hc : 0 < C)
    (hs : 0 ≤ S) (hK : C*K ≤ x^(δ/2)) (hg : G ≤ S * (K*x^(δ/4)))
    (h : 1 / (C*sqrt x) ≤ G * (x^(-(1:ℝ)/2 + δ/8))^2) :
    x^(1/2-δ) ≤ S := by
  have h1 := (div_le_iff₀ (show 0 < C*sqrt x by positivity)).mp h
  have h2 : 1 ≤ S * x^(-(1:ℝ)/2+δ) := by
    let a := -(1:ℝ)/2 + δ/8
    calc
      1 ≤ G * (x^a)^2 * (C*sqrt x) := h1
      _ ≤ S * (K*x^(δ/4)) * (x^a)^2 * (C*sqrt x) := by gcongr
      _ = S * (C*K * x^(-(1:ℝ)/2+δ/2)) := by
        rw [Real.sqrt_eq_rpow]
        rw [show -(1:ℝ)/2 + δ/2 = (δ/4 + a) + a + 1/2 by unfold a; ring,
          Real.rpow_add hx (δ/4 + a + a) (1/2), Real.rpow_add hx (δ/4 + a) a,
          Real.rpow_add hx (δ/4) a]
        ring
      _ ≤ S * (x^(δ/2) * x^(-(1:ℝ)/2+δ/2)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx, show δ/2 + (-(1:ℝ)/2+δ/2) = -1/2 + δ by ring]
  rw [show -(1:ℝ)/2+δ = -(1/2-δ) by ring, Real.rpow_neg hx.le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), one_mul] at h2
  exact h2

private theorem eventual_power {a : ℝ} (ha : 0 < a) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C ≤ x^a := by
  filter_upwards [eventually_ge_atTop (C ^ a⁻¹)] with x hx
  exact (Real.rpow_inv_rpow hc ha.ne').symm.trans_le (Real.rpow_le_rpow (by positivity) hx ha.le)

end Extraction

open Extraction in
theorem extract : extract_goal := by
  intro ε δ C hε hδ hC
  obtain ⟨A,hA,ha⟩ := divisor_subpower (δ/24) (by positivity)
  let K := (A * (2:ℝ)^(δ/24))^6
  have hA0 : 0 < A := by linarith
  have hc : 0 < C := by linarith
  have hL : ∀ᶠ x : ℝ in atTop, 32 ≤ log x ^ (1/8 : ℝ) :=
    Real.tendsto_log_atTop.eventually (eventual_power (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ), eventual_power hε (show (0:ℝ) ≤ 2 by norm_num),
    hL, eventual_power (show 0 < δ/2 by positivity) (show 0 ≤ C*K by unfold K; positivity)]
    with x hx h2 hL' hK
  intro s w hs hw
  have hx0 : 0 < x := by linarith
  let P := goodPairs x s
  have hP (v : Tri × Tri) (hv : v ∈ P) : usable x ε (candidate x v) :=
    candidate_usable hx h2 hL' (s := s) (fun a h =>
      ⟨(hs a h).1, (hs a h).2.1, (hs a h).2.2.2.2⟩) v hv
  refine ⟨P.image (candidate x), ?_, ?_⟩
  · apply mass_count hx0 hc (Nat.cast_nonneg _) hK (card_bound hx0 hδ hA0 ha hP)
    apply hw.trans
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hv).1
    obtain ⟨_,_,h₁₀,h₁',_⟩ := hs _ h₁
    obtain ⟨_,_,h₂₀,h₂',_⟩ := hs _ h₂
    rw [sq]
    exact mul_le_mul h₁' h₂' h₂₀ (by positivity)
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    exact ⟨(hP v hv).1, (hP v hv).2.2⟩

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

def mix_goal : Prop :=
  ∀ (x e δ A Z W C : ℝ) (p q s : Finset ℕ) (a : ℕ → ℝ),
    1 < x → 0 < e → 0 < δ → 1 < A → 1 < Z → 1 ≤ W → 1 ≤ C →
    4096*A*Z*W = Real.sqrt x → 16*A ≤ x^e → 16*Z ≤ x^e →
    40960000 * C * Real.log A * Real.log Z ≤ x^(δ/8) →
    Pack A p → Pack Z q →
    (∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W ∧
      ∀ r ∈ n.primeFactors, (r:ℝ) ≤ x^e) →
    ∃ (t : Finset Tri) (w : Tri → ℝ),
      (∀ v ∈ t, Real.sqrt x / 4096 ≤ (out3 v : ℝ) ∧ (out3 v : ℝ) ≤ Real.sqrt x / 4 ∧
        0 ≤ w v ∧ w v ≤ x ^ (-(1:ℝ)/2 + δ/8) ∧
        ∀ r ∈ (out3 v).primeFactors, (r:ℝ) ≤ x^e) ∧
      (∑ v ∈ t, w v) = ∑ n ∈ s, a n ∧
      ∀ j : ℕ, freq t w (fun v => ph (out3 v)) j =
        primeAvg p j * primeAvg q j * (∑ n ∈ s, (a n : ℂ) * ph n ^ j)

end
end LogWalk

/-!
# Mixing two prime averages with the terminal factor

Keep the triples distinct, so each prime coordinate contributes its own
normalization to the mass and to each Fourier coefficient.
-/
namespace LogWalk
noncomputable section
open Finset Real

namespace MixProof

def wt (p q : Finset ℕ) (a : ℕ → ℝ) (v : Tri) := a v.2.2 / (p.card * (q.card : ℝ))

lemma wt_bound {x δ A Z W C P Q y : ℝ} (hx : 0 < x) (hA : 1 < A) (hZ : 1 < Z)
    (hW : 0 < W) (hC : 0 < C) (hscale : 4096*A*Z*W = Real.sqrt x)
    (hlog : 40960000 * C * Real.log A * Real.log Z ≤ x^(δ/8))
    (hP : A/(100*Real.log A) ≤ P) (hQ : Z/(100*Real.log Z) ≤ Q) (hy : y ≤ C/W) :
    y / (P*Q) ≤ x ^ (-(1:ℝ)/2 + δ/8) := by
  have ha : 0 < A := by linarith
  have hz : 0 < Z := by linarith
  have hl := log_pos hA
  have hl' := log_pos hZ
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  calc
    _ ≤ C / W / (P * Q) := div_le_div_of_nonneg_right hy (by positivity)
    _ ≤ C / W / ((A / (100 * log A)) * (Z / (100 * log Z))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hP hQ (by positivity) hp.le)
    _ = 40960000 * C * log A * log Z / Real.sqrt x := by
      rw [← hscale]
      field_simp
      ring
    _ ≤ x^(δ/8) / Real.sqrt x := div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      congr 1
      ring

lemma wt_total (p q s : Finset ℕ) (a : ℕ → ℝ)
    (hp : 0 < (p.card:ℝ)) (hq : 0 < (q.card:ℝ)) :
    (∑ v ∈ p ×ˢ q ×ˢ s, wt p q a v) = ∑ n ∈ s, a n := by
  simp only [sum_product, wt, ← Finset.sum_div, sum_const, nsmul_eq_mul]
  field_simp

lemma wt_freq (p q s : Finset ℕ) (a : ℕ → ℝ) (hp : ∀ i ∈ p, 0 < (i:ℝ))
    (hq : ∀ i ∈ q, 0 < (i:ℝ)) (hs : ∀ i ∈ s, 0 < (i:ℝ)) (j : ℕ) :
    freq (p ×ˢ q ×ˢ s) (wt p q a) (fun v => ph (out3 v)) j =
      primeAvg p j * primeAvg q j * (∑ n ∈ s, (a n : ℂ) * ph n ^ j) := by
  rw [freq, primeAvg, primeAvg, div_mul_div_comm, div_mul_eq_mul_div, mul_assoc]
  simp only [sum_product, sum_mul_sum, Finset.sum_div]
  simp only [Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun n hn => ?_
  simp only [wt, out3, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul]
  rw [ph_mul (mul_pos (hp u hu) (hq v hv)) (hs n hn), ph_mul (hp u hu) (hq v hv),
    mul_pow, mul_pow]
  ring

end MixProof

open MixProof

theorem mix : mix_goal := by
  intro x e δ A Z W C p q s a hx _he _hδ hA hZ hW hC hscale hA' hZ' hlog hp hq hs
  have ha : 0 < A := by linarith
  have hz : 0 < Z := by linarith
  have hw : 0 < W := by linarith
  have hc : 0 < C := by linarith
  have hl := log_pos hA
  have hl' := log_pos hZ
  have hpc : 0 < (p.card:ℝ) := lt_of_lt_of_le (by positivity) hp.2.2
  have hqc : 0 < (q.card:ℝ) := lt_of_lt_of_le (by positivity) hq.2.2
  refine ⟨p ×ˢ q ×ˢ s, wt p q a, ?_, wt_total p q s a hpc hqc,
    wt_freq p q s a (fun i hi => ha.trans_le (hp.1 i hi).2.1)
      (fun i hi => hz.trans_le (hq.1 i hi).2.1) (fun i hi => hw.trans_le (hs i hi).1)⟩
  rintro ⟨u,v,n⟩ h
  simp only [mem_product] at h
  obtain ⟨hpu, hqu, hsn⟩ := h
  obtain ⟨hu, hu₁, hu₂⟩ := hp.1 u hpu
  obtain ⟨hv, hv₁, hv₂⟩ := hq.1 v hqu
  obtain ⟨hn₁, hn₂, hna, hnb, hnp⟩ := hs n hsn
  have hn : 0 < n := by exact_mod_cast (hw.trans_le hn₁)
  simp only [out3, wt, Nat.cast_mul]
  refine ⟨?_, ?_, div_nonneg hna (by positivity), wt_bound (by linarith) hA hZ hw hc
    hscale hlog hp.2.2 hq.2.2 hnb, ?_⟩
  · calc
      _ = A * Z * W := by rw [← hscale]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hu₁ hv₁ hz.le (by positivity)) hn₁ hw.le (by positivity)
  · calc
      _ ≤ (16*A) * (16*Z) * (4*W) := mul_le_mul
        (mul_le_mul hu₂ hv₂ (by positivity) (by positivity)) hn₂ (by positivity) (by positivity)
      _ = _ := by rw [← hscale]; ring
  · intro r hr
    rw [Nat.primeFactors_mul (Nat.mul_pos hu.pos hv.pos).ne' hn.ne',
      Nat.primeFactors_mul hu.ne_zero hv.ne_zero, hu.primeFactors, hv.primeFactors] at hr
    simp only [mem_union, mem_singleton] at hr
    rcases hr with (rfl | rfl) | h
    · exact hu₂.trans hA'
    · exact hv₂.trans hZ'
    · exact hnp r h

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

/-- The three mean square estimates used in the proof have lengths
ZW, A^k W, and Z^l. The moment costs must be compensated by the
two thresholds X,Y and the final cancellation factor V. -/
structure Levels (T : ℕ) (A Z W C V X Y : ℝ) (k l : ℕ) : Prop where
  a : 1 < A
  z : 1 < Z
  w : 1 ≤ W
  cost : 1 ≤ C
  v : 0 < V
  x : 100000000 * C^4 ≤ X
  xy : X ≤ Y
  kpos : 0 < k
  lpos : 0 < l
  length1 : (T:ℝ) ≤ Z*W
  length2 : (T:ℝ) ≤ A^k*W
  length3 : (T:ℝ) ≤ Z^l
  small1 : (100000*log Z)^2 ≤ X
  small2 : 100000 * (k:ℝ) * log A ≤ X
  small3 : 100000 * (l:ℝ) * log Z ≤ Y
  mid : X^(4*k) ≤ Y
  top : Y^(4*l)*X ≤ V^2

theorem primeAvg_norm (p : Finset ℕ) (j : ℕ) : ‖primeAvg p j‖ ≤ 1 := by
  rw [primeAvg, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ ((norm_sum_le _ _).trans (by simp [norm_pow])) (by positivity)

theorem partition_freq {P Q B : ℂ} (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1)
    {X Y V : ℝ} (hx : 0 < X) (hy : 0 < Y) (hv : 0 < V)
    (hb : ‖B‖ ≤ V⁻¹) (k l : ℕ) :
    ‖P * Q * B‖^2 ≤
      (1 / X)^2 * ‖Q * B‖^2 + (X^k / Y)^2 * ‖P^k * B‖^2 +
      (Y^l / V)^2 * ‖Q^l‖^2 := by
  simp only [norm_mul, norm_pow]
  by_cases h₁ : ‖P‖ ≤ 1 / X
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_assoc, mul_pow]
    gcongr
  by_cases h₂ : ‖Q‖ ≤ 1 / Y
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hu := (div_le_iff₀ hx).mp (le_of_not_ge h₁)
    have hk : 1 ≤ (‖P‖ * X)^k := one_le_pow₀ hu
    have hk' : ‖P‖ * ‖Q‖ ≤ X^k / Y * ‖P‖^k := by
      calc
        _ ≤ (‖P‖ * X)^k * (1/Y) := mul_le_mul (hp.trans hk) h₂ (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    rw [← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk' (norm_nonneg B)) 2
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hu := (div_le_iff₀ hy).mp (le_of_not_ge h₂)
  have hl : 1 ≤ (‖Q‖ * Y)^l := one_le_pow₀ hu
  have h' : ‖P‖ * ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg P]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul (h'.trans hl) hb (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)

theorem mid_cost {T k l : ℕ} {A Z W C V X Y : ℝ} (h : Levels T A Z W C V X Y k l)
    (hx : 0 < X) :
    (X^k / Y)^2 * (100000*k*log A)^(2*k) ≤ 1 / X := by
  have hy := hx.trans_le h.xy
  have hA := log_pos h.a
  calc
    _ ≤ (X^k / Y)^2 * X^(2*k) := by gcongr; exact h.small2
    _ = X^(4*k) / Y^2 := by rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add,
                              show k*2+2*k = 4*k by omega]
    _ ≤ Y / Y^2 := by gcongr; exact h.mid
    _ = 1/Y := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le hx h.xy

theorem high_cost {T k l : ℕ} {A Z W C V X Y : ℝ} (h : Levels T A Z W C V X Y k l)
    (hx : 0 < X) :
    (Y^l / V)^2 * (100000*l*log Z)^(2*l) ≤ 1/X := by
  have hv := h.v
  have hz := log_pos h.z
  calc
    _ ≤ (Y^l / V)^2 * Y^(2*l) := by gcongr; exact h.small3
    _ = Y^(4*l) / V^2 := by rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add,
                              show l*2+2*l = 4*l by omega]
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hx).2 (by rw [one_mul]; exact h.top)

end
end LogWalk

/-!
# Multiscale bound on all nonzero frequencies
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem narrow_sum {T : ℕ} {f : ℕ → ℝ} (hn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Icc 1 T, f i ≤ ∑ i ∈ range (T+1), f i := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) (fun i _ _ => hn i)

theorem energy_bound (hm : moment_goal) {T k l : ℕ} {A Z W C V X Y : ℝ}
    (h : Levels T A Z W C V X Y k l)
    {p q s : Finset ℕ} {a : ℕ → ℝ} (hp : Pack A p) (hq : Pack Z q)
    (hs : ∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W)
    (ha : 1 / C ≤ ∑ n ∈ s, a n)
    (hb : ∀ j ∈ Icc 1 T, ‖∑ n ∈ s, (a n : ℂ) * ph n ^ j‖ ≤ V⁻¹) :
    (∑ j ∈ Icc 1 T, ‖primeAvg p j * primeAvg q j * (∑ n ∈ s, (a n : ℂ) * ph n ^ j)‖ ^ 2)
      ≤ (∑ n ∈ s, a n)^2 / 32 := by
  have hc : 0 < C := by linarith [h.cost]
  have hx : 0 < X := lt_of_lt_of_le (by positivity) h.x
  have hy := hx.trans_le h.xy
  let B := fun j : ℕ => ∑ n ∈ s, (a n : ℂ) * ph n ^ j
  let M := 1000000 * C^2
  have hm' : 0 ≤ M := by unfold M; positivity
  have hq1 : (∑ j ∈ Icc 1 T, ‖primeAvg q j * B j‖ ^ 2) ≤ M * X := by
    refine (narrow_sum (fun j => sq_nonneg _)).trans ?_
    have ht := hm Z W C q s a 1 T h.z h.w h.cost hq hs one_pos (by rw [pow_one]; exact h.length1)
    simp only [pow_one, Nat.cast_one, mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left h.small1 hm')
  have hp1 : (∑ j ∈ Icc 1 T, ‖primeAvg p j ^ k * B j‖ ^ 2) ≤
      M * (100000*k*log A)^(2*k) :=
    (narrow_sum (fun j => sq_nonneg _)).trans
      (hm A W C p s a k T h.a h.w h.cost hp hs h.kpos h.length2)
  have hq2 : (∑ j ∈ Icc 1 T, ‖primeAvg q j ^ l‖ ^ 2) ≤
      M * (100000*l*log Z)^(2*l) := by
    refine (narrow_sum (fun j => sq_nonneg _)).trans ?_
    have ht := hm Z 1 C q {1} (fun _ => 1) l T h.z le_rfl h.cost hq
      (by simp; linarith [h.cost]) h.lpos (by rw [mul_one]; exact h.length3)
    have hphi : ph (1:ℝ) = 1 := by simp [ph, turn]
    simpa [hphi, M] using ht
  have hfirst : (1/X)^2 * (∑ j ∈ Icc 1 T, ‖primeAvg q j * B j‖ ^ 2) ≤ M * (1/X) := by
    refine (mul_le_mul_of_nonneg_left hq1 (sq_nonneg _)).trans_eq ?_
    field_simp
  have hmid : (X^k/Y)^2 * (∑ j ∈ Icc 1 T, ‖primeAvg p j ^ k * B j‖ ^ 2) ≤ M * (1/X) := by
    refine (mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mid_cost h hx) hm'
  have hhigh : (Y^l/V)^2 * (∑ j ∈ Icc 1 T, ‖primeAvg q j ^ l‖ ^ 2) ≤ M * (1/X) := by
    refine (mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (high_cost h hx) hm'
  have hsum := sum_le_sum (fun j hj =>
    partition_freq (primeAvg_norm p j) (primeAvg_norm q j) hx hy h.v (hb j hj) k l)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans ?_
  have hcap : 3 * (M * (1/X)) ≤ (1/C)^2 / 32 := by
    unfold M
    field_simp
    linarith [h.x, show 0 ≤ C^4 by positivity]
  have hcap' := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ha 2) (by norm_num : (0:ℝ) ≤ 32)
  exact (add_le_add (add_le_add hfirst hmid) hhigh).trans (by linarith)

end
end LogWalk

/-!
# Choosing the two integral moments
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem step_count {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    ∃ k : ℕ, 0 < k ∧ b ≤ a^k ∧ a^k ≤ b^2 ∧ (k:ℝ) * log a ≤ 2*log b := by
  have hla := log_pos ha
  have hlb := log_pos (ha.trans_le hb)
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hb
  let k := ⌈log b / log a⌉₊
  have h : log b ≤ (k:ℝ) * log a := (div_le_iff₀ hla).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ)*log a ≤ 2*log b := by
    have hu := (Nat.ceil_lt_add_one (div_pos hlb hla).le)
    have hu' := mul_lt_mul_of_pos_right hu hla
    rw [add_mul, div_mul_cancel₀ _ hla.ne', one_mul] at hu'
    exact hu'.le.trans (by linarith [log_le_log ha0 hb])
  refine ⟨k, Nat.ceil_pos.mpr (div_pos hlb hla), ?_, ?_, h₂⟩
  · rwa [← log_le_log_iff hb0 (by positivity), log_pow]
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    exact h₂

theorem build_levels {T : ℕ} {A Z U W C c η : ℝ}
    (ha : 1 < A) (haz : A ≤ Z) (hzu : Z ≤ U) (hw : 1 ≤ W)
    (hwu : U ≤ W^2) (hc : 1 ≤ C) (he : 0 < η) (hec : 9*η ≤ c)
    (hT : (T:ℝ) ≤ Z*W) (hTU : (T:ℝ) ≤ U)
    (hX : 100000000 * C^4 ≤ A^(η/16))
    (h₁ : (200000*log Z)^2 ≤ A^(η/16))
    (h₂ : 200000*log U ≤ Z^η) :
    ∃ k l : ℕ, Levels T A Z W C (W^c) (A^(η/16)) (Z^η) k l := by
  have hz := ha.trans_le haz
  have hu := hz.trans_le hzu
  have ha0 : 0 < A := by linarith
  have hz0 := ha0.trans_le haz
  have hu0 := hz0.trans_le hzu
  have hw0 : 0 < W := by linarith
  have hxy : A^(η/16) ≤ Z^η :=
    (rpow_le_rpow ha0.le haz (by positivity : 0 ≤ η/16)).trans
      (rpow_le_rpow_of_exponent_le hz.le (by linarith))
  have hxx : 1 ≤ A^(η/16) := one_le_rpow ha.le (by positivity)
  have hzl := log_pos hz
  obtain ⟨k,hk,hka,hkb,hkl⟩ := step_count ha haz
  obtain ⟨l,hl,hla,hlb,hll⟩ := step_count hz hzu
  refine ⟨k,l,ha,hz,hw,hc,by positivity,hX,hxy,hk,hl,hT,
    hT.trans (mul_le_mul_of_nonneg_right hka hw0.le),hTU.trans hla,?_,?_,?_,?_,?_⟩
  · exact le_trans (by gcongr; norm_num) h₁
  · have ht : 200000 * log Z ≤ A ^ (η/16) := by nlinarith
    exact le_trans (by linarith) ht
  · exact le_trans (by linarith) h₂
  · calc
      _ = ((A^k)^(η/16))^4 := by
        rw [mul_comm 4 k, pow_mul, ← rpow_mul_natCast ha0.le, ← rpow_natCast_mul ha0.le,
          mul_comm (k:ℝ)]
      _ ≤ (((Z^2)^(η/16))^4) := by gcongr
      _ = Z ^ (η/2) := by
        rw [← rpow_natCast_mul hz0.le, ← rpow_mul_natCast hz0.le]
        norm_num
        ring_nf
      _ ≤ _ := rpow_le_rpow_of_exponent_le hz.le (by linarith)
  · have hyu := rpow_le_rpow hz0.le hzu he.le
    calc
      _ = ((Z^l)^η)^4 * A^(η/16) := by
        rw [mul_comm 4 l, pow_mul, ← rpow_mul_natCast hz0.le, ← rpow_natCast_mul hz0.le,
          mul_comm (l:ℝ)]
      _ ≤ ((U^2)^η)^4 * U^η := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity)
          (rpow_le_rpow (by positivity) hlb he.le) 4) (hxy.trans hyu) (by positivity) (by positivity)
      _ = U ^ (9*η) := by
        rw [← rpow_natCast_mul hu0.le, ← rpow_mul_natCast hu0.le, ← rpow_add hu0]
        norm_num
        ring_nf
      _ ≤ U^c := rpow_le_rpow_of_exponent_le hu.le hec
      _ ≤ (W^2)^c := rpow_le_rpow hu0.le hwu (by linarith)
      _ = (W^c)^2 := by rw [← rpow_natCast_mul hw0.le, ← rpow_mul_natCast hw0.le, mul_comm]

end
end LogWalk

/-!
# Polylogarithmic, subpower and macroscopic scales
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

/-- It suffices to take one sufficiently small fixed power of log x. -/
theorem power_margin {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, C * log r ≤ r^b := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (half_pos hb)).eventually
    (eventually_ge_atTop (C / (b/2)))] with r hr hr'
  have hr0 : 0 < r := by linarith
  have hlog := log_le_sub_one_of_pos (rpow_pos_of_pos hr0 (b/2))
  rw [log_rpow hr0] at hlog
  have hC := (div_le_iff₀ (half_pos hb)).mp hr'
  calc
    _ ≤ r ^ (b/2) * (b/2) * log r := mul_le_mul_of_nonneg_right hC (log_nonneg hr)
    _ ≤ r ^ (b/2) * r ^ (b/2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [← rpow_add hr0, add_halves]

theorem slow_power {b : ℝ} (hb : 0 < b) (hb' : b < 1) {η d : ℝ}
    (he : 0 < η) (hd : 0 < d) :
    ∀ᶠ r : ℝ in atTop, r ^ 2 ≤ (exp (r^b))^η ∧ (exp (r^b))^4 ≤ exp (d*r) := by
  filter_upwards [eventually_ge_atTop 1, power_margin hb (2/η),
    (tendsto_rpow_atTop (sub_pos.mpr hb')).eventually
      (eventually_ge_atTop (4/d))] with r hr h₁ h₂
  have hr0 : 0 < r := by linarith
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow (exp_pos _), log_exp]
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at h₁
    norm_num
    linarith
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_exp, log_exp]
    norm_num
    have h := (div_le_iff₀ hd).mp h₂
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^b)
    rw [mul_right_comm, ← rpow_add hr0, sub_add_cancel, rpow_one] at h'
    linarith

structure Setup (x ε δ c C M A Z W : ℝ) (D : ℕ) : Prop where
  a : M ≤ A
  z : M ≤ Z
  w : M ≤ W
  wx : W ≤ x
  d : 0 < D
  du : (D:ℝ) ≤ √x
  dw : ((2*D:ℕ):ℝ) ≤ W^3
  dt : 8 ≤ D * (8 * log x ^ (1/8:ℝ) / √x)
  size : 4096*A*Z*W = √x
  ax : 16*A ≤ x^ε
  zx : 16*Z ≤ x^ε
  small : 40960000*C*log A*log Z ≤ x^(δ/8)
  levels : ∃ X Y : ℝ, ∃ k l : ℕ, Levels (2*D) A Z W C (W^c) X Y k l

theorem pickD {U A Z W : ℝ} (hu : 0 < U) (ha : 16384 ≤ A)
    (hz : 1 < Z) (hw : 0 < W) (he : 4096*A*Z*W = U) (h : A^2 ≤ U) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ)* (8*A^2/U) ≥ 8 ∧ ((2*D:ℕ):ℝ) ≤ Z * W := by
  have ha0 : 0 < A := by linarith
  have hz0 : 0 < Z := by linarith
  let D := ⌈U/A^2⌉₊
  have hD : (D:ℝ) ≤ 2 * (U/A^2) := by
    have h1 : 1 ≤ U / A^2 := (one_le_div (by positivity)).2 h
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ U/A^2)).le.trans (by linarith)
  have hl : U ≤ (D:ℝ)*A^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine ⟨D, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · rw [← mul_div_assoc, ge_iff_le, le_div_iff₀ hu]
    linarith
  · push_cast
    calc
      _ ≤ 4 * U / A^2 := by rw [mul_div_assoc]; linarith
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← he]
        linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A*Z*W)]

end
end LogWalk

/-!
# Final choice of the prime factors

For r = log x we take A = r^(1/16), Z = exp (r^(η/1024))
and W = √x / (4096 A Z). The value of η depends only on the
exponent in the terminal cancellation estimate.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem assemble_setup {x ε δ c C M A Z η : ℝ}
    (hx : 1 < x) (hc : 1 ≤ C) (_hm : 1 ≤ M) (he : 0 < η) (hec : 9*η ≤ c)
    (ha : 16384 ≤ A) (hM : M ≤ A) (haz : 4096*A ≤ Z)
    (hCZ : 40960000*C ≤ Z)
    (hzu : Z^4 ≤ √x) (hzx : Z^4 ≤ x^ε) (hzd : Z^4 ≤ x^(δ/8))
    (hdl : A^2 = log x ^ (1/8:ℝ))
    (hX : 100000000*C^4 ≤ A^(η/16)) (h₁ : (200000*log Z)^2 ≤ A^(η/16))
    (h₂ : 200000*log (√x) ≤ Z^η) :
    ∃ A Z W : ℝ, ∃ D : ℕ, Setup x ε δ c C M A Z W D := by
  have hA : 1 < A := by linarith
  have hAZ : A ≤ Z := by linarith
  have ha0 : 0 < A := by linarith
  have hz : 1 < Z := hA.trans_le hAZ
  have hz0 : 0 < Z := by linarith
  have hZ2 : Z ≤ Z^2 := by nlinarith
  have hZ4 : Z^2 ≤ Z^4 := pow_le_pow_right₀ hz.le (by decide)
  have hu0 : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hax2 : A^2 ≤ √x :=
    ((pow_le_pow_left₀ ha0.le hAZ 2).trans hZ4).trans hzu
  let W := √x / (4096*A*Z)
  have hW0 : 0 < W := by unfold W; positivity
  have heq : 4096*A*Z*W = √x := mul_div_cancel₀ _ (by positivity)
  have hW : Z^2 ≤ W := by
    apply (le_div_iff₀ (by positivity : 0 < 4096*A*Z)).mpr
    calc
      _ ≤ Z^2 * (Z*Z) := by gcongr
      _ = Z^4 := by ring
      _ ≤ _ := hzu
  have hw1 := (hz.le.trans hZ2).trans hW
  have hw2 : √x ≤ W^2 := by
    rw [← heq, sq W]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right haz hz0.le).trans
      (by rw [← sq]; exact hW)) hW0.le
  have hwu : W ≤ √x := by
    rw [← heq]
    exact le_mul_of_one_le_left hW0.le (by nlinarith [one_le_mul_of_one_le_of_one_le hA.le hz.le])
  obtain ⟨D, hd, hdt, ht⟩ := pickD hu0 ha hz hW0 heq hax2
  have ht' : ((2*D:ℕ):ℝ) ≤ √x := ht.trans (by
    rw [← heq, mul_assoc (4096*A) Z W]
    exact le_mul_of_one_le_left (by positivity) (by linarith))
  have hu : √x ≤ x := by nlinarith [sq_sqrt (show 0 ≤ x by linarith)]
  have hzx' : 16*Z ≤ x^ε := by
    have h16 : 16 ≤ Z := by linarith
    exact (show 16*Z ≤ Z^2 by nlinarith).trans (hZ4.trans hzx)
  refine ⟨A,Z,W,D,hM,hM.trans hAZ,hM.trans (hAZ.trans (hZ2.trans hW)), hwu.trans hu,hd,?_,
    ht'.trans (hw2.trans (pow_le_pow_right₀ hw1 (by decide))),?_,heq,?_,hzx',?_,?_⟩
  · push_cast at ht'
    linarith
  · rw [hdl] at hdt
    exact hdt
  · linarith
  · have hla : 0 ≤ log A := log_nonneg hA.le
    have hlz : 0 ≤ log Z := log_nonneg hz.le
    have ha' : log A ≤ Z := by linarith [log_le_sub_one_of_pos ha0]
    have hz' : log Z ≤ Z := by linarith [log_le_sub_one_of_pos hz0]
    calc
      _ ≤ Z * Z * Z := by gcongr
      _ = Z^3 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hz.le (by decide : 3 ≤ 4)).trans hzd
  · exact ⟨A^(η/16), Z^η, build_levels hA hAZ (hZ2.trans (hZ4.trans hzu))
      hw1 hw2 hc he hec ht ht' hX h₁ h₂⟩

end
end LogWalk

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

theorem scales {ε δ c C M : ℝ} (he : 0 < ε) (hd : 0 < δ) (hc : 0 < c)
    (hC : 1 ≤ C) (hm : 1 ≤ M) :
    ∀ᶠ x : ℝ in atTop, ∃ A Z W : ℝ, ∃ D : ℕ, Setup x ε δ c C M A Z W D := by
  let η := min 1 (c/10)
  let b := η/1024
  let d := min (1/2) (min ε (δ/8))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have hηc : 9*η ≤ c := by linarith [show η ≤ c/10 from min_le_right _ _]
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by unfold b; linarith
  have hd0 : 0 < d := by unfold d; positivity
  have ht := tendsto_log_atTop
  have hA := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp ht
  have hB := (tendsto_rpow_atTop hb).comp ht
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 200000),
    ht.eventually (eventually_ge_atTop (40960000*C)), ht.eventually (slow_power hb hb' hη hd0),
    hA.eventually (eventually_ge_atTop 16384), hA.eventually (eventually_ge_atTop M),
    hB.eventually (eventually_ge_atTop 200000), hB.eventually (eventually_ge_atTop (100*C))]
    with x hx hL hLC hpow ha hM hB₁ hB₂
  let r := log x
  let A := r ^ (1/16:ℝ)
  let Z := exp (r^b)
  have hx0 : 0 < x := by linarith
  have hr : 200000 ≤ r := hL
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have ha' : A ≤ r := by
    simpa only [Real.rpow_one] using (rpow_le_rpow_of_exponent_le hr1.le (by norm_num : (1:ℝ)/16 ≤ 1))
  have hza : r^2 ≤ Z^η := hpow.1
  have hzz : 1 ≤ Z := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ r^b)
  have hz : r^2 ≤ Z := by
    simpa using hza.trans (rpow_le_rpow_of_exponent_le hzz hη')
  have hz' : Z^4 ≤ x^d := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    exact hpow.2
  have hxz : 4096*A ≤ Z := le_trans (by nlinarith) hz
  have hcz : 40960000*C ≤ Z := by
    change 40960000*C ≤ r at hLC
    exact hLC.trans ((by nlinarith : r ≤ r^2).trans hz)
  have hzu : Z^4 ≤ √x := by
    rw [sqrt_eq_rpow]
    exact hz'.trans (rpow_le_rpow_of_exponent_le hx.le (min_le_left _ _))
  have hzx := hz'.trans (rpow_le_rpow_of_exponent_le hx.le
    ((min_le_right _ _).trans (min_le_left _ _) : d ≤ ε))
  have hzd := hz'.trans (rpow_le_rpow_of_exponent_le hx.le
    ((min_le_right _ _).trans (min_le_right _ _) : d ≤ δ/8))
  have hdl : A^2 = r^(1/8:ℝ) := by
    unfold A
    rw [← rpow_mul_natCast hr0.le]
    norm_num
  have hx4 : A^(η/16) = (r^b)^4 := by
    unfold A b
    rw [← rpow_mul hr0.le, ← rpow_mul_natCast hr0.le]
    push_cast
    congr 1
    ring
  refine assemble_setup (A:=A) hx hC hm hη hηc ha hM hxz hcz hzu hzx hzd hdl ?_ ?_ ?_
  · rw [hx4]
    exact (show 100000000*C^4 = (100*C)^4 by ring).trans_le
      (pow_le_pow_left₀ (by positivity) hB₂ 4)
  · rw [hx4, show log Z = r^b from log_exp _, show (4:ℕ) = 2*2 by rfl, pow_mul, sq (r^b)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hB₁ (by positivity)) 2
  · have hl : log (√x) ≤ r := log_le_log (Real.sqrt_pos.mpr hx0) (by nlinarith [sq_sqrt hx0.le])
    exact le_trans (by nlinarith) hza

end
end LogWalk

/-!
# A subpower loss suffices in the short interval

This is the only assembly step for the analytic number theory argument.
-/

namespace LogWalk
noncomputable section
open Finset Real Filter
open scoped ComplexConjugate

def tail_goal : Prop :=
  ∀ e : ℝ, 0 < e → e < 1/4 →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ W : ℝ in Filter.atTop,
      ∃ (s : Finset ℕ) (a : ℕ → ℝ),
        (∀ n ∈ s, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*W ∧ 0 ≤ a n ∧ a n ≤ C/W ∧
          ∀ p ∈ n.primeFactors, (p:ℝ) ≤ W^(3*e)) ∧
        1/C ≤ (∑ n ∈ s, a n) ∧ (∑ n ∈ s, a n) ≤ C ∧
        ∀ j : ℕ, 0 < j → (j:ℝ) ≤ W^3 →
          ‖∑ n ∈ s, (a n : ℂ) * ph n ^ j‖ ≤ W^(-c)

theorem subpower (hex : extract_goal) (hmix : mix_goal) (hm : moment_goal)
    (ht : tail_goal) (hp : ∀ᶠ X : ℝ in atTop, ∃ p : Finset ℕ, Pack X p)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, manySmooth x ε δ := by
  let e := min (ε/3) (1/8)
  have he' : 0 < e := by unfold e; positivity
  have he₁ : e < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have he₂ : 3 * e ≤ ε := by linarith [show e ≤ ε/3 from min_le_left _ _]
  obtain ⟨C,c,hC,hc,hT⟩ := ht e he' he₁
  obtain ⟨M,hM⟩ := eventually_atTop.1 (((eventually_ge_atTop (1:ℝ)).and hp).and hT)
  have hM₁ := (hM M le_rfl).1.1
  have hC0 : 0 < C := by linarith
  have hC' : 1 ≤ 8 * C^2 := by nlinarith
  filter_upwards [eventually_gt_atTop 1, scales he hd hc hC hM₁,
    hex ε δ (8 * C^2) he hd hC'] with x hx hS hE
  obtain ⟨A,Z,W,D,h⟩ := hS
  obtain ⟨X,Y,k,l,hL⟩ := h.levels
  obtain ⟨p,hp⟩ := (hM A h.a).1.2
  obtain ⟨q,hq⟩ := (hM Z h.z).1.2
  obtain ⟨s,a,hs,ha,_,hb⟩ := (hM W h.w).2
  have hw : 0 < W := by linarith [hL.w]
  have hx0 : 0 < x := by linarith
  have hpow : W^(3*e) ≤ x^ε := (rpow_le_rpow hw.le h.wx (by positivity : 0 ≤ 3*e)).trans
    (rpow_le_rpow_of_exponent_le hx.le he₂)
  obtain ⟨t,w,hw',hmass,hf⟩ :=
    hmix x ε δ A Z W C p q s a hx he hd hL.a hL.z hL.w hC h.size h.ax h.zx h.small hp hq
    (by
      intro n hn
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs n hn
      exact ⟨h₁,h₂,h₃,h₄,fun r hr => (h₅ r hr).trans hpow⟩)
  have hem := energy_bound hm hL hp hq
    (fun n hn => ⟨(hs n hn).1,(hs n hn).2.1,(hs n hn).2.2.1,(hs n hn).2.2.2.1⟩)
    ha (fun j hj => by
      rw [← rpow_neg hw.le]
      exact hb j (mem_Icc.mp hj).1 ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans h.dw))
  apply hE t w hw'
  have hf' : ∑ j ∈ Icc 1 (2*D), ‖freq t w (fun v => ph (out3 v)) j‖^2 ≤
      (∑ v ∈ t, w v)^2 / 32 := by
    simp_rw [hf, hmass]
    exact hem
  refine le_trans ?_ (good_mass t w x (fun i hi => (hw' i hi).2.2.1) h.d h.dt hf')
  rw [hmass]
  calc
    _ = (1/C)^2 / (8*√x) := by
      have hx' := sqrt_pos.mpr hx0
      field_simp
    _ ≤ _ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) ha 2)
      (by have := h.d; positivity) (mul_le_mul_of_nonneg_left h.du (by norm_num))

end
end LogWalk

namespace LogWalk

/-- A uniform supply of smooth integers, with arbitrarily small power loss. -/
theorem smooth_short_intervals : smooth_window := by
  have h : tail_goal := fun e he he' => terminal e he he' (fun b => log_cancel b vdc)
  exact subpower extract mix higher_moment h prime_set

end LogWalk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362458.main) := by
  exact LogWalk.walk_obstruction LogWalk.smooth_short_intervals
