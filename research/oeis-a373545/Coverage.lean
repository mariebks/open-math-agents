import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.S_oeis_a373545

/-- The next term after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if Odd (L.getLastD 0) then
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 0)}
  else
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getLastD 0)}

/-- `pre n = [a(1), ..., a(n+2)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => pre n ++ [next (pre n)]

/-- A373545(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

end OMA.S_oeis_a373545

/-!
# First multiples and the order of primes in A373545

Scott R. Shannon proposed the sequence. Michael De Vlieger conjectured
the prime pattern. The original definition is due to the formalizer
Sudharsan Rajendiran. The preliminary results below are from the
merged R1 by @Air-crypto. We use its infinitude of even terms but
give a shorter proof of occurrence by controlling all first multiples.
-/

namespace PrimeOrder
open OMA.S_oeis_a373545

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L9-L9 (via LTS Wiki)
noncomputable def b (t : ℕ) : ℕ := (pre t).getLastD 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L11-L11 (via LTS Wiki)
lemma b_zero : b 0 = 2 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L13-L14 (via LTS Wiki)
lemma b_succ (t : ℕ) : b (t + 1) = next (pre t) := by
  simp [b, pre]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L16-L19 (via LTS Wiki)
lemma pre_len (t : ℕ) : (pre t).length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pre, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L21-L28 (via LTS Wiki)
lemma pre_prefix (t : ℕ) : pre t = 1 :: ((List.range (t + 1)).map b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pre, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, b_succ]
    rw [ih]
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L30-L31 (via LTS Wiki)
lemma mem_pre {t m : ℕ} : m ∈ pre t ↔ m = 1 ∨ ∃ s ≤ t, b s = m := by
  simp [pre_prefix, eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L33-L33 (via LTS Wiki)
lemma b_mem (t : ℕ) : b t ∈ pre t := mem_pre.mpr (Or.inr ⟨t, le_rfl, rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L35-L43 (via LTS Wiki)
lemma sum_bound {L : List ℕ} {m : ℕ} (h : m ∈ L) : m ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L45-L84 (via LTS Wiki)
lemma next_spec (t : ℕ) (ht : 1 < b t) :
    (0 < b (t+1) ∧ b (t+1) ∉ pre t) ∧
    (Odd (b t) → 1 < (b (t+1)).gcd (b t)) ∧
    (¬ Odd (b t) → (b (t+1)).Coprime (b t)) ∧
    (∀ m : ℕ, 0 < m → m ∉ pre t → (Odd (b t) → 1 < m.gcd (b t)) →
      (¬ Odd (b t) → m.Coprime (b t)) → b (t+1) ≤ m) := by
  rw [b_succ t]
  have fold_b : (pre t).getLastD 0 = b t := rfl
  simp only [next, fold_b]
  by_cases ho : Odd (b t)
  · rw [if_pos ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ 1 < m.gcd (b t)}
    let w := ((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · have hd : b t ∣ w := dvd_mul_left _ _
        have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right w (by omega)) (Nat.dvd_gcd hd dvd_rfl)
        omega
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun _ => hg, fun h => (h ho).elim,
      fun m hm hn hh _ => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩
  · rw [if_neg ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ m.Coprime (b t)}
    let w := 1+((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · exact (Nat.coprime_add_mul_right_left ..).2 (Nat.coprime_one_left _)
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun h => (ho h).elim, fun _ => hg,
      fun m hm hn _ hh => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L86-L93 (via LTS Wiki)
lemma b_gt_one (t : ℕ) : 1 < b t := by
  induction t with
  | zero => rw [b_zero]; decide
  | succ t ih =>
    have hs := (next_spec t ih).1
    by_contra! h
    have he : b (t+1) = 1 := by omega
    exact hs.2 (mem_pre.mpr (Or.inl he))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L95-L95 (via LTS Wiki)
lemma b_fresh (t : ℕ) : b (t+1) ∉ pre t := (next_spec t (b_gt_one t)).1.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L97-L104 (via LTS Wiki)
lemma b_inj : Function.Injective b := by
  intro s t h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hs | ht
  · obtain ⟨t,rfl⟩ : ∃ i, t = i+1 := ⟨t-1,by omega⟩
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨s, by omega, h⟩))
  · obtain ⟨s,rfl⟩ : ∃ i, s = i+1 := ⟨s-1,by omega⟩
    exact b_fresh s (mem_pre.mpr (Or.inr ⟨t, by omega, h.symm⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L106-L112 (via LTS Wiki)
lemma eventually_large (K : ℕ) : ∃ T : ℕ, ∀ t ≥ T, K < b t := by
  have hfin := (Set.finite_Iic K).preimage b_inj.injOn
  obtain ⟨U, hU⟩ := hfin.bddAbove
  refine ⟨U + 1, fun t ht => ?_⟩
  by_contra! h
  have : t ≤ U := hU (show t ∈ b ⁻¹' Set.Iic K from h)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L114-L119 (via LTS Wiki)
lemma odd_upper (t m : ℕ) (ho : Odd (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    {q : ℕ} (hq : q.Prime) (hqb : q ∣ b t) (hqm : q ∣ m) : b (t+1) ≤ m := by
  have hh : q ≤ m.gcd (b t) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hqm hqb)
  have hq1 := hq.one_lt
  exact (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun _ => by omega) (fun h => (h ho).elim)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L121-L123 (via LTS Wiki)
lemma even_upper (t m : ℕ) (he : Even (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    (hc : m.Coprime (b t)) : b (t+1) ≤ m :=
  (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun h => (Nat.not_odd_iff_even.mpr he h).elim) (fun _ => hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L125-L129 (via LTS Wiki)
lemma gcd_prime (t : ℕ) (ho : Odd (b t)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b t ∧ q ∣ b (t+1) := by
  have hh := (next_spec t (b_gt_one t)).2.1 ho
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : (b (t+1)).gcd (b t) ≠ 1)
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_right _ _), hd.trans (Nat.gcd_dvd_left _ _)⟩

/-- Every prime term whose double is unused is followed by that double. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L132-L149 (via LTS Wiki)
lemma after_prime (t p : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b t = p)
    (hn : 2*p ∉ pre t) : b (t+1) = 2*p := by
  have up := odd_upper t (2*p) (hb ▸ ho) (Nat.mul_pos (by decide) hp.pos) hn hp (hb ▸ dvd_rfl) (dvd_mul_left _ _)
  obtain ⟨q, hq, hqp, hqn⟩ := gcd_prime t (hb ▸ ho)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hb ▸ hqp)
  have hd : p ∣ b (t+1) := he ▸ hqn
  obtain ⟨j,hj⟩ := hd
  have hs := b_gt_one (t+1)
  have hle : j ≤ 2 := by
    rw [hj, mul_comm 2 p] at up
    exact Nat.le_of_mul_le_mul_left up hp.pos
  have hj1 : j ≠ 1 := by
    rintro rfl
    rw [mul_one] at hj
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨t, le_rfl, hb.trans hj.symm⟩))
  have hj0 : 0 < j := by by_contra! h; interval_cases j; simp_all
  have : j=2 := by omega
  simpa [this, mul_comm] using hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L151-L162 (via LTS Wiki)
lemma b_eq_a (t : ℕ) : a (t + 2) = b t := by
  unfold a
  rw [if_neg (by omega), show t+2-1=t+1 by omega]
  rw [pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega),
    pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega)]
  cases t with
  | zero => rfl
  | succ t =>
    rw [pre, List.getD_append_right _ _ _ _ (by rw [pre_len]),pre_len]
    have hh : t+1+1-(t+2)=0 := by omega
    rw [hh]
    simpa using (b_succ t).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L164-L171 (via LTS Wiki)
lemma even_succ_odd (t : ℕ) (he : Even (b t)) : Odd (b (t+1)) := by
  by_contra hh
  have hc := (next_spec t (b_gt_one t)).2.2.1 (Nat.not_odd_iff_even.mpr he)
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh))
    (even_iff_two_dvd.mp he)
  change Nat.gcd _ _ = 1 at hc
  rw [hc] at hd
  norm_num at hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L173-L175 (via LTS Wiki)
lemma prime_two_ne_of_odd {q m : ℕ} (h : Odd m) (hd : q ∣ m) : q ≠ 2 := by
  rintro rfl
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L177-L182 (via LTS Wiki)
lemma mem_bound {t m E : ℕ} {P : ℕ → Prop} (hn : m ≠ 1)
    (hb : ∀ s, P (b s) → b s ≤ E) (hm : P m) (hf : m ∈ pre t) : m ≤ E := by
  rcases mem_pre.mp hf with h | ⟨s, _, hs⟩
  · exact (hn h).elim
  · rw [← hs]
    exact hb s (hs.symm ▸ hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L184-L188 (via LTS Wiki)
lemma prefix_bound {T : ℕ} {P : ℕ → Prop} (h : ∀ s ≥ T, ¬P (b s)) :
    ∀ s, P (b s) → b s ≤ (pre T).sum := by
  intro s hs
  have ht : s ≤ T := by by_contra! ht; exact h s (by omega) hs
  exact sum_bound (mem_pre.mpr (Or.inr ⟨s, ht, rfl⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L190-L198 (via LTS Wiki)
lemma small_odd_multiple {q m : ℕ} (hq : q.Prime) (hm : Odd m)
    (hd : q ∣ m) (hle : m ≤ 2*q) : m = q := by
  obtain ⟨j, rfl⟩ := hd
  rw [mul_comm 2 q] at hle
  have hj : j ≤ 2 := Nat.le_of_mul_le_mul_left hle hq.pos
  interval_cases j
  · simp at hm
  · simp
  · exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_left _ _)) hm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a373545.R1.lean#L200-L238 (via LTS Wiki)
lemma evens_unbounded (T : ℕ) : ∃ t ≥ T, Even (b t) := by
  by_contra! hT
  let E := (pre T).sum
  have hE : ∀ s, Even (b s) → b s ≤ E := prefix_bound hT
  obtain ⟨U, hU⟩ := eventually_large (E * (E+1))
  let t := max T U
  have ht : T ≤ t := le_max_left _ _
  have hlt : E*(E+1) < b (t+1) := hU _ (by dsimp [t]; omega)
  have hodd (j : ℕ) (hj : T ≤ j) : Odd (b j) := by
    by_contra h
    exact hT j hj (Nat.not_odd_iff_even.mp h)
  have ho := hodd t ht
  have hon := hodd (t+1) (by omega)
  obtain ⟨q, hq, hqt, hqn⟩ := gcd_prime t ho
  have hq1 := hq.one_lt
  have he : Even (2*q) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  by_cases hf : 2*q ∈ pre t
  · have hqE := mem_bound (by omega) hE he hf
    let w := 2*q*(E+1)
    have hw : E < w := by
      have hx := Nat.mul_le_mul_right (E+1) (show 1 ≤ 2*q by omega)
      simpa [w] using (show E < 2*q*(E+1) by omega)
    have hw1 : w ≠ 1 := by
      dsimp [w]
      have h := Nat.mul_le_mul_left (2*q) (show 1 ≤ E+1 by omega)
      omega
    have hwe : Even w := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).mul_right _)
    have hwn : w ∉ pre t := fun h => (not_le_of_gt hw) (mem_bound hw1 hE hwe h)
    have hle := odd_upper t w ho (by omega) hwn hq hqt ((dvd_mul_left q 2).mul_right _)
    have hlim := Nat.mul_le_mul_right (E+1) hqE
    exact (not_le_of_gt hlt) (hle.trans hlim)
  · have hle := odd_upper t (2*q) ho (by omega) hf hq hqt (dvd_mul_left _ _)
    have hnext := small_odd_multiple hq hon hqn hle
    have hdouble_unused : 2*q ∉ pre (t+1) := by
      rw [pre, List.mem_append, ← b_succ]
      simp only [List.mem_singleton, hnext, not_or]
      exact ⟨hf, by omega⟩
    have hh := after_prime (t+1) q hq (hnext ▸ hon) hnext hdouble_unused
    exact hT (t+1+1) (by omega) (hh.symm ▸ he)


/-- Before the first multiple of p, every even term has a successor at most p. -/
lemma bound_after_even {p t : ℕ} (hp : p.Prime)
    (fresh : ∀ s ≤ t, ¬ p ∣ b s) (he : Even (b t)) : b (t+1) ≤ p := by
  refine even_upper t p he hp.pos ?_ (hp.coprime_iff_not_dvd.mpr (fresh t le_rfl))
  intro h
  rcases mem_pre.mp h with h|⟨s,hs,es⟩
  · exact hp.ne_one h
  · exact fresh s hs (by rw [es])

/-- An odd predecessor cannot introduce a multiple of an unseen prime p.
    All (p−1)/2 smaller even multiples of the shared factor would have
    already occurred. Their distinct successors cannot all fit between
    3 and p−2 among the odd numbers. -/
theorem no_new_factor {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (fresh : ∀ s ≤ t, ¬ p ∣ b s) (ho : Odd (b t)) : ¬ p ∣ b (t+1) := by
  intro hd
  obtain ⟨q,hq,qx,qy⟩ := gcd_prime t ho
  have ne : p ≠ q := fun e => fresh t le_rfl (e.symm ▸ qx)
  have bound : p*q ≤ b (t+1) := Nat.le_of_dvd (by have := b_gt_one (t+1);omega)
    (((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd hd qy)
  have lp := hp.two_le
  have lq := hq.two_le
  have key (j : Fin (p/2)) : ∃ s < t, b s = 2*(j.val+1)*q := by
    have j0 := j.isLt
    have e : 2*(j.val+1) < p := by have := hp.eq_two_or_odd;omega
    have h1 := (Nat.mul_lt_mul_of_pos_right e hq.pos).trans_le bound
    have h2 : 1 < 2*(j.val+1)*q := by nlinarith
    have hm : 2*(j.val+1)*q ∈ pre t := by
      by_contra hn
      exact h1.not_ge (odd_upper _ _ ho (by omega) hn hq qx (dvd_mul_left _ _))
    obtain ⟨s,ls,es⟩ := (mem_pre.mp hm).resolve_left (by omega)
    have st : s ≠ t := by
      rintro rfl
      rw [es] at ho
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
        ((dvd_mul_right _ _).mul_right _)) ho
    exact ⟨s,by omega,es⟩
  choose f hf ef using key
  have bounds (j : Fin (p/2)) :
      1 < b (f j+1) ∧ Odd (b (f j+1)) ∧ b (f j+1) < p := by
    have ev : Even (b (f j)) := by
      rw [ef]
      exact even_iff_two_dvd.mpr ((dvd_mul_right _ _).mul_right _)
    have up := bound_after_even hp (fun s hs => fresh s (hs.trans (hf j).le)) ev
    have lt : b (f j+1) ≠ p := fun e => fresh _ (Nat.succ_le_of_lt (hf j)) (by rw [e])
    exact ⟨b_gt_one _, even_succ_odd _ ev, by omega⟩
  let g : Fin (p/2) → Fin (p/2) := fun j =>
    ⟨b (f j+1) / 2,by
      obtain ⟨_,⟨r,hr⟩,l⟩ := bounds j
      omega⟩
  have gi : Function.Injective g := by
    intro i j h
    have e : b (f i+1)/2 = b (f j+1)/2 := congrArg Fin.val h
    obtain ⟨_,⟨r,hr⟩,_⟩ := bounds i
    obtain ⟨_,⟨s,hs⟩,_⟩ := bounds j
    have fi : f i = f j := Nat.succ.inj (b_inj (by omega : b (f i+1) = b (f j+1)))
    have ef' : 2*(i.val+1)*q = 2*(j.val+1)*q := by rw [←ef,←ef,fi]
    have := Nat.eq_of_mul_eq_mul_right hq.pos ef'
    exact Fin.ext (by omega)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective gi (⟨0,by omega⟩ : Fin (p/2))
  have z : b (f j+1) / 2 = 0 := congrArg Fin.val hj
  have := (bounds j).1
  omega

theorem first_multiple {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (d : p ∣ b t) (h : ∀ s < t, ¬ p ∣ b s) :
    b t = p ∧ ∃ s, t = s+1 ∧ Even (b s) := by
  cases t with
  | zero =>
    rw [b_zero] at d
    exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)).elim
  | succ t =>
    have h' : ∀ s ≤ t, ¬ p ∣ b s := fun s hs => h s (by omega)
    have he : Even (b t) := Nat.not_odd_iff_even.mp (fun ho => no_new_factor hp hp2 h' ho d)
    exact ⟨(bound_after_even hp h' he).antisymm
      (Nat.le_of_dvd (by have := b_gt_one (t+1);omega) d),t,rfl,he⟩

theorem prime_earlier {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ b t) : ∃ s ≤ t, b s = p := by
  have ex : ∃ s, p ∣ b s := ⟨t,hd⟩
  exact ⟨Nat.find ex, Nat.find_min' ex hd,
    (first_multiple hp hp2 (Nat.find_spec ex) (fun _ h => Nat.find_min ex h)).1⟩


lemma prior_clean {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : b t = p) :
    ∀ j < t, ¬ p ∣ b j := by
  intro j hj hd
  obtain ⟨i,hi,e⟩ := prime_earlier hp hp2 hd
  have := b_inj (e.trans ht.symm)
  omega

lemma before_prime {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ht : b t = p) :
    ∃ s, t = s+1 ∧ Even (b s) :=
  (first_multiple hp hp2 (by rw [ht] : p ∣ b t) (prior_clean hp hp2 ht)).2

theorem prime_pairs {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ t, b t = p ∧ b (t+1) = 2*p := by
  have ex : ∃ t, b t = p := by
    obtain ⟨U,hU⟩ := eventually_large p
    obtain ⟨t,lu,he⟩ := evens_unbounded U
    by_contra! hh
    have clean : ∀ s ≤ t, ¬ p ∣ b s := by
      intro s _ hd
      obtain ⟨j,_,hj⟩ := prime_earlier hp hp2 hd
      exact hh j hj
    exact (hU (t+1) (by omega)).not_ge (bound_after_even hp clean he)
  obtain ⟨t,ht⟩ := ex
  refine ⟨t,ht,after_prime t p hp (hp.odd_of_ne_two hp2) ht ?_⟩
  intro h
  have := hp.pos
  obtain ⟨s,ls,es⟩ := (mem_pre.mp h).resolve_left (by omega)
  rcases eq_or_lt_of_le ls with rfl | lt
  · omega
  · exact prior_clean hp hp2 ht s lt (by rw [es]; exact dvd_mul_left _ _)

/-- The odd primes are taken in increasing order. Consecutive odd
    terms are allowed throughout the proof. -/
theorem earlier_prime {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (lq : q ≠ 2)
    (lt : q < p) (ht : b t = p) : ∃ j < t, b j = q := by
  have hq2 := hq.two_le
  obtain ⟨s,rfl,ev⟩ := before_prime hp (by omega) ht
  by_contra! h
  have clean : ∀ j ≤ s, ¬ q ∣ b j := by
    intro j hj hd
    obtain ⟨i,hi,ei⟩ := prime_earlier hq lq hd
    exact h i (by omega) ei
  have := bound_after_even hq clean ev
  omega

theorem sorted_primes {p q t u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ht : b t = p) (hu : b u = q) :
    t < u ↔ p < q := by
  constructor
  · intro lt
    by_contra! le
    rcases eq_or_lt_of_le le with e | e
    · have := b_inj (ht.trans (hu.trans e).symm)
      omega
    · obtain ⟨i,hi,ei⟩ := earlier_prime hp hq hq2 e ht
      have := b_inj (ei.trans hu.symm)
      omega
  · intro lt
    obtain ⟨i,hi,ei⟩ := earlier_prime hq hp hp2 lt hu
    rwa [b_inj (ei.trans ht.symm)] at hi

/-- Every odd integer greater than one occurs. A large prime followed by
    twice itself offers a coprime predecessor beyond any given bound. -/
theorem every_odd {m : ℕ} (hm : 2 ≤ m) (mo : Odd m) : ∃ t, b t = m := by
  obtain ⟨U,hU⟩ := eventually_large m
  obtain ⟨p,lp,hp⟩ := Nat.exists_infinite_primes ((pre U).sum+m+1)
  obtain ⟨t,ht,et⟩ := prime_pairs hp (by omega)
  have tu : U < t := by
    by_contra! le
    have hb := sum_bound (mem_pre.mpr (Or.inr ⟨t,le,ht⟩))
    omega
  have cp : p.Coprime m := hp.coprime_iff_not_dvd.mpr (fun hd =>
    lp.not_gt (by have := Nat.le_of_dvd (by omega : 0 < m) hd;omega))
  have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd) mo)
  have ct : m.Coprime (b (t+1)) := by rw [et];exact (c2.mul_left cp).symm
  have ev : Even (b (t+1)) := by
    rw [et];exact even_iff_two_dvd.mpr (dvd_mul_right _ _)
  have mem : m ∈ pre (t+1) := by
    by_contra hn
    exact (hU _ (by omega : U ≤ t+1+1)).not_ge
      (even_upper _ _ ev (by omega) hn ct)
  obtain ⟨i,_,ei⟩ := (mem_pre.mp mem).resolve_left (by omega)
  exact ⟨i,ei⟩

/-- Every positive multiple of an odd prime occurs. -/
theorem all_multiples {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) (hd : p ∣ m) : ∃ t, b t = m := by
  obtain ⟨U,hU⟩ := eventually_large m
  let x := p*(2*(pre U).sum+1)
  have px : p ∣ x := dvd_mul_right _ _
  have lo := hp.two_le
  have lx : 2 ≤ x := lo.trans (Nat.le_mul_of_pos_right _ (by omega))
  have Big : (pre U).sum < x := by
    have h : 2*(pre U).sum+1 ≤ x := Nat.le_mul_of_pos_left _ hp.pos
    omega
  have xo : Odd x := (hp.odd_of_ne_two hp2).mul (by exact ⟨(pre U).sum,rfl⟩)
  obtain ⟨i,ei⟩ := every_odd lx xo
  have ui : U < i := by
    by_contra! le
    exact Big.not_ge (sum_bound (mem_pre.mpr (Or.inr ⟨i,le,ei⟩)))
  have mem : m ∈ pre i := by
    by_contra hn
    exact (hU (i+1) (by omega)).not_ge
      (odd_upper i m (by rw [ei];exact xo) hm hn hp (by rwa [ei]) hd)
  have := Nat.le_of_dvd hm hd
  obtain ⟨j,_,ej⟩ := (mem_pre.mp mem).resolve_left (by omega)
  exact ⟨j,ej⟩

/-- Positive numbers which are not powers of two have an odd prime factor. -/
lemma odd_factor (m : ℕ) (hm : 0 < m) (h : ∀ k : ℕ, m ≠ 2^k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : 2 ∣ m
    · obtain ⟨t,rfl⟩ := he
      have nt : ∀ k : ℕ, t ≠ 2^k := by
        intro k e
        apply h (k+1)
        rw [e,pow_succ,mul_comm]
      obtain ⟨p,hp,hp2,hd⟩ := ih t (by omega) (by omega) nt
      exact ⟨p,hp,hp2,hd.mul_left _⟩
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by simpa using h 0 : m ≠ 1)
      exact ⟨p,hp,fun e => he (by rwa [← e]),hd⟩

lemma excludes_power {i k : ℕ} (hk : 2 ≤ k) : b i ≠ 2^k := by
  intro e
  cases i with
  | zero =>
    rw [b_zero] at e
    have : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    omega
  | succ i =>
    by_cases ho : Odd (b i)
    · obtain ⟨q,hq,qi,qn⟩ := gcd_prime i ho
      rw [e] at qn
      exact prime_two_ne_of_odd ho qi
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow qn))
    · have odd := even_succ_odd i (Nat.not_odd_iff_even.mp ho)
      rw [e] at odd
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))) odd

lemma a_one : a 1 = 1 := rfl

lemma prime_offset {i p : ℕ} (hp : p.Prime) (hi : a i = p) :
    ∃ t, i = t+2 ∧ b t = p := by
  have lo : 2 ≤ i := by
    by_contra! lt
    interval_cases i
    · exact hp.ne_zero hi.symm
    · exact hp.ne_one hi.symm
  obtain ⟨t,rfl⟩ : ∃ t, i=t+2 := ⟨i-2,by omega⟩
  exact ⟨t,rfl,(b_eq_a t).symm.trans hi⟩

/-- A373545 contains every positive integer except 4,8,16,... -/
theorem range_exact (m : ℕ) :
    (∃ i : ℕ, 1 ≤ i ∧ a i = m) ↔ 0 < m ∧ ∀ k : ℕ, 2 ≤ k → m ≠ 2^k := by
  constructor
  · rintro ⟨i,li,rfl⟩
    by_cases h : i=1
    · rw [h,a_one]
      refine ⟨by omega,fun k hk => ?_⟩
      have : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
      omega
    obtain ⟨t,rfl⟩ : ∃ t, i=t+2 := ⟨i-2,by omega⟩
    rw [b_eq_a]
    exact ⟨lt_trans Nat.zero_lt_one (b_gt_one _),fun _ => excludes_power⟩
  · rintro ⟨hm,hpow⟩
    by_cases h : m=1
    · exact ⟨1,le_rfl,a_one.trans h.symm⟩
    by_cases e : m=2
    · exact ⟨2,by decide,(b_eq_a 0).trans (b_zero.trans e.symm)⟩
    have np : ∀ k : ℕ, m ≠ 2^k := by
      intro k
      by_cases l : 2 ≤ k
      · exact hpow k l
      · interval_cases k <;> simp_all
    obtain ⟨p,hp,hp2,hd⟩ := odd_factor m hm np
    obtain ⟨t,ht⟩ := all_multiples hp hp2 hm hd
    exact ⟨t+2,by omega,(b_eq_a t).trans ht⟩

/-- The order of the prime values agrees exactly with that of their indices. -/
theorem primes_sorted {i j : ℕ} (hi : (a i).Prime) (hj : (a j).Prime) :
    i < j ↔ a i < a j := by
  obtain ⟨t,et,ht⟩ := prime_offset hi rfl
  obtain ⟨u,eu,hu⟩ := prime_offset hj rfl
  have li := hi.two_le
  have lj := hj.two_le
  by_cases e : a i = 2
  · have := b_inj ((ht.trans e).trans b_zero.symm)
    have : a j = 2 ↔ u=0 := by
      rw [← hu,← b_zero,b_inj.eq_iff]
    omega
  by_cases g : a j = 2
  · have := b_inj ((hu.trans g).trans b_zero.symm)
    omega
  exact (show i < j ↔ t < u by omega).trans (sorted_primes hi hj e g ht hu)

/-- The prime pairs, without a parity restriction on i. -/
theorem pairs {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ i, 1 ≤ i ∧ a i = p ∧ a (i+1) = 2*p := by
  obtain ⟨t,ht,et⟩ := prime_pairs hp hp2
  exact ⟨t+2,by omega,(b_eq_a t).trans ht,(b_eq_a (t+1)).trans et⟩

end PrimeOrder

#print axioms PrimeOrder.evens_unbounded
#print axioms PrimeOrder.bound_after_even
#print axioms PrimeOrder.no_new_factor
#print axioms PrimeOrder.first_multiple
#print axioms PrimeOrder.prime_earlier
#print axioms PrimeOrder.prime_pairs
#print axioms PrimeOrder.earlier_prime
#print axioms PrimeOrder.sorted_primes
#print axioms PrimeOrder.every_odd
#print axioms PrimeOrder.all_multiples
#print axioms PrimeOrder.excludes_power
#print axioms PrimeOrder.range_exact
#print axioms PrimeOrder.primes_sorted
#print axioms PrimeOrder.pairs
