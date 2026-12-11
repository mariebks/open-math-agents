import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous obstructions for Sun's conjectures in OEIS A233544

For any fixed K there are arbitrarily large n at which every candidate
with index at most K fails in all three questions. The inputs can
be chosen at bounded multiplicative gaps for each fixed K. The existence
of an unrestricted witness remains open.

Source: https://oeis.org/A233544, Zhi-Wei Sun, Conjecture 3.31.
The definition of a is from google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Proofs by @mariebks.
-/

namespace OeisA233544
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- One odd modulus suffices to make every totient in a run divisible by Q. -/
lemma consecutive (Q : ℕ) (hq : Q ≠ 0) (K : ℕ) :
    ∃ M c : ℕ, 0 < M ∧ Odd M ∧ ∀ n : ℕ, n ≡ c [MOD M] →
      ∀ i : ℕ, 1 ≤ i → i ≤ K → Q ∣ (n-i).totient := by
  induction K with
  | zero =>
    exact ⟨1,0,by decide,by decide,fun _ _ i hi hu => by omega⟩
  | succ K ih =>
    obtain ⟨M,c,hm,ho,prev⟩ := ih
    obtain ⟨p,hp,hl,hp1⟩ := Nat.exists_prime_gt_modEq_one (M+2) hq
    have co : M.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (Nat.le_of_dvd hm h).not_gt (by omega))).symm
    obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder co c (K+1)
    refine ⟨M*p,r,Nat.mul_pos hm hp.pos,ho.mul (hp.odd_of_ne_two (by omega)),?_⟩
    intro n hn i hi hu
    by_cases he : i = K+1
    · subst i
      have h : n ≡ K+1 [MOD p] :=
        (hn.of_dvd (dvd_mul_left p M)).trans hs
      have hd : p ∣ n - (K+1) := Nat.ModEq.dvd' h.symm
      have hq1 : Q ∣ p.totient := by
        rw [Nat.totient_prime hp]
        exact Nat.ModEq.dvd' hp1.symm
      exact hq1.trans (Nat.totient_dvd_of_dvd hd)
    · exact prev n ((hn.of_dvd (dvd_mul_right M p)).trans hr) i hi (by omega)

lemma scale_even {x : ℕ} (hx : Even x) (e : ℕ) :
    (2^e*x).totient = 2^e*x.totient := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,mul_assoc,Nat.totient_two_mul_of_even (hx.mul_left _),ih]

lemma odd_factor {x : ℕ} (hx : Even x) (L : ℕ) :
    ∃ R : ℕ, 0 < R ∧ Odd R ∧ ∀ v : ℕ, 1 ≤ v → v ≤ L → 1+x^v ∣ R := by
  induction L with
  | zero => exact ⟨1,by decide,by decide,fun v hv hu => by omega⟩
  | succ L ih =>
    obtain ⟨R,hr,ho,h⟩ := ih
    have hd : Even (x^(L+1)) := by rw [pow_succ]; exact hx.mul_left _
    have hh : Odd (1+x^(L+1)) := (show Odd (1:ℕ) by decide).add_even hd
    refine ⟨R*(1+x^(L+1)),Nat.mul_pos hr (by omega),ho.mul hh,?_⟩
    intro v hv hu
    by_cases e : v = L+1
    · subst v
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (h v hv (by omega)) _

/-- The same infinite geometric progression, shifted by one, works for
every offset i up to K and every totient exponent v up to L. -/
theorem run (Q K L : ℕ) (hq : Q ≠ 0) :
    ∃ x e : ℕ, K < x ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      let n := 2^(e*t)*x+1
      K < n ∧ (∀ i : ℕ, 1 ≤ i → i ≤ K → Q ∣ (n-i).totient) ∧
      ∀ v : ℕ, 1 ≤ v → v ≤ L → ¬ Nat.Prime (1+(n-1).totient^v) := by
  obtain ⟨M,c,hM,ho,h⟩ := consecutive Q hq K
  obtain ⟨z,hz,hc⟩ := Nat.chineseRemainder (Nat.coprime_two_left.mpr ho) 1 c
  let a := 2*M*(K+4)+z
  have ha : K+4 ≤ a := by
    unfold a
    have ht := Nat.mul_le_mul_right (K+4) (show 1 ≤ 2*M by omega)
    omega
  have hs : a ≡ z [MOD 2*M] := Nat.ModEq.modulus_mul_add
  let x := a-1
  have hx : K < x := by unfold x; omega
  have hx2 : 2 < x := by unfold x; omega
  have he : Even x := even_iff_two_dvd.mpr
    (((hs.of_dvd (dvd_mul_right 2 M)).trans hz).symm.dvd')
  have hm : x+1 ≡ c [MOD M] := by
    rw [show x+1 = a by unfold x; omega]
    exact (hs.of_dvd (dvd_mul_left M 2)).trans hc
  obtain ⟨R,hr,hor,hrv⟩ := odd_factor (Nat.totient_even hx2) L
  have hmr : Nat.Coprime 2 (M*R) := Nat.coprime_two_left.mpr (ho.mul hor)
  let e := (M*R).totient
  have hepos : 0 < e := Nat.totient_pos.mpr (Nat.mul_pos hM hr)
  refine ⟨x,e,hx,hepos,?_⟩
  intro t ht
  let w := 2^(e*t)
  have hw : 1 < w := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.mul_pos hepos ht).ne'
  have hm1 : w ≡ 1 [MOD M*R] := by
    unfold w e
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hmr).pow t
  have hl : x < w*x := by simpa using Nat.mul_lt_mul_of_pos_right hw (show 0 < x by omega)
  have hn : w*x+1 ≡ c [MOD M] := by
    have h₁ := ((hm1.of_dvd (dvd_mul_right M R)).mul_right x).add_right 1
    rw [one_mul] at h₁
    exact h₁.trans hm
  refine ⟨show K < w*x+1 by omega,h _ hn,?_⟩
  intro v hv hu
  rw [Nat.add_sub_cancel, scale_even he]
  have hy : 0 < x.totient := Nat.totient_pos.mpr (by omega)
  have hbig : x.totient < w*x.totient := by
    simpa using Nat.mul_lt_mul_of_pos_right hw hy
  let b := 1 + x.totient^v
  have hb : b ∣ M*R := dvd_mul_of_dvd_right (hrv v hv hu) _
  have hc1 : 1+(w*x.totient)^v ≡ b [MOD b] := by
    simpa only [one_mul] using (((hm1.of_dvd hb).mul_right x.totient).pow v).add_left 1
  have hd := Nat.modEq_zero_iff_dvd.mp (hc1.trans (dvd_refl b).modEq_zero_nat)
  apply Nat.not_prime_of_dvd_of_lt hd
  · have := Nat.pow_pos hy (n := v)
    unfold b
    omega
  · exact Nat.add_lt_add_left (Nat.pow_lt_pow_left hbig (by omega : v ≠ 0)) 1

/-- On a common shifted geometric progression, every positive power of
the divisor sum fails simultaneously, with the totient exponent bounded by L. -/
theorem obstruction (K L : ℕ) :
    ∃ x e : ℕ, K < x ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      let n := 2^(e*t)*x + 1
      K < n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
        ∀ u v : ℕ, 0 < u → 0 < v → v ≤ L →
          ¬ Nat.Prime (σ 1 i ^ u + (n-i).totient ^ v) := by
  let Q := ∏ j ∈ Finset.Icc 1 K, σ 1 j
  have hq : Q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact (sigma_pos 1 j (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
  obtain ⟨x,e,hx,he,H⟩ := run Q K L hq
  refine ⟨x,e,hx,he,?_⟩
  intro t ht
  obtain ⟨hn,hdiv,hfirst⟩ := H t ht
  refine ⟨hn,?_⟩
  intro i hi hiK u v hu hv hvL
  by_cases h1 : i = 1
  · subst i
    simpa only [sigma_one,one_pow] using hfirst v hv hvL
  have hp : 0 < σ 1 i := sigma_pos_iff.mpr hi
  have hne : σ 1 i ≠ 1 := mt (sigma_eq_one_iff 1 i).mp h1
  have hd : σ 1 i ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hi,hiK⟩)
  have ha : σ 1 i ∣ σ 1 i ^ u := dvd_pow_self _ hu.ne'
  have hb := (hd.trans (hdiv i hi hiK)).trans (dvd_pow_self _ hv.ne')
  have hφ : 0 < (2^(e*t)*x+1-i).totient := Nat.totient_pos.mpr (by omega)
  have hl := Nat.le_of_dvd (show 0 < σ 1 i ^ u from pow_pos hp _) ha
  have hvp : 0 < (2^(e*t)*x+1-i).totient ^ v := pow_pos hφ _
  exact Nat.not_prime_of_dvd_of_lt (dvd_add ha hb) (by omega) (by omega)

lemma geometric_cover (w x : ℕ) (hw : 1 < w) (hx : 0 < x) (B : ℕ) :
    ∃ t : ℕ, 0 < t ∧ B < w^t*x+1 ∧ w^t*x+1 ≤ (w*x+1)*(B+1) := by
  induction B with
  | zero => exact ⟨1,by decide,by omega,by simp⟩
  | succ B ih =>
    obtain ⟨t,ht,hl,hu⟩ := ih
    by_cases h : B+1 < w^t*x+1
    · exact ⟨t,ht,h,hu.trans (Nat.mul_le_mul_left _ (by omega))⟩
    have he : w^t*x = B := by omega
    have hb : 0 < B := he ▸ Nat.mul_pos (pow_pos (by omega : 0 < w) t) hx
    have hwx : w ≤ w*x := by simpa using Nat.mul_le_mul_left w hx
    have hbig : B < w*B := by simpa using Nat.mul_lt_mul_of_pos_right hw hb
    refine ⟨t+1,by omega,?_,?_⟩ <;> rw [pow_succ', mul_assoc, he]
    · omega
    · have h₁ := Nat.mul_le_mul_right (B+1+1) hwx
      nlinarith

/-- For a fixed cutoff K, every interval (B, C(B+1)] contains a common
obstruction for some constant C depending only on K. -/
theorem bounded_ratio (K : ℕ) :
    ∃ C : ℕ, ∀ B : ℕ, ∃ n : ℕ, B < n ∧ n ≤ C*(B+1) ∧ 2*K^2 < n ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K →
        ¬ Nat.Prime (σ 1 (k^2) + (n-k^2).totient) ∧
        ¬ Nat.Prime (σ 1 k ^ 2 + (n-k).totient) ∧
        ¬ Nat.Prime (σ 1 k + (n-k).totient ^ 2) := by
  obtain ⟨x,e,hx,he,H⟩ := obstruction (2*K^2+K) 2
  have hw : 1 < (2:ℕ)^e := one_lt_pow₀ (by decide) he.ne'
  refine ⟨2^e*x+1,?_⟩
  intro B
  obtain ⟨t,ht,hl,hu⟩ := geometric_cover (2^e) x hw (by omega) B
  rw [← pow_mul] at hl hu
  obtain ⟨hn,h⟩ := H t ht
  refine ⟨2^(e*t)*x+1,hl,hu,by omega,?_⟩
  intro k hk hK
  have hsq : k^2 ≤ K^2 := Nat.pow_le_pow_left hK _
  have h₁ := h (k^2) (Nat.one_le_pow 2 k hk) (by omega)
  have h₂ := h k hk (by omega)
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_one] using h₁ 1 1 (by decide) (by decide) (by decide)
  · simpa only [pow_one] using h₂ 2 1 (by decide) (by decide) (by decide)
  · simpa only [pow_one] using h₂ 1 2 (by decide) (by decide) (by decide)

/-- Each input n defeats the first K indices of all three conjectures.
It can be taken arbitrarily far out, with all of those indices admissible. -/
theorem simultaneous (K B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2*K^2 < n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ¬ Nat.Prime (σ 1 (k^2) + (n-k^2).totient) ∧
      ¬ Nat.Prime (σ 1 k ^ 2 + (n-k).totient) ∧
      ¬ Nat.Prime (σ 1 k + (n-k).totient ^ 2) := by
  obtain ⟨C,h⟩ := bounded_ratio K
  obtain ⟨n,hn,_,ht,hw⟩ := h B
  exact ⟨n,hn,ht,hw⟩

/-- Counting function in the pinned Formal Conjectures statement of A233544. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n),
    let m := n - k ^ 2
    if Nat.Prime (σ 1 (k ^ 2) + m.totient) then 1 else 0

/-- On arbitrarily late inputs, deleting the entire first K candidates
leaves the original count unchanged. -/
theorem tail_only (K B : ℕ) :
    ∃ n : ℕ, B < n ∧ 2*K^2 < n ∧ a n =
      ∑ k ∈ (Finset.Icc (K+1) n).filter (fun k => 2 * k ^ 2 ≤ n),
        if Nat.Prime (σ 1 (k ^ 2) + (n - k ^ 2).totient) then 1 else 0 := by
  obtain ⟨n,hn,hk,h⟩ := simultaneous K B
  refine ⟨n,hn,hk,?_⟩
  unfold a
  symm
  apply Finset.sum_subset
  · intro k ht
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h₂⟩,he⟩
  · intro k hi ht
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
    have hle : k ≤ K := by
      by_contra hlt
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h₂⟩,he⟩)
    exact if_neg (h k h₁ hle).1


end OeisA233544

#print axioms OeisA233544.consecutive
#print axioms OeisA233544.scale_even
#print axioms OeisA233544.run
#print axioms OeisA233544.obstruction
#print axioms OeisA233544.simultaneous
#print axioms OeisA233544.tail_only
#print axioms OeisA233544.bounded_ratio
