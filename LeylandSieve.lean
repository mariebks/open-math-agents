import Mathlib

namespace LeylandSieve

def F (n : ℕ) : ℕ := n^6+6^n

private lemma coprime_F {n : ℕ} (hn : 0 < n) (hc : Nat.Coprime 6 n) : Nat.Coprime 6 (F n) := by
  exact (Nat.coprime_add_iff_left (dvd_pow_self 6 hn.ne')).mpr (hc.pow_right 6)

/-- On every progression through a positive index coprime to 6, the number of
distinct prime divisors can be increased, while preserving the initial ones. -/
theorem extend {n M : ℕ} (hn : 0 < n) (hc : Nat.Coprime 6 n) (hM : 0 < M) :
    ∃ N, n < N ∧ N ≡ n [MOD M] ∧ (F n).primeFactors.card < (F N).primeFactors.card := by
  let U := F n
  have hu : 0 < U := by dsimp [U,F]; positivity
  have ht : 0 < (U^2).totient := Nat.totient_pos.mpr (by positivity)
  let d := M * U^2 * (U^2).totient
  let N := n+d
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : n < N := by dsimp [N]; omega
  have cong (q : ℕ) (hq : q ∣ d) : N ≡ n [MOD q] := by
    simpa [N] using (Nat.modEq_zero_iff_dvd.mpr hq).add_left n
  have hm := cong M (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have hs := cong (U^2) (by dsimp [d]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have he : 6^d ≡ 1 [MOD U^2] := by
    have heuler := Nat.ModEq.pow_totient ((coprime_F hn hc).pow_right 2)
    rw [show d=(U^2).totient*(M*U^2) by dsimp [d]; ring, pow_mul]
    simpa [U] using heuler.pow (M*U^2)
  have hpow : 6^N ≡ 6^n [MOD U^2] := by
    simpa [N,pow_add] using he.mul_left (6^n)
  have hmod : F n ≡ F N [MOD U^2] := ((hs.pow 6).add hpow).symm
  have hgt : U < F N := Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_left hN.le 6)
    (Nat.pow_lt_pow_right (by decide : 1 < 6) hN)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hmod
  change F N - U = U^2*k at hk
  have eq : F N = U*(1+k*U) := by nlinarith only [hk,Nat.sub_add_cancel hgt.le]
  have hk1 : 1 < 1+k*U := by
    by_contra! h
    have := Nat.mul_le_mul_left U h
    exact (not_le.mpr hgt) (by simpa only [← eq,mul_one] using this)
  have hco : Nat.Coprime U (1+k*U) := by simp
  have hcard := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hk1)
  refine ⟨N,hN,hm,?_⟩
  rw [eq, hco.primeFactors_mul, Finset.card_union_of_disjoint hco.disjoint_primeFactors]
  change U.primeFactors.card < _
  omega

private lemma seed (B : ℕ) : ∃ S : ℕ, S ≡ 1 [MOD 6] ∧
    ∀ p, p.Prime → 5 ≤ p → p ≤ B → p ∣ S := by
  induction B with
  | zero => exact ⟨1,by rfl,by omega⟩
  | succ B ih =>
    obtain ⟨S,hS,hpS⟩ := ih
    let b := B+1
    by_cases h : b % 6 = 1 ∨ b % 6 = 5
    · have hb : b^2 ≡ 1 [MOD 6] := by
        change b^2 % 6 = 1
        rw [Nat.pow_mod]
        rcases h with h|h <;> rw [h]
      refine ⟨b^2*S,by simpa using hb.mul hS,?_⟩
      intro p hp hl hh
      by_cases eq : p = b
      · subst p; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
      · exact dvd_mul_of_dvd_right (hpS p hp hl (by dsimp [b] at eq; omega)) _
    · refine ⟨S,hS,?_⟩
      intro p hp hl hh
      apply hpS p hp hl
      by_contra! hbig
      have eq : p = b := by dsimp [b]; omega
      subst p
      have h2 : ¬ 2 ∣ b := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd _ hd with e|e <;> omega
      have h3 : ¬ 3 ∣ b := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd _ hd with e|e <;> omega
      omega

private lemma iterate {n M : ℕ} (hn : 0 < n) (hc : Nat.Coprime 6 n) (hM : 0 < M)
    (h6M : 6 ∣ M) (k : ℕ) : ∃ N, n+k ≤ N ∧ N ≡ n [MOD M] ∧ k ≤ (F N).primeFactors.card := by
  induction k with
  | zero => exact ⟨n,by omega,by rfl,by omega⟩
  | succ k ih =>
    obtain ⟨x,hx,hmod,hcard⟩ := ih
    have hcx : Nat.Coprime 6 x := by
      apply Nat.Coprime.symm
      exact ((hmod.of_dvd h6M).gcd_eq).trans hc.symm.gcd_eq_one
    obtain ⟨y,hy,hym,hcy⟩ := extend (by omega : 0 < x) hcx hM
    exact ⟨y,by omega,hym.trans hmod,by omega⟩

/-- On either residual class there are arbitrarily large indices at which
all prime factors exceed any given bound, and there can be arbitrarily many
such distinct factors simultaneously. -/
theorem sieve_survivors (B K L c : ℕ) (hc : c=7 ∨ c=35) :
    ∃ N, L < N ∧ N % 42 = c ∧ K ≤ (F N).primeFactors.card ∧
      ∀ p, p.Prime → p ∣ F N → B < p := by
  obtain ⟨S,hS,hps⟩ := seed B
  let n := c*S
  have hSn : 0 < S := by
    change S % 6 = 1 at hS
    omega
  have hn : 0 < n := by dsimp [n]; rcases hc with rfl|rfl <;> positivity
  have hn42 : n ≡ c [MOD 42] := by
    dsimp [n]
    rcases hc with rfl|rfl
    · simpa using hS.mul_left' 7
    · simpa only [← Nat.mul_assoc, Nat.reduceMul, Nat.mul_one] using (hS.mul_left' 7).mul_left 5
  have hc6 : Nat.Coprime 6 c := by rcases hc with rfl|rfl <;> decide
  have hn6 : Nat.Coprime 6 n := Nat.Coprime.symm ((hn42.of_dvd (by decide : 6 ∣ 42)).gcd_eq.trans hc6.symm.gcd_eq_one : n.Coprime 6)
  let M := 42*n
  have h42M : 42 ∣ M := dvd_mul_right ..
  have hnM : n ∣ M := dvd_mul_left ..
  obtain ⟨N,hN,hmod,hcard⟩ := iterate hn hn6 (by dsimp [M]; positivity) (dvd_trans (by decide : 6 ∣ 42) h42M) (K+L+1)
  have hres := (hmod.of_dvd h42M).trans hn42
  have hc42 : c < 42 := by omega
  have hcn : Nat.Coprime 6 N := Nat.Coprime.symm ((hres.of_dvd (by decide : 6 ∣ 42)).gcd_eq.trans hc6.symm.gcd_eq_one : N.Coprime 6)
  have hres' : N % 42 = c := by
    change N % 42 = c % 42 at hres
    rwa [Nat.mod_eq_of_lt hc42] at hres
  refine ⟨N,by omega,hres',by omega,?_⟩
  intro p hp hpf
  by_contra! hsmall
  have hN0 : 0 < N := by omega
  by_cases h5 : 5 ≤ p
  · have hpn : p ∣ n := dvd_mul_of_dvd_right (hps p hp h5 hsmall) _
    have hdiv : p ∣ N := (hmod.dvd_iff (dvd_trans hpn hnM)).mpr hpn
    have hco : Nat.Coprime N (F N) :=
      (Nat.coprime_add_iff_right (dvd_pow_self N (by decide : 6 ≠ 0))).mpr (hcn.symm.pow_right N)
    exact hp.ne_one ((hco.of_dvd_left hdiv).eq_one_of_dvd hpf)
  · have h4 : p ≤ 4 := by omega
    have hp6 : p ∣ 6 := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;> decide
    exact hp.ne_one (((coprime_F hN0 hcn).of_dvd_left hp6).eq_one_of_dvd hpf)

#print axioms sieve_survivors
end LeylandSieve
