import Mathlib

/-! Computational certificates for the iterated divisor sum. All checks reduce in the kernel. -/
namespace SigmaCert

structure Factor where
  p : ℕ
  e : ℕ
  isPrime : p.Prime

def value : List Factor → ℕ
  | [] => 1
  | f :: fs => f.p^f.e * value fs

private def powerMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | t+1, x, k =>
    if k = 0 then 1 % m else
    ((if k%2=0 then 1 else x) * powerMod m t (x*x%m) (k/2)) % m

private theorem power_sound (m t x k : ℕ) (hk : k < 2^t) :
    ((powerMod m t x k : ℕ) : ZMod m) = (x : ZMod m)^k := by
  induction t generalizing x k with
  | zero =>
    have : k=0 := by simpa using hk
    simp [this,powerMod,ZMod.natCast_mod]
  | succ t ih =>
    by_cases hz : k=0
    · simp [hz,powerMod,ZMod.natCast_mod]
    have ht : k/2 < 2^t := by rw [pow_succ] at hk; omega
    simp only [powerMod,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,ih _ _ ht]
    by_cases he : k%2=0
    · simp only [if_pos he,Nat.cast_one,one_mul]
      have h : k=2*(k/2) := by omega
      conv_rhs => rw [h,pow_mul,pow_two]
    · simp only [if_neg he]
      have h : k=2*(k/2)+1 := by omega
      conv_rhs => rw [h,pow_succ',pow_mul,pow_two]

def primeCheck (p g : ℕ) (fs : List Factor) : Bool :=
  decide (p < 2^256 ∧ value fs = p-1 ∧
    powerMod p 256 g (p-1) % p = 1 % p) &&
  fs.all (fun f => decide (powerMod p 256 g ((p-1)/f.p) % p ≠ 1 % p))

theorem certifiedPrime (p g : ℕ) (fs : List Factor)
    (hc : primeCheck p g fs = true) : p.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨hlt,hprod,hfull⟩,hparts⟩ := hc
  have pow_iff (k : ℕ) (hk : k < 2^256) :
      (g:ZMod p)^k = 1 ↔ powerMod p 256 g k % p = 1 % p := by
    rw [← power_sound p 256 g k hk, ← Nat.cast_one (R:=ZMod p)]
    exact ZMod.natCast_eq_natCast_iff' _ _ _
  apply lucas_primality p (g:ZMod p) ((pow_iff _ (by omega)).2 hfull)
  intro q hq hdiv
  have member (xs : List Factor) (hd : q ∣ value xs) : ∃ f ∈ xs, f.p = q := by
    induction xs with
    | nil => exact (hq.not_dvd_one hd).elim
    | cons f xs ih =>
      rcases hq.dvd_mul.mp hd with hf|hs
      · exact ⟨f,List.mem_cons_self,(Nat.prime_dvd_prime_iff_eq hq f.isPrime).mp (hq.dvd_of_dvd_pow hf) |>.symm⟩
      · obtain ⟨v,hv,he⟩ := ih hs
        exact ⟨v,List.mem_cons_of_mem f hv,he⟩
  obtain ⟨f,hf,rfl⟩ := member fs (hprod ▸ hdiv)
  have hsmall := Nat.div_le_self (p-1) f.p
  exact fun h => hparts f hf ((pow_iff _ (by omega)).1 h)

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geom p e + p^(e+1)

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom,ih,Finset.sum_range_succ _ (e+1)]

def sigmaValue : List Factor → ℕ
  | [] => 1
  | f :: fs => geom f.p f.e * sigmaValue fs

def factorsOK : List Factor → Bool
  | [] => true
  | f :: fs => decide (¬ f.p ∣ value fs) && factorsOK fs

theorem sigma_sound (fs : List Factor) (hc : factorsOK fs = true) :
    ArithmeticFunction.sigma 1 (value fs) = sigmaValue fs := by
  induction fs with
  | nil => simp [value,sigmaValue]
  | cons f fs ih =>
    simp only [factorsOK,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hcpr := (f.isPrime.coprime_iff_not_dvd.mpr hc.1).pow_left f.e
    rw [value,sigmaValue,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcpr,
      ArithmeticFunction.sigma_one_apply_prime_pow f.isPrime,←geom_eq,ih hc.2]

end SigmaCert
