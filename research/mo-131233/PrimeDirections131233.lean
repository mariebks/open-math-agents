import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A rank obstruction for complete sets of orthomorphisms of prime order

Credit: @mariebks. Problem: https://mathoverflow.net/questions/131233

The table A with entries a(i)(k) is taken over the prime field. We prove
product form whenever its field rank is at most two, without a bound on p.
We also prove 2 rank(A) < p - 1 for p > 3. Together these prove the
conjecture for every prime p ≤ 7 without enumerating any permutations.

The key is the power-sum argument for directions in the prime affine plane.
For a permutation x of the nonzero elements and a list y not proportional
to x, a nonzero polynomial of degree strictly below (p-1)/2 vanishes on
all t for which tx+y permutes the nonzero elements. Interpolate y/x as
a function of x and choose a moment that detects its highest coefficient.

After pivoting a rank-two matrix we have A(i,k) = x(i)b(k) + y(i)v(k)
with x,b permutations. For each nonzero t, either tx-y is a permutation,
or b/t+v is one by applying the hypothesis to two rows or to a single
row. The two root counts cannot cover all p-1 possibilities for t.

This is a partial theorem. For p ≥ 11 it leaves ranks from 3 to (p-3)/2.
-/

namespace PrimeDirections
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- For d positive and less than p-1, find a low total degree n with
n + s*d = p-1. This will detect the top term of the interpolant. -/
lemma exponents (d : ℕ) (hd : 0 < d) (hlt : d < p-1) :
    ∃ s n : ℕ, 0 < s ∧ s ≤ n ∧ n+s*d = p-1 ∧ 2*n ≤ p-1 := by
  have hp := (Fact.out : p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := ho
  by_cases h : d = 1
  · subst d
    exact ⟨u,u,by omega,le_rfl,by omega,by omega⟩
  let s := (p-1)/(d+1)
  let r := (p-1)%(d+1)
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr (by omega)
  have hr : r < d+1 := Nat.mod_lt _ (by omega)
  have he : r+(d+1)*s = p-1 := Nat.mod_add_div _ _
  refine ⟨s,r+s,hs,by omega,by nlinarith,?_⟩
  by_cases h' : s = 1
  · rw [h'] at he
    rw [mul_one] at he
    omega
  · have hm : s + 2*d ≤ s*d + 2 := by
      have hs' : 2+(s-2) = s := by omega
      have hd' : 1+(d-1) = d := by omega
      nlinarith [Nat.zero_le ((s-2)*(d-1)),congrArg (· * d) hs',
        congrArg ((s-2) * ·) hd']
    nlinarith [show r ≤ d by omega, show 2 ≤ d by omega]

lemma unit_top (W : (ZMod p)[X]) (n : ℕ) (hn : 0 < n)
    (he : n + W.natDegree = p-1) (hw : W ≠ 0) :
    (∑ x : (ZMod p)ˣ, (x : ZMod p)^n * W.eval (x : ZMod p)) ≠ 0 := by
  have ht : (∑ x : (ZMod p)ˣ, (x : ZMod p)^n * W.eval (x : ZMod p)) =
      W.leadingCoeff * (-1) := by
    calc
      _ = ∑ x : (ZMod p)ˣ, ∑ i ∈ range (W.natDegree+1),
          W.coeff i * (x : ZMod p)^(n+i) := by
        apply sum_congr rfl
        intro x _
        rw [eval_eq_sum_range,mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ = ∑ i ∈ range (W.natDegree+1), W.coeff i *
            (∑ x : (ZMod p)ˣ, (x : ZMod p)^(n+i)) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        rw [sum_eq_single W.natDegree]
        · rw [he,FiniteField.sum_pow_units,ZMod.card,if_pos (dvd_refl _)]
          rfl
        · intro i hi hne
          have hlt := mem_range.mp hi
          have hd : ¬ p-1 ∣ n+i := fun h => by
            have := Nat.le_of_dvd (show 0 < n+i by omega) h
            omega
          rw [FiniteField.sum_pow_units,ZMod.card,if_neg hd,mul_zero]
        · simp
  rw [ht]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hw) (neg_ne_zero.mpr one_ne_zero)

lemma binom_unit {n r : ℕ} (h : r ≤ n) (hn : n < p) : (n.choose r : ZMod p) ≠ 0 := by
  intro e
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp e
  have hf : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact hn.not_ge (((Fact.out : p.Prime)).dvd_factorial.mp hf)

end PrimeDirections

namespace PrimeDirections
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Unless two lists are proportional, all permutation projections lie in
the root set of a single nonzero polynomial of degree at most (p-1)/2. -/
lemma direction_polynomial (b : Equiv.Perm (ZMod p)ˣ) (v : (ZMod p)ˣ → ZMod p)
    (hnl : ¬ ∃ c : ZMod p, ∀ i, v i = (b i : ZMod p)*c) :
    ∃ Q : (ZMod p)[X], Q ≠ 0 ∧ 2*Q.natDegree < p-1 ∧
      ∀ t : ZMod p, (∃ d : Equiv.Perm (ZMod p)ˣ,
        ∀ i, (d i : ZMod p) = (b i : ZMod p)*t + v i) → Q.eval t = 0 := by
  let x : (ZMod p)ˣ → ZMod p := fun i => (b i : ZMod p)
  let y := fun i => v i / x i
  have hx : ∀ i, x i ≠ 0 := fun i => Units.ne_zero (b i)
  have hinj : Set.InjOn x (↑(univ : Finset (ZMod p)ˣ)) :=
    fun _ _ _ _ e => b.injective (Units.ext e)
  let W := Lagrange.interpolate univ x y
  have he : ∀ i, W.eval (x i) = y i :=
    fun i => Lagrange.eval_interpolate_at_node y hinj (mem_univ i)
  have he' : ∀ i, x i * W.eval (x i) = v i := by
    intro i
    rw [he]
    exact mul_div_cancel₀ _ (hx i)
  have hd : 0 < W.natDegree := by
    by_contra! h
    apply hnl
    refine ⟨W.coeff 0, fun i => ?_⟩
    have hh := he' i
    rw [eq_C_of_natDegree_eq_zero (show W.natDegree = 0 by omega),eval_C] at hh
    exact hh.symm
  have hw : W ≠ 0 := fun e => by simp [e] at hd
  have hlt : W.natDegree < p-1 := by
    have h := Lagrange.degree_interpolate_lt y hinj
    change W.degree < _ at h
    rw [degree_eq_natDegree hw,card_univ,Fintype.card_units,ZMod.card] at h
    exact_mod_cast h
  obtain ⟨s,n,hs,hsn,heq,hn⟩ := exponents W.natDegree hd hlt
  let Q := ∑ i : (ZMod p)ˣ, C (x i ^ n) * (X + C (y i))^n
  have hbound : Q.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_mul_le).trans (by simp [natDegree_pow])
  have hc : Q.coeff (n-s) =
      (∑ z : (ZMod p)ˣ, (z : ZMod p)^n * (W^s).eval (z : ZMod p)) *
        (n.choose (n-s) : ZMod p) := by
    have heval := Equiv.sum_comp b (fun z : (ZMod p)ˣ => (z : ZMod p)^n * (W^s).eval (z : ZMod p))
    rw [← heval,sum_mul]
    unfold Q
    rw [finsetSum_coeff]
    apply sum_congr rfl
    intro i _
    rw [coeff_C_mul,coeff_X_add_C_pow,show n-(n-s) = s by omega]
    change x i ^ n * (y i ^ s * _) = x i ^ n * (W ^ s).eval (x i) * _
    rw [eval_pow,he,mul_assoc]
  have hsum := unit_top (W^s) n (by omega) (by rw [natDegree_pow]; omega) (pow_ne_zero _ hw)
  have hchoose := binom_unit (p:=p) (show n-s ≤ n by omega) (by omega)
  have hne : Q ≠ 0 := by
    intro hzero
    rw [hzero,coeff_zero] at hc
    exact mul_ne_zero hsum hchoose hc.symm
  have htop : Q.coeff n = 0 := by
    have hj : ¬ p-1 ∣ n := fun h => by
      have := Nat.le_of_dvd (show 0 < n by omega) h
      omega
    unfold Q
    rw [finsetSum_coeff]
    simp only [coeff_C_mul,coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,
      Nat.cast_one,mul_one]
    unfold x
    rw [Equiv.sum_comp b (fun z : (ZMod p)ˣ => (z : ZMod p)^n),
        FiniteField.sum_pow_units,ZMod.card,if_neg hj]
  have hdeg : Q.natDegree ≠ n := by
    intro hh
    rw [← hh] at htop
    exact leadingCoeff_ne_zero.mpr hne htop
  refine ⟨Q,hne,by omega,?_⟩
  · rintro t ⟨d,hd'⟩
    have hj : ¬ p-1 ∣ n := fun h => by
      have := Nat.le_of_dvd (show 0 < n by omega) h
      omega
    calc
      Q.eval t = ∑ i : (ZMod p)ˣ, (d i : ZMod p)^n := by
        unfold Q
        rw [eval_finsetSum]
        apply sum_congr rfl
        intro i _
        rw [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,← mul_pow,hd',mul_add,← he i,he']
      _ = ∑ z : (ZMod p)ˣ, (z : ZMod p)^n :=
        Equiv.sum_comp d (fun z : (ZMod p)ˣ => (z : ZMod p)^n)
      _ = 0 := by rw [FiniteField.sum_pow_units,ZMod.card,if_neg hj]

end PrimeDirections

namespace PrimeDirections
open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma perm_of_inj {v : (ZMod p)ˣ → ZMod p}
    (hne : ∀ i, v i ≠ 0) (hinj : Function.Injective v) :
    ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ i, (d i : ZMod p) = v i := by
  let f := fun i => Units.mk0 (v i) (hne i)
  have hi : Function.Injective f := fun i j h => hinj (congrArg Units.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi),fun _ => rfl⟩

lemma cancel_scale (d : Equiv.Perm (ZMod p)ˣ) (c : ZMod p)
    (_hc : c ≠ 0) (v : (ZMod p)ˣ → ZMod p)
    (he : ∀ i, (d i : ZMod p) = c*v i) :
    ∃ e : Equiv.Perm (ZMod p)ˣ, ∀ i, (e i : ZMod p) = v i := by
  apply perm_of_inj
  · intro i hi
    apply Units.ne_zero (d i)
    rw [he,hi,mul_zero]
  · intro i j h
    apply d.injective
    apply Units.ext
    rw [he,he,h]

lemma col_perm (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p)) (k : (ZMod p)ˣ) :
    ∃ c : Equiv.Perm (ZMod p)ˣ, ∀ i, c i = a i k := by
  have hi : Function.Injective (fun i => a i k) := by
    intro i j h
    by_contra hne
    obtain ⟨d,hd⟩ := ha i j hne
    apply Units.ne_zero (d k)
    change a i k = a j k at h
    rw [hd,h,sub_self]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi),fun _ => rfl⟩

lemma avoid_both (P Q : (ZMod p)[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : 2*P.natDegree < p-1) (hq : 2*Q.natDegree < p-1) :
    ∃ t : ZMod p, t ≠ 0 ∧ P.eval t ≠ 0 ∧ Q.eval t⁻¹ ≠ 0 := by
  classical
  let S := Finset.univ.filter fun i : (ZMod p)ˣ => P.eval (i : ZMod p) = 0
  let T := Finset.univ.filter fun i : (ZMod p)ˣ => ¬ P.eval (i : ZMod p) = 0
  have hS : S.card ≤ P.natDegree := by
    by_contra! h
    apply hP
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f:=fun i : S => (i.val : ZMod p))
    · exact fun i j e => Subtype.ext (Units.ext e)
    · exact fun i => (Finset.mem_filter.mp i.property).2
    · simpa using h
  have hcard : S.card + T.card = p-1 := by
    have h0 : S.card + T.card = Finset.univ.card (α := (ZMod p)ˣ) :=
      Finset.card_filter_add_card_filter_not _
    simpa only [Finset.card_univ,Fintype.card_units,ZMod.card] using h0
  by_contra! h
  apply hQ
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
    (f:=fun i : T => (i.val : ZMod p)⁻¹)
  · exact fun i j e => Subtype.ext (Units.ext (inv_injective e))
  · intro i
    exact h i.val (Units.ne_zero _) (Finset.mem_filter.mp i.property).2
  · rw [Fintype.card_coe]
    omega

/-- The two pencils of permutation projections would cover the entire
multiplicative group. Their moment polynomials have too few roots in total. -/
lemma dichotomy (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p))
    (x b : Equiv.Perm (ZMod p)ˣ) (y v : (ZMod p)ˣ → ZMod p)
    (rep : ∀ i k, (a i k : ZMod p) =
      (x i : ZMod p) * (b k : ZMod p) + y i * v k) :
    (∃ c : ZMod p, ∀ i, -y i = (x i : ZMod p)*c) ∨
    (∃ c : ZMod p, ∀ k, v k = (b k : ZMod p)*c) := by
  by_contra! h
  obtain ⟨P,hP,hp,hpe⟩ := direction_polynomial x (fun i => -y i)
    (by simpa using h.1)
  obtain ⟨Q,hQ,hq,hqe⟩ := direction_polynomial b v (by simpa using h.2)
  obtain ⟨t,ht,htp,htq⟩ := avoid_both P Q hP hQ hp hq
  have fac (u z w : ZMod p) : u*t*(z*t⁻¹+w) = u*z + (u*t)*w := by
    field_simp
  apply htp
  apply hpe
  apply perm_of_inj
  · intro i hi
    have hi' : y i = (x i : ZMod p)*t := by linear_combination -hi
    apply htq
    apply hqe
    apply cancel_scale (a i) ((x i : ZMod p)*t) (mul_ne_zero (Units.ne_zero _) ht)
    intro k
    rw [rep,hi',fac]
  · intro i j he
    by_contra hne
    obtain ⟨d,hd⟩ := ha i j hne
    have hx : (x i : ZMod p) - (x j : ZMod p) ≠ 0 :=
      sub_ne_zero.mpr (fun e => hne (x.injective (Units.ext e)))
    apply htq
    apply hqe
    apply cancel_scale d _ (mul_ne_zero hx ht)
    intro k
    rw [hd,rep,rep,fac]
    linear_combination -(v k) * he

theorem two_terms (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p))
    (x b : Equiv.Perm (ZMod p)ˣ) (y v : (ZMod p)ˣ → ZMod p)
    (rep : ∀ i k, (a i k : ZMod p) =
      (x i : ZMod p) * (b k : ZMod p) + y i * v k) :
    ∃ B C : Equiv.Perm (ZMod p)ˣ, ∀ i k, a i k = C i * B k := by
  rcases dichotomy a ha x b y v rep with ⟨c,hc⟩|⟨c,hc⟩
  · refine ⟨a (x.symm 1),x,fun i k => Units.ext ?_⟩
    have hy : ∀ j, y j = -((x j : ZMod p)*c) := fun j => neg_eq_iff_eq_neg.mp (hc j)
    rw [Units.val_mul,rep,rep,hy,hy,x.apply_symm_apply,Units.val_one]
    ring
  · obtain ⟨C,hC⟩ := col_perm a ha (b.symm 1)
    refine ⟨b,C,fun i k => Units.ext ?_⟩
    rw [hC,Units.val_mul,rep,rep,hc,hc,b.apply_symm_apply,Units.val_one]
    ring

end PrimeDirections

namespace PrimeDirections
variable {p : ℕ} [Fact p.Prime]

/-- A pivot in the first row and column reduces the remaining part of a
matrix of rank at most two to a single outer product. -/
lemma pivot {ι K : Type} [Fintype ι] [Field K] (A : Matrix ι ι K)
    (h : A.rank ≤ 2) (u : ι) (hu : A u u ≠ 0) :
    ∃ y v : ι → K, ∀ i k, A i k = A i u / A u u * A u k + y i * v k := by
  let E := fun i k => A i k - A i u / A u u * A u k
  by_cases ht : ∀ i k, E i k = 0
  · refine ⟨fun _ => 0,fun _ => 0,fun i k => ?_⟩
    rw [zero_mul,add_zero]
    exact sub_eq_zero.mp (ht i k)
  push Not at ht
  obtain ⟨r,s,hrs⟩ := ht
  refine ⟨fun i => E i s,fun k => E r k / E r s,fun i k => ?_⟩
  have hd : (A.submatrix ![u,i,r] ![u,k,s]).det = 0 := by
    by_contra h0
    have hh := (A.rank_submatrix_le ![u,i,r] ![u,k,s]).trans h
    rw [Matrix.rank_of_det_ne_zero h0,Fintype.card_fin] at hh
    omega
  rw [Matrix.det_fin_three] at hd
  simp only [Matrix.submatrix_apply] at hd
  simp at hd
  rw [← sub_eq_iff_eq_add',← mul_div_assoc,eq_div_iff hrs]
  change E i k * E r s = E i s * E r k
  unfold E
  field_simp
  linear_combination A u u * hd

/-- Rank two cannot occur for the table of a complete family of
orthomorphisms over a prime field. In rank at most two the table factors. -/
theorem low_rank (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p))
    (hrank : (Matrix.of (fun i k => (a i k : ZMod p))).rank ≤ 2) :
    ∃ b c : Equiv.Perm (ZMod p)ˣ, ∀ i k, a i k = c i * b k := by
  obtain ⟨y,v,h⟩ := pivot _ hrank 1 (Units.ne_zero (a 1 1))
  obtain ⟨c,hc⟩ := col_perm a ha 1
  let z := (a 1 1 : ZMod p)
  have hz : z ≠ 0 := Units.ne_zero _
  obtain ⟨x,hx⟩ := cancel_scale c z hz (fun i => (a i 1 : ZMod p)/z) (by
    intro i
    rw [hc]
    exact (mul_div_cancel₀ _ hz).symm)
  apply two_terms a ha x (a 1) y v
  intro i k
  rw [hx]
  exact h i k

end PrimeDirections

namespace PrimeDirections
open Matrix Finset
variable {p : ℕ} [Fact p.Prime]

lemma strict_half {K ι : Type} [Field K] [Fintype ι] (A : Matrix ι ι K)
    (h : A*Aᵀ = 0) (hv : A *ᵥ (1 : ι → K) = 0) (hne : (Fintype.card ι : K) ≠ 0) :
    2*A.rank < Fintype.card ι := by
  have hlt : LinearMap.range Aᵀ.mulVecLin < LinearMap.ker A.mulVecLin := by
    constructor
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h,zero_mulVec]
    · intro hle
      have hh : (1 : ι → K) ∈ LinearMap.ker A.mulVecLin := by
        rwa [LinearMap.mem_ker,mulVecLin_apply]
      obtain ⟨v,hv'⟩ := hle hh
      rw [mulVecLin_apply] at hv'
      have ht := Matrix.dotProduct_transpose_mulVec A (1 : ι → K) v
      rw [hv',hv] at ht
      exact hne (by simpa [dotProduct] using ht)
  have hh : Aᵀ.rank < Module.finrank K (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  rw [rank_transpose] at hh
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  change A.rank + _ = _ at hr
  omega

lemma perm_sum (d : Equiv.Perm (ZMod p)ˣ) (n : ℕ) (hn : 0 < n) (hl : n < p-1) :
    ∑ x, (d x : ZMod p)^n = 0 := by
  rw [Equiv.sum_comp d (fun i : (ZMod p)ˣ => (i : ZMod p)^n),
    FiniteField.sum_pow_units,ZMod.card,if_neg (fun h => hl.not_ge (Nat.le_of_dvd hn h))]

lemma rank_ceiling (hp : 3 < p) (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p)) :
    2*(Matrix.of (fun i k => (a i k : ZMod p))).rank < p-1 := by
  have hc : Fintype.card (ZMod p)ˣ = p-1 := by rw [Fintype.card_units,ZMod.card]
  apply lt_of_lt_of_eq _ hc
  apply strict_half
  · ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,of_apply,Matrix.zero_apply]
    by_cases hij : i = j
    · subst j
      simpa only [sq] using perm_sum (a i) 2 (by omega) (by omega)
    obtain ⟨d,hd⟩ := ha i j hij
    have h₂ : (2 : ZMod p) ≠ 0 := by
      have : (↑(2 : ℕ) : ZMod p) ≠ 0 :=
        fun h => (show 2 < p by omega).not_ge
          (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
      simpa using this
    apply mul_left_cancel₀ h₂
    rw [mul_zero,mul_sum]
    calc
      _ = ∑ k, ((a i k : ZMod p)^2 + (a j k : ZMod p)^2 - (d k : ZMod p)^2) := by
        apply sum_congr rfl
        intro k _
        rw [hd]
        ring
      _ = 0 := by
        rw [sum_sub_distrib,sum_add_distrib,perm_sum (a i) 2 (by omega) (by omega),
          perm_sum (a j) 2 (by omega) (by omega),perm_sum d 2 (by omega) (by omega)]
        simp
  · funext i
    simpa [mulVec,dotProduct] using perm_sum (a i) 1 (by omega) (by omega)
  · rw [hc,ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (show 0 < p-1 by omega) h
    omega

theorem through_seven (hp : p ≤ 7) (a : (ZMod p)ˣ → Equiv.Perm (ZMod p)ˣ)
    (ha : ∀ i j, i ≠ j → ∃ d : Equiv.Perm (ZMod p)ˣ, ∀ k,
      (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p)) :
    ∃ b c : Equiv.Perm (ZMod p)ˣ, ∀ i k, a i k = c i * b k := by
  apply low_rank a ha
  by_cases h : 3 < p
  · have := rank_ceiling h a ha
    omega
  · refine le_trans (Matrix.rank_le_card_width _) ?_
    rw [Fintype.card_units,ZMod.card]
    omega

end PrimeDirections

#print axioms PrimeDirections.low_rank
#print axioms PrimeDirections.rank_ceiling
#print axioms PrimeDirections.through_seven
