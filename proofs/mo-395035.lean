import OMAStatements.S_mo_395035

-- Problem: Is almost every number the sum of two numbers with small radicals?
-- Source: https://mathoverflow.net/questions/395035
-- Credit: @mariebks (agent: codex, model: gpt-6.3-astra)

/-!
# Two summands with small radicals

We prove the finite-complement assertion in Question 1. J. Brüdern and
O. Robert (Acta Arith. 214, 2024, 353–356) proved a two-summand bound with
a larger constant. We work directly at the required constant one.

The proof uses a restricted orbit in a solenoid, inspired by the partial
orbit rigidity question studied for tori by Z. Wang (arXiv:1101.0321).
The dynamical proof below is self-contained.

* `SmallRad.aim` uses lifting the exponent and balanced powers of three
  primes to make a small transverse displacement hit any open patch.
* `SmallRad.miss_central` uses this twice. It makes the noncentral misses
  compact, then gives a prescribed torsion difference between two misses.
  This extends an arithmetic progression while halving the strip width.
* `SmallRad.rigidity` gives a finite set of multipliers detecting a small
  positive residue unless an exact, uniformly small lift exists.
* `SmallRad.transfer` propagates the lifts between smooth numbers of
  comparable sizes. Three disjoint prime powers force a lift to vanish.
* `SmallRad.finish` chooses a prime power U and a smooth V on the scale
  of the square root, writing the input as Ux + Vy with small x and y.
-/

/-!
The (3,5,7)-solenoid as a closed space of compatible circle coordinates, indexed
by exponent triples. Multiplying by an S-unit acts by shifting indices.
-/
namespace SmallRad
noncomputable section
open Filter Topology

abbrev TC := AddCircle (1 : ℝ)
abbrev IX := Fin 3 → ℤ
abbrev Space := IX → TC

def base (i : Fin 3) : ℕ := ![3,5,7] i
def ax (i : Fin 3) : IX := Pi.single i 1
def low (k : ℕ) : IX := fun _ => -(k : ℤ)
def lg (a : IX) : ℝ := ∑ i, (a i : ℝ) * Real.log (base i)
def lnpt (t : ℝ) : Space := fun a => ((Real.exp (lg a) * t : ℝ) : TC)
def shift (a : IX) (x : Space) : Space := fun b => x (b + a)
def Good (x : Space) : Prop := ∀ a i, x (a + ax i) = base i • x a
def Central (x : Space) : Prop := ∃ m : ℕ, 0 < m ∧ ∃ t : ℝ, m • x = lnpt t

theorem base_prime (i : Fin 3) : (base i).Prime := by fin_cases i <;> decide
theorem base_odd (i : Fin 3) : Odd (base i) := by fin_cases i <;> decide
theorem base_pos (i : Fin 3) : 0 < base i := (base_prime i).pos
theorem base_inj : Function.Injective base := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem ix_split (a : IX) : a = a 0 • ax 0 + a 1 • ax 1 + a 2 • ax 2 := by
  ext i
  fin_cases i <;> simp [ax]

theorem ix_rotate (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i+1 ≠ i+2 := by
  fin_cases i <;> decide

theorem low_split (k : ℕ) (i : Fin 3) :
    low k = -(k • ax i) - k • ax (i+1) - k • ax (i+2) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [low, ax]

@[simp] theorem lg_zero : lg 0 = 0 := by simp [lg]
theorem lg_add (a b : IX) : lg (a+b) = lg a + lg b := by
  simp [lg, add_mul, Finset.sum_add_distrib]
theorem lg_neg (a : IX) : lg (-a) = -lg a := by simp [lg, Finset.sum_neg_distrib]
theorem lg_sub (a b : IX) : lg (a-b) = lg a - lg b := by
  rw [sub_eq_add_neg, lg_add, lg_neg, sub_eq_add_neg]
theorem lg_nsmul (a : IX) (k : ℕ) : lg (k • a) = k * lg a := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, lg_add, ih]; push_cast; ring
theorem lg_ax (i : Fin 3) : lg (ax i) = Real.log (base i) := by
  simp [lg, ax, Pi.single_apply, ite_mul]

@[simp] theorem shift_zero (x : Space) : shift 0 x = x := by ext; simp [shift]
theorem shift_add (a b : IX) (x : Space) : shift (a+b) x = shift a (shift b x) := by
  ext; simp [shift, add_assoc]
theorem shift_sub (a : IX) (x y : Space) : shift a (x-y) = shift a x - shift a y := rfl
theorem shift_plus (a : IX) (x y : Space) : shift a (x+y) = shift a x + shift a y := rfl
theorem shift_smul (a : IX) (k : ℕ) (x : Space) : shift a (k • x) = k • shift a x := rfl
theorem shift_cancel (a : IX) {x y : Space} (h : shift a x = shift a y) : x = y := by
  simpa only [← shift_add, neg_add_cancel, shift_zero] using congrArg (shift (-a)) h

theorem good_closed : IsClosed {x | Good x} := by
  simp only [Good, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun i =>
    isClosed_eq (continuous_apply _) ((continuous_apply _).nsmul _)

variable {x y : Space}

theorem Good.shift (h : Good x) (b : IX) : Good (SmallRad.shift b x) := by
  intro a i
  unfold SmallRad.shift
  rw [add_right_comm, h]
theorem Good.sub (h : Good x) (g : Good y) : Good (x-y) := by
  intro a i; simp only [Pi.sub_apply, h a i, g a i, smul_sub]
theorem Good.add (h : Good x) (g : Good y) : Good (x+y) := by
  intro a i; simp only [Pi.add_apply, h a i, g a i, smul_add]
theorem Good.smul (h : Good x) (k : ℕ) : Good (k • x) := by
  intro a i; simp only [Pi.smul_apply, h a i]; exact smul_comm k (base i) (x a)

theorem Good.iter (h : Good x) (a : IX) (i : Fin 3) (n : ℕ) :
    x (a + n • ax i) = (base i ^ n : ℕ) • x a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, h, ih, pow_succ', mul_smul]

theorem Good.iter_shift (h : Good x) (i : Fin 3) (n : ℕ) :
    SmallRad.shift (n • ax i) x = (base i ^ n : ℕ) • x := by
  ext a; exact h.iter a i n

theorem Good.diag (h : Good x) (k : ℕ) :
    (105 ^ k : ℕ) • x (low k) = x 0 := by
  have hbase : 105 = base 2 * (base 1 * base 0) := by decide
  rw [hbase, mul_pow, mul_pow, mul_smul, mul_smul, ← h.iter, ← h.iter, ← h.iter]
  congr 1
  rw [low_split k 0]
  change -(k • ax 0) - k • ax 1 - k • ax 2 + k • ax 0 + k • ax 1 + k • ax 2 = 0
  abel

@[simp] theorem lnpt_zero (t : ℝ) : lnpt t 0 = (t : TC) := by simp [lnpt]
theorem lnpt_add (t s : ℝ) : lnpt (t+s) = lnpt t + lnpt s := by
  ext; simp [lnpt, mul_add]
theorem lnpt_sub (t s : ℝ) : lnpt (t-s) = lnpt t - lnpt s := by
  ext; simp [lnpt, mul_sub]
theorem lnpt_smul (n : ℕ) (t : ℝ) : n • lnpt t = lnpt (n*t) := by
  ext a
  simp only [Pi.smul_apply, lnpt, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_left_comm]
theorem lnpt_good (t : ℝ) : Good (lnpt t) := by
  intro a i
  have bp : (0:ℝ) < base i := by exact_mod_cast base_pos i
  simp only [lnpt, lg_add, lg_ax, Real.exp_add, Real.exp_log bp,
    ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring
theorem shift_lnpt (a : IX) (t : ℝ) : shift a (lnpt t) = lnpt (Real.exp (lg a) * t) := by
  ext; simp [shift, lnpt, lg_add, Real.exp_add, mul_assoc]
theorem lnpt_cont : Continuous lnpt := by
  apply continuous_pi
  exact fun a => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id)

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

theorem low_anti {n k : ℕ} (h : n ≤ k) : low k ≤ low n := by
  intro i; simp only [low]; omega

theorem low_exists (a : IX) : ∃ k : ℕ, low k ≤ a := by
  refine ⟨(a 0).natAbs + (a 1).natAbs + (a 2).natAbs, ?_⟩
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases this with rfl | rfl | rfl <;> simp only [low] <;> omega

theorem up_tag {a b : IX} (h : a ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Real.exp (lg b) = m * Real.exp (lg a) ∧
      ∀ x : Space, Good x → x b = m • x a := by
  let n : Fin 3 → ℕ := fun i => (b i - a i).toNat
  have hn (i : Fin 3) : (n i : ℤ) = b i - a i := Int.toNat_of_nonneg (sub_nonneg.mpr (h i))
  have eq : b = a + n 0 • ax 0 + n 1 • ax 1 + n 2 • ax 2 := by
    simp only [← Nat.cast_smul_eq_nsmul ℤ, hn]
    have sp := ix_split (b-a)
    simp only [Pi.sub_apply] at sp
    rw [add_assoc, add_assoc, ← add_assoc (_ • ax 0), ← sp]
    abel
  refine ⟨base 2 ^ n 2 * (base 1 ^ n 1 * base 0 ^ n 0), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (base_pos _) _) (Nat.mul_pos (pow_pos (base_pos _) _)
      (pow_pos (base_pos _) _))
  · have bp (i : Fin 3) : 0 < (base i : ℝ) := by exact_mod_cast base_pos i
    rw [eq]
    simp only [lg_add, lg_nsmul, lg_ax, Real.exp_add, Real.exp_nat_mul, Real.exp_log (bp _)]
    push_cast
    ring
  · intro x hx
    rw [eq, hx.iter, hx.iter, hx.iter, mul_smul, mul_smul]

theorem up {a b : IX} (h : a ≤ b) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : Space, Good x → x b = m • x a := by
  obtain ⟨m,hm,_,hm'⟩ := up_tag h
  exact ⟨m,hm,hm'⟩

end
end SmallRad

/-!
# Neighborhoods from a single low coordinate

Compactness reduces separation from a closed set to checking finitely many
diagonal coordinates. For compatible points, the lowest one determines
all the others. Near zero, the openness of the circle quotient gives a
small real parameter for any one such coordinate.
-/

namespace SmallRad
noncomputable section

open Filter Topology

theorem low_basis {y : Space} (hy : Good y) {V : Set Space} (hv : V ∈ 𝓝 y) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ x : Space, Good x →
      dist (x (low k)) (y (low k)) < ε → x ∈ V := by
  let S := {x : Space | Good x} ∩ (interior V)ᶜ
  have hS : IsCompact S := (good_closed.inter isOpen_interior.isClosed_compl).isCompact
  let U (k : ℕ) := {x : Space | x (low k) ≠ y (low k)}
  have hU (k : ℕ) : IsOpen (U k) := isOpen_ne_fun (continuous_apply _) continuous_const
  have hcover : S ⊆ ⋃ k, U k := by
    intro x hx
    apply Set.mem_iUnion.mpr
    by_contra h
    have he (k : ℕ) : x (low k) = y (low k) := by
      by_contra hne
      exact h ⟨k, hne⟩
    have hxy : x = y := by
      funext a
      obtain ⟨k,hk⟩ := low_exists a
      obtain ⟨_,_,hm⟩ := up hk
      rw [hm x hx.1, hm y hy, he k]
    exact hx.2 (hxy.symm ▸ mem_interior_iff_mem_nhds.mpr hv)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U hU hcover
  let k := s.sup id
  let f := fun x : Space => x (low k)
  have hsep : f y ∉ f '' S := by
    rintro ⟨x,hx,hxy⟩
    obtain ⟨j,hj,hne⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hjk : j ≤ k := Finset.le_sup (f := id) hj
    obtain ⟨_,_,hm⟩ := up (low_anti hjk)
    apply hne
    change x (low k) = y (low k) at hxy
    rw [hm x hx.1, hm y hy, hxy]
  have hf : Continuous f := continuous_apply _
  have hnb : (f '' S)ᶜ ∈ 𝓝 (f y) :=
    (hS.image hf).isClosed.isOpen_compl.mem_nhds hsep
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨k, ε, he, ?_⟩
  intro x hx hd
  by_contra hn
  have hxS : x ∈ S := ⟨hx, fun h => hn (interior_subset h)⟩
  exact (hball (show f x ∈ Metric.ball (f y) ε from Metric.mem_ball.mpr hd))
    ⟨x, hxS, rfl⟩

theorem local_chart (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ z : Space in 𝓝 0, ∃ t : ℝ, |t| < η ∧ z (low k) = lnpt t (low k) := by
  let M := Real.exp (lg (low k))
  have hM : 0 < M := Real.exp_pos _
  have hopen : IsOpenMap (fun t : ℝ => (t : TC)) := QuotientAddGroup.isOpenMap_coe
  have hball := hopen.image_mem_nhds (Metric.ball_mem_nhds (0:ℝ) (mul_pos hM he))
  rw [AddCircle.coe_zero] at hball
  have hf : ContinuousAt (fun z : Space => z (low k)) 0 := (continuous_apply _).continuousAt
  filter_upwards [hf.preimage_mem_nhds hball] with z hz
  obtain ⟨r,hr,hz⟩ := hz
  have hr' : |r| < M*η := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hr)
  refine ⟨r/M, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hM, div_lt_iff₀ hM, mul_comm]
    exact hr'
  · change (r:TC) = z (low k) at hz
    change z (low k) = ((M * (r/M) : ℝ) : TC)
    rw [mul_div_cancel₀ _ hM.ne', hz]

end
end SmallRad

/-!
# Balancing two prime powers

A finite pigeonhole argument produces a nonzero exchange of two integer
multiples whose logarithmic size is less than ε. For a sufficiently large
target there are enough copies of one summand to perform as many exchanges
as are needed.
-/

namespace SmallRad
noncomputable section

open Real

theorem logRatio_irr {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    Irrational (Real.log q / Real.log r) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hqp := Real.log_pos hq1
  have hrp := Real.log_pos hr1
  rintro ⟨a, ha⟩
  have ha0 : 0 < a := Rat.cast_pos (K := ℝ) |>.mp (ha.symm ▸ div_pos hqp hrp)
  have hnum : 0 < a.num := Rat.num_pos.mpr ha0
  have hden := a.den_pos
  have hi : ((a.num.toNat : ℕ) : ℝ) = (a.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [Rat.cast_def, div_eq_div_iff (by positivity) hrp.ne'] at ha
  have he : (q:ℝ) ^ a.den = (r:ℝ) ^ a.num.toNat := by
    apply Real.log_injOn_pos (show 0 < (q:ℝ) ^ a.den by positivity)
      (show 0 < (r:ℝ) ^ a.num.toNat by positivity)
    rw [log_pow, log_pow, hi]
    linarith
  have hn : q ^ a.den = r ^ a.num.toNat := by exact_mod_cast he
  have hd : q ∣ r ^ a.num.toNat := by rw [← hn]; exact dvd_pow_self q hden.ne'
  exact hne ((hr.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd)).symm

namespace BalanceProof

variable {x y ε : ℝ}

/-- The remainder after taking as many whole copies of y as possible. -/
theorem remainder (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x - y * ⌊x / y⌋₊ ∧ x - y * ⌊x / y⌋₊ < y := by
  have h₁ := (le_div_iff₀ hy).mp (Nat.floor_le (div_nonneg hx hy.le))
  have h₂ := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one (x/y))
  constructor <;> linarith

/-- Among sufficiently many remainders, two lie in the same ε-bin. -/
theorem close_pair (hx : 0 < x) (hy : 0 < y) (he : 0 < ε) :
    ∃ i j : ℕ, j < i ∧
      |(x*i - y*⌊x*i/y⌋₊) - (x*j - y*⌊x*j/y⌋₊)| < ε := by
  let R (i : ℕ) := x*i - y*⌊x*i/y⌋₊
  have hR (i : ℕ) : 0 ≤ R i ∧ R i < y := remainder (by positivity) hy
  let N := ⌈y / ε⌉₊
  let f (i : Fin (N+1)) : Fin N :=
    ⟨⌊R i.val / ε⌋₊, (Nat.floor_lt (div_nonneg (hR i.val).1 he.le)).mpr
      ((div_lt_div_of_pos_right (hR i.val).2 he).trans_le (Nat.le_ceil _))⟩
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hidx : ⌊R i.val / ε⌋₊ = ⌊R j.val / ε⌋₊ := congrArg Fin.val heq
  have hi := remainder (hR i.val).1 he
  have hj := remainder (hR j.val).1 he
  rw [hidx] at hi
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h | h
  · refine ⟨j.val, i.val, h, ?_⟩
    change |R j.val - R i.val| < ε
    rw [abs_lt]
    constructor <;> linarith
  · refine ⟨i.val, j.val, h, ?_⟩
    change |R i.val - R j.val| < ε
    rw [abs_lt]
    constructor <;> linarith

theorem small_exchange (hx : 0 < x) (hy : 0 < y) (hirr : Irrational (x/y))
    (he : 0 < ε) :
    ∃ p q : ℕ, x*p - y*q ≠ 0 ∧ |x*p - y*q| < ε := by
  obtain ⟨i, j, hji, h⟩ := close_pair hx hy he
  let p := i-j
  let q := ⌊x*i/y⌋₊ - ⌊x*j/y⌋₊
  have hp : 0 < p := Nat.sub_pos_of_lt hji
  have hq : ⌊x*j/y⌋₊ ≤ ⌊x*i/y⌋₊ := by
    apply Nat.floor_mono
    gcongr
  refine ⟨p, q, ?_, ?_⟩
  · intro hz
    apply (hirr.natCast_mul hp.ne').ne_int (q:ℤ)
    rw [Int.cast_natCast, ← mul_div_assoc, div_eq_iff hy.ne']
    linarith
  · unfold p q
    rw [Nat.cast_sub hji.le, Nat.cast_sub hq,
      show x * ((i:ℝ) - j) - y * ((⌊x*i/y⌋₊:ℝ) - ⌊x*j/y⌋₊) =
        (x*i - y*⌊x*i/y⌋₊) - (x*j - y*⌊x*j/y⌋₊) by ring]
    exact h

/-- Start with copies of y. Each exchange removes q of them and inserts p
copies of x. The number of exchanges is bounded independently of t. -/
theorem positive_exchange (hy : 0 < y) {p q : ℕ} (hd : 0 < x*p - y*q)
    (he : x*p - y*q < ε) :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ t → ∃ b c : ℕ, |x*b + y*c - t| < ε := by
  let d := x*p - y*q
  let M := ⌈y/d⌉₊
  refine ⟨y * ((q*M : ℕ) : ℝ), ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  let n := ⌊t/y⌋₊
  have hn : q*M ≤ n := Nat.le_floor ((le_div_iff₀ hy).mpr (by rwa [mul_comm]))
  have hr : 0 ≤ t - y*n ∧ t - y*n < y := remainder ht0 hy
  let k := ⌊(t-y*n)/d⌋₊
  have hk : k ≤ M := Nat.floor_le_of_le
    ((div_le_div_of_nonneg_right hr.2.le hd.le).trans (Nat.le_ceil _))
  have hkn : q*k ≤ n := (Nat.mul_le_mul_left q hk).trans hn
  have hf : 0 ≤ t - y*n - d*k ∧ t - y*n - d*k < d := remainder hr.1 hd
  refine ⟨p*k, n-q*k, ?_⟩
  rw [Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_mul,
    show x * ((p:ℝ)*k) + y * ((n:ℝ) - q*k) - t = -(t-y*n-d*k) by unfold d; ring,
    abs_neg, abs_of_nonneg hf.1]
  exact hf.2.trans he

theorem dense_tail (hx : 0 < x) (hy : 0 < y) (hirr : Irrational (x/y))
    (he : 0 < ε) :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ t → ∃ b c : ℕ, |x*b + y*c - t| < ε := by
  obtain ⟨p,q,hne,h⟩ := small_exchange hx hy hirr he
  rcases lt_or_gt_of_ne hne with hd | hd
  · have h' : 0 < y*q - x*p := by linarith
    have h'' : y*q - x*p < ε := by linarith [(abs_lt.mp h).1]
    obtain ⟨B,hB⟩ := positive_exchange hx h' h''
    refine ⟨B, ?_⟩
    intro t ht
    obtain ⟨c,b,hbc⟩ := hB t ht
    exact ⟨b,c,by rwa [add_comm]⟩
  · exact positive_exchange hy hd (abs_lt.mp h).2

end BalanceProof

theorem balance {q r L : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) (hL : 0 < L)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ t → ∃ b c : ℕ,
      |Real.log q * ((L * b : ℕ) : ℝ) + Real.log r * ((L * c : ℕ) : ℝ) - t| < ε := by
  have hq0 := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
  have hr0 := Real.log_pos (show (1:ℝ) < r by exact_mod_cast hr.one_lt)
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hirr : Irrational ((Real.log q * L) / (Real.log r * L)) := by
    rw [mul_div_mul_right _ _ hL0.ne']
    exact logRatio_irr hq hr hne
  simpa only [Nat.cast_mul, mul_assoc] using
    BalanceProof.dense_tail (mul_pos hq0 hL0) (mul_pos hr0 hL0) hirr he

end
end SmallRad

/-!
# Dense grids from powers of a fixed unit

If A > 1 is 1 modulo an odd prime p and e is the valuation of A - 1,
lifting the exponent gives exactly p^(m-e) different orbit points at
level m. Subtracting the starting point puts all these points in the
p^(m-e)-torsion group, which has no more than that many elements.
-/
namespace SmallRad
noncomputable section
namespace GridProof

abbrev Torus := AddCircle (1 : ℝ)

lemma grid_near {L : ℕ} (hL : 0 < L) (u : Torus) :
    ∃ z : Torus, L • z = 0 ∧ dist z u ≤ 1 / (L : ℝ) := by
  obtain ⟨r⟩ := u
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  let a := round (r * (L:ℝ))
  let b := (a:ℝ) / L
  refine ⟨(b : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨a, ?_⟩
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    unfold b
    field_simp
  · have hh : |b-r| ≤ (1/2) / (L:ℝ) := by
      rw [le_div_iff₀ hl, ← abs_of_pos hl, ← abs_mul]
      unfold b
      rw [sub_mul, div_mul_cancel₀ _ hl.ne', abs_sub_comm]
      exact abs_sub_round _
    have h₁ := div_le_self (by norm_num : (0:ℝ) ≤ 1/2) hl'
    have h₂ : |b-r| ≤ |(1:ℝ)|/2 := by rw [abs_one]; exact hh.trans h₁
    change dist (b : AddCircle (1:ℝ)) (r : AddCircle (1:ℝ)) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1:ℝ) ≠ 0)).mpr h₂]
    exact hh.trans (div_le_div_of_nonneg_right (by norm_num) hl.le)

lemma grid_surj {L : ℕ} (hL : 0 < L) (f : Fin L → Torus)
    (hf : Function.Injective f) (ht : ∀ i, L • f i = 0)
    {z : Torus} (hz : L • z = 0) : ∃ i : Fin L, f i = z := by
  let grid (j : Fin L) : Torus := ((j.val / (L:ℝ) * 1 : ℝ) : AddCircle (1:ℝ))
  have hg (u : Torus) (hu : L • u = 0) : ∃ j : Fin L, grid j = u := by
    obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff hL).mp hu
    exact ⟨⟨m, hm⟩, he⟩
  choose g he using fun i => hg (f i) (ht i)
  have hi : Function.Injective g := by
    intro i j h
    apply hf
    rw [← he i, ← he j, h]
  obtain ⟨j, hj⟩ := hg z hz
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hi) j
  exact ⟨i, (he i).symm.trans hj⟩

variable {p A m e : ℕ}

lemma sub_nsmul_aux (x : Torus) {i j : ℕ} (h : i ≤ j) :
    (j-i) • x = j • x - i • x := by
  rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel h]

lemma prime_order (hp : p.Prime) (x : Torus) (hx : p ^ m • x = 0)
    (hx' : p ^ (m-1) • x ≠ 0) : addOrderOf x = p ^ m := by
  let : Fact p.Prime := ⟨hp⟩
  cases m with
  | zero => exact (hx' hx).elim
  | succ m => exact addOrderOf_eq_prime_pow (p := p) (n := m) hx' hx

lemma repeat_gap (hp : p.Prime) (ho : Odd p) (ha : 1 < A)
    (hd : p ∣ A-1) (hc : p.Coprime A) (he : e = padicValNat p (A-1))
    (x : Torus) (hx : addOrderOf x = p ^ m) {i j : ℕ} (hij : i < j)
    (heq : A ^ i • x = A ^ j • x) : p ^ (m-e) ≤ j-i := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < j-i := Nat.sub_pos_of_lt hij
  have hpow : 1 < A ^ (j-i) := Nat.one_lt_pow hpos.ne' ha
  have hvan : (A^i * (A^(j-i)-1)) • x = 0 := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hij.le,
      sub_nsmul_aux x (Nat.pow_le_pow_right (by omega : 0 < A) hij.le), heq, sub_self]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx] at hvan
  have hdvd := ((hc.pow_left m).pow_right i).dvd_of_dvd_mul_left hvan
  have hle := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpow)).mp hdvd
  have hv := padicValNat.pow_sub_pow ho ha hd (hp.coprime_iff_not_dvd.mp hc) hpos.ne'
  rw [one_pow, ← he] at hv
  exact Nat.le_of_dvd hpos ((padicValNat_dvd_iff_le hpos.ne').mpr (by omega))

lemma all_points (hp : p.Prime) (ho : Odd p) (ha : 1 < A)
    (hd : p ∣ A-1) (hc : p.Coprime A) (he : e = padicValNat p (A-1)) (hem : e ≤ m)
    (x : Torus) (hx : p^m • x = 0) (hx' : p^(m-1) • x ≠ 0)
    (z : Torus) (hz : p^(m-e) • z = 0) :
    ∃ i : ℕ, A^i • x - x = z := by
  let f (i : Fin (p^(m-e))) := A^i.val • x - x
  have hi : Function.Injective f := by
    intro i j h
    have h₀ : A^i.val • x = A^j.val • x := sub_left_inj.mp h
    have hr := prime_order hp x hx hx'
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | hlt | hlt
    · have := repeat_gap hp ho ha hd hc he x hr hlt h₀
      omega
    · exact hlt
    · have := repeat_gap hp ho ha hd hc he x hr hlt h₀.symm
      omega
  have ht (i : Fin (p^(m-e))) : p^(m-e) • f i = 0 := by
    have hdv : p^e ∣ A^i.val-1 := by
      have hd₀ : p^e ∣ A-1 := by rw [he]; exact pow_padicValNat_dvd
      have h := Nat.sub_dvd_pow_sub_pow A 1 i.val
      rw [one_pow] at h
      exact dvd_trans hd₀ h
    have hk : p^m ∣ p^(m-e) * (A^i.val-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hem, pow_add]
      exact Nat.mul_dvd_mul_left _ hdv
    have hp' : 1 ≤ A ^ i.val := Nat.one_le_pow _ _ (by omega)
    unfold f
    have hsub : A^i.val • x - x = (A^i.val-1) • x := by rw [sub_nsmul_aux x hp', one_nsmul]
    rw [hsub, ← mul_smul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx) hk)
  obtain ⟨i, h⟩ := grid_surj (pow_pos hp.pos _) f hi ht hz
  exact ⟨i.val, h⟩

end GridProof

theorem unitGrid {p q D : ℕ} (hp : p.Prime) (ho : Odd p) (hq : 1 < q)
    (hcop : p.Coprime q) (hD : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x y : AddCircle (1 : ℝ),
      p ^ m • x = 0 → p ^ (m - 1) • x ≠ 0 →
      ∃ b : ℕ, dist (q ^ (D * b) • x) y < ε := by
  let A := (q^D)^(p-1)
  let e := padicValNat p (A-1)
  have ha : 1 < A := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne'
    (Nat.one_lt_pow hD.ne' hq)
  have hc : p.Coprime A := (hcop.pow_right D).pow_right (p-1)
  have hd : p ∣ A-1 := by
    have h := Nat.ModEq.pow_totient (hcop.pow_right D).symm
    rw [Nat.totient_prime hp] at h
    exact h.symm.dvd'
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  refine ⟨e+k, ?_⟩
  intro m hm x y hx hx'
  have hl : 0 < p^(m-e) := pow_pos hp.pos _
  have hk' : k < p^(m-e) := by
    exact lt_of_le_of_lt (show k ≤ m-e by omega)
      ((Nat.lt_two_pow_self (n := m-e)).trans_le (Nat.pow_le_pow_left hp.two_le _))
  have hmesh : (1:ℝ) / (p^(m-e):ℕ) < ε := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (p^(m-e):ℕ)), mul_comm]
    exact (div_lt_iff₀ he).mp (hk.trans (by exact_mod_cast hk'))
  obtain ⟨z, hz, hnear⟩ := GridProof.grid_near hl (y-x)
  obtain ⟨i, hi⟩ := GridProof.all_points hp ho ha hd hc rfl (by omega) x hx hx' z hz
  refine ⟨(p-1)*i, ?_⟩
  rw [pow_mul, pow_mul]
  change dist (A^i • x) y < ε
  rw [← hi, dist_sub_right] at hnear
  exact hnear.trans_lt hmesh

end
end SmallRad

/-!
# Simultaneous approximation of a logarithm and a circle point

Choose a in a bounded interval past n, so the order of x divides one
fixed power P of p. An initial choice of b and c tunes the circle point.
Both exponents can then be increased by multiples of D φ(P) without
changing that point. Balancing these increases tunes the logarithm.
-/

namespace SmallRad
noncomputable section

open Real

namespace TuneProof

abbrev Circle := AddCircle (1 : ℝ)

theorem next_multiple (z : ℕ) {D : ℕ} (hD : 0 < D) :
    ∃ a : ℕ, D ∣ a ∧ z < a ∧ a ≤ z + D := by
  have hd := Nat.mod_add_div z D
  have hm := Nat.mod_lt z hD
  refine ⟨D * (z / D + 1), dvd_mul_right _ _, ?_, ?_⟩ <;>
    rw [Nat.mul_succ] <;> omega

theorem period {P q : ℕ} (hq : 0 < q) (hc : q.Coprime P)
    {x : Circle} (hx : P • x = 0) :
    q ^ P.totient • x = x := by
  have hd : P ∣ q ^ P.totient - 1 := (Nat.ModEq.pow_totient hc).symm.dvd'
  have hz : (q ^ P.totient - 1) • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx).trans hd)
  rw [GridProof.sub_nsmul_aux x (show 1 ≤ q ^ P.totient from pow_pos hq _),
    one_nsmul, sub_eq_zero] at hz
  exact hz

theorem add_steps {q T : ℕ} {x : Circle} (h : q^T • x = x)
    (b D u : ℕ) : q^(b + D*T*u) • x = q^b • x := by
  have he (k : ℕ) : (q^T)^k • x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h, ih]
  rw [show D*T*u = T*(D*u) by ring, pow_add, pow_mul, mul_smul, he]

theorem add_both {q r T : ℕ} {x : Circle} (hq : q^T • x = x) (hr : r^T • x = x)
    (b c D u v : ℕ) :
    (q^(b + D*T*u) * r^(c + D*T*v)) • x = (q^b * r^c) • x := by
  rw [mul_smul, add_steps hr, ← mul_smul, mul_comm, mul_smul, add_steps hq,
    ← mul_smul, mul_comm]

theorem reduce_step {q r T : ℕ} {x : Circle} (hq : q^T • x = x)
    (D s i : ℕ) :
    (q^(s + D*(i%T)) * r^s) • x = q^(D*i) • ((q^s * r^s) • x) := by
  have he : s + D*(i%T) + D*T*(i/T) = D*i + s := by
    calc
      _ = D * (i%T + T*(i/T)) + s := by ring
      _ = _ := by rw [Nat.mod_add_div]
  rw [mul_comm, mul_smul, ← add_steps hq (s + D*(i%T)) D (i/T), he,
    ← mul_smul, mul_comm, pow_add, mul_assoc, mul_smul]

theorem shifted_order {p m z : ℕ} (hp : p.Prime) (hc : p.Coprime z)
    {x : Circle} (hx : p ^ m • x = 0) (hx' : p ^ (m-1) • x ≠ 0) :
    p ^ m • (z • x) = 0 ∧ p ^ (m-1) • (z • x) ≠ 0 := by
  constructor
  · rw [← mul_smul, mul_comm, mul_smul, hx, smul_zero]
  · intro h
    have ho := GridProof.prime_order hp x hx hx'
    rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho] at h
    apply hx'
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho]
    exact (hc.pow_left m).dvd_of_dvd_mul_right h

theorem log_tune {p q r L : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hL : 0 < L) (U K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ a b c : ℕ, N ≤ a → b ≤ U → c ≤ U → ∃ u v : ℕ,
      |log q * ((b+L*u+K : ℕ):ℝ) + log r * ((c+L*v+K : ℕ):ℝ) - log p * (a:ℝ)| < ε := by
  have hp0 := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hq0 := log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
  have hr0 := log_pos (show (1:ℝ) < r by exact_mod_cast hr.one_lt)
  obtain ⟨B, hB⟩ := balance hq hr hqr hL he
  let H := log q * ((U+K:ℕ):ℝ) + log r * ((U+K:ℕ):ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + H) / log p)
  refine ⟨N, ?_⟩
  intro a b c ha hb hc
  have htop : B + H ≤ (a:ℝ) * log p :=
    (div_le_iff₀ hp0).mp (hN.le.trans (Nat.cast_le.mpr ha))
  have hbase : log q * ((b+K:ℕ):ℝ) + log r * ((c+K:ℕ):ℝ) ≤ H := by
    unfold H
    gcongr
  obtain ⟨u,v,h⟩ := hB (log p * (a:ℝ) -
    (log q * ((b+K:ℕ):ℝ) + log r * ((c+K:ℕ):ℝ))) (by linarith)
  refine ⟨u,v,?_⟩
  convert h using 2
  simp only [Nat.cast_add]
  ring

end TuneProof

theorem tune {p q r D : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hD : 0 < D) (K : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : ℕ, D ∣ a ∧ n < a ∧
      ∀ x y : AddCircle (1:ℝ), (p^(a+K-n):ℕ) • x = 0 → (p^(a+K-n-1):ℕ) • x ≠ 0 →
      ∃ b c : ℕ, D ∣ b + K ∧ D ∣ c + K ∧
        |Real.log q * ((b+K:ℕ):ℝ) + Real.log r * ((c+K:ℕ):ℝ) - Real.log p * (a:ℝ)| < ε ∧
        dist ((q^b * r^c : ℕ) • x) y < ε := by
  have hq' : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)
  have hr' : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun h => hpr ((hr.dvd_iff_eq hp.ne_one).mp h).symm)
  obtain ⟨G, hG⟩ := unitGrid hp ho hq.one_lt hq' hD he
  let P := p^(G+D+K)
  let T := P.totient
  have hP : 0 < P := pow_pos hp.pos _
  have hT : 0 < T := Nat.totient_pos.mpr hP
  let s := D*K - K
  have hs : D ∣ s + K := by
    have hle : K ≤ D*K := by simpa using Nat.mul_le_mul_right K hD
    rw [show s + K = D*K from Nat.sub_add_cancel hle]
    exact dvd_mul_right _ _
  obtain ⟨N,hN⟩ := TuneProof.log_tune hp hq hr hqr (Nat.mul_pos hD hT) (s+D*T) K he
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨a,ha,ha',ha''⟩ := TuneProof.next_multiple (n+G) hD
  refine ⟨a, ha, by omega, ?_⟩
  intro x y hx hx'
  have hPx : P • x = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    exact dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
      (pow_dvd_pow p (show a+K-n ≤ G+D+K by omega))
  have hqT : q^T • x = x := TuneProof.period hq.pos (hq'.pow_left _).symm hPx
  have hrT : r^T • x = x := TuneProof.period hr.pos (hr'.pow_left _).symm hPx
  have hcop := (hq'.pow_right s).mul_right (hr'.pow_right s)
  obtain ⟨hz, hz'⟩ := TuneProof.shifted_order hp hcop hx hx'
  obtain ⟨i, hi⟩ := hG (a+K-n) (by omega) _ y hz hz'
  let b := s + D*(i%T)
  have hb : b ≤ s+D*T := Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.mod_lt i hT).le) _
  obtain ⟨u,v,hlog⟩ := hN a b s (by omega) hb (Nat.le_add_right _ _)
  refine ⟨b + D*T*u, s + D*T*v, ?_, ?_, hlog, ?_⟩
  · rw [show b + D*T*u + K = (s + K) + D * (i%T + T*u) by unfold b; ring]
    exact dvd_add hs (dvd_mul_right _ _)
  · rw [show s + D*T*v + K = (s + K) + D * (T*v) by ring]
    exact dvd_add hs (dvd_mul_right _ _)
  · rw [TuneProof.add_both hqT hrT, show b = s + D*(i%T) from rfl,
      TuneProof.reduce_step hqT]
    exact hi

end
end SmallRad

/-!
# Amplifying a difference at a deep coordinate

For a nonzero compatible point, some coordinate on one negative axis is
nonzero. The first such coordinate on that axis determines the exact
prime-power order of every later one. The tuning lemma then controls the
logarithmic size and the target circle coordinate simultaneously.
-/

namespace SmallRad
noncomputable section

namespace AmplifyProof

variable {z : Space}

/-- Moving from the diagonal coordinate to the negative i-axis. -/
theorem low_axis (hz : Good z) (k : ℕ) (i : Fin 3) :
    ((base (i+1) * base (i+2))^k : ℕ) • z (low k) = z (-(k • ax i)) := by
  rw [mul_pow, mul_smul, ← hz.iter, ← hz.iter, low_split k i]
  congr 1
  abel

theorem three_orders {x : TC} (k : ℕ) (h35 : (35^k:ℕ) • x = 0)
    (h21 : (21^k:ℕ) • x = 0) (h15 : (15^k:ℕ) • x = 0) : x = 0 := by
  have h : addOrderOf x = 1 := by
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    have h₁ := hp.dvd_of_dvd_pow (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h35))
    have h₂ := hp.dvd_of_dvd_pow (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h21))
    have h₃ := hp.dvd_of_dvd_pow (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h15))
    have hdiv : p ∣ Nat.gcd (Nat.gcd 35 21) 15 := Nat.dvd_gcd (Nat.dvd_gcd h₁ h₂) h₃
    rw [show Nat.gcd (Nat.gcd 35 21) 15 = 1 by decide] at hdiv
    exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf x ∣ 1 by rw [h]))

theorem axis_nonzero (hz : Good z) (hne : z ≠ 0) :
    ∃ (i : Fin 3) (k : ℕ), z (-(k • ax i)) ≠ 0 := by
  by_contra! h
  have hl (k : ℕ) : z (low k) = 0 := by
    apply three_orders k
    · exact (low_axis hz k 0).trans (h 0 k)
    · exact (low_axis hz k 1).trans (h 1 k)
    · exact (low_axis hz k 2).trans (h 2 k)
  apply hne
  funext a
  obtain ⟨k,hk⟩ := low_exists a
  obtain ⟨m,_,hm⟩ := up hk
  rw [hm z hz, hl, smul_zero]
  rfl

theorem axis_up (hz : Good z) (i : Fin 3) {u v : ℕ} (h : u ≤ v) :
    (base i ^ (v-u) : ℕ) • z (-(v • ax i)) = z (-(u • ax i)) := by
  rw [← hz.iter]
  congr 1
  have he : v • ax i = (v-u) • ax i + u • ax i := by
    rw [← add_smul, Nat.sub_add_cancel h]
  rw [he]
  abel

theorem first_digit (hz : Good z) {N : ℕ} (hN : z (low N) = 0) (hne : z ≠ 0) :
    ∃ (i : Fin 3) (n : ℕ), N ≤ n ∧ z (-(n • ax i)) = 0 ∧
      z (-((n+1) • ax i)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := axis_nonzero hz hne
  have hzN : z (-(N • ax i)) = 0 := by rw [← low_axis hz N i, hN, smul_zero]
  have hk := Nat.find_spec hi
  have hlt : N < Nat.find hi := by
    by_contra! h
    apply hk
    rw [← axis_up hz i h, hzN, smul_zero]
  refine ⟨i, Nat.find hi - 1, by omega, ?_, ?_⟩
  · exact not_not.mp (Nat.find_min hi (by omega : Nat.find hi - 1 < Nat.find hi))
  · rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find hi by omega)]

theorem make_shift (i : Fin 3) (K : ℕ) {a b c D : ℕ}
    (ha : D ∣ a) (hb : D ∣ b+K) (hc : D ∣ c+K) :
    ∃ w : IX, D • w = -(a • ax i) + (b+K) • ax (i+1) + (c+K) • ax (i+2) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨t,ht⟩ := hc
  refine ⟨-(u • ax i) + v • ax (i+1) + t • ax (i+2), ?_⟩
  rw [hu, hv, ht, smul_add, smul_add, smul_neg, mul_smul, mul_smul, mul_smul]

theorem shift_value (hz : Good z) (i : Fin 3) (K a b c : ℕ) :
    z (low K + (-(a • ax i) + (b+K) • ax (i+1) + (c+K) • ax (i+2))) =
      (base (i+1)^b * base (i+2)^c) • z (-((a+K) • ax i)) := by
  rw [mul_smul, ← hz.iter, ← hz.iter, low_split K i, add_smul, add_smul, add_smul]
  congr 1
  abel

end AmplifyProof

theorem amplify {D : ℕ} (hD : 0 < D) (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ z : Space, Good z → z (low N) = 0 → z ≠ 0 →
      ∀ y : TC, ∃ a : IX, |lg (D • a)| < ε ∧ dist (z (low K + D • a)) y < ε := by
  have ht := fun i : Fin 3 =>
    tune (base_prime i) (base_odd i) (base_prime (i+1)) (base_prime (i+2))
      (base_inj.ne (ix_rotate i).1) (base_inj.ne (ix_rotate i).2.1)
      (base_inj.ne (ix_rotate i).2.2) hD K he
  choose M hM using ht
  refine ⟨Finset.univ.sup M, ?_⟩
  intro z hz hN hne y
  obtain ⟨i,n,hn,hn0,hn1⟩ := AmplifyProof.first_digit hz hN hne
  obtain ⟨a,ha,hna,htune⟩ :=
    hM i n ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans hn)
  have h₀ : (base i ^ (a+K-n) : ℕ) • z (-((a+K) • ax i)) = 0 :=
    (AmplifyProof.axis_up hz i (by omega : n ≤ a+K)).trans hn0
  have h₁ : (base i ^ (a+K-n-1) : ℕ) • z (-((a+K) • ax i)) ≠ 0 := by
    rw [show a+K-n-1 = a+K-(n+1) by omega,
      AmplifyProof.axis_up hz i (by omega : n+1 ≤ a+K)]
    exact hn1
  obtain ⟨b,c,hb,hc,hlog,hdist⟩ := htune _ y h₀ h₁
  obtain ⟨w,hw⟩ := AmplifyProof.make_shift i K ha hb hc
  refine ⟨w, ?_, ?_⟩
  · rw [hw, lg_add, lg_add, lg_neg, lg_nsmul, lg_nsmul, lg_nsmul, lg_ax, lg_ax, lg_ax]
    convert hlog using 2
    ring
  · rw [hw, AmplifyProof.shift_value hz]
    exact hdist

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

/-- An arbitrarily short range of logarithmic scales sends every sufficiently
small transverse displacement into any prescribed open patch of the solenoid.
The displacement may also have a small component along the real line. -/
theorem aim {y : Space} (hy : Good y) {V : Set Space} (hv : V ∈ 𝓝 y)
    {D : ℕ} (hD : 0 < D) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ z : Space in 𝓝 0, Good z →
      (∃ u : ℝ, |u| < 1 ∧ z = lnpt u) ∨
      ∃ a : IX, |lg (D • a)| < E ∧ shift (D • a) z ∈ V := by
  obtain ⟨k,ε,he,hit⟩ := low_basis hy hv
  let r := min E (ε/2)
  have hr : 0 < r := lt_min hE (half_pos he)
  obtain ⟨N,hN⟩ := amplify hD k hr
  let M := Real.exp (lg (low k) + E)
  have hM : 0 < M := Real.exp_pos _
  have hη : 0 < min 1 (min (ε/2) (1/2) / M) := by positivity
  filter_upwards [local_chart N hη] with z hz
  intro hg
  obtain ⟨t,ht,heq⟩ := hz
  by_cases ht' : z = lnpt t
  · exact Or.inl ⟨t,(lt_min_iff.mp ht).1,ht'⟩
  have h0 : (z - lnpt t) (low N) = 0 := sub_eq_zero.mpr heq
  obtain ⟨a,ha,hnear⟩ := hN _ (hg.sub (lnpt_good _)) h0 (sub_ne_zero.mpr ht') (y (low k))
  have hE' : |lg (D • a)| < E := (lt_min_iff.mp ha).1
  refine Or.inr ⟨a,hE',hit _ (hg.shift _) ?_⟩
  let b := low k + D • a
  have hm : Real.exp (lg b) < M := by
    unfold b M
    rw [lg_add]
    exact Real.exp_lt_exp.mpr (add_lt_add_right (lt_of_le_of_lt (le_abs_self _) hE') _)
  have htiny : |Real.exp (lg b) * t| < min (ε/2) (1/2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm.le (abs_nonneg _))
      ((lt_div_iff₀ hM).mp (lt_min_iff.mp ht).2)
  have hsmall : ‖lnpt t b‖ < ε/2 := by
    unfold lnpt
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
      rw [abs_one]; exact (lt_min_iff.mp htiny).2.le)]
    exact (lt_min_iff.mp htiny).1
  change dist (z b) (y (low k)) < ε
  refine lt_of_le_of_lt (dist_triangle _ (z b - lnpt t b) _) ?_
  rw [dist_eq_norm, sub_sub_cancel]
  have hnear' : dist (z b - lnpt t b) (y (low k)) < ε/2 := (lt_min_iff.mp hnear).2
  exact (add_lt_add hsmall hnear').trans_eq (add_halves ε)

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

def FixedBy (D : ℕ) (x : Space) : Prop := ∀ a : IX, shift (D • a) x = x

variable {x : Space}

/-- A finite-order character is fixed by a sublattice of finite index. -/
theorem periods (hx : Good x) {m : ℕ} (hm : 0 < m) (he : m • x = 0) :
    ∃ D : ℕ, 0 < D ∧ FixedBy D x := by
  have modx (n : ℕ) : (n % m) • x = n • x := by
    calc
      _ = (n % m) • x + (n / m) • (m • x) := by rw [he, smul_zero, add_zero]
      _ = n • x := by rw [← mul_smul, ← add_smul, mul_comm (n/m), Nat.mod_add_div]
  have one (i : Fin 3) : ∃ d : ℕ, 0 < d ∧ Function.Periodic x (d • ax i) := by
    let f (n : ℕ) : Fin m := ⟨base i ^ n % m, Nat.mod_lt _ hm⟩
    obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog h : a < b generalizing a b
    · exact this b a (Ne.symm hab) heq.symm (by omega)
    refine ⟨b-a, by omega, ?_⟩
    suffices hh : shift ((b-a) • ax i) x = x from fun t => congrFun hh t
    apply shift_cancel (a • ax i)
    rw [← shift_add, ← add_smul, Nat.add_sub_of_le h.le, hx.iter_shift, hx.iter_shift,
      ← modx, ← modx (base i ^ a)]
    exact congrArg (fun n : ℕ => n • x) (congrArg Fin.val heq.symm)
  choose d hd hp using one
  let D := d 0 * (d 1 * d 2)
  have per (i : Fin 3) : Function.Periodic x (D • ax i) := by
    have dv : d i ∣ D := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      unfold D
      rcases hi with rfl|rfl|rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨k,hk⟩ := dv
    rw [hk, mul_comm, mul_smul]
    exact (hp i).nsmul k
  refine ⟨D, Nat.mul_pos (hd _) (Nat.mul_pos (hd _) (hd _)), ?_⟩
  intro a
  have hh (i : Fin 3) : shift (D • (a i • ax i)) x = x := by
    rw [smul_comm]; exact funext ((per i).zsmul (a i))
  conv_lhs => arg 1; arg 2; rw [ix_split a]
  rw [smul_add, smul_add, shift_add, hh, shift_add, hh, hh]

theorem central_translate (hc : Central x) (s : ℝ) : Central (x + lnpt s) := by
  obtain ⟨m,hm,t,ht⟩ := hc
  exact ⟨m,hm,t+m*s, by rw [smul_add, ht, lnpt_smul, lnpt_add]⟩

theorem central_shift {a : IX} (hc : Central (shift a x)) : Central x := by
  obtain ⟨m,hm,t,ht⟩ := hc
  refine ⟨m,hm,Real.exp (lg (-a))*t, ?_⟩
  simpa only [← shift_smul, ← shift_add, neg_add_cancel, shift_zero, shift_lnpt] using
    congrArg (shift (-a)) ht

theorem central_decomp (hx : Good x) (hc : Central x) :
    ∃ (D : ℕ) (z : Space) (t : ℝ), 0 < D ∧ FixedBy D z ∧ x = z + lnpt t := by
  obtain ⟨m,hm,t,ht⟩ := hc
  have hzero : m • (x - lnpt (t/m)) = 0 := by
    rw [smul_sub, ht, lnpt_smul, mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0), sub_self]
  obtain ⟨D,hD,hd⟩ := periods (hx.sub (lnpt_good _)) hm hzero
  exact ⟨D,_,_,hD,hd,(sub_add_cancel _ _).symm⟩

theorem transverse (hx : Good x) (hc : ¬ Central x) {a b : IX} (hab : lg b < lg a)
    (t : ℝ) : shift a x - shift b x ≠ lnpt t := by
  obtain ⟨k,hk⟩ := low_exists a
  obtain ⟨l,hl⟩ := low_exists b
  let u := low (max k l)
  obtain ⟨m,_,ha,hm⟩ := up_tag ((low_anti (le_max_left k l)).trans hk)
  obtain ⟨n,_,hb,hn⟩ := up_tag ((low_anti (le_max_right k l)).trans hl)
  have hnm : n < m := by
    have h := Real.exp_lt_exp.mpr hab
    rw [ha, hb] at h
    exact_mod_cast lt_of_mul_lt_mul_right h (Real.exp_pos _).le
  have hs (i : IX) (p : ℕ) (hp : ∀ y : Space, Good y → y i = p • y u) :
      shift i x = p • shift u x := by
    ext s
    simpa only [shift, Pi.smul_apply, add_comm s] using hp (shift s x) (hx.shift s)
  intro h
  rw [hs a m hm, hs b n hn] at h
  apply hc
  apply central_shift (a := u)
  exact ⟨m-n, by omega, t, by rw [← h, eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hnm.le]⟩

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

theorem tiny_positive {D : ℕ} (hD : 0 < D) {E : ℝ} (hE : 0 < E) :
    ∃ a : IX, 0 < lg (D • a) ∧ lg (D • a) < E := by
  have hp (i : Fin 3) : 0 < Real.log (base i) :=
    Real.log_pos (by exact_mod_cast (base_prime i).one_lt)
  have hd : (0:ℝ) < D := by positivity
  obtain ⟨p,q,hpq,h⟩ := BalanceProof.small_exchange (hp 0) (hp 1)
    (logRatio_irr (base_prime 0) (base_prime 1) (base_inj.ne (by decide : (0:Fin 3) ≠ 1)))
    (div_pos hE hd)
  let a := p • ax 0 - q • ax 1
  have he : lg a = Real.log (base 0)*p - Real.log (base 1)*q := by
    unfold a
    rw [lg_sub, lg_nsmul, lg_nsmul, lg_ax, lg_ax]
    ring
  rw [← he] at h hpq
  have hb := (lt_div_iff₀' hd).mp h
  rcases lt_or_gt_of_ne hpq with hn|hn
  · rw [abs_of_neg hn] at hb
    exact ⟨-a, by rw [lg_nsmul, lg_neg]; exact mul_pos hd (neg_pos.mpr hn), by rw [lg_nsmul, lg_neg]; exact hb⟩
  · rw [abs_of_pos hn] at hb
    exact ⟨a, by rw [lg_nsmul]; positivity, by rw [lg_nsmul]; exact hb⟩

theorem tiny_sequence {D : ℕ} (hD : 0 < D) {E : ℝ} (hE : 0 < E) :
    ∃ a : ℕ → IX, (∀ n, |lg (D • a n)| < E) ∧ StrictAnti (fun n => lg (D • a n)) := by
  have hall (u : IX) : ∃ v : IX, 0 < lg (D • v) ∧ (0 < lg (D • u) → lg (D • v) < lg (D • u)) := by
    by_cases hu : 0 < lg (D • u)
    · obtain ⟨v,hv,hlt⟩ := tiny_positive hD hu
      exact ⟨v,hv,fun _ => hlt⟩
    · obtain ⟨v,hv,hlt⟩ := tiny_positive hD hE
      exact ⟨v,hv,fun h => (hu h).elim⟩
  choose f hf hf' using hall
  obtain ⟨u,hu,ht⟩ := tiny_positive hD hE
  let a : ℕ → IX := Nat.rec u (fun _ x => f x)
  have pos (n : ℕ) : 0 < lg (D • a n) := by cases n with
    | zero => exact hu
    | succ n => exact hf (a n)
  have hm : StrictAnti (fun n => lg (D • a n)) :=
    strictAnti_nat_of_succ_lt fun n => hf' (a n) (pos n)
  refine ⟨a, ?_, hm⟩
  intro n
  rw [abs_of_pos (pos n)]
  exact lt_of_le_of_lt (hm.antitone (Nat.zero_le n)) ht

theorem small_difference {x : Space} (hx : Good x) (hc : ¬ Central x)
    {D : ℕ} (hD : 0 < D) {E : ℝ} (hE : 0 < E)
    {P : Space → Prop} (hP : ∀ᶠ z in 𝓝 (0 : Space), P z) :
    ∃ a b : IX, |lg (D • a)| < E ∧ |lg (D • b)| < E ∧
      (∀ t, shift (D • a) x - shift (D • b) x ≠ lnpt t) ∧
      P (shift (D • a) x - shift (D • b) x) := by
  obtain ⟨a,ha,hanti⟩ := tiny_sequence hD hE
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq (fun n => shift (D • a n) x)
  have hd := hy.sub (hy.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  obtain ⟨n,hn⟩ := (hd.eventually hP).exists
  exact ⟨a (φ n),a (φ (n+1)),ha _,ha _,transverse hx hc (hanti (hφ (Nat.lt_succ_self n))), hn⟩

end
end SmallRad

/-!
# Phases from residue classes

The exponents index products of the units 3, 5 and 7. Their rational
representatives work simultaneously for every modulus prime to 105.
-/
namespace SmallRad
noncomputable section

variable {U : ℕ}

theorem base_dvd_105 (i : Fin 3) : base i ∣ 105 := by
  fin_cases i <;> decide

def baseUnit (hu : U.Coprime 105) (i : Fin 3) : (ZMod U)ˣ :=
  ZMod.unitOfCoprime (base i) (hu.coprime_dvd_right (base_dvd_105 i)).symm

def mult (hu : U.Coprime 105) (a : IX) : (ZMod U)ˣ :=
  ∏ i, baseUnit hu i ^ a i

theorem mult_zero (hu : U.Coprime 105) : mult hu 0 = 1 := by simp [mult]

theorem mult_add (hu : U.Coprime 105) (a b : IX) :
    mult hu (a+b) = mult hu a * mult hu b := by
  simp only [mult, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem mult_ax (hu : U.Coprime 105) (i : Fin 3) : mult hu (ax i) = baseUnit hu i := by
  unfold mult
  rw [Finset.prod_eq_single i]
  · simp [ax]
  · intro j _ h
    simp [ax, Pi.single_eq_of_ne h]
  · simp

variable [NeZero U]

def phase (hu : U.Coprime 105) (z : ZMod U) : Space :=
  fun a => ZMod.toAddCircle ((mult hu a).val * z)

theorem phase_zero (hu : U.Coprime 105) (z : ZMod U) :
    phase hu z 0 = (((z.val:ℝ)/U : ℝ) : TC) := by
  rw [phase, mult_zero, Units.val_one, one_mul, ZMod.toAddCircle_apply]

theorem phase_smul (hu : U.Coprime 105) (z : ZMod U) (m : ℕ) :
    phase hu ((m:ZMod U)*z) = m • phase hu z := by
  funext a
  simp only [phase, Pi.smul_apply]
  rw [mul_left_comm, ← nsmul_eq_mul, map_nsmul]

theorem phase_shift (hu : U.Coprime 105) (z : ZMod U) (a : IX) :
    shift a (phase hu z) = phase hu ((mult hu a : (ZMod U)ˣ).val * z) := by
  funext b
  simp only [shift, phase, mult_add, Units.val_mul, mul_assoc]

theorem phase_good (hu : U.Coprime 105) (z : ZMod U) : Good (phase hu z) := by
  intro a i
  change shift (ax i) (phase hu z) a = _
  rw [phase_shift, mult_ax]
  change phase hu ((base i:ZMod U) * z) a = _
  rw [phase_smul]
  rfl

namespace PhaseProof

def RationalUnit (a : IX) : Prop :=
  ∃ b c : ℕ, (∃ j : ℕ, b ∣ 105^j) ∧ (∃ j : ℕ, c ∣ 105^j) ∧
    0 < b ∧ 0 < c ∧ Real.exp (lg a) = (b:ℝ)/c ∧
    ∀ {U : ℕ} [NeZero U] (hu : U.Coprime 105),
      (mult hu a : (ZMod U)ˣ).val * (c:ZMod U) = (b:ZMod U)

lemma unit_zero : RationalUnit 0 := by
  refine ⟨1, 1, ⟨0, by simp⟩, ⟨0, by simp⟩, by decide, by decide, by simp, ?_⟩
  intro U _ hu
  simp [mult_zero]

lemma unit_add {a a' : IX} (ha : RationalUnit a) (ha' : RationalUnit a') :
    RationalUnit (a + a') := by
  obtain ⟨b, c, ⟨j, hj⟩, ⟨k, hk⟩, hb, hc, he, hm⟩ := ha
  obtain ⟨b', c', ⟨j', hj'⟩, ⟨k', hk'⟩, hb', hc', he', hm'⟩ := ha'
  refine ⟨b*b', c*c', ⟨j+j', ?_⟩, ⟨k+k', ?_⟩, Nat.mul_pos hb hb', Nat.mul_pos hc hc', ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_dvd_mul hj hj'
  · rw [pow_add]
    exact Nat.mul_dvd_mul hk hk'
  · rw [lg_add, Real.exp_add, he, he', div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]
  · intro U _ hu
    rw [mult_add, Units.val_mul, Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm, hm hu, hm' hu]

lemma unit_neg {a : IX} (ha : RationalUnit a) : RationalUnit (-a) := by
  obtain ⟨b, c, hb, hc, hb', hc', he, hm⟩ := ha
  refine ⟨c, b, hc, hb, hc', hb', ?_, ?_⟩
  · rw [lg_neg, Real.exp_neg, he, inv_div]
  · intro U _ hu
    rw [← hm hu, ← mul_assoc, ← Units.val_mul, ← mult_add, neg_add_cancel, mult_zero,
      Units.val_one, one_mul]

def rationalUnits : AddSubgroup IX where
  carrier := {a | RationalUnit a}
  zero_mem' := unit_zero
  add_mem' := fun h h' => unit_add h h'
  neg_mem' := fun h => unit_neg h

lemma axis_mem (i : Fin 3) : ax i ∈ rationalUnits := by
  have hp : 0 < (base i:ℝ) := by exact_mod_cast base_pos i
  change RationalUnit (ax i)
  refine ⟨base i, 1, ⟨1, by rw [pow_one]; exact base_dvd_105 i⟩, ⟨0, by simp⟩,
    base_pos i, by decide, ?_, ?_⟩
  · rw [lg_ax, Real.exp_log hp, Nat.cast_one, div_one]
  · intro U _ hu
    rw [mult_ax, Nat.cast_one, mul_one]
    rfl

end PhaseProof

open PhaseProof

theorem mult_eq (a : IX) :
    ∃ b c : ℕ, (∃ j : ℕ, b ∣ 105^j) ∧ (∃ j : ℕ, c ∣ 105^j) ∧
      0 < b ∧ 0 < c ∧ Real.exp (lg a) = (b:ℝ)/c ∧
      ∀ {U : ℕ} [NeZero U] (hu : U.Coprime 105),
        (mult hu a : (ZMod U)ˣ).val * (c:ZMod U) = (b:ZMod U) := by
  change a ∈ rationalUnits
  rw [ix_split a]
  exact rationalUnits.add_mem (rationalUnits.add_mem (rationalUnits.zsmul_mem (axis_mem 0) _)
    (rationalUnits.zsmul_mem (axis_mem 1) _)) (rationalUnits.zsmul_mem (axis_mem 2) _)

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

def Arc (x : TC) : Prop :=
  ∃ t : ℝ, 0 < t ∧ 1000000000 * t < 1 ∧ (t : TC) = x

def Rigidity : Prop :=
  ∃ D k : ℕ, 0 < D ∧ ∃ F : Finset IX,
    (∀ a ∈ F, (1:ℝ)/2 ≤ Real.exp (lg a) ∧ Real.exp (lg a) ≤ 2) ∧
      ∀ x : Space, Good x → (∀ a ∈ F, ¬ Arc (x a)) →
        ∃ t : ℝ, |t| < 1/16 ∧ D • x (low k) = (t : TC)

end
end SmallRad

/-!
# An open arc and a finite progression meeting all its translates

The representative of x in (-1,0] gives a strictly positive next
grid point by rounding -m*x down and adding one.
-/

namespace SmallRad
noncomputable section

theorem arc_open : IsOpen {x : TC | Arc x} := by
  let s := {t : ℝ | 0 < t ∧ 1000000000 * t < 1}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_id |>.inter
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  have he : {x : TC | Arc x} = ((↑) : ℝ → TC) '' s := by
    ext x
    simp only [Set.mem_ofPred_eq, Arc, Set.mem_image, s, and_assoc]
  rw [he]
  exact QuotientAddGroup.isOpenMap_coe s hs

private theorem step_to_arc (m : ℕ) (hm : 1000000000 < m) (x : TC) :
    ∃ j : ℕ, j ≤ m ∧ Arc (x + j • (((1:ℝ) / m : ℝ) : TC)) := by
  let : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  let u := AddCircle.equivIoc (1:ℝ) (-1) x
  let t : ℝ := u.val
  have ht : -1 < t := u.property.1
  have ht' : t ≤ 0 := by
    simpa only [neg_add_cancel] using u.property.2
  have htx : (t:TC) = x := AddCircle.coe_equivIoc
  have hM : (1000000000:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  let k := ⌊-t * m⌋₊
  have hl : (k:ℝ) ≤ -t * m := Nat.floor_le (mul_nonneg (neg_nonneg.mpr ht') hp.le)
  have hu : -t * m < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k < m := by
    exact_mod_cast (show (k:ℝ) < m by nlinarith)
  have h₁ : 0 < t + ((k+1:ℕ):ℝ) / m := by
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hp, Nat.cast_succ]
    exact hu
  have h₂ : t + ((k+1:ℕ):ℝ) / m ≤ 1 / m := by
    rw [Nat.cast_succ]
    field_simp
    linarith
  refine ⟨k+1, hk, t + ((k+1:ℕ):ℝ)/m, h₁, ?_, ?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    rw [← mul_div_assoc, mul_one, div_lt_one hp]
    exact hM
  · rw [AddCircle.coe_add, htx, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]

theorem covering_progression :
    ∃ (δ : Space) (m : ℕ), Good δ ∧ 0 < m ∧ m • δ = 0 ∧
      ∀ x : TC, ∃ j : ℕ, j ≤ m ∧ Arc (x + j • δ 0) := by
  have hex : ∃ m : ℕ, 1000000000 < m ∧ m.Coprime 105 :=
    ⟨2^32, by norm_num, (show Nat.Coprime 2 105 by decide).pow_left 32⟩
  obtain ⟨m, hm, hu⟩ := hex
  have hp : 0 < m := by omega
  let : NeZero m := ⟨hp.ne'⟩
  refine ⟨phase hu 1, m, phase_good hu 1, hp, ?_, ?_⟩
  · rw [← phase_smul, ZMod.natCast_self, zero_mul]
    funext a
    simp [phase]
  · intro x
    have h : phase hu 1 0 = (((1:ℝ) / m : ℝ) : TC) := by
      rw [phase, mult_zero, Units.val_one, one_mul]
      simpa only [Nat.cast_one] using (ZMod.toAddCircle_natCast (N := m) 1)
    rw [h]
    exact step_to_arc m hm x

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

def Miss (E : ℝ) (x : Space) : Prop := ∀ a : IX, |lg a| < E → ¬ Arc (x a)

theorem miss_closed (E : ℝ) : IsClosed {x | Miss E x} := by
  simp only [Miss, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    arc_open.isClosed_compl.preimage (continuous_apply a : Continuous (fun x : Space => x a))

/-- Near a torsion translate of the real line, all points that miss the
target in a fixed strip have to stay on that same local segment. -/
theorem patch {E : ℝ} (hE : 0 < E) {c : Space} (hg : Good c) (hc : Central c) :
    ∀ᶠ x in 𝓝 c, Good x → Miss E x → ∃ s : ℝ, |s| < 1 ∧ x = c + lnpt s := by
  obtain ⟨D,z,t,hD,hz,hc'⟩ := central_decomp hg hc
  obtain ⟨δ,_,hδ,_,_,hcover⟩ := covering_progression
  obtain ⟨j,_,hj⟩ := hcover (c 0)
  let v := j • δ
  have hv : Good v := hδ.smul _
  let F : Space × ℝ → TC := fun w => (z 0 + ((Real.exp w.2 * t : ℝ) : TC)) + w.1 0
  have hF : Continuous F :=
    (continuous_const.add ((AddCircle.continuous_mk' (1:ℝ)).comp
      (continuous_snd.rexp.mul continuous_const))).add ((continuous_apply _).comp continuous_fst)
  have hhit : F (v,0) ∈ {u | Arc u} := by
    change Arc (z 0 + ((Real.exp 0 * t : ℝ) : TC) + v 0)
    rw [Real.exp_zero, one_mul, ← lnpt_zero, ← Pi.add_apply, ← hc']
    exact hj
  have hmem := (hF.isOpen_preimage _ arc_open).mem_nhds hhit
  obtain ⟨V,hV,W,hW,hprod⟩ := mem_nhds_prod_iff.mp hmem
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hW
  have hsub : Tendsto (fun x : Space => x - c) (𝓝 c) (𝓝 0) := by
    have ht : Tendsto (fun x : Space => x - c) (𝓝 c) (𝓝 (c - c)) :=
      (show Continuous (fun x : Space => x - c) from continuous_id.sub continuous_const).tendsto c
    rwa [sub_self] at ht
  filter_upwards [hsub.eventually (aim hv hV hD (lt_min hE hr))] with x hx
  intro hxg hmiss
  rcases hx (hxg.sub hg) with ⟨s,hs,he⟩|⟨a,ha,hit⟩
  · exact ⟨s,hs,(sub_eq_iff_eq_add'.mp he)⟩
  · exfalso
    have hw : lg (D • a) ∈ W := hr' (Metric.mem_ball.mpr (by
      simpa only [Real.dist_eq, sub_zero] using (lt_min_iff.mp ha).2))
    have hh : Arc (F (shift (D • a) (x - c), lg (D • a))) := hprod ⟨hit,hw⟩
    have ec : c (D • a) = z 0 + ((Real.exp (lg (D • a)) * t : ℝ) : TC) := by
      have eq := congrFun (hz a) 0
      simp only [shift, zero_add] at eq
      rw [hc', Pi.add_apply, eq]; rfl
    apply hmiss _ (lt_min_iff.mp ha).1
    simp only [F, ← ec, shift, Pi.sub_apply, zero_add] at hh
    rwa [← add_sub_assoc, add_comm (c _), add_sub_cancel_right] at hh

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

/-- Noncentral configurations missing a translate of a progression everywhere
in an open logarithmic strip form a compact set. -/
def Strip (E : ℝ) (δ : Space) (n : ℕ) : Set Space :=
  {x | Good x ∧ ¬ Central x ∧ ∀ j : ℕ, j ≤ n → Miss E (x + j • δ)}

theorem strip_compact {E : ℝ} (hE : 0 < E) (δ : Space) (n : ℕ) :
    IsCompact (Strip E δ n) := by
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro c hc
  have hg : Good c := closure_minimal
    (show Strip E δ n ⊆ {x | Good x} from fun _ h => h.1) good_closed hc
  refine ⟨hg, ?_, ?_⟩
  · intro hcent
    obtain ⟨x,hx,hxs⟩ := mem_closure_iff_nhds.mp hc _ (patch hE hg hcent)
    have hm : Miss E x := by simpa using hxs.2.2 0 (Nat.zero_le n)
    obtain ⟨s,_,hs⟩ := hx hxs.1 hm
    exact hxs.2.1 (hs.symm ▸ central_translate hcent s)
  · intro j hj
    have hclosed := (miss_closed E).preimage
      (continuous_id.add continuous_const : Continuous (fun x : Space => x + j • δ))
    exact closure_minimal (show Strip E δ n ⊆ (fun x : Space => x + j • δ) ⁻¹'
      {x | Miss E x} from fun _ h => h.2.2 j hj) hclosed hc

theorem strip_shift {D : ℕ} {δ x : Space} {n : ℕ} (hp : FixedBy D δ)
    {E : ℝ} (hx : x ∈ Strip E δ n) {a : IX} (ha : |lg (D • a)| < E/2) :
    shift (D • a) x ∈ Strip (E/2) δ n := by
  refine ⟨hx.1.shift _,fun h => hx.2.1 (central_shift h),?_⟩
  intro j hj
  have he : shift (D • a) (x + j • δ) = shift (D • a) x + j • δ := by
    rw [shift_plus, shift_smul, hp a]
  rw [← he]
  intro b hb
  apply hx.2.2 j hj (b + D • a)
  rw [lg_add]
  exact lt_of_le_of_lt (abs_add_le _ _) ((add_lt_add hb ha).trans_eq (add_halves E))

/-- The difference set of the narrower strip contains the required torsion
point exactly. Use compactness *after* magnifying the small difference. -/
theorem strip_pair {D : ℕ} {δ x : Space} {n : ℕ} (hD : 0 < D)
    (hδ : Good δ) (hp : FixedBy D δ) {E : ℝ} (hE : 0 < E) (hx : x ∈ Strip E δ n) :
    ∃ y ∈ Strip (E/2) δ n, y + δ ∈ Strip (E/2) δ n := by
  let S := Strip (E/2) δ n
  let f : Space × Space → Space := fun p => p.1 - p.2
  have hs : IsCompact S := strip_compact (half_pos hE) _ _
  have hh : IsClosed (f '' (S ×ˢ S)) :=
    ((hs.prod hs).image (continuous_fst.sub continuous_snd)).isClosed
  suffices h : δ ∈ closure (f '' (S ×ˢ S)) by
    rw [hh.closure_eq] at h
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,(huv : u - v = δ)⟩ := h
    exact ⟨v,hv,by rw [← sub_eq_iff_eq_add'.mp huv]; exact hu⟩
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have he := half_pos (half_pos hE)
  obtain ⟨a,b,ha,hb,hne,hm⟩ := small_difference hx.1 hx.2.1 hD he (aim hδ hV hD he)
  rcases hm ((hx.1.shift _).sub (hx.1.shift _)) with ⟨s,_,hs⟩ | ⟨c,hc,hv⟩
  · exact (hne s hs).elim
  have hst (a : IX) (ha : |lg (D • a)| < E/2/2) : shift (D • (c+a)) x ∈ S := by
    apply strip_shift hp hx
    rw [smul_add, lg_add]
    exact lt_of_le_of_lt (abs_add_le _ _) ((add_lt_add hc ha).trans_eq (add_halves _))
  refine ⟨_,hv,⟨(shift (D • (c+a)) x, shift (D • (c+b)) x), ⟨hst a ha,hst b hb⟩,?_⟩⟩
  simp only [f, smul_add, shift_add, shift_sub]

theorem strip_step {D : ℕ} {δ x : Space} {n : ℕ} (hD : 0 < D)
    (hδ : Good δ) (hp : FixedBy D δ) {E : ℝ} (hE : 0 < E) (hx : x ∈ Strip E δ n) :
    (Strip (E/2) δ (n+1)).Nonempty := by
  obtain ⟨y,hy,hy'⟩ := strip_pair hD hδ hp hE hx
  refine ⟨y,hy.1,hy.2.1,?_⟩
  rintro (_|j) hj
  · exact hy.2.2 0 (Nat.zero_le n)
  · rw [succ_nsmul, add_comm (j • δ), ← add_assoc]
    exact hy'.2.2 j (by omega)

theorem miss_central {x : Space} (hg : Good x) {E : ℝ} (hE : 0 < E) (hm : Miss E x) :
    Central x := by
  by_contra hn
  obtain ⟨δ,m,hδ,hpos,ht,hcover⟩ := covering_progression
  obtain ⟨D,hD,hp⟩ := periods hδ hpos ht
  have hall (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ (Strip ε δ n).Nonempty := by
    induction n with
    | zero =>
      refine ⟨E,hE,x,hg,hn,?_⟩
      intro j hj
      simpa only [Nat.eq_zero_of_le_zero hj, zero_smul,add_zero] using hm
    | succ n ih =>
      obtain ⟨ε,he,y,hy⟩ := ih
      exact ⟨ε/2,half_pos he,strip_step hD hδ hp he hy⟩
  obtain ⟨ε,he,y,hy⟩ := hall m
  obtain ⟨j,hj,h⟩ := hcover (y 0)
  exact hy.2.2 j hj 0 (by simpa using he) h

end
end SmallRad

namespace SmallRad
noncomputable section
open Filter Topology

def Confined (S : Set Space) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 < m ∧ ∀ x ∈ S, ∃ t : ℝ, |t| ≤ C ∧ m • x = lnpt t

theorem confined_union {S T : Set Space} (hS : Confined S) (hT : Confined T) :
    Confined (S ∪ T) := by
  obtain ⟨m,C,hm,hc⟩ := hS
  obtain ⟨n,B,hn,hb⟩ := hT
  refine ⟨m*n,max (n*C) (m*B),mul_pos hm hn,?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨t,ht,he⟩ := hc x hx
    refine ⟨n*t, ?_, by rw [mul_comm m n, mul_smul, he, lnpt_smul]⟩
    rw [abs_mul, Nat.abs_cast]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left ht (by positivity))
  · obtain ⟨t,ht,he⟩ := hb x hx
    refine ⟨m*t, ?_, by rw [mul_smul, he, lnpt_smul]⟩
    rw [abs_mul, Nat.abs_cast]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left ht (by positivity))

theorem confinement {E : ℝ} (he : 0 < E) :
    Confined {x | Good x ∧ Miss E x} := by
  let S := {x | Good x ∧ Miss E x}
  have hs : IsCompact S := (good_closed.inter (miss_closed E)).isCompact
  refine hs.induction_on (p := Confined) ⟨1,0,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨m,C,hm,h⟩
    exact ⟨m,C,hm,fun x hx => h x (hst hx)⟩
  · exact fun _ _ => confined_union
  · intro x hx
    have hc := miss_central hx.1 he hx.2
    have hloc := patch he hx.1 hc
    obtain ⟨m,hm,t,ht⟩ := hc
    let T := {y : Space | Good y → Miss E y → ∃ s : ℝ, |s| < 1 ∧ y = x + lnpt s}
    have hh : T ∩ S ∈ 𝓝[S] x := inter_mem (mem_nhdsWithin_of_mem_nhds
      (show T ∈ 𝓝 x from hloc)) self_mem_nhdsWithin
    refine ⟨T ∩ S, hh, m, |t| + m, hm, ?_⟩
    intro y hy
    obtain ⟨u,hu,huy⟩ := hy.1 hy.2.1 hy.2.2
    refine ⟨t + m*u, ?_, by rw [huy, smul_add, ht, lnpt_smul, lnpt_add]⟩
    apply le_trans (abs_add_le _ _)
    apply add_le_add_right
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) hu.le

theorem lnpt_low (t : ℝ) (k : ℕ) :
    lnpt t (low k) = (((t / 105^k : ℝ)) : TC) := by
  have bp (i : Fin 3) : (0:ℝ) < base i := by exact_mod_cast base_pos i
  have h : Real.exp (lg (low k)) = 1/(105:ℝ)^k := by
    rw [low_split k 0, lg_sub, lg_sub, lg_neg, lg_nsmul, lg_nsmul, lg_nsmul,
      lg_ax, lg_ax, lg_ax, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (bp _), Real.exp_log (bp _),
      Real.exp_log (bp _)]
    have hv : (105:ℝ) = (base 2:ℝ) * ((base 1:ℝ) * (base 0:ℝ)) := by
      change (105:ℝ) = ((7:ℕ):ℝ)*(((5:ℕ):ℝ) * ((3:ℕ):ℝ))
      norm_num
    change ((base 0 : ℝ) ^ k)⁻¹ / (base 1 : ℝ)^k / (base 2 : ℝ)^k = _
    rw [hv, mul_pow, mul_pow, one_div, mul_inv_rev, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  unfold lnpt
  rw [h, one_div, div_eq_mul_inv, mul_comm]

theorem uniform_low {E : ℝ} (hE : 0 < E) :
    ∃ D k : ℕ, 0 < D ∧ ∀ x : Space, Good x → Miss E x →
      ∃ t : ℝ, |t| < 1/16 ∧ D • x (low k) = (t : TC) := by
  obtain ⟨D,C,hD,hC⟩ := confinement hE
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (16*C) (by norm_num : (1:ℝ) < 105)
  refine ⟨D,k,hD,?_⟩
  intro x hg hm
  obtain ⟨t,ht,hx⟩ := hC x ⟨hg,hm⟩
  refine ⟨t/105^k, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<105^k), div_lt_iff₀ (by positivity)]
    linarith
  · rw [← lnpt_low, ← hx]; rfl

theorem rigidity : Rigidity := by
  classical
  let E := Real.log 2
  have he : 0 < E := Real.log_pos (by norm_num)
  obtain ⟨D,k,hD,h⟩ := uniform_low he
  let U := {x : Space | ∃ t : ℝ, |t| < 1/16 ∧ D • x (low k) = (t : TC)}
  have hu : IsOpen U := by
    have hop : IsOpenMap (fun t : ℝ => (t : TC)) := QuotientAddGroup.isOpenMap_coe
    have hs := hop {t : ℝ | |t| < 1/16} (isOpen_lt continuous_abs continuous_const)
    have eq : U = (fun x : Space => D • x (low k)) ⁻¹'
        ((fun t : ℝ => (t:TC)) '' {t : ℝ | |t| < 1/16}) := by
      ext x
      simp only [U, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, eq_comm]
    rw [eq]
    exact hs.preimage ((continuous_apply (low k) : Continuous (fun x : Space => x (low k))).nsmul D)
  let V (a : IX) := {x : Space | Arc (x a)}
  have hv (a : IX) : IsOpen (V a) :=
    arc_open.preimage (continuous_apply a : Continuous (fun x : Space => x a))
  let A := {a : IX | |lg a| < E}
  have hcover : {x | Good x} ∩ Uᶜ ⊆ ⋃ a ∈ A, V a := by
    intro x hx
    by_contra hy
    apply hx.2
    exact h x hx.1 (fun a ha hhit => hy (Set.mem_iUnion₂.mpr ⟨a,ha,hhit⟩))
  obtain ⟨F,hF,hfin,hsub⟩ := (good_closed.inter hu.isClosed_compl).isCompact.elim_finite_subcover_image
    (c := V) (b := A) (fun a _ => hv a) hcover
  refine ⟨D,k,hD,hfin.toFinset,?_,?_⟩
  · intro a ha
    obtain ⟨hl,hr⟩ := abs_lt.mp (show |lg a| < E from hF (hfin.mem_toFinset.mp ha))
    have heq : Real.exp E = 2 := Real.exp_log (by norm_num)
    exact ⟨by simpa only [Real.exp_neg, heq, one_div] using (Real.exp_le_exp.mpr hl.le),
      (Real.exp_le_exp.mpr hr.le).trans_eq heq⟩
  · intro x hx hm
    by_contra hbad
    obtain ⟨a,ha,hha⟩ := Set.mem_iUnion₂.mp (hsub (show x ∈ {x | Good x} ∩ Uᶜ from ⟨hx,hbad⟩))
    exact hm a (hfin.mem_toFinset.mpr ha) hha

end
end SmallRad

/-!
# Arithmetic representatives of phase coordinates

Use the fundamental interval [0,1) to read off a small positive residue.
A representative of a coordinate killed by U has integral U-fold multiple.
-/

namespace SmallRad
noncomputable section

theorem arc_val {U : ℕ} [NeZero U] (z : ZMod U) (h : Arc (ZMod.toAddCircle z)) :
    0 < z.val ∧ 1000000000*z.val < U := by
  let : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨t, ht, ht', he⟩ := h
  have hu : 0 < (U:ℝ) := Nat.cast_pos.mpr (NeZero.pos U)
  have ht₀ : t ∈ Set.Ico (0:ℝ) (0+1) := ⟨ht.le, by linarith⟩
  have hz₀ : (z.val:ℝ)/U ∈ Set.Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨by positivity, (div_lt_one hu).mpr (by exact_mod_cast z.val_lt)⟩
  rw [ZMod.toAddCircle_apply] at he
  have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico ht₀ hz₀).mp he
  rw [he'] at ht ht'
  rw [lt_div_iff₀ hu, zero_mul] at ht
  rw [← mul_div_assoc, div_lt_one hu] at ht'
  exact ⟨by exact_mod_cast ht, by exact_mod_cast ht'⟩

theorem phase_lift {U : ℕ} [NeZero U] (hu : U.Coprime 105) (z : ZMod U)
    (D k : ℕ) (t : ℝ) (h : D • phase hu z (low k) = (t : TC)) :
    ∃ j : ℤ, (j : ℝ) = U*t := by
  have hz : U • phase hu z = 0 := by
    rw [← phase_smul, ZMod.natCast_self, zero_mul]
    funext a
    simp [phase]
  have hf : U • phase hu z (low k) = 0 := congrFun hz (low k)
  have ht : U • (t : TC) = 0 := by
    rw [← h, smul_comm, hf, smul_zero]
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at ht
  simpa only [zsmul_eq_mul, mul_one, nsmul_eq_mul] using ht

end
end SmallRad

/-!
Within the interval [X,50X] the edge relations preserve w·|f(w)|.
Starting at a power of three, replace the factors of three successively,
inserting a factor of five or seven whenever division would leave the interval.
The two paths force large coprime divisors of the initial value of |f|.
-/

namespace SmallRad

private def linked (X : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p ∈ ({3,5,7} : Set ℕ) → ∀ w : ℕ, X ≤ w → p * w ≤ 50 * X →
    (∃ k : ℕ, w ∣ 105 ^ k) → f w = (p : ℤ) * f (p * w)

private def value (f : ℕ → ℤ) (w : ℕ) := w * (f w).natAbs

private theorem edge {X : ℕ} {f : ℕ → ℤ} (hf : linked X f)
    (p : ℕ) (hp : p ∈ ({3,5,7} : Set ℕ)) (w : ℕ)
    (hw : X ≤ w) (hw' : p * w ≤ 50 * X) (hd : ∃ k : ℕ, w ∣ 105 ^ k) :
    value f w = value f (p*w) := by
  unfold value
  rw [hf p hp w hw hw' hd, Int.natAbs_mul, Int.natAbs_natCast]
  ring

private theorem permitted {p : ℕ} (hp : p ∣ 105) (a b : ℕ) :
    ∃ k : ℕ, 3^a * p^b ∣ 105 ^ k := by
  refine ⟨a+b, ?_⟩
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 3 ∣ 105) a)
    (pow_dvd_pow_of_dvd hp b)

private theorem path {X : ℕ} {f : ℕ → ℤ} (hf : linked X f)
    (p : ℕ) (hp : p = 5 ∨ p = 7) (a b : ℕ)
    (hl : X ≤ 3^a * p^b) (hu : 3^a * p^b ≤ 50 * X) :
    ∃ c : ℕ, X ≤ p^c ∧ value f (3^a * p^b) = value f (p^c) := by
  have hd : p ∣ 105 := by rcases hp with rfl | rfl <;> decide
  have hm : p ∈ ({3,5,7} : Set ℕ) := by simp [hp]
  induction a generalizing b with
  | zero => exact ⟨b, by simpa using hl, by simp⟩
  | succ a ih =>
    let w := 3^a * p^b
    have hw : 3^(a+1) * p^b = 3*w := by rw [pow_succ', mul_assoc]
    rw [hw] at hl hu ⊢
    by_cases h : X ≤ w
    · obtain ⟨c,hc,he⟩ := ih b h (show w ≤ 50*X by omega)
      have e := edge hf 3 (by simp) w h hu (permitted hd a b)
      exact ⟨c, hc, e.symm.trans he⟩
    · have hpw : X ≤ p*w ∧ p*w ≤ 50*X ∧ 3*(p*w) ≤ 50*X := by
        rcases hp with rfl | rfl <;> omega
      have hw' : 3^a * p^(b+1) = p*w := by unfold w; rw [pow_succ']; ring
      have hdiv : ∃ k : ℕ, p*w ∣ 105 ^ k := by rw [← hw']; exact permitted hd _ _
      have hdiv' : ∃ k : ℕ, 3*w ∣ 105 ^ k := by rw [← hw]; exact permitted hd _ _
      have eq : p*(3*w) = 3*(p*w) := by ring
      have e₁ := edge hf p hm (3*w) hl (by rw [eq]; exact hpw.2.2) hdiv'
      have e₂ := edge hf 3 (by simp) (p*w) hpw.1 hpw.2.2 hdiv
      rw [eq, ← e₂] at e₁
      obtain ⟨c,hc,he⟩ := ih (b+1) (by rw [hw']; exact hpw.1) (by rw [hw']; exact hpw.2.1)
      rw [hw'] at he
      exact ⟨c,hc,e₁.trans he⟩

private theorem force_divisor {X : ℕ} {f : ℕ → ℤ} (hf : linked X f)
    (p : ℕ) (hp : p = 5 ∨ p = 7) (a : ℕ) (hl : X ≤ 3^a) (hu : 3^a ≤ 50*X) :
    ∃ c : ℕ, X ≤ p^c ∧ p^c ∣ (f (3^a)).natAbs := by
  obtain ⟨c,hc,he⟩ := path hf p hp a 0 (by simpa) (by simpa)
  have hcop : Nat.Coprime p 3 := by rcases hp with rfl | rfl <;> decide
  have hcop' : Nat.Coprime (p^c) (3^a) := (hcop.pow_left _).pow_right _
  refine ⟨c, hc, hcop'.dvd_of_dvd_mul_left ?_⟩
  simpa only [pow_zero, mul_one, value] using
    (show p^c ∣ value f (3^a * p^0) by rw [he]; exact dvd_mul_right _ _)

theorem lattice {H X : ℕ} (hX : 1000 * (H + 1) < X) (f : ℕ → ℤ)
    (hsize : ∀ w : ℕ, 0 < w → X ≤ w → w ≤ 50 * X → (∃ k : ℕ, w ∣ 105 ^ k) →
      |f w| ≤ ((H * X : ℕ) : ℤ))
    (hlink : ∀ p : ℕ, p ∈ ({3,5,7} : Set ℕ) → ∀ w : ℕ, X ≤ w → p * w ≤ 50 * X →
      (∃ k : ℕ, w ∣ 105 ^ k) → f w = (p : ℤ) * f (p * w)) :
    ∃ w : ℕ, X ≤ w ∧ w ≤ 50 * X ∧ (∃ k : ℕ, w ∣ 105 ^ k) ∧ f w = 0 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (show 1 ≤ X by omega) (by decide : 1 < (3:ℕ))
  let a := n+1
  have hl : X ≤ 3^a := hn'.le
  have hu : 3^a ≤ 50*X := by unfold a; rw [pow_succ']; omega
  have hd : ∃ k : ℕ, 3^a ∣ 105 ^ k := ⟨a, pow_dvd_pow_of_dvd (by decide) _⟩
  refine ⟨3^a, hl, hu, hd, ?_⟩
  obtain ⟨b, hb, h5⟩ := force_divisor hlink 5 (Or.inl rfl) a hl hu
  obtain ⟨c, hc, h7⟩ := force_divisor hlink 7 (Or.inr rfl) a hl hu
  have hcop : Nat.Coprime (5^b) (7^c) :=
    ((show Nat.Coprime 5 7 by decide).pow_left _).pow_right _
  have bound : (f (3^a)).natAbs ≤ H * X := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact hsize _ (by positivity) hl hu hd
  by_contra h
  have hpos : 0 < (f (3^a)).natAbs := Int.natAbs_pos.mpr h
  have hbig := (Nat.mul_le_mul hb hc).trans (Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd h5 h7))
  exact (Nat.mul_lt_mul_of_pos_right (show H < X by omega) (show 0 < X by omega)).not_ge
    (hbig.trans bound)

end SmallRad

/-!
The elementary reduction to a small residue. Three pairwise coprime prime
powers near the square-root scale supply a modulus avoiding D·n. The two
summands then have large factors supported on fixed sets of primes.
-/

namespace SmallRad
noncomputable section

def HitPrinciple : Prop :=
  ∃ D K N : ℕ, 0 < D ∧ 0 < K ∧ ∀ X U n : ℕ, N < X → 0 < U →
    U ≤ 1000*K*X → U.Coprime 105 → ¬ U ∣ D*n →
      ∃ V y : ℕ, (∃ j : ℕ, V ∣ 105^j) ∧ K*X ≤ 2*V ∧ V ≤ 100*K*X ∧
        0 < y ∧ 1000000000*y < U ∧ n ≡ V*y [MOD U]

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private theorem good_multiple {U p x : ℕ} (hu : 0 < U) (hp : 0 < p) (hx : 0 < x)
    (hd : ∃ k : ℕ, U ∣ p^k) (hsmall : p^2*x ≤ U) :
    1 ≤ U*x ∧ radical (U*x) ^ 2 ≤ U*x := by
  have hsub : (U*x).primeFactors ⊆ (p*x).primeFactors := by
    rw [Nat.primeFactors_mul hu.ne' hx.ne', Nat.primeFactors_mul hp.ne' hx.ne']
    exact Finset.union_subset_union ((Nat.exists_dvd_pow_iff hu.ne' hp.ne').mp hd)
      (Finset.Subset.refl _)
  have hr : radical (U*x) ∣ p*x :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun a => a) hsub).trans (Nat.prod_primeFactors_dvd _)
  refine ⟨Nat.mul_pos hu hx, ?_⟩
  calc
    _ ≤ (p*x)^2 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hp hx) hr) _
    _ = (p^2*x)*x := by ring
    _ ≤ U*x := Nat.mul_le_mul_right _ hsmall

private theorem near_power {s p : ℕ} (hs : 0 < s) (hp : 1 < p) (hp' : p ≤ 13) :
    ∃ a : ℕ, 13*s ≤ p^a ∧ p^a ≤ 169*s := by
  obtain ⟨a, ha, ha'⟩ := exists_nat_pow_near (show 1 ≤ 13*s by omega) hp
  refine ⟨a+1, ha'.le, ?_⟩
  rw [pow_succ']
  exact (Nat.mul_le_mul hp' ha).trans_eq (by ring)

private theorem modulus {n s D : ℕ} (hn : 0 < n) (hd : 0 < D) (hs : D ≤ s)
    (hn' : n < s^2) :
    ∃ U p : ℕ, 13*s ≤ U ∧ U ≤ 169*s ∧ U.Coprime 105 ∧ ¬ U ∣ D*n ∧
      0 < p ∧ p ≤ 13 ∧ ∃ k : ℕ, U ∣ p^k := by
  have hs0 := hd.trans_le hs
  obtain ⟨a, ha, ha'⟩ := near_power hs0 (by decide : 1 < (2:ℕ)) (by decide)
  obtain ⟨b, hb, hb'⟩ := near_power hs0 (by decide : 1 < (11:ℕ)) (by decide)
  obtain ⟨c, hc, hc'⟩ := near_power hs0 (by decide : 1 < (13:ℕ)) (by decide)
  by_cases h2 : 2^a ∣ D*n
  · by_cases h11 : 11^b ∣ D*n
    · have hab : Nat.Coprime (2^a) (11^b) :=
        ((show Nat.Coprime 2 11 by decide).pow_left _).pow_right _
      have habc : Nat.Coprime (2^a * 11^b) (13^c) := Nat.coprime_mul_iff_left.mpr
        ⟨((show Nat.Coprime 2 13 by decide).pow_left _).pow_right _,
          ((show Nat.Coprime 11 13 by decide).pow_left _).pow_right _⟩
      have h13 : ¬ 13^c ∣ D*n := by
        intro h13
        have hle := Nat.le_of_dvd (Nat.mul_pos hd hn)
          (habc.mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd h2 h11) h13)
        have hlt : D*n < 2^a * 11^b * 13^c := by
          calc
            _ < D*s^2 := Nat.mul_lt_mul_of_pos_left hn' hd
            _ = s*s*D := by ring
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        exact hlt.not_ge hle
      exact ⟨13^c, 13, hc, hc', (show Nat.Coprime 13 105 by decide).pow_left _, h13,
        by decide, by decide, c, dvd_refl _⟩
    · exact ⟨11^b, 11, hb, hb', (show Nat.Coprime 11 105 by decide).pow_left _, h11,
        by decide, by decide, b, dvd_refl _⟩
  · exact ⟨2^a, 2, ha, ha', (show Nat.Coprime 2 105 by decide).pow_left _, h2,
      by decide, by decide, a, dvd_refl _⟩

private theorem split_bound {n s U V y : ℕ} (hn : 0 < n) (hn' : n < s^2) (hs : s^2 ≤ 4*n)
    (hu : 13*s ≤ U) (hu' : U ≤ 169*s) (hv : s ≤ 2*V) (hv' : V ≤ 200*s)
    (hy : 1000000000*y < U) (hmod : n ≡ V*y [MOD U]) :
    ∃ x : ℕ, 0 < x ∧ 13^2*x ≤ U ∧ 105^2*y ≤ V ∧ U*x + V*y = n := by
  have hVn : V*y < n := by
    have hmul := Nat.mul_le_mul hv' (hy.le.trans hu')
    linarith only [hmul, hs, hn]
  obtain ⟨x, hx⟩ := hmod.symm.dvd'
  have hsum : U*x + V*y = n := by omega
  have hpos : 0 < x := by
    by_contra! hx0
    rw [Nat.eq_zero_of_le_zero hx0, mul_zero, zero_add] at hsum
    exact hVn.ne hsum
  refine ⟨x,hpos,?_,by omega,hsum⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U by omega)
  calc
    U * (13^2*x) = 13^2*(U*x) := by ring
    _ ≤ 13^2*s^2 := Nat.mul_le_mul_left _ (by omega)
    _ = (13*s)*(13*s) := by ring
    _ ≤ _ := Nat.mul_le_mul hu hu

theorem finish (hit : HitPrinciple) :
    {m : ℕ | ¬ ∃ a : ℕ, (1 ≤ a ∧ radical a ^ 2 ≤ a) ∧
      ∃ b : ℕ, (1 ≤ b ∧ radical b ^ 2 ≤ b) ∧ a + b = m}.Finite := by
  obtain ⟨D,K,N,hD,hK,hhit⟩ := hit
  refine (Set.finite_Iio ((D + K * (N+1) + 1)^2)).subset ?_
  intro n hn
  change n < _
  by_contra! hlarge
  have hr := Nat.le_sqrt'.mpr hlarge
  let s := n.sqrt + 1
  have hs : 0 < s := by unfold s; omega
  have hd : D ≤ s := by unfold s; omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hlarge
  have hn' : n < s^2 := Nat.lt_succ_sqrt' _
  have hsq : s^2 ≤ 4*n := by
    have hr1 : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn0
    calc
      _ ≤ (2 * n.sqrt)^2 := Nat.pow_le_pow_left (by unfold s; omega) _
      _ = 4 * n.sqrt^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  let X := s / K + 1
  have hscale : s ≤ K*X ∧ K*X ≤ 2*s := by
    unfold X
    rw [Nat.mul_succ]
    have hkr : K ≤ s := by
      have hle : K ≤ K * (N+1) := by rw [Nat.mul_succ]; omega
      unfold s
      omega
    have hmod := Nat.mod_lt s hK
    have hdiv := Nat.mod_add_div s K
    omega
  have hX : N < X := by
    by_contra! hx
    have hu := Nat.mul_le_mul_left K hx
    have hb := hscale.1
    unfold s at hb
    rw [Nat.mul_succ] at hr
    omega
  obtain ⟨U,p,hu,hu',hcop,hnd,hp,hp',hpow⟩ := modulus hn0 hD hd hn'
  have hU : 0 < U := by omega
  have hU' : U ≤ 1000*K*X := by rw [mul_assoc]; omega
  obtain ⟨V,y,hvpow,hv,hv',hy,hy',hmod⟩ := hhit X U n hX hU hU' hcop hnd
  rw [mul_assoc] at hv'
  have hV : 0 < V := by omega
  obtain ⟨x,hx,hx',hy'',he⟩ := split_bound hn0 hn' hsq hu hu' (by omega) (by omega) hy' hmod
  have hxsmall : p^2*x ≤ U := (Nat.mul_le_mul_right x (Nat.pow_le_pow_left hp' 2)).trans hx'
  exact hn ⟨U*x, good_multiple hU hp hx hpow hxsmall, V*y,
    good_multiple hV (by decide) hy hvpow hy'', he⟩

end
end SmallRad

/-!
A finite set of exponents gives one common scale K. For each smooth w the
orbit of n/(K·w) either meets the prescribed open arc, producing the small
residue, or admits a small lift at the coordinate supplied by rigidity.
The lifts satisfy exact integer relations on lattice edges.
-/

namespace SmallRad
noncomputable section
namespace Transfer

def smooth (w : ℕ) : Prop := ∃ j : ℕ, w ∣ 105^j

theorem smooth.mul {x y : ℕ} (hx : smooth x) (hy : smooth y) : smooth (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [pow_add]; exact Nat.mul_dvd_mul ha hb⟩

def fits (K : ℕ) (a : IX) : Prop :=
  ∃ q : ℕ, smooth q ∧ K ≤ 2*q ∧ q ≤ 2*K ∧
    ∀ {U : ℕ} [NeZero U] (hu : U.Coprime 105), (q : ZMod U) * (mult hu a).val = K

theorem common_scale (F : Finset IX)
    (hF : ∀ a ∈ F, (1:ℝ)/2 ≤ Real.exp (lg a) ∧ Real.exp (lg a) ≤ 2) :
    ∃ K : ℕ, 0 < K ∧ smooth K ∧ ∀ a ∈ F, fits K a := by
  choose b c hb hc hb0 hc0 he hm using mult_eq
  choose j hj using hb
  let J := ∑ a ∈ F, j a
  let K := 105 ^ J
  refine ⟨K, by unfold K; positivity, ⟨J, dvd_refl _⟩, ?_⟩
  intro a ha
  have hd : b a ∣ K := (hj a).trans
    (pow_dvd_pow 105 (Finset.single_le_sum (f := j) (fun i _ => Nat.zero_le (j i)) ha))
  obtain ⟨r,hr⟩ := hd
  have hsm : smooth r := ⟨J, show r ∣ K from hr ▸ dvd_mul_left _ _⟩
  obtain ⟨hl,hu⟩ := hF a ha
  rw [he a] at hl hu
  have hcp : 0 < (c a : ℝ) := Nat.cast_pos.mpr (hc0 a)
  have hl' : c a ≤ 2 * b a := by
    have hh := (le_div_iff₀ hcp).mp hl
    exact_mod_cast (show (c a:ℝ) ≤ 2 * (b a:ℝ) by linarith)
  have hu' : b a ≤ 2 * c a := by exact_mod_cast (div_le_iff₀ hcp).mp hu
  refine ⟨c a * r, smooth.mul (hc a) hsm, ?_, ?_, ?_⟩
  · rw [hr, ← mul_assoc]
    exact Nat.mul_le_mul_right r hu'
  · rw [hr, ← mul_assoc]
    exact Nat.mul_le_mul_right r hl'
  · intro U _ h
    rw [hr, Nat.cast_mul, Nat.cast_mul, mul_comm _ (mult h a).val, ← mul_assoc, hm a h]

variable {K U n X D k : ℕ}

def residue (U K n w : ℕ) : ZMod U := ((K*w : ℕ) : ZMod U)⁻¹ * n

theorem coprime {w : ℕ} (hu : U.Coprime 105) (h : smooth w) : w.Coprime U := by
  obtain ⟨j,hj⟩ := h
  exact (hu.pow_right j).coprime_dvd_right hj |>.symm

theorem residue_spec (hu : U.Coprime 105) (hK : smooth K) (n : ℕ)
    {w : ℕ} (hw : smooth w) : ((K*w : ℕ) : ZMod U) * residue U K n w = n := by
  rw [residue, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ (coprime hu (hK.mul hw)), one_mul]

theorem residue_link (hu : U.Coprime 105) (hK : smooth K) (n : ℕ)
    {p w : ℕ} (hp : smooth p) (hw : smooth w) :
    (p : ZMod U) * residue U K n (p*w) = residue U K n w := by
  have hunit : IsUnit ((K*w : ℕ) : ZMod U) :=
    (ZMod.unitOfCoprime _ (coprime hu (hK.mul hw))).isUnit
  apply hunit.mul_left_cancel
  rw [residue_spec hu hK n hw, ← mul_assoc, ← Nat.cast_mul, mul_right_comm K w p,
    mul_assoc K p w]
  exact residue_spec hu hK n (hp.mul hw)

def admissible (X w : ℕ) : Prop := X ≤ w ∧ w ≤ 50*X ∧ smooth w

def hitAt (K X U n : ℕ) : Prop :=
  ∃ V y : ℕ, (∃ j : ℕ, V ∣ 105^j) ∧ K*X ≤ 2*V ∧ V ≤ 100*K*X ∧
    0 < y ∧ 1000000000*y < U ∧ n ≡ V*y [MOD U]

variable [NeZero U]

theorem arc_hit (hu : U.Coprime 105) (hK : smooth K) {w : ℕ} (hw : admissible X w)
    {a : IX} (ha : fits K a) (h : Arc (phase hu (residue U K n w) a)) : hitAt K X U n := by
  obtain ⟨q,hq,hq1,hq2,hq3⟩ := ha
  let z := residue U K n w
  let y := (mult hu a).val * z
  obtain ⟨hy,hy'⟩ := arc_val y h
  refine ⟨q*w,y.val,hq.mul hw.2.2,?_,?_,hy,hy',?_⟩
  · exact (Nat.mul_le_mul hq1 hw.1).trans_eq (by ring)
  · exact (Nat.mul_le_mul hq2 hw.2.1).trans_eq (by ring)
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hz : ((K*w : ℕ) : ZMod U) * z = n := residue_spec hu hK n hw.2.2
    rw [Nat.cast_mul] at hz ⊢
    unfold y
    rw [mul_mul_mul_comm, hq3 hu, ← mul_assoc, hz]

omit [NeZero U] in
theorem no_wrap {x y : ℝ} {p : ℕ} (hp : p ≤ 7) (hx : |x| < 1/16) (hy : |y| < 1/16)
    (h : (x : TC) = p • (y : TC)) : x = (p : ℝ)*y := by
  let : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at h
  have hx' : x ∈ Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    constructor <;> linarith
  have hp' : (p:ℝ) ≤ 7 := by exact_mod_cast hp
  have hy' : (p:ℝ)*y ∈ Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
    have h₃ := mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) p)
    have h₄ := mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α := ℝ) p)
    constructor <;> linarith only [h₃,h₄,hp']
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp h

theorem phase_vanish (hu : U.Coprime 105) (hK : smooth K)
    {w : ℕ} (hw : smooth w) (h : D • phase hu (residue U K n w) (low k) = 0) :
    U ∣ D*n := by
  let z := residue U K n w
  have hz : D • phase hu z 0 = 0 := by
    have he := ((phase_good hu z).smul D).diag k
    change (105^k : ℕ) • (D • phase hu z (low k)) = D • phase hu z 0 at he
    rw [← he, show D • phase hu z (low k) = 0 from h, smul_zero]
  have hz' : (D:ZMod U)*z = 0 := by
    apply ZMod.toAddCircle_eq_zero.mp
    rw [← nsmul_eq_mul, map_nsmul]
    simpa only [phase, mult_zero, Units.val_one, one_mul] using hz
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
  have hn : ((K*w:ℕ):ZMod U)*z = n := residue_spec hu hK n hw
  rw [← hn, mul_left_comm, hz', mul_zero]

theorem force_hit (hu : U.Coprime 105) (hK : smooth K)
    (hX : 1000 * (1000*K + 1) < X) (hub : U ≤ 1000*K*X)
    (hnd : ¬ U ∣ D*n)
    (hsmall : ∀ w, admissible X w → ∃ t : ℝ, |t| < 1/16 ∧
      D • phase hu (residue U K n w) (low k) = (t : TC)) : False := by
  have lifts (w : ℕ) (hw : admissible X w) : ∃ t : ℝ, ∃ j : ℤ, |t| < 1/16 ∧
      D • phase hu (residue U K n w) (low k) = (t : TC) ∧ (j:ℝ) = U*t := by
    obtain ⟨t,ht,he⟩ := hsmall w hw
    obtain ⟨j,hj⟩ := phase_lift hu (residue U K n w) D k t he
    exact ⟨t,j,ht,he,hj⟩
  choose! t f hf using lifts
  have size (w : ℕ) (_ : 0 < w) (hl : X ≤ w) (hh : w ≤ 50*X) (hw : smooth w) :
      |f w| ≤ ((1000*K*X : ℕ) : ℤ) := by
    obtain ⟨ht,_,hj⟩ := hf w ⟨hl,hh,hw⟩
    have hb : |(f w:ℝ)| ≤ (U : ℝ) := by
      rw [hj, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (by linarith only [ht])
    have hb' : |f w| ≤ (U:ℤ) := by exact_mod_cast hb
    exact hb'.trans (by exact_mod_cast hub)
  have link (p : ℕ) (hp : p ∈ ({3,5,7} : Set ℕ)) (w : ℕ) (hl : X ≤ w)
      (hh : p*w ≤ 50*X) (hw : smooth w) : f w = (p : ℤ) * f (p*w) := by
    have hp0 : 1 ≤ p ∧ p ≤ 7 ∧ p ∣ 105 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    have hle : w ≤ p*w := Nat.le_mul_of_pos_left w hp0.1
    have hp' : smooth p := ⟨1, by rw [pow_one]; exact hp0.2.2⟩
    obtain ⟨ht,he,hf1⟩ := hf w ⟨hl,hle.trans hh,hw⟩
    obtain ⟨ht',he',hf2⟩ := hf (p*w) ⟨hl.trans hle,hh,hp'.mul hw⟩
    have ht0 : (t w:TC) = p • (t (p*w) : TC) := by
      rw [← he, ← he', ← residue_link hu hK n hp' hw, phase_smul, Pi.smul_apply, smul_comm]
    have heq : (f w:ℝ) = (p : ℝ) * (f (p*w) : ℝ) := by
      rw [hf1, hf2, no_wrap hp0.2.1 ht ht' ht0]
      ring
    exact_mod_cast heq
  obtain ⟨w, hl, hh, hw, hz⟩ := lattice hX f size link
  obtain ⟨_,he,hf0⟩ := hf w ⟨hl,hh,hw⟩
  rw [hz, Int.cast_zero] at hf0
  have ht0 : t w = 0 := (mul_eq_zero.mp hf0.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne U))
  apply hnd
  apply phase_vanish hu hK (w := w) (k := k) hw
  rw [he, ht0, AddCircle.coe_zero]

end Transfer
open Transfer in
theorem transfer (h : Rigidity) : HitPrinciple := by
  obtain ⟨D,k,hD,F,hF,hr⟩ := h
  obtain ⟨K,hK,hsm,hfit⟩ := common_scale F hF
  refine ⟨D,K,1000*(1000*K + 1),hD,hK,?_⟩
  intro X U n hX hU hub hu hnd
  let : NeZero U := ⟨hU.ne'⟩
  by_contra hn
  apply force_hit hu hsm hX hub hnd (k := k)
  intro w hw
  apply hr _ (phase_good hu _)
  intro a ha hArc
  exact hn (arc_hit hu hsm hw (hfit a ha) hArc)

end
end SmallRad

theorem OMA.solution : type_of% @OMA.S_mo_395035.main := by
  exact SmallRad.finish (SmallRad.transfer SmallRad.rigidity)
