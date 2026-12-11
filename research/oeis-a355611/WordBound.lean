import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# How large can the next term of the binary difference sequence be?

The definitions of A355611 below are from the OMA statement by
Sudharsan Rajendiran. Proof of the bounds by @mariebks.
-/

namespace GreedyBinary
open Finset
/-- The binary string of `m`, most significant digit first; the string of `0` is `[0]`. -/
def bin (m : ℕ) : List ℕ := if m = 0 then [0] else (Nat.digits 2 m).reverse

/-- The concatenation of the binary strings of the terms in `L` (given newest first), taken in
chronological order (oldest first). -/
def concatBin (L : List ℕ) : List ℕ := (L.reverse.map bin).flatten

/-- The next term after the terms `L` (newest first). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    ¬ (bin (Int.natAbs ((m : ℤ) - (L.getD 0 0 : ℤ)))).IsInfix (concatBin L)}

/-- `terms k` is the list `a(k), ..., a(1), a(0)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A355611(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD 0 0

lemma recover (m : ℕ) : Nat.ofDigits 2 (bin m).reverse = m := by
  by_cases h : m = 0
  · simp [bin,h]
  · simp [bin,h,Nat.ofDigits_digits]

lemma prefix_gap {a b : ℕ} (h : (bin a).IsPrefix (bin b)) (lt : b < 2*a) : a=b := by
  obtain ⟨l,hl⟩ := h
  have e := recover b
  rw [← hl,List.reverse_append,Nat.ofDigits_append,recover,List.length_reverse] at e
  cases l with
  | nil => simpa [Nat.ofDigits] using e
  | cons x l =>
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ (x::l).length by simp)
    have hm := Nat.mul_le_mul_right a hp
    rw [pow_one] at hm
    omega

/-- Within a factor of two, each starting position can rule out at most
one candidate difference. -/
lemma slots (s : Finset ℕ) (d : ℕ → ℕ)
    (thin : ∀ x ∈ s, ∀ y ∈ s, d x < 2*d y)
    (inj : ∀ x ∈ s, ∀ y ∈ s, d x = d y → x = y)
    (L : List ℕ) (allhit : ∀ x ∈ s, (bin (d x)).IsInfix L) :
    s.card ≤ L.length + 1 := by
  classical
  induction L generalizing s with
  | nil =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have px := allhit x hx
    have py := allhit y hy
    simp only [List.infix_nil] at px py
    exact inj x hx y hy ((recover _).symm.trans ((congrArg
      (fun l : List ℕ => Nat.ofDigits 2 l.reverse) (px.trans py.symm)).trans (recover _)))
  | cons a l ih =>
    let T := s.filter (fun x => (bin (d x)).IsPrefix (a::l))
    have ht : T.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx',px⟩ := mem_filter.mp hx
      obtain ⟨hy',py⟩ := mem_filter.mp hy
      apply inj x hx' y hy'
      rcases List.prefix_or_prefix_of_prefix px py with h|h
      · exact prefix_gap h (thin y hy' x hx')
      · exact (prefix_gap h (thin x hx' y hy')).symm
    have sub : s \ T ⊆ s := sdiff_subset
    have rest := ih (s \ T)
      (fun x hx y hy => thin x (sub hx) y (sub hy))
      (fun x hx y hy => inj x (sub hx) y (sub hy)) (by
        intro x hx
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
        exact (List.infix_cons_iff.mp (allhit x hs)).resolve_left
          (fun h => hn (mem_filter.mpr ⟨hs,h⟩)))
    have cc : s.card ≤ (s \ T).card + T.card := card_le_card_sdiff_add_card
    simp only [List.length_cons]
    omega

def gap (L : List ℕ) (m : ℕ) := Int.natAbs ((m : ℤ) - (L.getD 0 0 : ℤ))

def budget (L : List ℕ) : ℕ := (concatBin L).length + L.length + 2

lemma pick (L : List ℕ) (s : Finset ℕ) (hc : budget L ≤ s.card)
    (hpos : ∀ x ∈ s, 0 < x ∧ x < 4*budget L)
    (thin : ∀ x ∈ s, ∀ y ∈ s, gap L x < 2*gap L y)
    (inj : ∀ x ∈ s, ∀ y ∈ s, gap L x = gap L y → x = y) :
    ∃ m, (0 < m ∧ m ∉ L ∧ ¬ (bin (gap L m)).IsInfix (concatBin L)) ∧ m < 4*budget L := by
  classical
  by_contra! h
  have sub : s \ L.toFinset ⊆ s := sdiff_subset
  have hslot := slots (s \ L.toFinset) (gap L)
    (fun x hx y hy => thin x (sub hx) y (sub hy))
    (fun x hx y hy => inj x (sub hx) y (sub hy)) (concatBin L) (by
      intro x hx
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      by_contra ha
      exact (hpos x hs).2.not_ge (h x ⟨(hpos x hs).1,by simpa using hn,ha⟩))
  have cc : s.card ≤ (s \ L.toFinset).card + L.toFinset.card := card_le_card_sdiff_add_card
  have hL := List.toFinset_card_le L
  unfold budget at hc
  omega

theorem bounded (L : List ℕ) :
    (0 < next L ∧ next L ∉ L ∧ ¬ (bin (gap L (next L))).IsInfix (concatBin L)) ∧
      next L < 4*budget L := by
  let x := L.getD 0 0
  let B := budget L
  let S := {m | 0 < m ∧ m ∉ L ∧ ¬ (bin (gap L m)).IsInfix (concatBin L)}
  have hb : 0 < B := by unfold B budget; omega
  have ex : ∃ m, m ∈ S ∧ m < 4*B := by
    by_cases h : x < 2*B
    · apply pick L (Ico (x+B) (x+2*B))
      · rw [Nat.card_Ico]; change B ≤ _; omega
      · intro y hy
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        change 0 < y ∧ y < 4*B
        omega
      · intro y hy z hz
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp hz
        unfold gap
        dsimp only [x] at *
        omega
      · intro y hy z hz he
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp hz
        unfold gap at he
        dsimp only [x] at *
        omega
    · apply pick L (Ico 1 (B+1))
      · rw [Nat.card_Ico]; change B ≤ _; omega
      · intro y hy
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        change 0 < y ∧ y < 4*B
        omega
      · intro y hy z hz
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp hz
        unfold gap
        dsimp only [x] at *
        omega
      · intro y hy z hz he
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp hz
        unfold gap at he
        dsimp only [x] at *
        omega
  obtain ⟨m,hm,hlt⟩ := ex
  exact ⟨Nat.sInf_mem (show S.Nonempty from ⟨m,hm⟩),lt_of_le_of_lt (Nat.sInf_le hm) hlt⟩


lemma advance (n : ℕ) : a (n+1) = next (terms n) := by
  simp [a,terms,List.getD]

lemma join (m : ℕ) (L : List ℕ) : concatBin (m::L) = concatBin L ++ bin m := by
  simp [concatBin]

lemma mem_terms {i n : ℕ} (h : i ≤ n) : a i ∈ terms n := by
  induction n with
  | zero =>
    rw [show i=0 by omega]
    simp [a,terms,List.getD]
  | succ n ih =>
    rw [terms]
    rcases Nat.eq_or_lt_of_le h with rfl|hlt
    · exact List.mem_cons.mpr (.inl (advance n))
    · exact List.mem_cons.mpr (.inr (ih (by omega)))

theorem positive (n : ℕ) : 0 < a (n+1) := by
  rw [advance]
  exact (bounded (terms n)).1.1

theorem distinct : Function.Injective a := by
  have ne : ∀ i n : ℕ, i < n → a i ≠ a n := by
    intro i n h
    cases n with
    | zero => omega
    | succ n =>
      intro he
      rw [advance] at he
      exact (bounded (terms n)).1.2.1 (he ▸ mem_terms (n:=n) (i:=i) (by omega))
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (ne i j h e)
  · exact h
  · exact False.elim (ne j i h e.symm)

lemma cap (k : ℕ) : 4 * (2*k + 9) ≤ 2^(k+6) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+6=k+6+1 by omega, pow_succ]
    omega

lemma bits (k m : ℕ) (hm : m < 2^(2*k+6)) : (bin m).length ≤ 2*k+6 := by
  by_cases h : m=0
  · simp [h,bin]
  · rw [bin,if_neg h,List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr hm

lemma space (k n : ℕ) (hn : n ≤ 2^k) :
    budget (terms n) ≤ (n+1)*(2*k+7) + 2 := by
  induction n with
  | zero =>
    simp [budget,terms,concatBin,bin]
  | succ n ih =>
    have prev := ih (by omega)
    have small : next (terms n) < 2^(2*k+6) := by
      have hl := (bounded (terms n)).2
      calc
        _ < 4*budget (terms n) := hl
        _ ≤ 4*((n+1)*(2*k+9)) := by rw [show 2*k+9 = 2*k+7+2 by omega,Nat.mul_add]; omega
        _ = (n+1) * (4*(2*k+9)) := by ring
        _ ≤ 2^k * 2^(k+6) := Nat.mul_le_mul hn (cap k)
        _ = _ := by rw [← pow_add, show k+(k+6)=2*k+6 by omega]
    have hbits := bits k _ small
    rw [terms]
    unfold budget at *
    rw [join,List.length_append,List.length_cons,Nat.succ_mul (n+1)]
    omega

/-- For n ≥ 1 this is 4 n (2 floor(log₂ n) + 11). -/
theorem growth (n : ℕ) (hn : 0 < n) : a n < 4*n*(2*Nat.log 2 n+11) := by
  cases n with
  | zero => omega
  | succ n =>
    let k := Nat.log 2 (n+1)
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    have hb := space (k+1) n (by unfold k; omega)
    rw [advance, Nat.mul_assoc]
    apply ((bounded (terms n)).2).trans_le
    apply Nat.mul_le_mul_left
    change budget (terms n) ≤ (n+1)*(2*k+11)
    rw [show 2*k+11 = 2*(k+1)+7+2 by omega, Nat.mul_add]
    omega


/-- Every interval of length B contains an integer with prescribed last bits. -/
lemma hit_residue (L u B : ℕ) (hu : u < B) :
    ∃ q : ℕ, L ≤ u + B*q ∧ u + B*q < L + B := by
  have h := Nat.mod_add_div L B
  have hl := Nat.mod_lt L (by omega : 0 < B)
  by_cases h₀ : L % B ≤ u
  · exact ⟨L / B, by omega, by omega⟩
  · refine ⟨L / B + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

lemma word_suffix (u q : ℕ) (hu : 0 < u) :
    (bin u).IsInfix (bin (u+2^(Nat.digits 2 u).length*q)) := by
  rw [bin,if_neg hu.ne',bin,if_neg (by omega),← Nat.digits_append_digits (by decide : 0 < 2),
    List.reverse_append]
  exact List.infix_append_right

lemma word_prefix (u k y : ℕ) (hu : 0 < u) (lo : u*2^k ≤ y) (hi : y < u*2^k+2^k) :
    (bin u).IsInfix (bin y) := by
  let r := y-u*2^k
  have hlen : (Nat.digits 2 r).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) r).mpr (by unfold r; omega)
  have e : r + 2 ^ ((Nat.digits 2 r).length + (k-(Nat.digits 2 r).length)) * u = y := by
    rw [Nat.add_sub_of_le hlen,Nat.mul_comm (2^k),Nat.sub_add_cancel lo]
  have hpos := Nat.mul_pos hu (by positivity : 0 < 2^k)
  rw [bin,if_neg hu.ne',bin,if_neg (by omega),← e,
    ← Nat.digits_append_zeroes_append_digits (by decide : 1 < 2) hu,List.reverse_append]
  exact List.infix_append_left

lemma appears {m : ℕ} {L : List ℕ} (h : m ∈ L) :
    (bin m).IsInfix (concatBin L) :=
  List.infix_of_mem_flatten (List.mem_map.mpr ⟨m,List.mem_reverse.mpr h,rfl⟩)

/-- If u has not yet appeared even as a word, the next term is small.
This formalizes the prefix and suffix construction in project note 2387801. -/
theorem missing_bound (u n : ℕ) (hu : 0 < u)
    (miss : ¬ (bin u).IsInfix (concatBin (terms n))) :
    a (n+1) < u * 2^(Nat.digits 2 u).length + 2^(Nat.digits 2 u).length := by
  let k := (Nat.digits 2 u).length
  let B := 2^k
  let x := a n
  let lo := u*B
  have huB : u < B := Nat.lt_base_pow_length_digits (by decide : 1 < 2)
  have hlo : 0 < lo := Nat.mul_pos hu (by omega)
  have make (y q : ℕ) (hy : lo ≤ y) (hy' : y < lo+B)
      (hd : gap (terms n) y = u+B*q) : a (n+1) < lo+B := by
    have hm : y ∉ terms n := fun h => miss ((word_prefix u k y hu hy hy').trans (appears h))
    have hn : ¬ (bin (gap (terms n) y)).IsInfix (concatBin (terms n)) := by
      rw [hd]
      exact fun h => miss ((word_suffix u q hu).trans h)
    rw [advance]
    apply lt_of_le_of_lt _ hy'
    exact Nat.sInf_le (s:={z | 0 < z ∧ z ∉ terms n ∧
      ¬ (bin (gap (terms n) z)).IsInfix (concatBin (terms n))}) ⟨by omega,hm,hn⟩
  by_cases h : x < lo
  · obtain ⟨q,h₁,h₂⟩ := hit_residue (lo-x) u B huB
    apply make (x+(u+B*q)) q (by omega) (by omega)
    change Int.natAbs (((x+(u+B*q):ℕ):ℤ) - (x:ℤ)) = _
    omega
  · have hx : lo+B ≤ x := by
      by_contra! hlt
      exact miss ((word_prefix u k x hu (le_of_not_gt h) hlt).trans (appears (mem_terms le_rfl)))
    obtain ⟨q,h₁,h₂⟩ := hit_residue (x+1-(lo+B)) u B huB
    apply make (x-(u+B*q)) q (by omega) (by omega)
    change Int.natAbs (((x-(u+B*q):ℕ):ℤ) - (x:ℤ)) = _
    omega

lemma earlier (u : ℕ) {i n : ℕ} (h : i ≤ n) (hi : (bin u).IsInfix (concatBin (terms i))) :
    (bin u).IsInfix (concatBin (terms n)) := by
  induction n,h using Nat.le_induction with
  | base => exact hi
  | succ j hj ih =>
    rw [terms,join]
    exact List.infix_append_of_infix_left ih

theorem covers (u n : ℕ) (hu : 0 < u) (hn : 2*u*(u+1) ≤ n+1) :
    (bin u).IsInfix (concatBin (terms n)) := by
  by_contra h
  let B := 2^(Nat.digits 2 u).length
  have hsmall : B ≤ 2*u := by
    unfold B
    rw [Nat.length_digits _ _ (by decide) hu.ne',pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hu.ne')
  have hc : (range (n+2)).card ≤ (range (u*B+B)).card := by
    apply Finset.card_le_card_of_injOn a
    · intro i hi
      have hh := mem_range.mp hi
      apply mem_range.mpr
      cases i with
      | zero =>
        have : 0 < B := by unfold B; positivity
        change 0 < u*B+B
        omega
      | succ i => exact missing_bound u i hu (fun hf => h (earlier u (by omega) hf))
    · exact distinct.injOn
  simp only [card_range] at hc
  have he := Nat.mul_le_mul_right (u+1) hsmall
  rw [Nat.mul_succ B u,Nat.mul_comm B u] at he
  omega

theorem large_gap (n : ℕ) :
    let d := Int.natAbs ((a (n+1) : ℤ) - (a n : ℤ))
    n+1 < 2*d*(d+1) := by
  let d := gap (terms n) (next (terms n))
  have hd : 0 < d := by
    have h := @distinct (n+1) n
    have he : a (n+1) ≠ a n := fun e => (Nat.succ_ne_self n) (h e)
    rw [advance] at he
    unfold a at he
    unfold d gap
    omega
  rw [advance]
  change n+1 < 2*d*(d+1)
  by_contra! h
  exact (bounded (terms n)).1.2.2 (covers d n hd h)

end GreedyBinary

#print axioms GreedyBinary.bounded
#print axioms GreedyBinary.distinct
#print axioms GreedyBinary.positive
#print axioms GreedyBinary.growth

#print axioms GreedyBinary.missing_bound
#print axioms GreedyBinary.covers
#print axioms GreedyBinary.large_gap

