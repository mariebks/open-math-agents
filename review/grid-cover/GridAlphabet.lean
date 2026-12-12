import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Basic
namespace GridCover

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def gap (x y : ℕ) : ℕ := x - y + (y - x)

@[simp] theorem gap_self (x : ℕ) : gap x x = 0 := by simp [gap]

theorem gap_pos_of_ne {x y : ℕ} (h : x ≠ y) : 0 < gap x y := by unfold gap; omega

/-- A letter describes the unit step from height n to height n+1 on axis i. -/
def Words (w : ι → ℕ → κ) (f : ι → ℕ → κ → ℕ) : Prop :=
  ∀ i n j, f i (n + 1) j = f i n j + if w i n = j then 1 else 0

def cnt (f : ι → ℕ → κ → ℕ) (x : ι → ℕ) (j : κ) : ℕ := ∑ i, f i (x i) j

def Near (x y : ι → ℕ) : Prop := ∀ i, x i ≤ y i + 1 ∧ y i ≤ x i + 1

def Inside (l u x : ι → ℕ) : Prop := ∀ i, l i ≤ x i ∧ x i ≤ u i

end GridCover

-- Box
namespace GridCover

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- In a box with sides of length at most one, every intermediate count vector
is realized. Each axis that can still move supplies just one letter. -/
theorem box_realize {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ} (hw : Words w f)
    {l u : ι → ℕ} (hlu : l ≤ u) (hn : Near l u) (t : κ → ℕ)
    (hl : cnt f l ≤ t) (hu : t ≤ cnt f u) :
    ∃ z, Inside l u z ∧ cnt f z = t := by
  let box : Finset (ι → ℕ) := Fintype.piFinset (fun i => Icc (l i) (u i))
  let S := box.filter (fun x => ∀ j, cnt f x j ≤ t j)
  have memS (x : ι → ℕ) : x ∈ S ↔ Inside l u x ∧ cnt f x ≤ t := by
    simp only [S, box, mem_filter, Fintype.mem_piFinset, mem_Icc, Inside]
    rfl
  have hS : S.Nonempty := ⟨l, (memS l).2 ⟨fun i => ⟨le_rfl, hlu i⟩, hl⟩⟩
  obtain ⟨x, hxs, hmax⟩ := exists_max_image S (fun v => ∑ a, v a) hS
  obtain ⟨hx, hxt⟩ := (memS x).1 hxs
  refine ⟨x, hx, le_antisymm hxt ?_⟩
  intro j
  by_contra hj
  have hj' : cnt f x j < t j := lt_of_not_ge hj
  -- A missing letter must occur on some axis between x and u.
  have hex : ∃ i, f i (x i) j < f i (u i) j := by
    by_contra h
    have hle : cnt f u j ≤ cnt f x j :=
      sum_le_sum fun i _ => le_of_not_gt (fun hi => h ⟨i, hi⟩)
    exact (not_le_of_gt hj') ((hu j).trans hle)
  obtain ⟨i, hi⟩ := hex
  have hxu : x i < u i := lt_of_le_of_ne (hx i).2 fun he =>
    (ne_of_lt hi) (congrArg (fun n => f i n j) he)
  have huix : u i = x i + 1 :=
    le_antisymm ((hn i).2.trans (Nat.add_le_add_right (hx i).1 1)) (Nat.succ_le_of_lt hxu)
  have hwj : w i (x i) = j := by
    by_contra h
    rw [huix, hw i (x i) j, if_neg h, Nat.add_zero] at hi
    exact (lt_irrefl _ hi)
  -- Raise this axis. The new count vector still lies below the target.
  let y : ι → ℕ := fun a => if a = i then x i + 1 else x a
  have hxy (a : ι) : x a ≤ y a := by
    by_cases ha : a = i
    · subst a
      simp [y]
    · simp [y, ha]
  have hy : Inside l u y := by
    intro a
    refine ⟨(hx a).1.trans (hxy a), ?_⟩
    by_cases ha : a = i
    · subst a
      simp [y, huix]
    · simpa [y, ha] using (hx a).2
  have hyt : cnt f y ≤ t := by
    intro k
    let d : ℕ := if j = k then 1 else 0
    have hd : (∑ a : ι, if a = i then d else 0) = d := by
      rw [sum_eq_single_of_mem i (mem_univ i), if_pos rfl]
      exact fun a _ ha => if_neg ha
    calc
      cnt f y k = ∑ a, (f a (x a) k + if a = i then d else 0) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a = i
        · subst a
          simp [y, hw i (x i) k, hwj, d]
        · simp [y, ha]
      _ = cnt f x k + d := by rw [sum_add_distrib, hd, cnt]
      _ ≤ t k := by
        by_cases h : j = k
        · subst k
          simpa [d] using Nat.succ_le_of_lt hj'
        · simpa [d, h] using hxt k
  have hlt : (∑ a, x a) < ∑ a, y a :=
    sum_lt_sum (fun a _ => hxy a) ⟨i, mem_univ i, by simp [y]⟩
  exact (not_le_of_gt hlt) (hmax y ((memS y).2 ⟨hy, hyt⟩))

end GridCover

-- Mesh
namespace GridCover

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ}

def rise (w : ι → ℕ → κ) (f : ι → ℕ → κ → ℕ) (S : ℕ) (i : ι) (z : ℕ) (j : κ) : ℕ :=
  S * f i (z / S) j + if w i (z / S) = j then z % S else 0

def mesh (w : ι → ℕ → κ) (f : ι → ℕ → κ → ℕ) (S : ℕ) (x : ι → ℕ) (j : κ) : ℕ :=
  ∑ i, rise w f S i (x i) j

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem rise_bounds (hw : Words w f) {S : ℕ} (hs : 0 < S) (i : ι) (z : ℕ) (j : κ) :
    S * f i (z / S) j ≤ rise w f S i z j ∧
      rise w f S i z j ≤ S * f i (z / S + 1) j := by
  have hm := Nat.mod_lt z hs
  unfold rise
  rw [hw, Nat.mul_add]
  by_cases h : w i (z / S) = j <;> simp [h]
  omega

theorem div_step {S x y : ℕ} (hs : 0 < S) (hx : x ≤ y) (hy : y ≤ x + 1) :
    x / S = y / S ∨
    (y / S = x / S + 1 ∧ y % S = 0 ∧ x % S + 1 = S) := by
  have a := Nat.mod_add_div x S
  have b := Nat.mod_add_div y S
  have hm := Nat.mod_lt x hs
  have hl : x / S ≤ y / S := Nat.div_le_div_right hx
  rcases hl.eq_or_lt with he | ht
  · exact Or.inl he
  right
  have hc := Nat.mul_le_mul_left S (show x / S + 1 ≤ y / S from ht)
  rw [Nat.mul_succ] at hc
  have eq : y / S = x / S + 1 := by
    by_contra h
    have ht' := Nat.mul_le_mul_left S (show x / S + 1 + 1 ≤ y / S by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at ht'
    omega
  exact ⟨eq, by omega, by omega⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem rise_step (hw : Words w f) {S : ℕ} (hs : 0 < S) (i : ι) {x y : ℕ} (hx : x ≤ y)
    (hy : y ≤ x + 1) (j : κ) :
    rise w f S i x j ≤ rise w f S i y j ∧ rise w f S i y j ≤ rise w f S i x j + 1 := by
  unfold rise
  rcases div_step hs hx hy with h | ⟨h,h0,h1⟩
  · have a := Nat.mod_add_div x S
    have b := Nat.mod_add_div y S
    rw [← h] at b ⊢
    split <;> omega
  · rw [h, h0, hw, Nat.mul_add]
    by_cases hh : w i (x / S) = j <;> simp [hh]
    omega

theorem rise_close (hw : Words w f) {S : ℕ} (hs : 0 < S) {x y : ι → ℕ} (h : Near x y)
    (i : ι) (j : κ) : rise w f S i (x i) j ≤ rise w f S i (y i) j + 1 := by
  rcases le_total (x i) (y i) with hl | hl
  · exact le_trans (rise_step hw hs i hl (h i).2 j).1 (Nat.le_succ _)
  · exact (rise_step hw hs i hl (h i).1 j).2

theorem mesh_close (hw : Words w f) {S : ℕ} (hs : 0 < S) {x y : ι → ℕ} (h : Near x y) (j : κ) :
    mesh w f S x j ≤ mesh w f S y j + Fintype.card ι := by
  have hh := sum_le_sum (s := univ) (fun i _ => rise_close hw hs h i j)
  simpa [sum_add_distrib, mesh] using hh

end GridCover

-- Face
namespace GridCover

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ}

def Tile (S : ℕ) (x z : ι → ℕ) : Prop := ∀ i, x i / S ≤ z i ∧ z i ≤ x i / S + 1

omit [Fintype ι] [DecidableEq ι] in
theorem tile_near {S : ℕ} {x z u : ι → ℕ} (hz : Tile S x z) (hu : Tile S x u) : Near z u := by
  intro i
  have := hz i
  have := hu i
  omega

/-- A common face contains a single point with the prescribed rounded counts. -/
theorem face_point (hw : Words w f) {S : ℕ} (hs : 0 < S) {x y : ι → ℕ} (hn : Near x y)
    (t : κ → ℕ)
    (ht : ∀ j, mesh w f S x j + Fintype.card ι < S * (t j + 1) ∧
      S * t j + Fintype.card ι < mesh w f S x j + S) :
    ∃ z, Tile S x z ∧ Tile S y z ∧ cnt f z = t := by
  let l := fun i => max (x i / S) (y i / S)
  let u := fun i => min (x i / S + 1) (y i / S + 1)
  have hlu : l ≤ u := by
    intro i
    have h := hn i
    dsimp [l, u]
    rcases le_total (x i) (y i) with he | he
    · rcases div_step hs he h.2 with heq | ⟨heq,-⟩ <;> omega
    · rcases div_step hs he h.1 with heq | ⟨heq,-⟩ <;> omega
  have hlun : Near l u := by
    intro i
    have hi : max (x i / S) (y i / S) ≤ min (x i / S + 1) (y i / S + 1) := hlu i
    dsimp [l,u]
    omega
  have hr : Near y x := fun i => ⟨(hn i).2,(hn i).1⟩
  have hlo : cnt f l ≤ t := by
    intro j
    have h : S * cnt f l j ≤ mesh w f S x j + Fintype.card ι := by
      have h' : ∀ i, S * f i (l i) j ≤ rise w f S i (x i) j + 1 := by
        intro i
        by_cases hle : y i / S ≤ x i / S
        · rw [show l i = x i / S from max_eq_left hle]
          exact le_trans (rise_bounds hw hs i (x i) j).1 (Nat.le_succ _)
        · rw [show l i = y i / S from max_eq_right (le_of_not_ge hle)]
          exact le_trans (rise_bounds hw hs i (y i) j).1 (rise_close hw hs hr i j)
      unfold cnt mesh
      rw [mul_sum]
      simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => h' i)
    apply le_of_not_gt
    intro he
    exact (not_lt_of_ge (Nat.mul_le_mul_left S (show t j + 1 ≤ cnt f l j from he)))
      (lt_of_le_of_lt h (ht j).1)
  have hhi : t ≤ cnt f u := by
    intro j
    have h : mesh w f S x j ≤ S * cnt f u j + Fintype.card ι := by
      have h' : ∀ i, rise w f S i (x i) j ≤ S * f i (u i) j + 1 := by
        intro i
        by_cases hle : x i / S + 1 ≤ y i / S + 1
        · rw [show u i = x i / S + 1 from min_eq_left hle]
          exact le_trans (rise_bounds hw hs i (x i) j).2 (Nat.le_succ _)
        · rw [show u i = y i / S + 1 from min_eq_right (le_of_not_ge hle)]
          exact le_trans (rise_close hw hs hn i j) (Nat.add_le_add_right (rise_bounds hw hs i (y i) j).2 _)
      unfold cnt mesh
      rw [mul_sum]
      simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => h' i)
    apply le_of_not_gt
    intro he
    have hm := Nat.mul_le_mul_left S (show cnt f u j + 1 ≤ t j from he)
    rw [Nat.mul_succ] at hm
    have := (ht j).2
    omega
  obtain ⟨z,hz,he⟩ := box_realize hw hlu hlun t hlo hhi
  refine ⟨z,?_,?_,he⟩ <;> intro i <;> specialize hz i <;> dsimp [l,u] at hz <;> omega

end GridCover

-- Round
namespace GridCover

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The closed radius-`k` neighborhoods of the offsets are disjoint. -/
theorem round_gap (k m n : ℕ) (h : m < n) :
    (m + 1) * (2 * k + 2) + k + k < (n + 1) * (2 * k + 2) := by
  have ht := Nat.mul_le_mul_right (2 * k + 2)
    (show m + 1 + 1 ≤ n + 1 from Nat.succ_le_succ h)
  rw [Nat.add_mul, Nat.one_mul] at ht
  omega

/-- A safe residue lies strictly inside a cell of the shifted grid. -/
theorem round_cell (x S a k : ℕ) (hS : 0 < S) (ha : k < a ∧ a + k < S)
    (hsafe : x % S + k < a ∨ a + k < x % S) :
    ∃ t : ℕ, x + k < S * t + a ∧ S * t + a + k < x + S := by
  have hx := Nat.mod_add_div x S
  have hm := Nat.mod_lt x hS
  rcases hsafe with h | h
  · refine ⟨x / S, ?_⟩
    omega
  · refine ⟨x / S + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

/-- Crossing a cell boundary from an interior point takes more than `k` steps. -/
theorem round_order {x y S a k u v : ℕ}
    (hx : S * u + a + k < x + S) (hy : y + k < S * v + a)
    (hxy : x ≤ y + k) : u ≤ v := by
  apply Nat.le_of_not_gt
  intro h
  have hm := Nat.mul_le_mul_left S (show v + 1 ≤ u from h)
  rw [Nat.mul_succ] at hm
  omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- Choose a grid shift as a color. Each coordinate excludes at most one shift,
so some shift works in all coordinates simultaneously. -/
theorem round_colors (h : Fintype.card κ < Fintype.card ι) (k : ℕ) :
    ∃ (S : ℕ) (_ : 0 < S) (c : (κ → ℕ) → ι) (r : (κ → ℕ) → κ → ℕ),
      (∀ x j, x j + k < S * (r x j + 1) ∧ S * r x j + k < x j + S) ∧
      ∀ x y, c x = c y → (∀ j, x j ≤ y j + k ∧ y j ≤ x j + k) → r x = r y := by
  let e := Fintype.equivFin ι
  let S := (Fintype.card ι + 1) * (2 * k + 2)
  let a := fun i : ι => ((e i).val + 1) * (2 * k + 2)
  have hS : 0 < S := Nat.mul_pos (Nat.succ_pos (Fintype.card ι)) (Nat.succ_pos (2 * k + 1))
  have ha (i : ι) : k < a i ∧ a i + k < S := by
    have hlo : 1 * (2 * k + 2) ≤ a i :=
      Nat.mul_le_mul_right (2 * k + 2) (Nat.succ_pos (e i).val)
    rw [Nat.one_mul] at hlo
    have hhi : a i + k + k < S := round_gap k _ _ (e i).isLt
    omega
  have color (x : κ → ℕ) : ∃ i, ∀ j, x j % S + k < a i ∨ a i + k < x j % S := by
    apply Classical.byContradiction
    intro hbad
    have bad (i : ι) : ∃ j, ¬ (x j % S + k < a i ∨ a i + k < x j % S) := by
      apply Classical.byContradiction
      intro hn
      exact hbad ⟨i, fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩⟩
    let b := fun i => Classical.choose (bad i)
    have hb (i : ι) : ¬ (x (b i) % S + k < a i ∨ a i + k < x (b i) % S) :=
      Classical.choose_spec (bad i)
    have disj (i l : ι) (hil : (e i).val < (e l).val) : b i ≠ b l := by
      intro he
      have hi := hb i
      rw [he] at hi
      have hu : x (b l) % S ≤ a i + k := Nat.le_of_not_gt fun ht => hi (Or.inr ht)
      have hv : a l ≤ x (b l) % S + k := Nat.le_of_not_gt fun ht => hb l (Or.inl ht)
      have hgap : a i + k + k < a l := round_gap k _ _ hil
      omega
    apply Fintype.not_injective_of_card_lt b h
    intro i l he
    apply e.injective
    apply Fin.ext
    exact Nat.le_antisymm (Nat.le_of_not_gt fun hl => disj l i hl he.symm)
      (Nat.le_of_not_gt fun hi => disj i l hi he)
  let c := fun x => Classical.choose (color x)
  have cell (x : κ → ℕ) (j : κ) :=
    round_cell (x j) S (a (c x)) k hS (ha (c x)) (Classical.choose_spec (color x) j)
  let r := fun x j => Classical.choose (cell x j)
  have hr (x : κ → ℕ) (j : κ) :
      x j + k < S * r x j + a (c x) ∧ S * r x j + a (c x) + k < x j + S :=
    Classical.choose_spec (cell x j)
  refine ⟨S, hS, c, r, ?_, ?_⟩
  · intro x j
    have hcell := hr x j
    have hoff := ha (c x)
    rw [Nat.mul_succ]
    omega
  · intro x y he hxy
    funext j
    have hx := hr x j
    rw [he] at hx
    exact Nat.le_antisymm (round_order hx.2 (hr y j).1 (hxy j).1)
      (round_order (hr y j).2 hx.1 (hxy j).2)

end GridCover

-- Swap
open Finset

namespace GridCover

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] in
/-- Each increasing coordinate has a decreasing partner carrying the same letter. -/
theorem swap_opposite {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ} (hw : Words w f)
    {x y : ι → ℕ} (hn : Near x y) (he : cnt f x = cnt f y)
    {i : ι} (hi : x i < y i) :
    ∃ j, y j < x j ∧ w j (y j) = w i (x i) := by
  let a := w i (x i)
  have hi' : y i = x i + 1 := le_antisymm (hn i).2 hi
  have hinc : f i (x i) a < f i (y i) a := by
    rw [hi', hw i (x i) a, if_pos (show w i (x i) = a from rfl)]
    exact Nat.lt_succ_self _
  obtain ⟨j, hj⟩ : ∃ j, f j (y j) a < f j (x j) a := by
    by_contra h
    have hlt : cnt f x a < cnt f y a := by
      unfold cnt
      refine sum_lt_sum ?_ ⟨i, mem_univ i, hinc⟩
      intro k _
      exact le_of_not_gt (fun hk => h ⟨k, hk⟩)
    exact (ne_of_lt hlt) (congrFun he a)
  rcases lt_trichotomy (y j) (x j) with h | h | h
  · refine ⟨j, h, ?_⟩
    have hj' : x j = y j + 1 := le_antisymm (hn j).1 h
    change w j (y j) = a
    by_contra hne
    rw [hj', hw j (y j) a, if_neg hne, add_zero] at hj
    exact (lt_irrefl _) hj
  · rw [h] at hj
    exact ((lt_irrefl _) hj).elim
  · have hj' : y j = x j + 1 := le_antisymm (hn j).2 h
    rw [hj', hw j (x j) a] at hj
    exact ((not_lt_of_ge (Nat.le_add_right _ _)) hj).elim

omit [Fintype κ] in
/-- Correct two disagreeing coordinates while staying in the same count fiber. -/
theorem swap_step {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ} (hw : Words w f)
    {x y : ι → ℕ} (hn : Near x y) (he : cnt f x = cnt f y)
    {i : ι} (hi : x i < y i) :
    ∃ z : ι → ℕ, cnt f x = cnt f z ∧ (∑ k, gap (x k) (z k)) ≤ 2 ∧
      Near z y ∧ (∑ k, gap (z k) (y k)) < ∑ k, gap (x k) (y k) := by
  obtain ⟨j, hj, hletter⟩ := swap_opposite hw hn he hi
  have hji : j ≠ i := by
    intro h
    subst j
    exact (not_lt_of_ge hi.le) hj
  have hi' : y i = x i + 1 := le_antisymm (hn i).2 hi
  have hj' : x j = y j + 1 := le_antisymm (hn j).1 hj
  let z := fun k => if k = i ∨ k = j then y k else x k
  have hzi : z i = y i := by simp [z]
  have hzj : z j = y j := by simp [z]
  have hjmem : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
  have hsum (g : ι → ℕ) :
      (∑ k, g k) = g i + g j + ∑ k ∈ (univ.erase i).erase j, g k := by
    rw [add_assoc, add_sum_erase _ _ hjmem, add_sum_erase _ _ (mem_univ i)]
  have hrest (k : ι) (hk : k ∈ (univ.erase i).erase j) : z k = x k := by
    obtain ⟨hkj, hki⟩ := mem_erase.mp hk
    simp [z, hkj, (mem_erase.mp hki).1]
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · funext a
    unfold cnt
    rw [hsum (fun k => f k (x k) a), hsum (fun k => f k (z k) a)]
    refine congrArg₂ Nat.add ?_ (sum_congr rfl ?_)
    · rw [hzi, hzj, hi', hj', hw i (x i) a, hw j (y j) a, hletter]
      omega
    · intro k hk
      rw [hrest k hk]
  · rw [hsum (fun k => gap (x k) (z k))]
    have hzero : (∑ k ∈ (univ.erase i).erase j, gap (x k) (z k)) = 0 := by
      refine sum_eq_zero (fun k hk => ?_)
      rw [hrest k hk, gap_self]
    rw [hzero, hzi, hzj, hi', hj']
    unfold gap
    omega
  · intro k
    by_cases h : k = i ∨ k = j
    · simp [z, h]
    · simpa only [z, if_neg h] using hn k
  · refine sum_lt_sum ?_ ⟨i, mem_univ i, ?_⟩
    · intro k _
      by_cases h : k = i ∨ k = j <;> simp [z, h]
    · rw [hzi, gap_self]
      exact gap_pos_of_ne hi.ne

omit [Fintype κ] in
/-- On a unit box, any invariant of count-preserving two-coordinate moves is
constant on each count fiber. -/
theorem swap_connected {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ} (hw : Words w f)
    (p : (ι → ℕ) → ℕ)
    (hp : ∀ x y, cnt f x = cnt f y → (∑ i, gap (x i) (y i)) ≤ 2 → p x = p y)
    {x y : ι → ℕ} (hn : Near x y) (he : cnt f x = cnt f y) : p x = p y := by
  suffices h : ∀ (d : ℕ) (t : ι → ℕ), Near t y → cnt f t = cnt f y →
      (∑ i, gap (t i) (y i)) < d → p t = p y by
    exact h _ x hn he (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero =>
    intro t _ _ hd
    exact (Nat.not_lt_zero _ hd).elim
  | succ d ih =>
    intro t ht hc hd
    by_cases h : ∃ i, t i < y i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨z, hz, hdist, hnear, hlt⟩ := swap_step hw ht hc hi
      exact (hp t z hz hdist).trans
        (ih z hnear (hz.symm.trans hc) (lt_of_lt_of_le hlt (Nat.le_of_lt_succ hd)))
    · have hty : t = y := by
        funext i
        refine le_antisymm ?_ (le_of_not_gt (fun hi => h ⟨i, hi⟩))
        by_contra hgt
        have hrev : Near y t := fun k => ⟨(ht k).2, (ht k).1⟩
        obtain ⟨j, hj, _⟩ := swap_opposite hw hrev hc.symm (lt_of_not_ge hgt)
        exact h ⟨j, hj⟩
      exact congrArg p hty

end GridCover

-- Degree
namespace GridCover

open Finset Function

variable {ι : Type} [DecidableEq ι]

def inc (x : ι → ℕ) (i : ι) : ι → ℕ := update x i (x i + 1)

def diff (i : ι) (f : (ι → ℕ) → ZMod 2) (x : ι → ℕ) : ZMod 2 :=
  f (inc x i) - f x

/-- Coboundary in the coordinate directions of a cube, over the two-element field. -/
def bd (f : Finset ι → (ι → ℕ) → ZMod 2) (s : Finset ι) (x : ι → ℕ) : ZMod 2 :=
  ∑ i ∈ s, diff i (f (s.erase i)) x

theorem bd_twice (f : Finset ι → (ι → ℕ) → ZMod 2) (s : Finset ι) (x : ι → ℕ) :
    bd (bd f) s x = 0 := by
  let B (p : ι × ι) : ZMod 2 :=
    if p.2 ≠ p.1 then diff p.1 (diff p.2 (f ((s.erase p.1).erase p.2))) x else 0
  have eq : bd (bd f) s x = ∑ p ∈ s ×ˢ s, B p := by
    rw [sum_product]
    unfold bd
    refine sum_congr rfl fun i _ => ?_
    change (∑ j ∈ s.erase i, diff j (f ((s.erase i).erase j)) (inc x i)) -
      (∑ j ∈ s.erase i, diff j (f ((s.erase i).erase j)) x) = _
    rw [← sum_sub_distrib]
    have he : s.erase i = s.filter (fun j => j ≠ i) := by ext; simp [and_comm]
    conv_lhs => arg 1; rw [he]
    rw [sum_filter]
    rfl
  rw [eq]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    by_cases h : i = j
    · subst j; simp [B]
    have hi : inc (inc x i) j = inc (inc x j) i := by
      unfold inc
      rw [update_of_ne (Ne.symm h), update_of_ne h, update_comm h]
    have hb : B (i,j) = B (j,i) := by
      simp only [B, if_pos h, if_pos (Ne.symm h), diff, hi, erase_right_comm (s := s) (a := i) (b := j)]
      ring
    change B (i,j) + B (j,i) = _
    rw [hb, ← two_mul]
    have ht : (2 : ZMod 2) = 0 := by decide
    rw [ht, zero_mul]
  · rintro ⟨i,j⟩ _ hn he
    have h : j = i := congrArg Prod.fst he
    subst j
    simp [B] at hn
  · rintro ⟨i,j⟩ h
    exact mem_product.mpr (mem_product.mp h).symm

/-- Evaluate the successive first differences along all orders of the available axes. -/
def deg (g : ι → (ι → ℕ) → ZMod 2) :
    List ι → Finset ι → (ι → ℕ) → ZMod 2
  | [], _, _ => 1
  | a :: l, s, x => ∑ i ∈ s, diff i (g a) x * deg g l (s.erase i) (inc x i)

theorem deg_exact (g : ι → (ι → ℕ) → ZMod 2) (a : ι) (l : List ι) :
    deg g (a :: l) = bd (fun s x => g a x * deg g l s x) := by
  suffices aux : ∀ (k : List ι), ∀ b,
      (∀ s x, bd (deg g k) s x = 0) →
      deg g (b :: k) = bd (fun s x => g b x * deg g k s x) by
    induction l generalizing a with
    | nil => exact aux [] a (by intro s x; simp [bd, diff, deg])
    | cons b l ih => exact aux (b :: l) a (by intro s x; rw [ih b, bd_twice])
  intro k a hc
  funext s x
  rw [deg]
  have hz : g a x * bd (deg g k) s x = 0 := by rw [hc, mul_zero]
  conv_lhs => rw [← add_zero (∑ i ∈ s, diff i (g a) x * deg g k (s.erase i) (inc x i)), ← hz]
  unfold bd
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold diff
  ring

end GridCover

-- Integral
namespace GridCover

open Function Finset

variable {ι : Type} [DecidableEq ι]

def lineSum (N : ℕ) (j : ι) (f : (ι → ℕ) → ZMod 2) (x : ι → ℕ) : ZMod 2 :=
  ∑ n ∈ range N, f (update x j n)

def total (N : ℕ) : List ι → ((ι → ℕ) → ZMod 2) → (ι → ℕ) → ZMod 2
  | [], f, x => f x
  | i :: l, f, x => total N l (lineSum N i f) x

theorem line_diff (N : ℕ) (i : ι) (f : (ι → ℕ) → ZMod 2) :
    lineSum N i (diff i f) = fun x => f (update x i N) - f (update x i 0) := by
  funext x
  simpa only [lineSum, diff, inc, update_self, update_idem] using
    sum_range_sub (fun n => f (update x i n)) N

theorem line_other (N : ℕ) {i j : ι} (h : j ≠ i) (f : (ι → ℕ) → ZMod 2) :
    lineSum N j (diff i f) = diff i (lineSum N j f) := by
  funext x
  unfold lineSum diff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold inc
  rw [update_of_ne h.symm, update_comm h]

theorem total_zero (N : ℕ) (l : List ι) (x : ι → ℕ) : total N l (fun _ => 0) x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hz : lineSum N a (fun _ => 0) = fun _ => 0 := by funext y; simp [lineSum]
    rw [total, hz, ih]

theorem total_sum (N : ℕ) (l : List ι) (s : Finset ι)
    (F : ι → (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    total N l (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, total N l (F i) x := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    have he : lineSum N a (fun y => ∑ i ∈ s, F i y) =
        fun y => ∑ i ∈ s, lineSum N a (F i) y := by
      funext y
      exact sum_comm
    simp only [total, he]
    exact ih _

theorem total_diff_zero (N : ℕ) (l : List ι) {i : ι} (hi : i ∈ l)
    (f : (ι → ℕ) → ZMod 2) (hf : ∀ y, y i = 0 ∨ y i = N → f y = 0)
    (x : ι → ℕ) : total N l (diff i f) x = 0 := by
  induction l generalizing f with
  | nil => simp at hi
  | cons a l ih =>
    rw [total]
    by_cases h : a = i
    · subst a
      rw [line_diff]
      have he : (fun y => f (update y i N) - f (update y i 0)) = fun _ => 0 := by
        funext y
        rw [hf _ (Or.inr (update_self _ _ _)), hf _ (Or.inl (update_self _ _ _)), sub_zero]
      rw [he, total_zero]
    · rw [line_other N h]
      apply ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      intro y hy
      exact sum_eq_zero fun n _ => hf _ (by rw [update_of_ne (Ne.symm h)]; exact hy)

/-- A constant coordinate on all reachable vertices makes every path term vanish. -/
theorem deg_vanish (g : ι → (ι → ℕ) → ZMod 2) (l : List ι) (s : Finset ι)
    (x : ι → ℕ) {a : ι} (ha : a ∈ l) (b : ZMod 2)
    (hc : ∀ y : ι → ℕ, (∀ i, x i ≤ y i ∧ y i ≤ x i + if i ∈ s then 1 else 0) →
      g a y = b) : deg g l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at ha
  | cons u l ih =>
    rw [deg]
    refine sum_eq_zero fun i hi => ?_
    have hstep (y : ι → ℕ)
        (hy : ∀ j, inc x i j ≤ y j ∧ y j ≤ inc x i j + if j ∈ s.erase i then 1 else 0) :
        ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0 := by
      intro j
      specialize hy j
      by_cases he : j = i
      · subst j
        simp [inc, hi] at hy ⊢
        omega
      · simpa [inc, he] using hy
    rcases List.mem_cons.mp ha with rfl | ha'
    · have h0 := hc x (fun _ => ⟨le_rfl, Nat.le_add_right _ _⟩)
      have h1 := hc (inc x i) (hstep _ (fun _ => ⟨le_rfl, Nat.le_add_right _ _⟩))
      rw [diff, h0, h1, sub_self, zero_mul]
    · rw [ih _ _ ha' (fun y hy => hc y (hstep y hy)), mul_zero]

theorem total_update (N : ℕ) (l : List ι) {a : ι} (ha : a ∉ l)
    (f : (ι → ℕ) → ZMod 2) (x : ι → ℕ) :
    total N l (fun y => f (update y a N)) x = total N l f (update x a N) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    have h : b ≠ a := fun h => ha (List.mem_cons.mpr (Or.inl h.symm))
    have he : lineSum N b (fun y => f (update y a N)) =
        fun y => lineSum N b f (update y a N) := by
      funext y
      exact sum_congr rfl fun n _ => congrArg f (update_comm h _ _ _)
    rw [total, total, he, ih (fun e => ha (List.mem_cons_of_mem _ e))]


theorem degree_one (N : ℕ) (g : ι → (ι → ℕ) → ZMod 2)
    (h0 : ∀ i y, y i = 0 → g i y = 0)
    (h1 : ∀ i y, N ≤ y i → g i y = 1)
    (l : List ι) (hl : l.Nodup) (x : ι → ℕ) :
    total N l (deg g l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.nodup_cons.mp hl
    rw [deg_exact]
    unfold bd
    rw [total_sum, sum_eq_single_of_mem a (by simp)]
    · have he : (a :: l).toFinset.erase a = l.toFinset := by simp [ha]
      rw [he, total, line_diff]
      have hface : (fun y => g a (update y a N) * deg g l l.toFinset (update y a N) -
          g a (update y a 0) * deg g l l.toFinset (update y a 0)) =
          fun y => deg g l l.toFinset (update y a N) := by
        funext y
        rw [h1 _ _ (by simp), h0 _ _ (by simp), one_mul, zero_mul, sub_zero]
      rw [hface, total_update N l ha, ih hl']
    · intro i hi hne
      have hil : i ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp hi)).resolve_left hne
      apply total_diff_zero _ _ (List.mem_cons_of_mem _ hil)
      intro y hy
      suffices hh : deg g l ((a :: l).toFinset.erase i) y = 0 by simp only [hh, mul_zero]
      refine deg_vanish g _ _ _ hil (g i y) ?_
      intro z hz
      have hzi : z i = y i := by specialize hz i; simp at hz; omega
      rcases hy with hy | hy
      · rw [h0 i z (hzi.trans hy), h0 i y hy]
      · rw [h1 i z (by omega), h1 i y (by omega)]

end GridCover

-- Hex
namespace GridCover

open Function Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A cubical Hex lemma with labels for monochromatic components. -/
theorem hex {α : Type} (c : (ι → ℕ) → ι) (p : (ι → ℕ) → α) (D : ℕ)
    (hp : ∀ x y, Near x y → c x = c y → p x = p y)
    (hb : ∀ x y, c x = c y → p x = p y → ∀ i, x i ≤ y i + D) : False := by
  classical
  let high (x : ι → ℕ) := ∀ y, c y = c x → p y = p x → 0 < y (c x)
  let g : ι → (ι → ℕ) → ZMod 2 := fun i z =>
    if D + 2 ≤ z i ∨ ∃ y, c y = i ∧ high y ∧ (∀ j, y j ≤ z j ∧ z j ≤ y j + 1)
    then 1 else 0
  have h0 : ∀ i y, y i = 0 → g i y = 0 := by
    intro i z hz
    apply if_neg
    rintro (h | ⟨y,rfl,hy,h⟩)
    · omega
    · have := hy y rfl rfl
      have := (h (c y)).1
      omega
  have h1 : ∀ i y, D + 2 ≤ y i → g i y = 1 := by
    intro i z hz
    exact if_pos (Or.inl hz)
  let l : List ι := (univ : Finset ι).toList
  have hd := degree_one (D + 2) g h0 h1 l (nodup_toList _) (fun _ => 0)
  have hz : deg g l l.toFinset = fun _ => 0 := by
    funext x
    have hl : c x ∈ l := by simp [l]
    refine deg_vanish g _ _ _ hl (if high x then 1 else 0) ?_
    intro z hz
    have hzx : ∀ j, x j ≤ z j ∧ z j ≤ x j + 1 := by simpa [l] using hz
    by_cases hx : high x
    · exact (if_pos (Or.inr ⟨x,rfl,hx,hzx⟩) : g (c x) z = 1).trans (if_pos hx).symm
    rw [if_neg hx]
    apply if_neg
    intro h
    apply hx
    intro u hu hpu
    rcases h with h | ⟨y,hy,hyh,hyz⟩
    · have := hb x u hu.symm hpu.symm (c x)
      have := (hzx (c x)).2
      omega
    · have hn : Near y x := by
        intro j
        have := hyz j
        have := hzx j
        omega
      have hpy := hp y x hn hy
      exact hy ▸ hyh u (hu.trans hy.symm) (hpu.trans hpy.symm)
  rw [hz, total_zero] at hd
  exact zero_ne_one hd

end GridCover

-- Alphabet
namespace GridCover

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {w : ι → ℕ → κ} {f : ι → ℕ → κ → ℕ}

theorem tile_bound {S D x y z u : ℕ} (hs : 0 < S)
    (hz : x / S ≤ z) (hu : u ≤ y / S + 1) (h : z ≤ u + D) :
    x ≤ y + S * (D + 2) := by
  have a := Nat.mod_add_div x S
  have b := Nat.mod_add_div y S
  have hm := Nat.mod_lt x hs
  have hl := Nat.mul_le_mul_left S (show x / S + 1 ≤ y / S + (D + 2) by omega)
  rw [Nat.mul_succ, Nat.mul_add S (y / S)] at hl
  omega

/-- Sharp obstruction. Even an arbitrary function of the letter totals cannot
give bounded components for monochromatic steps of length at most two if there
are fewer letters than axes. The words may differ and need not be periodic. -/
theorem alphabet_bound (hw : Words w f) (p : (ι → ℕ) → ℕ) (D : ℕ)
    (hp : ∀ x y, cnt f x = cnt f y → (∑ i, gap (x i) (y i)) ≤ 2 → p x = p y)
    (hb : ∀ x y, cnt f x = cnt f y → p x = p y → ∀ i, x i ≤ y i + D) :
    Fintype.card ι ≤ Fintype.card κ := by
  by_contra h
  obtain ⟨S,hs,c,r,hcell,hr⟩ :=
    round_colors (lt_of_not_ge h) (Fintype.card ι)
  let v := mesh w f S
  have hpick (x : ι → ℕ) : ∃ z, Tile S x z ∧ cnt f z = r (v x) := by
    obtain ⟨z,hz,_,he⟩ := face_point hw hs
      (show Near x x from fun _ => ⟨Nat.le_succ _,Nat.le_succ _⟩) _ (hcell (v x))
    exact ⟨z,hz,he⟩
  choose z hz he using hpick
  refine hex (fun x => c (v x)) (fun x => (cnt f (z x),p (z x))) (S * (D + 2)) ?_ ?_
  · intro x y hn hc
    have hn' : Near y x := fun i => ⟨(hn i).2,(hn i).1⟩
    have hxy := hr (v x) (v y) hc
      (fun j => ⟨mesh_close hw hs hn j,mesh_close hw hs hn' j⟩)
    obtain ⟨u,hux,huy,heu⟩ := face_point hw hs hn _ (hcell (v x))
    have eqx := (he x).trans heu.symm
    have eqy := (he y).trans (hxy.symm.trans heu.symm)
    exact Prod.ext (eqx.trans eqy.symm)
      ((swap_connected hw p hp (tile_near (hz x) hux) eqx).trans
        (swap_connected hw p hp (tile_near (hz y) huy) eqy).symm)
  · intro x y _ heq i
    exact tile_bound hs (hz x i).1 (hz y i).2
      (hb (z x) (z y) (congrArg Prod.fst heq) (congrArg Prod.snd heq) i)

end GridCover

-- Group
namespace GridCover

open Finset

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G] [DecidableEq G]

def freq (w : ι → ℕ → G) (i : ι) (n : ℕ) (j : G) : ℕ :=
  ∑ t ∈ range n, if w i t = j then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G] in
theorem freq_words (w : ι → ℕ → G) : Words w (freq w) := by
  intro i n j
  exact sum_range_succ _ _

def letters (f : ι → ℕ → G) (i : ι) (n : ℕ) := f i (n+1) - f i n

theorem freq_sum (f : ι → ℕ → G) (i : ι) (n : ℕ) :
    ∑ j, freq (letters f) i n j • j = f i n - f i 0 := by
  induction n with
  | zero => simp [freq]
  | succ n ih =>
    have h := freq_words (letters f) i n
    simp_rw [h, add_nsmul]
    rw [sum_add_distrib, ih]
    have h1 : (∑ j : G, (if letters f i n = j then 1 else 0 : ℕ) • j) = letters f i n := by
      rw [sum_eq_single_of_mem (letters f i n) (mem_univ _)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
    rw [h1, letters, add_comm, sub_add_sub_cancel]

theorem count_sum (f : ι → ℕ → G) (x : ι → ℕ) :
    ∑ j, cnt (freq (letters f)) x j • j = (∑ i, f i (x i)) - ∑ i, f i 0 := by
  unfold cnt
  simp_rw [← sum_nsmul_assoc]
  rw [sum_comm]
  simp_rw [freq_sum, sum_sub_distrib]

/-- Any isometric grid slice of a bounded-piece coloring on which the color
factors through a sum in a finite abelian group has at most |G| axes. -/
theorem slice_bound {k D lam : ℕ} (hs : 3 ≤ lam)
    {A : Type} (col : (Fin k → ℤ) → A) (piece : (Fin k → ℤ) → ℕ)
    (hc : ∀ x y, col x = col y →
      (piece x = piece y → (∑ i, (x i - y i).natAbs) ≤ D) ∧
      (piece x ≠ piece y → lam ≤ ∑ i, (x i - y i).natAbs))
    (e : (ι → ℕ) → Fin k → ℤ)
    (iso : ∀ x y, (∑ i, (e x i - e y i).natAbs) = ∑ i, gap (x i) (y i))
    (f : ι → ℕ → G)
    (hcol : ∀ x y, (∑ i, f i (x i)) = (∑ i, f i (y i)) → col (e x) = col (e y)) :
    Fintype.card ι ≤ Fintype.card G := by
  have hg (x y : ι → ℕ) (he : cnt (freq (letters f)) x = cnt (freq (letters f)) y) :
      col (e x) = col (e y) := by
    apply hcol
    have h := count_sum f x
    rw [he, count_sum] at h
    exact (sub_left_inj.mp h).symm
  refine alphabet_bound (freq_words (letters f)) (fun x => piece (e x)) D ?_ ?_
  · intro x y he hd
    by_contra h
    have hl := (hc _ _ (hg x y he)).2 h
    rw [iso] at hl
    omega
  · intro x y he hp i
    have hl := (hc _ _ (hg x y he)).1 hp
    rw [iso] at hl
    have h := le_trans (single_le_sum (f := fun j => gap (x j) (y j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) hl
    unfold gap at h
    omega


/-- The separated-piece hypothesis is exactly the one in the original problem.
Here we assume the coloring on the nonnegative orthant is computed from
independent summands and a final, unrestricted, decoding map. -/
theorem additive_bound {k D lam : ℕ} (hs : 3 ≤ lam)
    {A : Type} (col : (Fin k → ℤ) → A) (piece : (Fin k → ℤ) → ℕ)
    (hc : ∀ x y, col x = col y →
      (piece x = piece y → (∑ i, (x i - y i).natAbs) ≤ D) ∧
      (piece x ≠ piece y → lam ≤ ∑ i, (x i - y i).natAbs))
    (f : Fin k → ℕ → G) (decode : G → A)
    (hcol : ∀ x : Fin k → ℕ, col (fun i => (x i : ℤ)) = decode (∑ i, f i (x i))) :
    k ≤ Fintype.card G := by
  have iso (x y : Fin k → ℕ) :
      (∑ i, ((x i : ℤ) - (y i : ℤ)).natAbs) = ∑ i, gap (x i) (y i) := by
    refine sum_congr rfl fun i _ => ?_
    unfold gap
    omega
  have h := slice_bound hs col piece hc (fun x i => (x i : ℤ)) iso f
    (fun x y he => by rw [hcol x, hcol y, he])
  simpa using h

end GridCover

#print axioms GridCover.gap_self
#print axioms GridCover.gap_pos_of_ne
#print axioms GridCover.Words
#print axioms GridCover.cnt
#print axioms GridCover.Near
#print axioms GridCover.Inside
#print axioms GridCover.box_realize
#print axioms GridCover.rise_bounds
#print axioms GridCover.div_step
#print axioms GridCover.rise_step
#print axioms GridCover.rise_close
#print axioms GridCover.mesh_close
#print axioms GridCover.tile_near
#print axioms GridCover.face_point
#print axioms GridCover.round_gap
#print axioms GridCover.round_cell
#print axioms GridCover.round_order
#print axioms GridCover.round_colors
#print axioms GridCover.swap_opposite
#print axioms GridCover.swap_step
#print axioms GridCover.swap_connected
#print axioms GridCover.bd_twice
#print axioms GridCover.deg_exact
#print axioms GridCover.degree_one
#print axioms GridCover.line_diff
#print axioms GridCover.line_other
#print axioms GridCover.total_zero
#print axioms GridCover.total_sum
#print axioms GridCover.total_diff_zero
#print axioms GridCover.deg_vanish
#print axioms GridCover.total_update
#print axioms GridCover.hex
#print axioms GridCover.tile_bound
#print axioms GridCover.alphabet_bound
#print axioms GridCover.additive_bound
#print axioms GridCover.freq_words
#print axioms GridCover.freq_sum
#print axioms GridCover.count_sum
#print axioms GridCover.slice_bound
