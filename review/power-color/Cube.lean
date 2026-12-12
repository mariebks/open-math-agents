import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PowerColor

open Finset

/-- Count words agreeing with a given word on at least `m` coordinates.
Choose `m` matches and record the word on the complementary coordinates. -/
theorem bad_bound {n d m : ℕ} (hm : m ≤ n) (l : Fin n → Fin d) :
    ((Finset.univ : Finset (Fin n → Fin d)).filter (fun w =>
      m ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => w i = l i)).card)).card ≤
      2 ^ n * d ^ (n - m) := by
  let choices := powersetCard m (univ : Finset (Fin n))
  let words (s : Finset (Fin n)) :=
    (univ : Finset (Fin n → Fin d)).filter (fun w => ∀ i ∈ s, w i = l i)
  have hchoices : choices.card ≤ 2 ^ n := by
    have h : choices ⊆ (univ : Finset (Fin n)).powerset :=
      fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
    simpa only [card_powerset, card_univ, Fintype.card_fin] using card_le_card h
  have hwords : ∀ s ∈ choices, (words s).card ≤ d ^ (n - m) := by
    intro s hs
    have hsize : (sᶜ : Finset (Fin n)).card = n - m := by
      suffices h : (sᶜ : Finset (Fin n)).card + m = n - m + m from
        Nat.add_right_cancel h
      rw [Nat.sub_add_cancel hm, ← (mem_powersetCard.mp hs).2,
        card_compl_add_card, Fintype.card_fin]
    let restrictWord (w : Fin n → Fin d) : ↥(sᶜ : Finset (Fin n)) → Fin d :=
      fun i => w i.val
    have hinj : Set.InjOn restrictWord (words s : Set (Fin n → Fin d)) := by
      intro u hu v hv heq
      funext i
      by_cases hi : i ∈ s
      · exact ((mem_filter.mp hu).2 i hi).trans ((mem_filter.mp hv).2 i hi).symm
      · exact congrFun heq ⟨i, mem_compl.mpr hi⟩
    have hcard := card_le_card_of_injOn (s := words s)
      (t := (univ : Finset (↥(sᶜ : Finset (Fin n)) → Fin d))) restrictWord
      (fun _ _ => mem_univ _) hinj
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      hsize] using hcard
  refine le_trans ?_ ((card_biUnion_le_card_mul choices words _ hwords).trans
    (Nat.mul_le_mul_right _ hchoices))
  apply card_le_card
  intro w hw
  obtain ⟨s, hs, hsize⟩ := exists_subset_card_eq (mem_filter.mp hw).2
  exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hsize⟩,
    mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp (hs hi)).2⟩⟩

end PowerColor

namespace PowerColor

/-- The corner indexed by a bit vector, using one labelled edge per coordinate. -/
def corner {n : ℕ} {V D : Type} (σ : D → V → V) (x : Fin n → V)
    (w : Fin n → D) (b : Fin n → Bool) : Fin n → V :=
  fun i => if b i then σ (w i) (x i) else x i

/-- Changing the base corner is reversible when the edge maps are involutions. -/
def flipEquiv {n : ℕ} {V D : Type} (σ : D → V → V)
    (h : ∀ j, Function.Involutive (σ j)) (b : Fin n → Bool) :
    ((Fin n → V) × (Fin n → D)) ≃ ((Fin n → V) × (Fin n → D)) := by
  let f := fun p : (Fin n → V) × (Fin n → D) => (corner σ p.1 p.2 b, p.2)
  have hf : Function.Involutive f := by
    intro p
    apply Prod.ext
    · funext i
      cases hb : b i <;> simp [f, corner, hb, h (p.2 i) (p.1 i)]
    · rfl
  exact ⟨f, f, hf, hf⟩

@[simp] theorem flipEquiv_apply {n : ℕ} {V D : Type} (σ : D → V → V)
    (h : ∀ j, Function.Involutive (σ j)) (b : Fin n → Bool)
    (p : (Fin n → V) × (Fin n → D)) :
    flipEquiv σ h b p = (corner σ p.1 p.2 b, p.2) := rfl

end PowerColor

namespace PowerColor

variable {d r : ℕ}

/-- Edge labels from the current vertex back to the root, with no backtracking. -/
def ReducedWord : List (Fin d) → Prop
  | [] => True
  | j :: w => w.head? ≠ some j ∧ ReducedWord w

abbrev State (d r : ℕ) := {w : List (Fin d) // w.length ≤ r ∧ ReducedWord w}

noncomputable instance stateFintype : Fintype (State d r) := by
  refine Fintype.ofInjective (fun (s : State d r) (i : Fin r) => s.val[i.val]?) ?_
  intro s t h
  apply Subtype.ext
  apply List.ext_getElem?'
  intro n hn
  exact congrFun h ⟨n, lt_of_lt_of_le hn (max_le s.property.1 t.property.1)⟩

def height (s : State d r) : ℕ := s.val.length

def parentLabel (s : State d r) : Option (Fin d) := s.val.head?

def zeroState : State d r := ⟨[], Nat.zero_le _, trivial⟩

@[simp] theorem height_zeroState : height (zeroState : State d r) = 0 := rfl

@[simp] theorem parentLabel_zeroState : parentLabel (zeroState : State d r) = none := rfl

private def stepWord (r : ℕ) (j : Fin d) (w : List (Fin d)) : List (Fin d) :=
  if w.head? = some j then w.tail else if w.length < r then j :: w else w

private theorem stepWord_pop (j : Fin d) (w : List (Fin d)) :
    stepWord r j (j :: w) = w := by
  simp [stepWord]

private theorem stepWord_valid (j : Fin d) (w : List (Fin d))
    (hw : w.length ≤ r ∧ ReducedWord w) :
    (stepWord r j w).length ≤ r ∧ ReducedWord (stepWord r j w) := by
  unfold stepWord
  split
  · cases w with
    | nil => exact hw
    | cons a t => exact ⟨Nat.le_trans (Nat.le_succ _) hw.1, hw.2.2⟩
  · rename_i hne
    split
    · rename_i hlt
      exact ⟨hlt, hne, hw.2⟩
    · exact hw

/-- At the boundary an absent outward edge is replaced by a fixed point. -/
def toggle (j : Fin d) (s : State d r) : State d r :=
  ⟨stepWord r j s.val, stepWord_valid j s.val s.property⟩

theorem toggle_inv (j : Fin d) : Function.Involutive (toggle (r := r) j) := by
  rintro ⟨w, hw⟩
  apply Subtype.ext
  change stepWord r j (stepWord r j w) = w
  by_cases he : w.head? = some j
  · cases w with
    | nil => cases he
    | cons a t =>
      have ha : a = j := Option.some.inj he
      subst a
      rw [stepWord_pop]
      have hne : t.head? ≠ some j := hw.2.1
      have hlt : t.length < r := hw.1
      rw [stepWord, if_neg hne, if_pos hlt]
  · by_cases hlt : w.length < r
    · have hup : stepWord r j w = j :: w := by rw [stepWord, if_neg he, if_pos hlt]
      rw [hup, stepWord_pop]
    · have hfix : stepWord r j w = w := by rw [stepWord, if_neg he, if_neg hlt]
      rw [hfix, hfix]

theorem height_le (j : Fin d) (s : State d r) : height (toggle j s) ≤ height s + 1 := by
  change (stepWord r j s.val).length ≤ s.val.length + 1
  unfold stepWord
  split
  · rw [List.length_tail]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)
  · split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem height_up (j : Fin d) (s : State d r) (h : height s < r)
    (hne : parentLabel s ≠ some j) : height (toggle j s) = height s + 1 := by
  change (stepWord r j s.val).length = s.val.length + 1
  change s.val.head? ≠ some j at hne
  change s.val.length < r at h
  rw [stepWord, if_neg hne, if_pos h, List.length_cons]

end PowerColor

namespace PowerColor

open Finset

/-- The choice of one exceptional direction per coordinate may depend
arbitrarily on the entire corner. A single labelled box avoids too many
exceptional directions at every one of its corners simultaneously. -/
theorem avoid_all {n d m : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (hm : m ≤ n) (hsize : 2^n * (2^n * d^(n-m)) < d^n)
    (σ : Fin d → V → V) (hσ : ∀ j, Function.Involutive (σ j))
    (l : (Fin n → V) → Fin n → Fin d) :
    ∃ (x : Fin n → V) (w : Fin n → Fin d), ∀ b : Fin n → Bool,
      ((univ : Finset (Fin n)).filter fun i => w i = l (corner σ x w b) i).card < m := by
  classical
  let X := Fin n → V
  let W := Fin n → Fin d
  let bad (x : X) := (univ : Finset W).filter fun w =>
    m ≤ ((univ : Finset (Fin n)).filter fun i => w i = l x i).card
  let marked : Finset (X × W) := (univ : Finset X).biUnion fun x =>
    (bad x).image fun w => (x,w)
  have hmarked : marked.card ≤ Fintype.card X * (2^n * d^(n-m)) := by
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (bad_bound hm (l x)))
  let cover (b : Fin n → Bool) := marked.image (flipEquiv σ hσ b).symm
  let all := (univ : Finset (Fin n → Bool)).biUnion cover
  have hall : all.card < (univ : Finset (X × W)).card := by
    have small : all.card ≤ (univ : Finset (Fin n → Bool)).card *
        (Fintype.card X * (2^n * d^(n-m))) :=
      card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans hmarked)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool,Fintype.card_fin] at small
    rw [card_univ, Fintype.card_prod]
    have hw : Fintype.card W = d^n := by simp [W]
    rw [hw]
    refine small.trans_lt ?_
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hsize Fintype.card_pos
  obtain ⟨⟨x,w⟩,_,hp⟩ := exists_mem_notMem_of_card_lt_card hall
  refine ⟨x,w,fun b => ?_⟩
  by_contra! fail
  apply hp
  refine mem_biUnion.mpr ⟨b,mem_univ _,?_⟩
  apply mem_image.mpr
  refine ⟨flipEquiv σ hσ b (x,w),?_,Equiv.symm_apply_apply _ _⟩
  rw [flipEquiv_apply]
  exact mem_biUnion.mpr ⟨corner σ x w b,mem_univ _,
    mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,fail⟩,rfl⟩⟩

theorem enough_edges (n : ℕ) :
    2^n * (2^n * (2^24)^(n - (n/10+1))) < (2^24 : ℕ)^n ∨ n = 0 := by
  by_cases h : n = 0
  · exact Or.inr h
  left
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (by omega)

end PowerColor

namespace PowerColor

abbrev Vertex (d r : ℕ) := Equiv.Perm (State d r)

variable {d r : ℕ}

def turn (j : Fin d) (x : Vertex d r) : Vertex d r :=
  x.trans ⟨toggle j, toggle j, toggle_inv j, toggle_inv j⟩

theorem turn_apply (j : Fin d) (x : Vertex d r) (z : State d r) :
    turn j x z = toggle j (x z) := rfl

theorem turn_inv (j : Fin d) : Function.Involutive (turn (r := r) j) := by
  intro x
  ext z : 1
  exact toggle_inv j (x z)

theorem turn_ne (hr : 0 < r) (j : Fin d) (x : Vertex d r) : x ≠ turn j x := by
  intro h
  have hz := congrArg (fun y : Vertex d r => height (y (x.symm zeroState))) h
  simp only [turn_apply, Equiv.apply_symm_apply, height_zeroState] at hz
  rw [height_up _ _ hr (by simp), height_zeroState] at hz
  exact Nat.zero_ne_one hz

def near (a x : Vertex d r) : ℕ := height (x (a.symm zeroState))

theorem near_self (x : Vertex d r) : near x x = 0 := by
  simp [near]

theorem near_le (a x : Vertex d r) (j : Fin d) : near a (turn j x) ≤ near a x + 1 :=
  height_le _ _

def parent (hd : 0 < d) (a x : Vertex d r) : Fin d :=
  (parentLabel (x (a.symm zeroState))).getD ⟨0,hd⟩

theorem near_up {hd : 0 < d} {a x : Vertex d r} (j : Fin d)
    (h : near a x < r) (hne : j ≠ parent hd a x) :
    near a (turn j x) = near a x + 1 := by
  apply height_up _ _ h
  intro he
  apply hne
  rw [parent,he]
  rfl

end PowerColor

namespace PowerColor
open Finset

variable {n d r k s : ℕ}

def mismatch {V : Type} [DecidableEq V] (x y : Fin n → V) : ℕ :=
  ((univ : Finset (Fin n)).filter (fun i => x i ≠ y i)).card

noncomputable def step (s : ℕ) (x y : Fin n → Vertex d r) : Prop := by
  classical
  exact mismatch x y ≤ s ∧ ∀ i, x i = y i ∨ ∃ j, y i = turn j (x i)

theorem step_symm (s : ℕ) (x y : Fin n → Vertex d r) (h : step s x y) : step s y x := by
  classical
  constructor
  · refine le_trans (card_le_card ?_) h.1
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm (mem_filter.mp hi).2⟩
  · intro i
    rcases h.2 i with hi|⟨j,hj⟩
    · exact Or.inl hi.symm
    · exact Or.inr ⟨j,by rw [hj,turn_inv j (x i)]⟩

theorem corner_step (x : Fin n → Vertex d r) (w : Fin n → Fin d)
    (b b' : Fin n → Bool) (h : mismatch b b' ≤ s) :
    step s (corner turn x w b) (corner turn x w b') := by
  classical
  constructor
  · refine le_trans (card_le_card ?_) h
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 ?_⟩
    simp [corner,he]
  · intro i
    cases hb : b i <;> cases hb' : b' i
    · exact Or.inl (by simp [corner,hb,hb'])
    · exact Or.inr ⟨w i,by simp [corner,hb,hb']⟩
    · exact Or.inr ⟨w i,by simp [corner,hb,hb',turn_inv (w i) (x i)]⟩
    · exact Or.inl (by simp [corner,hb,hb'])

/-- Select the nearer endpoint, with ties broken in favor of the base. -/
def center (x : Fin n → Vertex d r) (w : Fin n → Fin d)
    (a : Fin n → Vertex d r) : Fin n → Bool :=
  fun i => decide (near (a i) (turn (w i) (x i)) < near (a i) (x i))

theorem center_eq (hd : 0 < d) (x : Fin n → Vertex d r) (w : Fin n → Fin d)
    (a : Fin n → Vertex d r) (b : Fin n → Bool) (i : Fin n)
    (h : near (a i) (corner turn x w b i) < r)
    (hne : w i ≠ parent hd (a i) (corner turn x w b i)) :
    b i = center x w a i := by
  have hu := near_up (w i) h hne
  cases hb : b i
  · simp only [corner,hb,Bool.false_eq_true,if_false] at hu
    simp [center,hu]
  · simp only [corner,hb,if_true,turn_inv (w i) (x i)] at hu
    exact (decide_eq_true (show near (a i) (turn (w i) (x i)) < near (a i) (x i)
      from by omega)).symm

/-- A simultaneous choice of centers with small Hamming error, locally constant at
pairs of identically colored corners up to the specified Hamming distance. -/
theorem center_cover (hn : 0 < n) (c : (Fin n → Vertex (2^24) r) → Fin k)
    (R : (Fin n → Vertex (2^24) r) → (Fin n → Vertex (2^24) r))
    (hR : ∀ x i, near (R x i) (x i) < r)
    (he : ∀ x y, step s x y → c x = c y → R x = R y) :
    ∃ (x : Fin n → Vertex (2^24) r) (w : Fin n → Fin (2^24))
      (f : (Fin n → Bool) → Fin n → Bool),
      (∀ b, mismatch b (f b) ≤ n/10) ∧
      (∀ b b', mismatch b b' ≤ s →
        c (corner turn x w b) = c (corner turn x w b') → f b = f b') := by
  let l := fun x : Fin n → Vertex (2^24) r =>
    fun i => parent (by decide) (R x i) (x i)
  obtain ⟨x,w,hw⟩ := avoid_all (V := Vertex (2^24) r) (m := n/10+1)
    (by omega) ((enough_edges n).resolve_right hn.ne') turn turn_inv l
  let z := corner turn x w
  refine ⟨x, w, fun b => center x w (R (z b)), ?_, ?_⟩
  · intro b
    refine le_trans (card_le_card ?_) (Nat.le_of_lt_succ (hw b))
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hne
    exact (mem_filter.mp hi).2 (center_eq (by decide) x w (R (z b)) b i (hR (z b) i) hne)
  · intro b b' hb hc
    exact congrArg (center x w) (he (z b) (z b') (corner_step x w b b' hb) hc)

end PowerColor

namespace PowerColor

/-- A common representative of each monochromatic component bounds every
natural-valued function increasing by at most one per step from that root. -/
theorem path_roots {X : Type} {k B : ℕ} (step : X → X → Prop)
    (hs : ∀ x y, step x y → step y x) (c : X → Fin k)
    (h : ∀ (m : ℕ) (p : Fin (m + 1) ↪ X),
      (∀ i : Fin m, step (p i.castSucc) (p i.succ)) →
      (∀ i j, c (p i) = c (p j)) → m + 1 ≤ B) :
    ∃ R : X → X,
      (∀ x (f : X → ℕ), f (R x) = 0 →
        (∀ u v, step u v → f v ≤ f u + 1) → f x ≤ B) ∧
      (∀ x y, step x y → c x = c y → R x = R y) := by
  classical
  let edge (u v : X) := step u v ∧ c u = c v
  let walk (z x : X) (m : ℕ) := ∃ p : ℕ → X, p 0 = z ∧ p m = x ∧
    ∀ i, i < m → edge (p i) (p (i + 1))
  let component (x : X) : {P : X → Prop // ∃ z, P z} :=
    ⟨fun z => ∃ m, walk z x m, x, 0, fun _ => x, rfl, rfl,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  let pick (P : {P : X → Prop // ∃ z, P z}) := Classical.choose P.property
  have extend (z x y : X) (e : edge x y) :
      (∃ m, walk z x m) → ∃ m, walk z y m := by
    rintro ⟨m, p, h0, hm, hp⟩
    refine ⟨m + 1, fun t => if t ≤ m then p t else y,
      (if_pos (Nat.zero_le m)).trans h0, if_neg (by omega), ?_⟩
    intro i hi
    simp only [if_pos (show i ≤ m by omega)]
    by_cases him : i < m
    · rw [if_pos (show i + 1 ≤ m by omega)]
      exact hp i him
    · have him' : i = m := by omega
      subst i
      rw [if_neg (show ¬ m + 1 ≤ m by omega), hm]
      exact e
  refine ⟨fun x => pick (component x), ?_, ?_⟩
  · intro x f h0 hf
    have reach : ∃ m, walk (pick (component x)) x m :=
      Classical.choose_spec (component x).property
    obtain ⟨m, hm, hmin⟩ : ∃ m, walk (pick (component x)) x m ∧
        ∀ l, l < m → ¬ walk (pick (component x)) x l :=
      ⟨Nat.find reach, Nat.find_spec reach, fun _ hl => Nat.find_min reach hl⟩
    obtain ⟨p, hp0, hpm, hp⟩ := hm
    -- Skipping a repeated segment would shorten a shortest walk.
    have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ m) : p i ≠ p j := by
      intro heq
      let q (t : ℕ) := if t ≤ i then p t else p (t + (j - i))
      have left (t : ℕ) (ht : t ≤ i) : q t = p t := if_pos ht
      have right (t : ℕ) (ht : i ≤ t) : q t = p (t + (j - i)) := by
        by_cases hti : t ≤ i
        · rw [left t hti, show t + (j - i) = j by omega, show t = i by omega]
          exact heq
        · exact if_neg hti
      apply hmin (m - (j - i)) (by omega)
      refine ⟨q, (left 0 (Nat.zero_le i)).trans hp0, ?_, ?_⟩
      · rw [right (m - (j - i)) (by omega), show m - (j - i) + (j - i) = m by omega]
        exact hpm
      · intro t ht
        by_cases hti : t < i
        · rw [left t (by omega), left (t + 1) (by omega)]
          exact hp t (by omega)
        · rw [right t (by omega), right (t + 1) (by omega),
            show t + 1 + (j - i) = t + (j - i) + 1 by omega]
          exact hp (t + (j - i)) (by omega)
    let path : Fin (m + 1) ↪ X := {
      toFun := fun t => p t.val
      inj' := by
        intro a b hab
        apply Fin.ext
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact (distinct _ _ hlt (Nat.le_of_lt_succ b.isLt) hab).elim
        · exact heq
        · exact (distinct _ _ hgt (Nat.le_of_lt_succ a.isLt) hab.symm).elim
    }
    have bounds (t : ℕ) (ht : t ≤ m) : c (p t) = c (p 0) ∧ f (p t) ≤ t := by
      induction t with
      | zero => exact ⟨rfl, (congrArg f hp0 |>.trans h0).le⟩
      | succ t ih =>
        obtain ⟨hc, hb⟩ := ih (Nat.le_of_succ_le ht)
        obtain ⟨he, hec⟩ := hp t ht
        exact ⟨hec.symm.trans hc, (hf _ _ he).trans (Nat.succ_le_succ hb)⟩
    have hlen := h m path (fun i => (hp i.val i.isLt).1)
      (fun i j => (bounds i.val (Nat.le_of_lt_succ i.isLt)).1.trans
        (bounds j.val (Nat.le_of_lt_succ j.isLt)).1.symm)
    rw [← hpm]
    exact (bounds m le_rfl).2.trans (Nat.le_of_succ_le hlen)
  · intro x y hxy hcol
    apply congrArg pick
    apply Subtype.ext
    funext z
    exact propext ⟨extend z x y ⟨hxy, hcol⟩, extend z y x ⟨hs x y hxy, hcol.symm⟩⟩

end PowerColor

namespace PowerColor

variable {n k B s : ℕ}

/-- Only the finite permutation graph with depth B+1 is needed for cutoff B. -/
theorem finite_transfer (hn : 0 < n)
    (c : (Fin n → Vertex (2^24) (B+1)) → Fin k)
    (h : ∀ (m : ℕ) (p : Fin (m + 1) ↪ (Fin n → Vertex (2^24) (B+1))),
      (∀ i : Fin m, step s (p i.castSucc) (p i.succ)) →
      (∀ i j, c (p i) = c (p j)) → m + 1 ≤ B) :
    ∃ (x : Fin n → Vertex (2^24) (B+1)) (w : Fin n → Fin (2^24))
      (f : (Fin n → Bool) → Fin n → Bool),
      (∀ b, mismatch b (f b) ≤ n/10) ∧
      (∀ b b', mismatch b b' ≤ s →
        c (corner turn x w b) = c (corner turn x w b') → f b = f b') := by
  obtain ⟨R,hR,he⟩ := path_roots (step s) (step_symm s) c h
  refine center_cover hn c R ?_ he
  intro x i
  refine Nat.lt_succ_of_le (hR x (fun u => near (R x i) (u i)) (near_self _) ?_)
  intro u v huv
  rcases huv.2 i with hi | ⟨j,hj⟩
  · rw [hi]
    exact Nat.le_succ _
  · rw [hj]
    exact near_le _ _ _

end PowerColor

namespace PowerColor

/-- The disjoint union over all depths. Every label defines a fixed-point-free
involution, so the degree bound is independent of the path cutoff. -/
abbrev UniverseV := Σ t : ℕ, Vertex (2^24) (t+1)

def move (j : Fin (2^24)) (v : UniverseV) : UniverseV :=
  ⟨v.1,turn j v.2⟩

theorem universe_infinite : Infinite UniverseV := by
  apply Infinite.of_injective (fun t : ℕ =>
    (⟨t,Equiv.refl _⟩ : UniverseV))
  intro i j h
  exact congrArg Sigma.fst h

theorem move_inv (j : Fin (2^24)) : Function.Involutive (move j) := by
  rintro ⟨t,x⟩
  exact congrArg (fun v : Vertex (2^24) (t+1) => (⟨t,v⟩ : UniverseV)) (turn_inv j x)

theorem move_ne (j : Fin (2^24)) (x : UniverseV) : x ≠ move j x := by
  rcases x with ⟨t,x⟩
  intro h
  have hinj : Function.Injective (fun v : Vertex (2^24) (t+1) => (⟨t,v⟩ : UniverseV)) :=
    fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
  exact turn_ne (Nat.succ_pos t) j x (hinj h)

def edge (x y : UniverseV) : Prop := ∃ j, y = move j x

theorem edge_symm (x y : UniverseV) (h : edge x y) : edge y x := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j,(move_inv j x).symm⟩

theorem edge_irrefl (x : UniverseV) : ¬edge x x := by
  rintro ⟨j,h⟩
  exact move_ne _ _ h

theorem degree_bound (x : UniverseV) :
    ∃ S : Finset UniverseV, S.card ≤ 2^24 ∧ ∀ y, edge x y ↔ y ∈ S := by
  classical
  refine ⟨Finset.univ.image (fun j => move j x),Finset.card_image_le.trans (by simp),?_⟩
  intro y
  simp [edge, eq_comm]

variable {n k s B : ℕ}

/-- Any allowable path relation containing all simultaneous single-edge moves in at
most s coordinates satisfies the transfer. This includes Cartesian distance at most s. -/
theorem global_transfer (hn : 0 < n)
    (allowed : (Fin n → UniverseV) → (Fin n → UniverseV) → Prop)
    (hstep : ∀ x y (S : Finset (Fin n)), S.card ≤ s →
      (∀ i, x i = y i ∨ (i ∈ S ∧ edge (x i) (y i))) → allowed x y)
    (c : (Fin n → UniverseV) → Fin k)
    (h : ∀ (m : ℕ) (p : Fin (m + 1) ↪ (Fin n → UniverseV)),
      (∀ i : Fin m, allowed (p i.castSucc) (p i.succ)) →
      (∀ i j, c (p i) = c (p j)) → m + 1 ≤ B) :
    ∃ (x : Fin n → UniverseV) (w : Fin n → Fin (2^24))
      (f : (Fin n → Bool) → Fin n → Bool),
      (∀ b, mismatch b (f b) ≤ n/10) ∧
      (∀ b b', mismatch b b' ≤ s →
        c (corner move x w b) = c (corner move x w b') → f b = f b') := by
  classical
  let liftV : (Fin n → Vertex (2^24) (B+1)) ↪ (Fin n → UniverseV) := {
    toFun := fun x i => ⟨B,x i⟩
    inj' := by
      intro x y hxy
      funext i
      exact eq_of_heq (Sigma.mk.inj (congrFun hxy i)).2
  }
  suffices thin : ∀ (m : ℕ) (p : Fin (m + 1) ↪ (Fin n → Vertex (2^24) (B+1))),
      (∀ i : Fin m, step s (p i.castSucc) (p i.succ)) →
      (∀ i j, c (liftV (p i)) = c (liftV (p j))) → m + 1 ≤ B by
    obtain ⟨x,w,f,hf,he⟩ := finite_transfer (B := B) hn (c ∘ liftV) thin
    refine ⟨liftV x, w, f, hf, ?_⟩
    have comm (b : Fin n → Bool) :
        liftV (corner turn x w b) = corner move (liftV x) w b := by
      funext i
      change (⟨B,corner turn x w b i⟩ : UniverseV) =
        if b i then (⟨B,turn (w i) (x i)⟩ : UniverseV) else ⟨B,x i⟩
      cases hb : b i <;> simp [corner,hb]
    intro b b' hd hc
    apply he b b' hd
    simp only [Function.comp_apply,comm]
    exact hc
  intro m p hp hc
  apply h m (p.trans liftV) _ hc
  intro t
  let X := p t.castSucc
  let Y := p t.succ
  refine hstep (liftV X) (liftV Y) (Finset.univ.filter fun i => X i ≠ Y i)
    (hp t).1 ?_
  intro i
  by_cases he : X i = Y i
  · exact Or.inl (congrArg (fun v : Vertex (2^24) (B+1) => (⟨B,v⟩ : UniverseV)) he)
  · obtain ⟨j,hj⟩ := ((hp t).2 i).resolve_left he
    exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩, j,
      congrArg (fun v : Vertex (2^24) (B+1) => (⟨B,v⟩ : UniverseV)) hj⟩

end PowerColor

namespace PowerColor
open Finset

variable {n : ℕ} {W : Type} [AddCommGroup W]

theorem swap_cost (b : Fin n → Bool) (i j : Fin n) :
    mismatch b (b ∘ Equiv.swap i j) ≤ 2 := by
  have h : ({i,j} : Finset (Fin n)).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le i ({j} : Finset (Fin n))
  refine le_trans (card_le_card ?_) h
  intro t ht
  by_contra hne
  simp only [mem_insert,mem_singleton,not_or] at hne
  exact (mem_filter.mp ht).2 (by simp [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2])

theorem swap_sum (g : Fin n → UniverseV → W) (x : Fin n → UniverseV)
    (w : Fin n → Fin (2^24)) (b : Fin n → Bool) (i j : Fin n)
    (h : g i (move (w i) (x i)) - g i (x i) = g j (move (w j) (x j)) - g j (x j)) :
    (∑ t, g t (corner move x w b t)) =
      ∑ t, g t (corner move x w (b ∘ Equiv.swap i j) t) := by
  let d (t : Fin n) := g t (move (w t) (x t)) - g t (x t)
  have expand (a : Fin n → Bool) :
      (∑ t, g t (corner move x w a t)) =
      (∑ t, g t (x t)) + ∑ t, (if a t then d t else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    cases ha : a t <;> simp [corner,ha,d]
  rw [expand,expand]
  apply congrArg (_ + ·)
  rw [← Equiv.sum_comp (Equiv.swap i j) (fun t => if b t then d t else 0)]
  refine sum_congr rfl ?_
  intro t _
  have hd : d (Equiv.swap i j t) = d t := by
    by_cases hi : t = i
    · subst t
      rw [Equiv.swap_apply_left]
      exact h.symm
    by_cases hj : t = j
    · subst t
      rw [Equiv.swap_apply_right]
      exact h
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [Function.comp_apply,hd]

end PowerColor

namespace PowerColor
open Finset

/-- Pair off coordinates of equal type inside `S`. Swapping opposite bits on each
pair leaves the output unchanged, with at most `Fintype.card W` agreements in `S`. -/
theorem swap_agreements {n : ℕ} {W : Type} [Fintype W] (w : Fin n → W)
    (f : (Fin n → Bool) → Fin n → Bool)
    (h : ∀ b i j, w i = w j → f b = f (b ∘ Equiv.swap i j))
    (S : Finset (Fin n)) (z : Fin n → Bool) :
    ∃ x y : Fin n → Bool, f x = f y ∧
      (∀ k ∉ S, x k = z k ∧ y k = z k) ∧
      (S.filter (fun k => x k = y k)).card ≤ Fintype.card W := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    rcases le_or_gt S.card (Fintype.card W) with hs | hs
    · exact ⟨z, z, rfl, fun _ _ => ⟨rfl, rfl⟩, (card_le_card (filter_subset _ _)).trans hs⟩
    have hc : (univ : Finset W).card < S.card := by simpa only [card_univ] using hs
    obtain ⟨i, hi, j, hj, hij, hw⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (f := w) hc (fun _ _ => mem_univ _)
    let T := (S.erase i).erase j
    have ht : T ⊂ S := Finset.ssubset_of_subset_of_ssubset
      (erase_subset j (S.erase i)) (erase_ssubset hi)
    let z' := fun k => if k = i then false else if k = j then true else z k
    obtain ⟨x, y, he, hout, ha⟩ := ih T ht z'
    have h₁ : x i = false ∧ y i = false := by
      simpa [z'] using hout i (by simp [T])
    have h₂ : x j = true ∧ y j = true := by
      simpa [z', hij.symm] using hout j (by simp [T])
    refine ⟨x, y ∘ Equiv.swap i j, he.trans (h y i j hw), ?_, ?_⟩
    · intro k hk
      have hki : k ≠ i := fun e => hk (e.symm ▸ hi)
      have hkj : k ≠ j := fun e => hk (e.symm ▸ hj)
      simpa [Equiv.swap_apply_of_ne_of_ne hki hkj, z', hki, hkj] using
        hout k (by simp [T, hk])
    · refine le_trans (card_le_card ?_) ha
      intro k hk
      obtain ⟨hks, hxy⟩ := mem_filter.mp hk
      have hki : k ≠ i := by
        intro e
        subst k
        simp [h₁.1, h₂.2] at hxy
      have hkj : k ≠ j := by
        intro e
        subst k
        simp [h₂.1, h₁.2] at hxy
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, hks⟩⟩, ?_⟩
      simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hxy

/-- An approximate identity invariant under swaps of equal types needs many types. -/
theorem many_types {n : ℕ} {W : Type} [Fintype W] (w : Fin n → W)
    (f : (Fin n → Bool) → Fin n → Bool) (hf : ∀ b, mismatch b (f b) ≤ n/10)
    (h : ∀ b i j, w i = w j → f b = f (b ∘ Equiv.swap i j)) :
    n ≤ Fintype.card W + 2 * (n/10) := by
  obtain ⟨x, y, he, _, ha⟩ := swap_agreements w f h univ (fun _ => false)
  have hd : mismatch x y ≤ mismatch x (f x) + mismatch y (f y) := by
    unfold mismatch
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro k hk
    by_cases hx : x k = f x k
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, fun hy =>
        (mem_filter.mp hk).2 (hx.trans ((congrFun he k).trans hy.symm))⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hx⟩))
  have hc : (univ.filter (fun k => x k = y k)).card + mismatch x y = n := by
    calc
      _ = (univ : Finset (Fin n)).card :=
        card_filter_add_card_filter_not (fun k => x k = y k)
      _ = n := by rw [card_univ, Fintype.card_fin]
  have hx := hf x
  have hy := hf y
  omega

end PowerColor

namespace PowerColor
open Finset

variable {n k B : ℕ} {W : Type} [AddCommGroup W]

/-- Even for an infinite target group, the number of colors used bounds the number
of different increments in a box, by inspecting the neighbors of the base. -/
theorem additive_lower (hn : 0 < n)
    (allowed : (Fin n → UniverseV) → (Fin n → UniverseV) → Prop)
    (hstep : ∀ x y (S : Finset (Fin n)), S.card ≤ 2 →
      (∀ i, x i = y i ∨ (i ∈ S ∧ edge (x i) (y i))) → allowed x y)
    (c : (Fin n → UniverseV) → Fin k) (g : Fin n → UniverseV → W)
    (hc : ∀ x y, c x = c y ↔ (∑ t, g t (x t)) = ∑ t, g t (y t))
    (h : ∀ (m : ℕ) (p : Fin (m + 1) ↪ (Fin n → UniverseV)),
      (∀ i : Fin m, allowed (p i.castSucc) (p i.succ)) →
      (∀ i j, c (p i) = c (p j)) → m + 1 ≤ B) :
    n ≤ k + 2 * (n/10) := by
  obtain ⟨x,w,f,hf,he⟩ := global_transfer (s := 2) hn allowed hstep c h
  let y (i : Fin n) := Function.update x i (move (w i) (x i))
  have diff (i : Fin n) :
      (∑ t, g t (y i t)) - (∑ t, g t (x t)) = g i (move (w i) (x i)) - g i (x i) := by
    rw [← sum_sub_distrib,sum_eq_single i]
    · simp [y]
    · intro t _ ht
      simp [y,Function.update_of_ne ht]
    · simp
  suffices hs : ∀ b i j, c (y i) = c (y j) → f b = f (b ∘ Equiv.swap i j) by
    simpa only [Fintype.card_fin] using many_types (fun i => c (y i)) f hf hs
  intro b i j hij
  apply he _ _ (swap_cost b i j)
  apply (hc _ _).mpr
  apply swap_sum
  rw [← diff i, ← diff j, (hc _ _).mp hij]

end PowerColor

#print axioms PowerColor.bad_bound
#print axioms PowerColor.corner
#print axioms PowerColor.flipEquiv
#print axioms PowerColor.flipEquiv_apply
#print axioms PowerColor.stateFintype
#print axioms PowerColor.height_zeroState
#print axioms PowerColor.parentLabel_zeroState
#print axioms PowerColor.toggle_inv
#print axioms PowerColor.height_le
#print axioms PowerColor.height_up
#print axioms PowerColor.avoid_all
#print axioms PowerColor.enough_edges
#print axioms PowerColor.turn_apply
#print axioms PowerColor.turn_inv
#print axioms PowerColor.turn_ne
#print axioms PowerColor.near_self
#print axioms PowerColor.near_le
#print axioms PowerColor.near_up
#print axioms PowerColor.step_symm
#print axioms PowerColor.corner_step
#print axioms PowerColor.center_eq
#print axioms PowerColor.center_cover
#print axioms PowerColor.path_roots
#print axioms PowerColor.finite_transfer
#print axioms PowerColor.universe_infinite
#print axioms PowerColor.move_inv
#print axioms PowerColor.move_ne
#print axioms PowerColor.edge_symm
#print axioms PowerColor.edge_irrefl
#print axioms PowerColor.degree_bound
#print axioms PowerColor.global_transfer
#print axioms PowerColor.swap_cost
#print axioms PowerColor.swap_sum
#print axioms PowerColor.swap_agreements
#print axioms PowerColor.many_types
#print axioms PowerColor.additive_lower
