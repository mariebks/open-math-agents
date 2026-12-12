/-
Affine subspaces of the binary orthogonal group, in all dimensions
MathOverflow 319337, asked by DavitS
https://mathoverflow.net/questions/319337

Proof and Lean formalization for @mariebks with Codex, December 2026.
A prior construction of the lower bound by @ckpxgfnksd-max appears in
https://github.com/lefttosolve2/open-math-agents/issues/243863
The all-dimensions upper bound is proved below by a two-case dimension induction.
The final statements are BinaryOrthogonal.main and BinaryOrthogonal.largest_size.
Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Module

/-! A common pair of vectors for a linear family of deviations from the identity. -/
namespace BinaryOrthogonal

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

variable {n : ℕ} {L : Submodule F (Mat n)} {A B : Mat n} {u v : V n}

/-- Expanded form of the assertion that every `1 + A` is an isometry. -/
def Good (L : Submodule F (Mat n)) : Prop :=
  ∀ A ∈ L, ∀ x y : V n, (A *ᵥ x) ⬝ᵥ y + x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ (A *ᵥ y)

lemma dot_eq (x y : V n) (h : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x = y := by
  funext i
  simpa only [dotProduct_single_one] using h (Pi.single i 1)

lemma dot_zero (x : V n) (h : ∀ z, x ⬝ᵥ z = 0) : x = 0 :=
  dot_eq _ _ fun z => (h z).trans (zero_dotProduct z).symm

lemma add_zero_eq {a b : F} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (ZModModule.add_self b).symm)

lemma Good.iso (h : Good L) (ha : A ∈ L) (x : V n) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
  rw [← h A ha x x, dotProduct_comm x, ZModModule.add_self]

lemma Good.orth (h : Good L) (ha : A ∈ L) (hx : A *ᵥ v = 0) (y : V n) :
    v ⬝ᵥ (A *ᵥ y) = 0 := by
  simpa only [hx, zero_dotProduct, zero_add] using h A ha v y

lemma Good.isometry (h : Good L) (ha : A ∈ L) (x y : V n) :
    (x + A *ᵥ x) ⬝ᵥ (y + A *ᵥ y) = x ⬝ᵥ y := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, add_assoc, ← add_assoc (x ⬝ᵥ (A *ᵥ y)),
    add_comm (x ⬝ᵥ (A *ᵥ y)), h A ha, ZModModule.add_self, add_zero]

lemma Good.inj (h : Good L) (ha : A ∈ L) :
    Function.Injective (fun x => x + A *ᵥ x) := by
  intro x z hx
  apply dot_eq
  intro y
  exact (h.isometry ha x y).symm.trans
    ((congrArg (fun w => w ⬝ᵥ (y + A *ᵥ y)) hx).trans (h.isometry ha z y))

lemma Good.kill (h : Good L) (ha : A ∈ L) (hx : ∀ y, v ⬝ᵥ (A *ᵥ y) = 0) :
    A *ᵥ v = 0 := by
  apply dot_zero
  intro z
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective (h.inj ha) z
  have hh := h A ha v y
  rw [hx, add_zero] at hh
  rw [dotProduct_add, hh, ZModModule.add_self]

/-- Polarize in the matrix variable. -/
lemma Good.cross (h : Good L) (ha : A ∈ L) (hb : B ∈ L) (x y : V n) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ (A *ᵥ y) := by
  have hh := h (A+B) (L.add_mem ha hb) x y
  simp only [add_mulVec, add_dotProduct, dotProduct_add] at hh
  rw [add_add_add_comm, h A ha, h B hb] at hh
  apply add_zero_eq
  apply add_left_cancel (a := (A *ᵥ x) ⬝ᵥ (A *ᵥ y) + (B *ᵥ x) ⬝ᵥ (B *ᵥ y))
  rw [add_zero]
  exact Eq.trans (by ac_rfl) hh.symm

lemma Good.stable (h : Good L) (ha : A ∈ L) (hb : B ∈ L) (hv : B *ᵥ v = 0) :
    B *ᵥ (A *ᵥ v) = 0 := by
  apply h.kill hb
  intro y
  rw [h.cross ha hb, hv, zero_dotProduct]

def evaluate (v : V n) : Mat n →ₗ[F] V n where
  toFun A := A *ᵥ v
  map_add' A B := add_mulVec A B v
  map_smul' a A := smul_mulVec a A v

def E (L : Submodule F (Mat n)) (v : V n) : Submodule F (V n) :=
  LinearMap.range ((evaluate v).domRestrict L)

def K (L : Submodule F (Mat n)) (v : V n) : Submodule F (Mat n) :=
  (LinearMap.ker ((evaluate v).domRestrict L)).map L.subtype

lemma mem_E : u ∈ E L v ↔ ∃ A ∈ L, A *ᵥ v = u := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

lemma mem_K : A ∈ K L v ↔ A ∈ L ∧ A *ᵥ v = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, ha⟩
  · rintro ⟨ha, hx⟩
    exact ⟨⟨A, ha⟩, hx, rfl⟩

lemma K_le : K L v ≤ L := fun _ ha => (mem_K.mp ha).1

lemma Good.kernel (h : Good L) (v : V n) : Good (K L v) :=
  fun a ha => h a (K_le ha)

lemma rank_eval (L : Submodule F (Mat n)) (v : V n) :
    finrank F (E L v) + finrank F (K L v) = finrank F L := by
  unfold K E
  rw [Submodule.finrank_map_subtype_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

lemma Good.ker_le (h : Good L) (ha : A ∈ L) (v : V n) : K L v ≤ K L (A *ᵥ v) := by
  intro B hb
  obtain ⟨hb, hv⟩ := mem_K.mp hb
  exact mem_K.mpr ⟨hb, h.stable ha hb hv⟩

/-- Image vectors of the family. -/
def Hit (L : Submodule F (Mat n)) (u : V n) : Prop := ∃ A ∈ L, ∃ v, A *ᵥ v = u

lemma exists_hit (hl : L ≠ ⊥) : ∃ u, Hit L u ∧ u ≠ 0 := by
  by_contra hn
  apply hl
  apply eq_bot_iff.mpr
  intro A ha
  change A = 0
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [zero_mulVec]
  exact Classical.byContradiction fun hne => hn ⟨_, ⟨A, ha, x, rfl⟩, hne⟩

lemma Good.square (h : Good L) (alt : ∀ A ∈ L, ∀ v, (A *ᵥ v) ⬝ᵥ v = 0)
    (ha : A ∈ L) (x : V n) : A *ᵥ (A *ᵥ x) = 0 := by
  apply h.kill ha
  intro y
  have hh := alt A ha (x + y)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, alt A ha, alt A ha y,
    zero_add, add_zero, dotProduct_comm (A *ᵥ y) x] at hh
  exact (h A ha x y).symm.trans hh

/-- Either some image pairs with its preimage, or there is a common nonzero
image vector annihilated by the entire family. Both yield the same pair property. -/
theorem Good.pair (h : Good L) (hl : L ≠ ⊥) :
    ∃ u v, Hit L u ∧ u ⬝ᵥ v ≠ 0 ∧ K L v ≤ K L u := by
  classical
  by_cases he : ∃ A ∈ L, ∃ v, (A *ᵥ v) ⬝ᵥ v ≠ 0
  · obtain ⟨A, ha, v, hv⟩ := he
    exact ⟨_, v, ⟨A, ha, v, rfl⟩, hv, h.ker_le ha v⟩
  have alt : ∀ A ∈ L, ∀ v, (A *ᵥ v) ⬝ᵥ v = 0 := by
    intro A ha v
    exact Classical.byContradiction fun hn => he ⟨A, ha, v, hn⟩
  let s := Finset.univ.filter (fun u : V n => Hit L u ∧ u ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨u, hu⟩ := exists_hit hl
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨u, hu, huMax⟩ := s.exists_max_image (fun u => finrank F (K L u)) hs
  obtain ⟨huHit, huNe⟩ := (Finset.mem_filter.mp hu).2
  have hex : ∃ v, u ⬝ᵥ v ≠ 0 := by
    by_contra hn
    exact huNe (dot_zero u fun v => Classical.byContradiction fun hv => hn ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := hex
  refine ⟨u, v, huHit, hv, ?_⟩
  intro B hb
  have hb' : B ∈ L := K_le hb
  refine mem_K.mpr ⟨hb', ?_⟩
  by_contra hbu
  have hlt : K L u < K L (B *ᵥ u) := by
    refine lt_of_le_not_ge (h.ker_le hb' u) ?_
    intro hle
    exact hbu (mem_K.mp (hle (mem_K.mpr ⟨hb', h.square alt hb' u⟩))).2
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    (huMax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨B, hb', u, rfl⟩, hbu⟩))

end BinaryOrthogonal

/-! Dimension estimates from subspaces annihilated by all matrices in the family. -/
namespace BinaryOrthogonal

variable {n : ℕ} {L : Submodule F (Mat n)} {D P : Submodule F (V n)} {u v : V n}

def Kills (L : Submodule F (Mat n)) (D : Submodule F (V n)) : Prop :=
  ∀ A ∈ L, ∀ x ∈ D, A *ᵥ x = 0

def Regular (D : Submodule F (V n)) : Prop :=
  ∀ x ∈ D, (∀ y ∈ D, x ⬝ᵥ y = 0) → x = 0

def enlarge (D : Submodule F (V n)) (v : V n) : Submodule F (V n) :=
  D ⊔ Submodule.span F {v}

lemma mem_enlarge : u ∈ enlarge D v ↔ ∃ z ∈ D, ∃ a : F, z + a • v = u := by
  constructor
  · intro hu
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨z, hz, a, rfl⟩
  · rintro ⟨z, hz, a, rfl⟩
    exact Submodule.mem_sup.mpr ⟨z, hz, _, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, rfl⟩

lemma le_enlarge (D : Submodule F (V n)) (v : V n) : D ≤ enlarge D v := le_sup_left

lemma self_enlarge (D : Submodule F (V n)) (v : V n) : v ∈ enlarge D v :=
  mem_enlarge.mpr ⟨0, D.zero_mem, 1, by rw [zero_add, one_smul]⟩

lemma rank_enlarge (hv : v ∉ D) : finrank F (enlarge D v) = finrank F D + 1 :=
  Submodule.finrank_sup_span_singleton hv

lemma dim_V : finrank F (V n) = n := by
  change finrank F (Fin n → F) = n
  rw [Module.finrank_pi, Fintype.card_fin]

lemma dim_le (D : Submodule F (V n)) : finrank F D ≤ n :=
  D.finrank_le.trans_eq dim_V

lemma Kills.restrict (hd : Kills L D) (v : V n) : Kills (K L v) D :=
  fun A ha => hd A (K_le ha)

lemma Kills.extend (hd : Kills L D) (hv : ∀ A ∈ L, A *ᵥ v = 0) :
    Kills L (BinaryOrthogonal.enlarge D v) := by
  intro A ha x hx
  obtain ⟨z, hz, a, rfl⟩ := mem_enlarge.mp hx
  rw [mulVec_add, mulVec_smul, hd A ha z hz, hv A ha, smul_zero, zero_add]

lemma Kills.sup (hd : Kills L D) (hp : Kills L P) : Kills L (D ⊔ P) := by
  intro A ha x hx
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add, hd A ha z hz, hp A ha y hy, zero_add]

lemma Kills.at_eval (hd : Kills L D) (v : V n) : Kills (K L v) (enlarge D v) :=
  (hd.restrict v).extend fun _ ha => (mem_K.mp ha).2

lemma Kills.full (hd : Kills L D) (hsize : finrank F D = n) : L = ⊥ := by
  have ht : D = ⊤ := Submodule.eq_top_of_finrank_eq (hsize.trans dim_V.symm)
  apply eq_bot_iff.mpr
  intro A ha
  change A = 0
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [zero_mulVec]
  exact hd A ha x (by rw [ht]; exact Submodule.mem_top)

lemma Good.hit_orth (h : Good L) (hd : Kills L D) (hu : Hit L u) (z : V n) (hz : z ∈ D) :
    u ⬝ᵥ z = 0 := by
  obtain ⟨A, ha, x, rfl⟩ := hu
  rw [dotProduct_comm, h.orth ha (hd A ha z hz)]

lemma Good.eval_orth (h : Good L) (hd : Kills L D) (hu : u ∈ E L v) (z : V n) (hz : z ∈ D) :
    u ⬝ᵥ z = 0 := by
  obtain ⟨A, ha, rfl⟩ := mem_E.mp hu
  exact h.hit_orth hd ⟨A, ha, v, rfl⟩ z hz

/-- The image under evaluation embeds in the annihilator of D. -/
lemma Good.rank_E (h : Good L) (hd : Kills L D) (v : V n) :
    finrank F D + finrank F (E L v) ≤ n := by
  let f : ↥(E L v) →ₗ[F] Dual F (V n) :=
    (dotProductBilin F F).domRestrict (E L v)
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact dot_eq _ _ fun z => DFunLike.congr_fun he z
  have hr : LinearMap.range f ≤ D.dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h.eval_orth hd x.property)
  have hle := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hinj] at hle
  exact (Nat.add_le_add_left hle _).trans_eq
    ((Subspace.finrank_add_finrank_dualAnnihilator_eq D).trans dim_V)

lemma Good.kills_E (h : Good L) (v : V n) : Kills (K L v) (E L v) := by
  intro B hb x hx
  obtain ⟨A, ha, rfl⟩ := mem_E.mp hx
  exact (mem_K.mp (h.ker_le ha v hb)).2

/-- Preliminary triangular bound, with no nondegeneracy assumption on D. -/
theorem preliminary (t : ℕ) (h : Good L) (hd : Kills L D) (ht : finrank F D + t = n) :
    2 * finrank F L ≤ t * (t+1) := by
  induction t generalizing L D with
  | zero =>
    rw [hd.full ht, finrank_bot]
  | succ t ih =>
    have hex : ∃ v, v ∉ D := by
      by_contra hn
      have htop : D = ⊤ := top_unique fun v _ => Classical.byContradiction fun hv => hn ⟨v, hv⟩
      rw [htop, finrank_top, dim_V] at ht
      omega
    obtain ⟨v, hv⟩ := hex
    have hker := ih (h.kernel v) (hd.at_eval v) (by rw [rank_enlarge hv]; omega)
    have he : finrank F (E L v) ≤ t + 1 := by have := h.rank_E hd v; omega
    rw [← rank_eval L v]
    nlinarith

lemma Good.hit_iso (h : Good L) (hu : Hit L u) : u ⬝ᵥ u = 0 := by
  obtain ⟨A, ha, x, rfl⟩ := hu
  exact h.iso ha x

/-- Adjoining a nonzero isotropic vector perpendicular to D, followed by a
vector that pairs nontrivially with it, restores nondegeneracy. -/
lemma pair_enlarge (hr : Regular D) (ho : ∀ z ∈ D, u ⬝ᵥ z = 0)
    (hi : u ⬝ᵥ u = 0) (hp : u ⬝ᵥ v ≠ 0) :
    Regular (enlarge (enlarge D u) v) ∧
    finrank F (enlarge (enlarge D u) v) = finrank F D + 2 := by
  have hu : u ∉ D := by
    intro hm
    exact hp (by rw [hr u hm ho, zero_dotProduct])
  have hu' : ∀ w ∈ enlarge D u, u ⬝ᵥ w = 0 := by
    intro w hw
    obtain ⟨z, hz, a, rfl⟩ := mem_enlarge.mp hw
    rw [dotProduct_add, dotProduct_smul, hi, smul_zero, ho z hz, zero_add]
  have hv : v ∉ enlarge D u := fun hmem => hp (hu' v hmem)
  refine ⟨?_, by rw [rank_enlarge hv, rank_enlarge hu]⟩
  intro x hx hx'
  obtain ⟨w, hw, b, rfl⟩ := mem_enlarge.mp hx
  have hb := hx' u (le_enlarge _ _ (self_enlarge D u))
  rw [dotProduct_comm, dotProduct_add, hu' w hw, zero_add, dotProduct_smul, smul_eq_mul] at hb
  have hb0 := (mul_eq_zero.mp hb).resolve_right hp
  rw [hb0, zero_smul, add_zero] at hx' ⊢
  obtain ⟨z, hz, a, rfl⟩ := mem_enlarge.mp hw
  have hz0 : z = 0 := by
    apply hr z hz
    intro y hy
    have he := hx' y (le_enlarge _ _ (le_enlarge _ _ hy))
    rwa [add_dotProduct, smul_dotProduct, ho y hy, smul_zero, add_zero] at he
  rw [hz0, zero_add] at hx' ⊢
  have ha := hx' v (self_enlarge _ _)
  rw [smul_dotProduct, smul_eq_mul] at ha
  rw [(mul_eq_zero.mp ha).resolve_right hp, zero_smul]

lemma Good.big_rank (h : Good L) (hd : Kills L D) (hr : Regular D) (hv : v ∉ D) :
    finrank F (enlarge (D ⊔ E L v) v) = finrank F D + finrank F (E L v) + 1 := by
  have hinter : D ⊓ E L v = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hr x hx.1 (h.eval_orth hd hx.2)
  have hnot : v ∉ D ⊔ E L v := by
    intro hmem
    obtain ⟨z, hz, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨A, ha, rfl⟩ := mem_E.mp hw
    have hvz : v = z := by
      apply h.inj ha
      change v + A *ᵥ v = z + A *ᵥ z
      calc
        _ = z + A *ᵥ v + A *ᵥ v := congrArg (· + A *ᵥ v) heq.symm
        _ = z + A *ᵥ z := by rw [add_assoc, ZModModule.add_self, hd A ha z hz]
    exact hv (hvz.symm ▸ hz)
  have hdims := Submodule.finrank_sup_add_finrank_inf_eq D (E L v)
  rw [hinter, finrank_bot, add_zero] at hdims
  rw [rank_enlarge hnot, hdims]

lemma numerical {d k t m : ℕ} (hlarge : m + 1 < d)
    (ht : t + d + 1 = 2 * (m + 1)) (hk : 2 * k ≤ t * (t+1)) :
    2 * (d + k) ≤ (m+1) * (m+1+1) := by
  have hp : t + 1 ≤ m := by omega
  nlinarith [Nat.mul_le_mul_right m hp, Nat.mul_le_mul_right t (show t ≤ m by omega)]

/-- The sharp bound when a common annihilated nondegenerate subspace has
codimension twice m. The large evaluation case uses the preliminary bound. -/
theorem sharp (m : ℕ) (h : Good L) (hd : Kills L D) (hr : Regular D)
    (ht : finrank F D + 2 * m = n) : 2 * finrank F L ≤ m * (m + 1) := by
  induction m generalizing L D with
  | zero =>
    rw [hd.full (by omega), finrank_bot]
  | succ m ih =>
    by_cases hl : L = ⊥
    · rw [hl, finrank_bot, mul_zero]
      exact Nat.zero_le _
    obtain ⟨u, v, hu, hp, hle⟩ := h.pair hl
    rw [← rank_eval L v]
    by_cases he : finrank F (E L v) ≤ m + 1
    · obtain ⟨hr', ht'⟩ := pair_enlarge hr (h.hit_orth hd hu) (h.hit_iso hu) hp
      have hk : Kills (K L v) (enlarge (enlarge D u) v) :=
        ((hd.restrict v).extend (fun _ ha => (mem_K.mp (hle ha)).2)).extend
          (fun _ ha => (mem_K.mp ha).2)
      have hk' := ih (h.kernel v) hk hr' (by omega)
      nlinarith
    · have hv : v ∉ D := fun hv => hp (h.hit_orth hd hu _ hv)
      let P := enlarge (D ⊔ E L v) v
      have hk : Kills (K L v) P :=
        ((hd.restrict v).sup (h.kills_E v)).extend (fun _ ha => (mem_K.mp ha).2)
      have hpdim : finrank F P = finrank F D + finrank F (E L v) + 1 := h.big_rank hd hr hv
      have hpl := dim_le P
      have hb := preliminary (n - finrank F P) (h.kernel v) hk (by omega)
      exact numerical (by omega) (by omega) hb

end BinaryOrthogonal

/-! Reduction to a family based at the identity, including odd ambient dimension. -/
namespace BinaryOrthogonal

variable {n : ℕ} {L : Submodule F (Mat n)}

/-- The dot product with the constant vector one is the self-pairing over 𝔽₂. -/
lemma ones_dot (x : V n) : (1 : V n) ⬝ᵥ x = x ⬝ᵥ x := by
  have hs : ∀ a : F, a * a = a := by decide
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.one_apply, one_mul, hs]

lemma ones_odd (hn : n % 2 = 1) : (1 : V n) ⬝ᵥ (1 : V n) ≠ 0 := by
  have hd : (1 : V n) ⬝ᵥ (1 : V n) = (n : F) := by
    simp [dotProduct]
  rw [hd]
  intro h
  have hv := congrArg (ZMod.val (n := 2)) h
  rw [ZMod.val_natCast, hn, ZMod.val_zero] at hv
  contradiction

lemma Good.bound (h : Good L) : 2 * finrank F L ≤ (n/2) * (n/2 + 1) := by
  have hb : Kills L (⊥ : Submodule F (V n)) := by
    intro A _ x hx
    change x = 0 at hx
    rw [hx, mulVec_zero]
  by_cases he : n % 2 = 0
  · exact sharp (n/2) h hb (fun _ hx _ => hx) (by rw [finrank_bot]; omega)
  have hn : n % 2 = 1 := by omega
  have hone := ones_odd hn
  have hmem : (1 : V n) ∉ (⊥ : Submodule F (V n)) := by
    intro hz
    change (1 : V n) = 0 at hz
    exact hone (by rw [hz, zero_dotProduct])
  have hkill : ∀ A ∈ L, A *ᵥ (1 : V n) = 0 := by
    intro A ha
    apply h.kill ha
    intro y
    rw [ones_dot, h.iso ha y]
  apply sharp (n/2) h (hb.extend hkill)
  · intro x hx hx'
    obtain ⟨z, hz, a, rfl⟩ := mem_enlarge.mp hx
    change z = 0 at hz
    have ha := hx' 1 (self_enlarge _ _)
    rw [hz, zero_add, smul_dotProduct, smul_eq_mul] at ha
    rw [hz, (mul_eq_zero.mp ha).resolve_right hone, zero_smul, zero_add]
  · rw [rank_enlarge hmem, finrank_bot]
    omega

lemma isometry_of_mul (M : Mat n) (hm : M.transpose * M = 1) (x y : V n) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hm, one_mulVec]

lemma good_of_mul (h : ∀ A ∈ L, (1 + A).transpose * (1 + A) = 1) : Good L := by
  intro A ha x y
  have hh := isometry_of_mul _ (h A ha) x y
  rw [add_mulVec, add_mulVec, one_mulVec, one_mulVec,
    add_dotProduct, dotProduct_add, dotProduct_add, add_assoc,
    ← add_assoc (x ⬝ᵥ (A *ᵥ y)), add_comm (x ⬝ᵥ (A *ᵥ y))] at hh
  exact add_zero_eq (add_left_cancel (hh.trans (add_zero _).symm))

/-- Left multiplying the original affine space by the transpose of a member
makes it pass through the identity and preserves direction dimension. -/
theorem upper (W : AffineSubspace F (Mat n)) (hne : (W : Set (Mat n)).Nonempty)
    (hw : ∀ A ∈ W, A * A.transpose = 1) :
    finrank F W.direction ≤ (n/2) * (n/2 + 1) / 2 := by
  obtain ⟨P, hp⟩ := hne
  have hp1 := hw P hp
  have hp2 : P.transpose * P = 1 := mul_eq_one_comm.mp hp1
  let f : W.direction →ₗ[F] Mat n := (LinearMap.mulLeft F P.transpose).domRestrict W.direction
  have hi : Function.Injective f := by
    intro x y he
    change P.transpose * (x : Mat n) = P.transpose * (y : Mat n) at he
    apply Subtype.ext
    have hh := congrArg (fun M => P * M) he
    simpa only [← mul_assoc, hp1, one_mul] using hh
  have hgood : Good (LinearMap.range f) := by
    apply good_of_mul
    rintro _ ⟨X, rfl⟩
    have hq : (X : Mat n) + P ∈ W := AffineSubspace.vadd_mem_of_mem_direction X.property hp
    have hq2 : ((X : Mat n) + P).transpose * ((X : Mat n) + P) = 1 :=
      mul_eq_one_comm.mp (hw _ hq)
    have he : 1 + f X = P.transpose * ((X : Mat n) + P) := by
      rw [mul_add, hp2, add_comm]
      rfl
    rw [he, transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc P, hp1, one_mul, hq2]
  have hd := hgood.bound
  rw [LinearMap.finrank_range_of_inj hi] at hd
  omega

end BinaryOrthogonal

/-! A family parametrized by the independent entries of a symmetric matrix. -/
namespace BinaryOrthogonal

variable {n m : ℕ}

abbrev Data (m : ℕ) := Sym2 (Fin m) → F

def symmetric : Data m →ₗ[F] Mat m where
  toFun x := Matrix.of fun i j => x (Sym2.mk i j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma symmetric_transpose (x : Data m) : (symmetric x).transpose = symmetric x := by
  ext i j
  exact congrArg x Sym2.eq_swap

lemma data_rank : finrank F (Data m) = m * (m + 1) / 2 := by
  change finrank F (Sym2 (Fin m) → F) = _
  rw [Module.finrank_pi, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm]

def evenIx (i : Fin (n/2)) : Fin n := ⟨2*i.val, by omega⟩
def oddIx (i : Fin (n/2)) : Fin n := ⟨2*i.val + 1, by omega⟩

lemma even_ne_odd (i j : Fin (n/2)) : evenIx i ≠ oddIx j := by
  intro h
  have he := congrArg Fin.val h
  change 2*i.val = 2*j.val + 1 at he
  omega

lemma even_inj : Function.Injective (@evenIx n) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2*i.val = 2*j.val at he
  omega

lemma odd_inj : Function.Injective (@oddIx n) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2*i.val + 1 = 2*j.val + 1 at he
  omega

/-- Column i is the sum of the two standard basis vectors in pair i. -/
def pairs (n : ℕ) : Matrix (Fin n) (Fin (n/2)) F :=
  Matrix.of fun r i => (Pi.single (evenIx i) 1 + Pi.single (oddIx i) 1 : V n) r

lemma even_row (i : Fin (n/2)) : pairs n (evenIx i) = Pi.single i 1 := by
  funext j
  change (Pi.single (evenIx j) 1 + Pi.single (oddIx j) 1 : V n) (evenIx i) = _
  rw [Pi.add_apply, Pi.single_eq_of_ne (even_ne_odd i j), add_zero]
  by_cases he : i = j
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (even_inj.ne he), Pi.single_eq_of_ne (Ne.symm he)]

lemma gram_zero (n : ℕ) : (pairs n).transpose * pairs n = 0 := by
  ext i j
  change (Pi.single (evenIx i) 1 + Pi.single (oddIx i) 1 : V n) ⬝ᵥ
    (Pi.single (evenIx j) 1 + Pi.single (oddIx j) 1 : V n) = 0
  rw [add_dotProduct, single_one_dotProduct, single_one_dotProduct, Pi.add_apply, Pi.add_apply,
    Pi.single_eq_of_ne (even_ne_odd i j), Pi.single_eq_of_ne (even_ne_odd j i).symm,
    add_zero, zero_add]
  by_cases he : i = j
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same, ZModModule.add_self]
  · rw [Pi.single_eq_of_ne (even_inj.ne he), Pi.single_eq_of_ne (odd_inj.ne he), add_zero]

def embed (n : ℕ) : Data (n/2) →ₗ[F] Mat n where
  toFun x := pairs n * symmetric x * (pairs n).transpose
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma read_entry (x : Data (n/2)) (i j : Fin (n/2)) :
    embed n x (evenIx i) (evenIx j) = x (Sym2.mk i j) := by
  change ((pairs n * symmetric x) (evenIx i)) ⬝ᵥ (pairs n (evenIx j)) = _
  rw [even_row, dotProduct_single_one, Matrix.mul_apply', even_row, single_one_dotProduct]
  rfl

lemma embed_inj (n : ℕ) : Function.Injective (embed n) := by
  intro x y he
  funext ij
  induction ij using Sym2.ind with
  | _ i j => rw [← read_entry x i j, ← read_entry y i j, he]

lemma embed_transpose (n : ℕ) (x : Data (n/2)) : (embed n x).transpose = embed n x := by
  change (pairs n * symmetric x * (pairs n).transpose).transpose =
    pairs n * symmetric x * (pairs n).transpose
  rw [transpose_mul, transpose_mul, transpose_transpose, symmetric_transpose, Matrix.mul_assoc]

lemma embed_square (n : ℕ) (x : Data (n/2)) : embed n x * embed n x = 0 := by
  let B := pairs n
  change (B * symmetric x * B.transpose) * (B * symmetric x * B.transpose) = 0
  have hg : B.transpose * B = 0 := gram_zero n
  rw [Matrix.mul_assoc (B * symmetric x) B.transpose, ← Matrix.mul_assoc B.transpose,
    ← Matrix.mul_assoc B.transpose, hg, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]

lemma embed_orthogonal (n : ℕ) (x : Data (n/2)) :
    (1 + embed n x) * (1 + embed n x).transpose = 1 := by
  rw [transpose_add, transpose_one, embed_transpose, add_mul, one_mul, mul_add,
    mul_one, embed_square, add_zero, add_assoc, ZModModule.add_self, add_zero]

theorem lower (n : ℕ) :
    ∃ W : AffineSubspace F (Mat n), (W : Set (Mat n)).Nonempty ∧
      (∀ A ∈ W, A * A.transpose = 1) ∧ finrank F W.direction = (n/2) * (n/2 + 1) / 2 := by
  refine ⟨AffineSubspace.mk' 1 (LinearMap.range (embed n)), AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · intro A ha
    obtain ⟨x, hx⟩ := AffineSubspace.mem_mk'.mp ha
    change embed n x = A - 1 at hx
    have he : A = 1 + embed n x := by rw [hx, add_comm, sub_add_cancel]
    rw [he]
    exact embed_orthogonal n x
  · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj (embed_inj n), data_rank]

end BinaryOrthogonal

namespace BinaryOrthogonal

/-- The sharp maximum for all matrix sizes, including zero. -/
theorem main (n : ℕ) :
    IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      (W : Set (Matrix (Fin n) (Fin n) (ZMod 2))).Nonempty ∧
      (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k}
    ((n / 2) * (n / 2 + 1) / 2) := by
  refine ⟨lower n, ?_⟩
  rintro k ⟨W, hne, hw, rfl⟩
  exact upper W hne hw

lemma affine_card {n : ℕ} (W : AffineSubspace F (Mat n)) (hne : (W : Set (Mat n)).Nonempty) :
    Nat.card W = 2 ^ Module.finrank F W.direction := by
  obtain ⟨p, hp⟩ := hne
  let : Nonempty W := ⟨⟨p, hp⟩⟩
  let e : W.direction ≃ W := Equiv.vaddConst (⟨p, hp⟩ : W)
  have hc : Nat.card F = 2 := Nat.card_eq_fintype_card.trans (ZMod.card 2)
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), hc]

/-- The corresponding largest size, allowing the empty subspace too. -/
theorem largest_size (n : ℕ) :
    IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ A ∈ W, A * A.transpose = 1) ∧ Nat.card W = k}
    (2 ^ ((n / 2) * (n / 2 + 1) / 2)) := by
  constructor
  · obtain ⟨W, hne, hw, hd⟩ := lower n
    exact ⟨W, hw, by rw [affine_card W hne, hd]⟩
  · rintro k ⟨W, hw, rfl⟩
    by_cases hne : (W : Set (Mat n)).Nonempty
    · rw [affine_card W hne]
      exact Nat.pow_le_pow_right (by decide) (upper W hne hw)
    · let : IsEmpty W := ⟨fun x => hne ⟨x, x.property⟩⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

end BinaryOrthogonal

#print axioms BinaryOrthogonal.Good.pair
#print axioms BinaryOrthogonal.rank_eval
#print axioms BinaryOrthogonal.preliminary
#print axioms BinaryOrthogonal.sharp
#print axioms BinaryOrthogonal.upper
#print axioms BinaryOrthogonal.lower
#print axioms BinaryOrthogonal.main
#print axioms BinaryOrthogonal.largest_size
