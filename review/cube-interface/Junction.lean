import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range

/-! # How many contacts can survive in a plane drawing?

A strip of four columns already witnesses the obstruction. The last three
columns P, Q, R meet along the three-way junction. F is a neighbouring column
of the large wall. All edges are read in the underlying undirected graph.
-/
namespace Junction
open Finset

inductive Col where
  | F | P | Q | R
  deriving DecidableEq
open Col

abbrev V := ℕ × Col
abbrev Edges := V → V → Prop

/-- Edges inside the two flat walls. Links across the junction are separate. -/
structure Walls (n : ℕ) (E : Edges) : Prop where
  up : ∀ i d, i+1 < n → E (i,d) (i+1,d)
  fp : ∀ i, i < n → E (i,F) (i,P)
  pq : ∀ i, i < n → E (i,P) (i,Q)

/-- A chain using only vertices of S and edges of E in either direction. -/
inductive Chain (E : Edges) (S : V → Prop) : V → V → Prop where
  | refl {x} (hx : S x) : Chain E S x x
  | step {x y} (hx : S x) (hy : S y) (he : E x y) : Chain E S x y
  | symm {x y} (h : Chain E S x y) : Chain E S y x
  | trans {x y z} (h : Chain E S x y) (h' : Chain E S y z) : Chain E S x z

def Joined (E : Edges) (S : V → Prop) : Prop :=
  ∀ x y, S x → S y → Chain E S x y

/-- A K₅ minor with three singleton branch sets and two connected branch sets.
The ten edges are three inside the triangle, six from the triangle to the two
sets, and one between the latter. -/
def Five (E : Edges) : Prop :=
  ∃ (x y z : V) (A B : V → Prop),
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (∀ v, A v → ¬ B v) ∧
    (∀ v, (v=x ∨ v=y ∨ v=z) → ¬ A v ∧ ¬ B v) ∧
    Joined E A ∧ Joined E B ∧
    E x y ∧ E x z ∧ E y z ∧
    (∀ v, (v=x ∨ v=y ∨ v=z) →
      (∃ a, A a ∧ E a v) ∧ (∃ b, B b ∧ E v b)) ∧
    ∃ a b, A a ∧ B b ∧ E a b

variable {n : ℕ} {E : Edges}

private theorem ascend (h : Walls n E) (S : V → Prop) (d : Col)
    {i j : ℕ} (hij : i ≤ j) (hjn : j < n)
    (hs : ∀ k, i ≤ k → k ≤ j → S (k,d)) :
    Chain E S (i,d) (j,d) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl (hs i le_rfl le_rfl)
  | succ j hij ih =>
    exact .trans (ih (by omega) (fun k hk hkj => hs k hk (by omega)))
      (.step (hs j hij (by omega)) (hs (j+1) (by omega) le_rfl) (h.up j d hjn))

private theorem across (h : Walls n E) (S : V → Prop) (d : Col)
    {i : ℕ} (hi : i < n) (qr : E (i,Q) (i,R)) (hs : ∀ e, S (i,e)) :
    Chain E S (i,F) (i,d) := by
  have hp := Chain.step (E:=E) (S:=S) (hs F) (hs P) (h.fp i hi)
  have hq := hp.trans (.step (hs P) (hs Q) (h.pq i hi))
  cases d with
  | F => exact .refl (hs F)
  | P => exact hp
  | Q => exact hq
  | R => exact hq.trans (.step (hs Q) (hs R) qr)

def below (a b : ℕ) (v : V) : Prop :=
  a ≤ v.1 ∧ (v.1 < b ∨ (v.1 = b ∧ v.2 = F))

def above (b c : ℕ) (v : V) : Prop :=
  b < v.1 ∧ v.1 ≤ c

private theorem lower_connected (h : Walls n E) {a b : ℕ}
    (hab : a < b) (hbn : b < n) (ha : E (a,Q) (a,R)) :
    Joined E (below a b) := by
  have reach : ∀ v, below a b v → Chain E (below a b) (a,F) v := by
    rintro ⟨i,d⟩ hi
    change a ≤ i ∧ (i < b ∨ (i=b ∧ d=F)) at hi
    refine (across h _ d (i:=a) (by omega) ha (fun _ => ⟨le_rfl,.inl hab⟩)).trans ?_
    refine ascend h _ d hi.1 (by omega) ?_
    intro k hk hki
    refine ⟨hk,?_⟩
    rcases hi.2 with hi | ⟨hi,hd⟩
    · exact .inl (show k < b by omega)
    · by_cases hk' : k < b
      · exact .inl hk'
      · exact .inr ⟨show k = b by omega,hd⟩
  exact fun x y hx hy => (reach x hx).symm.trans (reach y hy)

private theorem upper_connected (h : Walls n E) {b c : ℕ}
    (hbc : b < c) (hcn : c < n) (hc : E (c,Q) (c,R)) :
    Joined E (above b c) := by
  have reach : ∀ v, above b c v → Chain E (above b c) (c,F) v := by
    rintro ⟨i,d⟩ hi
    change b < i ∧ i ≤ c at hi
    refine (across h _ d hcn hc (fun _ => ⟨hbc,le_rfl⟩)).trans ?_
    exact (ascend h (above b c) d hi.2 hcn
      (fun k hk hkc => ⟨show b < k by omega,hkc⟩)).symm
  exact fun x y hx hy => (reach x hx).symm.trans (reach y hy)

/-- Three double contacts force a K₅ minor, even at nonconsecutive levels.
Only the Q–R edges of the two outside levels are needed. -/
theorem obstruction (h : Walls n E) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hcn : c < n) (ha : E (a,Q) (a,R)) (hc : E (c,Q) (c,R))
    (hp : E (b,P) (b,R)) (hq : E (b,Q) (b,R)) : Five E := by
  have hb : b < n := by omega
  refine ⟨(b,P),(b,Q),(b,R),below a b,above b c,by simp,by simp,by simp,
    ?_,?_,lower_connected h hab hb ha,upper_connected h hbc hcn hc,
    h.pq b hb,hp,hq,?_,?_⟩
  · rintro ⟨i,d⟩ hi hi'
    simp only [below, above] at hi hi'
    omega
  · rintro v (rfl|rfl|rfl) <;> simp [below,above]
  · have ports (d : Col) :
        (∃ u, below a b u ∧ E u (b,d)) ∧ (∃ u, above b c u ∧ E (b,d) u) := by
      have hup := h.up (b-1) d (by omega)
      rw [show b-1+1=b by omega] at hup
      exact ⟨⟨(b-1,d),⟨show a ≤ b-1 by omega,.inl (show b-1 < b by omega)⟩,hup⟩,
        ⟨(b+1,d),⟨Nat.lt_succ_self b,show b+1 ≤ c by omega⟩,h.up b d (by omega)⟩⟩
    rintro v (rfl|rfl|rfl) <;> exact ports _
  · exact ⟨(b,F),(b+1,F),⟨hab.le,.inr ⟨rfl,rfl⟩⟩,
      ⟨Nat.lt_succ_self b,hbc⟩,h.up b F (by omega)⟩

/-- A finite plane dual cannot have the minor certified above. Consequently
at most n+2 out of the 2n cross-wall contacts can be preserved. -/
theorem contact_bound (h : Walls n E) (hplanar : ¬ Five E)
    (p q : Finset ℕ) (hp : ∀ i ∈ p, i < n ∧ E (i,P) (i,R))
    (hq : ∀ i ∈ q, i < n ∧ E (i,Q) (i,R)) :
    p.card + q.card ≤ n + 2 := by
  have hu : p ∪ q ⊆ range n := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h'|h'
    · exact (hp i h').1
    · exact (hq i h').1
  have hsize := card_le_card hu
  rw [card_range] at hsize
  have hs : (p ∩ q).card ≤ 2 := by
    by_cases hne : (p ∩ q).Nonempty
    · let a := (p ∩ q).min' hne
      let c := (p ∩ q).max' hne
      have ha : a ∈ p ∩ q := min'_mem _ hne
      have hc : c ∈ p ∩ q := max'_mem _ hne
      have sub : p ∩ q ⊆ {a,c} := by
        intro b hb
        have h1 : a ≤ b := min'_le _ _ hb
        have h2 : b ≤ c := le_max' _ _ hb
        simp only [mem_insert,mem_singleton]
        by_contra bad
        have ah := hq a (mem_inter.mp ha).2
        have ch := hq c (mem_inter.mp hc).2
        exact hplanar (obstruction h (show a < b by omega) (show b < c by omega)
          ch.1 ah.2 ch.2 (hp b (mem_inter.mp hb).1).2 (hq b (mem_inter.mp hb).2).2)
      exact (card_le_card sub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
      omega
  rw [← card_union_add_card_inter]
  omega

theorem achieved_count (n : ℕ) (hn : 2 ≤ n) :
    ({0,n-1} : Finset ℕ).card + (range n).card = n+2 := by
  rw [card_range,card_pair (by omega)]
  omega

end Junction
#print axioms Junction.obstruction
#print axioms Junction.contact_bound
#print axioms Junction.achieved_count
