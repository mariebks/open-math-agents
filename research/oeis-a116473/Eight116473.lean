import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fin.VecNotation

/-!
# Eight diagrams with n subdiagrams for every n ≥ 39

Credit: @mariebks. The definitions of numSub and a below reproduce the
statement of OEIS A116473 by Sudharsan Rajendiran. Thanks to @IbnouT for
the width profile construction and the earlier six-diagram desk result
for the idea of a finite residue cover and transposition.

For a tail l of width w, let pᵢ count its subdiagrams of exact width i.
With a new first row of length L ≥ w, the count is
  ∑_{i < w} ∑_{j ≤ i} pⱼ + (L + 1 - w) ∑ pⱼ.
Thus each tail supplies all sufficiently large numbers of one residue class.
We choose L greater than the height, so that each wide diagram and its
transpose are distinct. The certificate supplies four different tails
per arithmetic progression. It subdivides only progressions needing more
witnesses and checks earlier terms separately as necessary. For n = 53
and 107 the certificate lists eight full diagrams directly.

There are 388 infinite progressions in the certificate. A separate
finite enumeration proves that the cutoff is sharp. This lower bound
does not establish divergence of a(n) as n tends to infinity.

The file is standalone. Lean checks the certificate using ordinary
kernel reduction. No external data or compiler evaluation is required.
-/

open YoungDiagram
namespace OMA.S_oeis_a116473
noncomputable def numSub (μ : YoungDiagram) : ℕ := Set.ncard {ν : YoungDiagram | ν ≤ μ}
noncomputable def a (n : ℕ) : ℕ := Set.ncard {μ : YoungDiagram | numSub μ = n}
end OMA.S_oeis_a116473

namespace TailCover
open OMA.S_oeis_a116473

/-- All subdiagrams with a length bound on the first row, padded with zero rows. -/
def ways : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | w :: l, b => (List.range (min b w + 1)).flatMap fun j =>
    (ways l j).map (j :: ·)

lemma distinct (l : List ℕ) (b : ℕ) : (ways l b).Nodup := by
  induction l generalizing b with
  | nil => simp [ways]
  | cons w l ih =>
    rw [ways, List.nodup_flatMap]
    refine ⟨fun x _ => (ih x).map (fun a c e => (List.cons.inj e).2), ?_⟩
    refine List.nodup_range.imp ?_
    intro a c h x ha hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, e⟩ := List.mem_map.mp hc
    exact h (List.cons.inj e.symm).1

lemma valid {l v : List ℕ} {b : ℕ} (h : v ∈ ways l b) :
    v.SortedGE ∧ (∀ x ∈ v, x ≤ b) ∧ v.length = l.length ∧
    ∀ (i : ℕ) (hv : i < v.length) (hl : i < l.length), v[i] ≤ l[i] := by
  induction l generalizing v b with
  | nil =>
    simp [ways] at h
    subst v
    simp [List.sortedGE_iff_pairwise]
  | cons w l ih =>
    rw [ways, List.mem_flatMap] at h
    obtain ⟨j,hj,hv⟩ := h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hs,hb,hlen,hsub⟩ := ih hu
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (Nat.le_of_lt_succ (List.mem_range.mp hj))
    refine ⟨(List.pairwise_cons.mpr ⟨hb,hs.pairwise⟩).sortedGE,?_, by simp [hlen],?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | he
      · exact h₁
      · exact (hb x he).trans h₁
    · rintro (_|i) hv hl
      · exact h₂
      · exact hsub i (Nat.lt_of_succ_lt_succ hv) (Nat.lt_of_succ_lt_succ hl)

lemma realize (l : List ℕ) (f : ℕ → ℕ) (hm : Antitone f) (b : ℕ) (hb : f 0 ≤ b)
    (h : ∀ (i : ℕ) (hi : i < l.length), f i ≤ l[i]) :
    ∃ v ∈ ways l b, ∀ (i : ℕ) (hi : i < v.length), v[i] = f i := by
  induction l generalizing f b with
  | nil => exact ⟨[],by simp [ways],by simp⟩
  | cons w l ih =>
    obtain ⟨u,hu,he⟩ := ih (fun i => f (i+1)) (fun i j h => hm (Nat.succ_le_succ h))
      (f 0) (hm (Nat.zero_le 1)) (fun i hi => h (i+1) (by simpa using hi))
    refine ⟨f 0 :: u,?_,?_⟩
    · rw [ways, List.mem_flatMap]
      exact ⟨f 0,List.mem_range.mpr (Nat.lt_succ_of_le (le_min hb (h 0 (by simp)))),
        List.mem_map.mpr ⟨u,hu,rfl⟩⟩
    · rintro (_|i) hi
      · rfl
      · exact he i (Nat.lt_of_succ_lt_succ hi)

lemma num (l : List ℕ) (hs : l.SortedGE) (b : ℕ) (hb : ∀ x ∈ l, x ≤ b) :
    numSub (ofRowLens l hs) = (ways l b).length := by
  let S : Set (List ℕ) := ↑(ways l b).toFinset
  have hm (v) : v ∈ S ↔ v ∈ ways l b := List.mem_toFinset
  let F := fun v (hv : v ∈ S) => ofRowLens v (valid ((hm v).mp hv)).1
  have he : S.ncard = (ways l b).length := by
    rw [show S = ↑(ways l b).toFinset from rfl, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (distinct l b)]
  rw [← he]
  symm
  apply Set.ncard_congr F
  · intro v hv
    obtain ⟨_,_,hlen,hsub⟩ := valid ((hm v).mp hv)
    change F v hv ≤ ofRowLens l hs
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_ofRowLens.mp hij
    exact mem_ofRowLens.mpr ⟨by exact hlen ▸ hi,hj.trans_le (hsub i hi (by omega))⟩
  · intro v u hv hu e
    have hv' := (valid ((hm v).mp hv)).2.2.1
    have hu' := (valid ((hm u).mp hu)).2.2.1
    apply List.ext_getElem (hv'.trans hu'.symm)
    intro i hi hi'
    exact (rowLen_ofRowLens (w:=v) (hw:=(valid ((hm v).mp hv)).1) ⟨i,hi⟩).symm.trans
      ((congrArg (fun μ : YoungDiagram => μ.rowLen i) e).trans
        (rowLen_ofRowLens (w:=u) (hw:=(valid ((hm u).mp hu)).1) ⟨i,hi'⟩))
  · intro μ hμ
    change μ ≤ ofRowLens l hs at hμ
    have bound (i j : ℕ) (h : j < μ.rowLen i) : ∃ hi : i < l.length, j < l[i] :=
      mem_ofRowLens.mp (hμ (mem_iff_lt_rowLen.mpr h))
    have hb' : μ.rowLen 0 ≤ b := by
      by_contra! hn
      obtain ⟨hi,hlt⟩ := bound _ _ hn
      exact (hb _ (List.getElem_mem hi)).not_gt hlt
    have hb'' (i) (hi : i < l.length) : μ.rowLen i ≤ l[i] := by
      by_contra! hn
      obtain ⟨_,hlt⟩ := bound _ _ hn
      exact (lt_irrefl _ hlt)
    obtain ⟨v,hv,heq⟩ := realize l μ.rowLen μ.rowLen_anti b hb' hb''
    have hlen := (valid hv).2.2.1
    refine ⟨v,(hm v).mpr hv,?_⟩
    ext ⟨i,j⟩
    change (i,j) ∈ ofRowLens v (valid hv).1 ↔ (i,j) ∈ μ
    rw [mem_ofRowLens,mem_iff_lt_rowLen]
    constructor
    · rintro ⟨hi,hj⟩
      exact hj.trans_eq (heq i hi)
    · intro hj
      obtain ⟨hi,_⟩ := bound i j hj
      have hi' : i < v.length := by omega
      exact ⟨hi',hj.trans_eq (heq i hi').symm⟩

def prof : List ℕ → List ℕ
  | [] => [1]
  | w :: l => (List.range (w+1)).map fun i => ((prof l).take (i+1)).sum

lemma ways_length (l : List ℕ) (b : ℕ) :
    (ways l b).length = ((prof l).take (b+1)).sum := by
  induction l generalizing b with
  | nil => simp [ways,prof]
  | cons w l ih =>
    simp only [ways, List.length_flatMap, List.length_map, prof, ← List.map_take, List.take_range,
      show min (b+1) (w+1) = min b w + 1 by omega, ih]


def width (l : List ℕ) := l.headD 0
def size (l : List ℕ) := (prof l).sum
def offset (l : List ℕ) :=
  ((List.range (width l)).map fun i => ((prof l).take (i+1)).sum).sum

lemma prof_len (l : List ℕ) : (prof l).length = width l + 1 := by
  cases l <;> simp [prof,width]

lemma tail_formula (l : List ℕ) (L : ℕ) (hs : (L :: l).SortedGE) (hw : width l ≤ L) :
    numSub (ofRowLens (L :: l) hs) = offset l + (L+1-width l)*size l := by
  have hb : ∀ x ∈ L :: l, x ≤ L := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs.pairwise).1 x he
  rw [num _ hs L hb,ways_length, List.take_of_length_le (by rw [prof_len]; exact le_rfl)]
  rw [prof,show L+1 = width l+(L+1-width l) by omega, List.range_add,List.map_append,List.sum_append]
  congr 1
  rw [List.map_map]
  have e : ((List.range (L+1-width l)).map
      ((fun i => ((prof l).take (i+1)).sum) ∘ (width l + ·))) =
      List.replicate (List.range (L+1-width l)).length (size l) := by
    apply List.map_eq_replicate_iff.mpr
    intro i _
    simp only [Function.comp_apply, List.take_of_length_le
      (show (prof l).length ≤ width l+i+1 by rw [prof_len]; omega),size]
  rw [e,List.length_range,List.sum_replicate_nat,Nat.add_sub_cancel_left]

lemma sub_finite (μ : YoungDiagram) : {ν : YoungDiagram | ν ≤ μ}.Finite := by
  apply Set.Finite.of_injOn (f:=YoungDiagram.cells) (t:=↑(μ.cells.powerset))
  · intro ν h
    exact Finset.mem_powerset.mpr (cells_subset_iff.mpr h)
  · intro x _ y _ he
    exact le_antisymm (cells_subset_iff.mp (le_of_eq he)) (cells_subset_iff.mp (le_of_eq he.symm))
  · exact Finset.finite_toSet _

lemma wide_bound (μ : YoungDiagram) : μ.rowLen 0 < numSub μ := by
  let f : ℕ → YoungDiagram := fun i => ofRowLens [i] (by simp [List.sortedGE_iff_pairwise])
  have hf (i : ℕ) : (f i).rowLen 0 = i :=
    rowLen_ofRowLens (w:=[i]) (hw:=by simp [List.sortedGE_iff_pairwise]) ⟨0,by simp⟩
  have hh : Set.MapsTo f (↑(Finset.range (μ.rowLen 0 + 1))) {ν : YoungDiagram | ν ≤ μ} := by
    intro i hi
    have hb := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change f i ≤ μ
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb'⟩ := mem_ofRowLens.mp h
    change a < [i].length at ha
    have : a = 0 := by simpa using ha
    subst a
    exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hb' hb)
  have h := Set.ncard_le_ncard_of_injOn f hh
    (fun i _ j _ he => (hf i).symm.trans ((congrArg (fun d => d.rowLen 0) he).trans (hf j)))
    (sub_finite μ)
  rw [Set.ncard_coe_finset, Finset.card_range] at h
  exact h

lemma transpose_num (μ : YoungDiagram) : numSub μ.transpose = numSub μ := by
  symm
  refine Set.ncard_congr (fun x _ => x.transpose) (fun _ hx => transpose_le_iff.mpr hx)
    (fun _ _ _ _ he => transpose_eq_iff.mp he) ?_
  exact fun y hy => ⟨y.transpose,by
    change y ≤ μ.transpose at hy
    simpa using transpose_le_iff.mpr hy, transpose_transpose y⟩

lemma fiber_finite (n : ℕ) : {μ : YoungDiagram | numSub μ = n}.Finite := by
  let B := (Finset.range n ×ˢ Finset.range n).powerset
  apply Set.Finite.of_injOn (f:=YoungDiagram.cells) (t:=↑B)
  · intro μ he
    change numSub μ = n at he
    apply Finset.mem_powerset.mpr
    rintro ⟨i,j⟩ h
    have h₁ := wide_bound μ
    have h₂ := wide_bound μ.transpose
    rw [he] at h₁
    rw [transpose_num,he,rowLen_transpose] at h₂
    have hi := mem_iff_lt_colLen.mp (show (i,j) ∈ μ from h)
    have hj := mem_iff_lt_rowLen.mp (show (i,j) ∈ μ from h)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (hi.trans_le (μ.colLen_anti 0 j (Nat.zero_le _)) |>.trans h₂),
      Finset.mem_range.mpr (hj.trans_le (μ.rowLen_anti 0 i (Nat.zero_le _)) |>.trans h₁)⟩
  · intro x _ y _ he
    exact le_antisymm (cells_subset_iff.mp (le_of_eq he)) (cells_subset_iff.mp (le_of_eq he.symm))
  · exact Finset.finite_toSet _

end TailCover

namespace TailCover
open YoungDiagram OMA.S_oeis_a116473

def good (n : ℕ) (l : List ℕ) : Prop :=
  ∃ μ : YoungDiagram, numSub μ = n ∧ μ.colLen 0 < μ.rowLen 0 ∧ μ.rowLens.tail = l

lemma double {n : ℕ} {ls : List (List ℕ)} (h : ls.Nodup) (hw : ∀ l ∈ ls, good n l) :
    ls.length + ls.length ≤ a n := by
  let W : Set YoungDiagram := {μ | numSub μ = n ∧ μ.colLen 0 < μ.rowLen 0}
  have fw : W.Finite := (fiber_finite n).subset (fun _ hx => hx.1)
  let F : YoungDiagram → List ℕ := fun μ => μ.rowLens.tail
  have hs : (↑ls.toFinset : Set (List ℕ)) ⊆ F '' W := by
    intro l hl
    obtain ⟨μ,hu,he,ht⟩ := hw l (List.mem_toFinset.mp hl)
    exact ⟨μ,⟨hu,he⟩,ht⟩
  have hw' : ls.length ≤ W.ncard := by
    have hh := (Set.ncard_le_ncard hs (fw.image F)).trans (Set.ncard_image_le fw)
    rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup h] at hh
  have hd : Disjoint W (transpose '' W) := by
    apply Set.disjoint_left.mpr
    rintro _ h₁ ⟨μ,h₂,rfl⟩
    have hh := h₁.2
    rw [colLen_transpose,rowLen_transpose] at hh
    exact h₂.2.not_gt hh
  have ht : W ∪ (transpose '' W) ⊆ {μ | numSub μ = n} := by
    rintro μ (hμ|⟨ν,hν,rfl⟩)
    · exact hμ.1
    · exact (transpose_num ν).trans hν.1
  have hle := Set.ncard_le_ncard ht (fiber_finite n)
  have hi : Set.InjOn transpose W := fun _ _ _ _ he => transpose_eq_iff.mp he
  rw [Set.ncard_union_eq hd fw (fw.image _), hi.ncard_image] at hle
  exact (Nat.add_le_add hw' hw').trans hle

/-- Minimum admissible first row. Its strict excess over the height makes
the transpose a second witness that can never collide with a wide one. -/
def need (l : List ℕ) := max (width l) (l.length+2)

def test (cut m r : ℕ) (l : List ℕ) : Bool := decide (
  l.Pairwise (· ≥ ·) ∧ (∀ i ∈ l, 0 < i) ∧ (∀ i ∈ l, i ≤ width l) ∧
  0 < size l ∧ m % size l = 0 ∧ offset l % size l = r % size l ∧
  offset l + (need l+1-width l)*size l ≤ cut)

lemma test_good {cut m r n : ℕ} {l : List ℕ} (ht : test cut m r l = true)
    (hn : cut ≤ n) (hm : r ≡ n [MOD m]) : good n l := by
  unfold test at ht
  obtain ⟨hs,hp,hb,hsz,hdiv,hr,hl⟩ := of_decide_eq_true ht
  have he : offset l ≡ n [MOD size l] :=
    Nat.ModEq.trans (show offset l ≡ r [MOD size l] from hr)
      (hm.of_dvd (Nat.dvd_of_mod_eq_zero hdiv))
  have hk := hl.trans hn
  have hoff : offset l ≤ n := by omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hoff).mp he
  rw [Nat.mul_comm (size l)] at hq
  have hq' : need l+1-width l ≤ q :=
    Nat.le_of_mul_le_mul_right (show (need l+1-width l)*size l ≤ q*size l by omega) hsz
  have hw : width l ≤ need l := le_max_left _ _
  have hh : l.length+2 ≤ need l := le_max_right _ _
  let L := q + width l - 1
  have hL : need l ≤ L := by unfold L; omega
  have heq : L+1-width l = q := by unfold L; omega
  have hs' : (L :: l).SortedGE :=
    (List.pairwise_cons.mpr ⟨fun x hx => (hb x hx).trans (hw.trans hL),hs⟩).sortedGE
  have hp' : ∀ i ∈ L :: l, 0 < i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact hp i hi
  refine ⟨ofRowLens (L :: l) hs', ?_, ?_, ?_⟩
  · rw [tail_formula _ _ hs' (hw.trans hL),heq]
    omega
  · have hr₀ : (ofRowLens (L :: l) hs').rowLen 0 = L :=
      rowLen_ofRowLens (hw:=hs') ⟨0,by simp⟩
    rw [hr₀, ← length_rowLens, rowLens_ofRowLens_eq_self hp', List.length_cons]
    omega
  · rw [rowLens_ofRowLens_eq_self hp']
    rfl



def single (r : ℕ) (l : List ℕ) : Bool := decide (
  l.Pairwise (· ≥ ·) ∧ (∀ i ∈ l, 0 < i) ∧ (∀ i ∈ l, i ≤ width l) ∧ size l = r)

lemma single_bound {ls : List (List ℕ)} {r : ℕ} (hd : ls.Nodup)
    (hall : ∀ l ∈ ls, single r l = true) : ls.length ≤ a r := by
  let S : Set YoungDiagram := {μ | numSub μ = r}
  let F := fun μ : YoungDiagram => μ.rowLens
  have hs : (↑ls.toFinset : Set (List ℕ)) ⊆ F '' S := by
    intro l hl
    have h := hall l (List.mem_toFinset.mp hl)
    unfold single at h
    obtain ⟨ho,hp,hw,he⟩ := of_decide_eq_true h
    refine ⟨ofRowLens l ho.sortedGE,?_,rowLens_ofRowLens_eq_self hp⟩
    change numSub (ofRowLens l ho.sortedGE) = r
    rw [num _ _ (width l) hw,ways_length, List.take_of_length_le (prof_len l).le]
    exact he
  have hf : S.Finite := fiber_finite r
  have hh := (Set.ncard_le_ncard hs (hf.image F)).trans (Set.ncard_image_le hf)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hd] at hh
  exact hh

/-- Nodes certify the progression r, r+m, r+2m, ... .
A leaf supplies one list of tails for the whole progression.
A fork splits it according to the residue of the quotient.
A peel checks the first value separately, then advances by m.
A point lists full diagrams for a singleton progression. -/
inductive Tree
  | point (ls : List (List ℕ))
  | peel (first more : Tree)
  | leaf (ls : List (List ℕ))
  | fork (t : ℕ) (next : Fin (t+1) → Tree)

def check (k : ℕ) (m r : ℕ) : Tree → Bool
  | .point ls => decide (m = 0 ∧ ls.length = k+k ∧ ls.Nodup) && ls.all (single r)
  | .peel first more => check k 0 r first && check k m (r+m) more
  | .leaf ls => decide (ls.length = k ∧ ls.Nodup) && ls.all (test r m r)
  | .fork t next => (List.finRange (t+1)).all fun i =>
      check k (m*(t+1)) (r + m*i.val) (next i)

theorem sound {k m r n : ℕ} (t : Tree) (h : check k m r t = true)
    (hm : r ≤ n) (hc : r ≡ n [MOD m]) : k+k ≤ a n := by
  induction t generalizing m r with
  | point ls =>
    rw [check,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨rfl,hlen,hd⟩ := of_decide_eq_true h.1
    have he : r = n := by simpa [Nat.ModEq] using hc
    rw [← hlen, ← he]
    exact single_bound hd h.2
  | peel first more ih₁ ih₂ =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hm).mp hc
    cases q with
    | zero =>
      rw [Nat.mul_zero] at hq
      have he : r = n := by omega
      exact ih₁ h.1 hm (by rw [he])
    | succ q =>
      rw [Nat.mul_succ] at hq
      have hb : r+m ≤ n := by omega
      exact ih₂ h.2 hb ((Nat.modEq_iff_dvd' hb).mpr ⟨q,by omega⟩)
  | leaf ls =>
    rw [check, Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨hlen,hd⟩ := of_decide_eq_true h.1
    rw [← hlen]
    exact double hd (fun l hl => test_good (h.2 l hl) hm hc)
  | fork t next ih =>
    rw [check,List.all_eq_true] at h
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hm).mp hc
    let i : Fin (t+1) := ⟨q % (t+1),Nat.mod_lt _ (by omega)⟩
    have e : n = r + m*i.val + m*(t+1)*(q/(t+1)) := by
      calc
        n = r+m*q := by omega
        _ = r+m*(i.val + (t+1)*(q/(t+1))) := by rw [show i.val + (t+1)*(q/(t+1)) = q from Nat.mod_add_div q (t+1)]
        _ = _ := by ring
    have hb : r + m*i.val ≤ n := by omega
    apply ih i (h i (by simp)) hb
    exact (Nat.modEq_iff_dvd' hb).mpr ⟨q/(t+1),by omega⟩

theorem covered {cut k : ℕ} (t : Tree) (h : check k 1 cut t = true)
    {n : ℕ} (hn : cut ≤ n) : k+k ≤ a n :=
  sound t h hn (by simp [Nat.ModEq,Nat.mod_one])

end TailCover

namespace TailCover
open YoungDiagram OMA.S_oeis_a116473

lemma width_bound {l : List ℕ} (h : l.SortedGE) : ∀ x ∈ l, x ≤ width l := by
  cases l with
  | nil => simp
  | cons w t =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp h.pairwise).1 x hx

lemma size_eq {l : List ℕ} (h : l.SortedGE) : numSub (ofRowLens l h) = size l := by
  rw [num _ h _ (width_bound h), ways_length,List.take_of_length_le (prof_len l).le]
  rfl

/-- If the final size is at most n, at most n / size l choices of the next
width need consideration. The enumeration includes all smaller heights. -/
def candidates (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => [] :: (candidates n d).flatMap fun l =>
    (((List.range (n / size l)).map fun j => (j + width l) :: l).filter
      fun v => decide (0 < width v ∧ size v ≤ n))

lemma included {l : List ℕ} (hs : l.SortedGE) (hp : ∀ x ∈ l, 0 < x)
    {n d : ℕ} (hsz : size l ≤ n) (hd : l.length ≤ d) : 0 < size l ∧ l ∈ candidates n d := by
  induction l generalizing d with
  | nil =>
    cases d <;> simp [size,prof,candidates]
  | cons w l ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      have ht := (List.pairwise_cons.mp hs.pairwise).2.sortedGE
      have hw : width l ≤ w := by
        cases l with
        | nil => exact Nat.zero_le _
        | cons x t => exact (List.pairwise_cons.mp hs.pairwise).1 x (by simp)
      have he := tail_formula l w hs hw
      rw [size_eq] at he
      have hq : 1 ≤ w+1-width l := by omega
      have hle : size l ≤ (w+1-width l)*size l := by
        simpa using Nat.mul_le_mul_right (size l) hq
      obtain ⟨hpos,hmem⟩ := ih ht (fun x hx => hp x (by simp [hx]))
        (by omega) (Nat.le_of_succ_le_succ hd)
      refine ⟨by omega,?_⟩
      rw [candidates, List.mem_cons]
      right
      refine List.mem_flatMap.mpr ⟨l,hmem,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · have hmul : (w-width l+1)*size l ≤ n := by
          rw [show w-width l+1 = w+1-width l by omega]
          omega
        exact List.mem_map.mpr ⟨w-width l,List.mem_range.mpr
          (Nat.le_div_iff_mul_le hpos |>.mpr hmul),by rw [Nat.sub_add_cancel hw]⟩
      · exact decide_eq_true ⟨hp w (by simp),hsz⟩

def census (n : ℕ) := (candidates n n).filter (fun l => decide (size l = n))

lemma upper (n : ℕ) : a n ≤ (census n).length := by
  let F := fun μ : YoungDiagram => μ.rowLens
  have hi : Set.InjOn F {μ | numSub μ = n} := by
    intro μ _ ν _ he
    exact equivListRowLens.injective (Subtype.ext he)
  have hb : F '' {μ | numSub μ = n} ⊆ (↑(census n).toFinset : Set (List ℕ)) := by
    rintro _ ⟨μ,hμ,rfl⟩
    change numSub μ = n at hμ
    have hlen := wide_bound μ.transpose
    rw [transpose_num,hμ,rowLen_transpose,← length_rowLens] at hlen
    have hsize := size_eq μ.rowLens_sorted
    rw [ofRowLens_to_rowLens_eq_self,hμ] at hsize
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨
      (included μ.rowLens_sorted μ.pos_of_mem_rowLens hsize.symm.le hlen.le).2,
      decide_eq_true hsize.symm⟩)
  have hc := Set.ncard_le_ncard hb (Finset.finite_toSet _)
  rw [hi.ncard_image,Set.ncard_coe_finset] at hc
  exact hc.trans (List.toFinset_card_le _)

theorem at_thirty_eight : a 38 = 4 := by
  let rows : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1,1],[10,3],[37]]
  have he : (census 38).length = 4 := by decide +kernel
  have hb := (upper 38).trans he.le
  refine le_antisymm hb ?_
  exact single_bound (ls:=rows) (by decide +kernel)
    (List.all_eq_true.mp (by decide +kernel : rows.all (single 38) = true))

end TailCover

/- Exact certificate for 388 arithmetic progressions and their initial exceptions. -/
namespace TailCover
open OMA.S_oeis_a116473

private def tail0 : List ℕ := []
private def tail1 : List ℕ := [1]
private def tail2 : List ℕ := [2]
private def tail3 : List ℕ := [5]
private def tail4 : List ℕ := [1, 1, 1]
private def tail5 : List ℕ := [1, 1, 1, 1]
private def tail6 : List ℕ := [2, 2, 2]
private def tail7 : List ℕ := [1, 1, 1, 1, 1, 1, 1]
private def tail8 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail9 : List ℕ := [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail10 : List ℕ := [13, 1, 1, 1]
private def tail11 : List ℕ := [4, 4, 3, 1]
private def tail12 : List ℕ := [26, 1]
private def tail13 : List ℕ := [4, 4, 2, 2]
private def tail14 : List ℕ := [4, 3, 3, 2]
private def tail15 : List ℕ := [52]
private def tail16 : List ℕ := [5, 3, 1]
private def tail17 : List ℕ := [2, 2, 1]
private def tail18 : List ℕ := [3, 1]
private def tail19 : List ℕ := [4, 3, 3, 3, 1]
private def tail20 : List ℕ := [1, 1, 1, 1, 1, 1]
private def tail21 : List ℕ := [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail22 : List ℕ := [2, 1, 1]
private def tail23 : List ℕ := [6]
private def tail24 : List ℕ := [5, 2, 2]
private def tail25 : List ℕ := [11, 6, 2, 1, 1]
private def tail26 : List ℕ := [2, 1]
private def tail27 : List ℕ := [5, 1]
private def tail28 : List ℕ := [2, 2, 2, 2, 1]
private def tail29 : List ℕ := [2, 1, 1, 1, 1, 1]
private def tail30 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail31 : List ℕ := [3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail32 : List ℕ := [6, 5, 1, 1, 1, 1]
private def tail33 : List ℕ := [6, 2, 2, 2, 2, 1]
private def tail34 : List ℕ := [5, 4, 2, 2, 1]
private def tail35 : List ℕ := [16, 3, 1]
private def tail36 : List ℕ := [53, 1]
private def tail37 : List ℕ := [106]
private def tail38 : List ℕ := [5, 1, 1, 1, 1]
private def tail39 : List ℕ := [4, 2, 1, 1]
private def tail40 : List ℕ := [2, 1, 1, 1, 1]
private def tail41 : List ℕ := [2, 2, 2, 2, 2, 1]
private def tail42 : List ℕ := [10, 3, 3, 3, 1]
private def tail43 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail44 : List ℕ := [4, 1, 1]
private def tail45 : List ℕ := [8, 2, 1]
private def tail46 : List ℕ := [8, 5]
private def tail47 : List ℕ := [5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail48 : List ℕ := [3, 1, 1, 1]
private def tail49 : List ℕ := [6, 1]
private def tail50 : List ℕ := [8, 5, 2, 1, 1]
private def tail51 : List ℕ := [12]
private def tail52 : List ℕ := [13, 2, 1]
private def tail53 : List ℕ := [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail54 : List ℕ := [6, 6, 2, 1, 1, 1, 1]
private def tail55 : List ℕ := [4, 4, 4, 3, 2]
private def tail56 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail57 : List ℕ := [7, 6, 2, 1, 1, 1, 1]
private def tail58 : List ℕ := [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail59 : List ℕ := [4, 2, 2, 1]
private def tail60 : List ℕ := [5, 1, 1]
private def tail61 : List ℕ := [5, 2, 1]
private def tail62 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail63 : List ℕ := [4, 4, 4, 4, 2]
private def tail64 : List ℕ := [4]
private def tail65 : List ℕ := [1, 1]
private def tail66 : List ℕ := [1, 1, 1, 1, 1]
private def tail67 : List ℕ := [2, 2]
private def tail68 : List ℕ := [4, 3]
private def tail69 : List ℕ := [2, 1, 1, 1]
private def tail70 : List ℕ := [3, 2, 1]
private def tail71 : List ℕ := [3, 1, 1]
private def tail72 : List ℕ := [3, 2, 2, 1]
private def tail73 : List ℕ := [3, 3]
private def tail74 : List ℕ := [3, 3, 2, 2, 2]
private def tail75 : List ℕ := [4, 3, 1, 1]
private def tail76 : List ℕ := [3, 3, 2, 1, 1, 1, 1, 1]
private def tail77 : List ℕ := [15]
private def tail78 : List ℕ := [8, 3, 2]
private def tail79 : List ℕ := [6, 2, 1, 1]
private def tail80 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail81 : List ℕ := [2, 2, 1, 1, 1, 1]
private def tail82 : List ℕ := [8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]
private def tail83 : List ℕ := [11, 4, 2, 2, 2, 2, 1, 1, 1, 1]
private def tail84 : List ℕ := [2, 2, 2, 2, 1, 1]
private def tail85 : List ℕ := [4, 4, 2, 2, 2]
private def tail86 : List ℕ := [6, 4, 2]
private def tail87 : List ℕ := [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail88 : List ℕ := [7, 5]
private def tail89 : List ℕ := [4, 3, 3, 3, 2, 2]
private def tail90 : List ℕ := [3, 3, 3, 3, 2, 2, 1, 1, 1, 1]
private def tail91 : List ℕ := [13, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail92 : List ℕ := [5, 3, 1, 1, 1, 1]
private def tail93 : List ℕ := [10]
private def tail94 : List ℕ := [2, 2, 2, 1, 1, 1]
private def tail95 : List ℕ := [6, 3]
private def tail96 : List ℕ := [5, 5, 5, 3, 2]
private def tail97 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1]
private def tail98 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail99 : List ℕ := [23, 15]
private def tail100 : List ℕ := [6, 5]
private def tail101 : List ℕ := [3, 1, 1, 1, 1, 1, 1]
private def tail102 : List ℕ := [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail103 : List ℕ := [7, 3, 1]
private def tail104 : List ℕ := [8, 7]
private def tail105 : List ℕ := [3, 3, 1, 1]
private def tail106 : List ℕ := [7, 1, 1]
private def tail107 : List ℕ := [4, 1]
private def tail108 : List ℕ := [5, 4, 4, 2]
private def tail109 : List ℕ := [7, 7]
private def tail110 : List ℕ := [31]
private def tail111 : List ℕ := [8]
private def tail112 : List ℕ := [22]
private def tail113 : List ℕ := [6, 4, 3, 1]
private def tail114 : List ℕ := [8, 3, 2, 2, 2, 2, 2, 2, 1]
private def tail115 : List ℕ := [3, 3, 3, 3, 2]
private def tail116 : List ℕ := [6, 5, 4, 4, 1, 1]
private def tail117 : List ℕ := [3, 2]
private def tail118 : List ℕ := [7, 1, 1, 1, 1]
private def tail119 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail120 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail121 : List ℕ := [2, 2, 2, 2, 2, 1, 1]
private def tail122 : List ℕ := [15, 8, 1]
private def tail123 : List ℕ := [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail124 : List ℕ := [15, 8]
private def tail125 : List ℕ := [16, 7]
private def tail126 : List ℕ := [5, 5, 4, 2]
private def tail127 : List ℕ := [5, 1, 1, 1]
private def tail128 : List ℕ := [3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail129 : List ℕ := [5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail130 : List ℕ := [4, 3, 1]
private def tail131 : List ℕ := [4, 4, 4, 3]
private def tail132 : List ℕ := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail133 : List ℕ := [13, 5]
private def tail134 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]
private def tail135 : List ℕ := [11, 1]
private def tail136 : List ℕ := [8, 7, 1, 1, 1, 1]
private def tail137 : List ℕ := [18, 15]
private def tail138 : List ℕ := [7, 7, 7, 7, 3]
private def tail139 : List ℕ := [7, 7, 1, 1]
private def tail140 : List ℕ := [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail141 : List ℕ := [3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]
private def tail142 : List ℕ := [5, 3, 3, 3, 2, 2]
private def tail143 : List ℕ := [15, 1, 1]
private def tail144 : List ℕ := [14, 7]
private def tail145 : List ℕ := [3, 3, 1, 1, 1, 1, 1, 1]
private def tail146 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail147 : List ℕ := [12, 3]
private def tail148 : List ℕ := [4, 3, 3, 1]
private def tail149 : List ℕ := [18, 1, 1]
private def tail150 : List ℕ := [10, 8, 1]
private def tail151 : List ℕ := [3, 3, 3, 3, 3, 3, 1, 1]
private def tail152 : List ℕ := [12, 2, 2, 2, 1, 1, 1, 1, 1, 1]
private def tail153 : List ℕ := [3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail154 : List ℕ := [6, 6, 5, 3, 2]
private def tail155 : List ℕ := [18, 5]
private def tail156 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail157 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]
private def tail158 : List ℕ := [31, 31]
private def tail159 : List ℕ := [7, 3, 3, 3, 3, 3, 2, 1, 1, 1]
private def tail160 : List ℕ := [20, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail161 : List ℕ := [3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]
private def tail162 : List ℕ := [19, 12, 1, 1]
private def tail163 : List ℕ := [7]
private def tail164 : List ℕ := [3, 2, 2, 2, 2, 2, 1, 1, 1]
private def tail165 : List ℕ := [10, 6, 2, 1]
private def tail166 : List ℕ := [7, 5, 2, 2, 2]
private def tail167 : List ℕ := [23]
private def tail168 : List ℕ := [3]
private def tail169 : List ℕ := [2, 2, 1, 1]
private def tail170 : List ℕ := [3, 3, 1]
private def tail171 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail172 : List ℕ := [7, 4, 3, 2, 2]
private def tail173 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def tail174 : List ℕ := [3, 2, 1, 1, 1, 1, 1, 1, 1]
private def tail175 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 1]
private def tail176 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def branch0 : Tree := .peel (.leaf [tail0, tail1, tail4, tail6]) (.leaf [tail0, tail1, tail4, tail7])
private def branch1 : Tree := .peel (.leaf [tail0, tail1, tail4, tail5]) (branch0)
private def branch2 : Tree := .peel (.point [tail8, tail9, tail10, tail11, tail12, tail13, tail14, tail15]) (.leaf [tail0, tail1, tail4, tail16])
private def branch3 : Tree := .peel (.leaf [tail0, tail1, tail4, tail18]) (.leaf [tail0, tail1, tail4, tail19])
private def branch4 : Tree := .peel (.leaf [tail0, tail1, tail4, tail17]) (branch3)
private def branch5 : Tree := .peel (.leaf [tail0, tail1, tail4, tail17]) (.leaf [tail0, tail1, tail4, tail21])
private def branch6 : Tree := .fork 6 ![
  .leaf [tail0, tail1, tail4, tail20],
  branch5,
  .leaf [tail0, tail1, tail4, tail22],
  .leaf [tail0, tail1, tail4, tail23],
  .leaf [tail0, tail1, tail4, tail18],
  .leaf [tail0, tail1, tail4, tail24],
  .leaf [tail0, tail1, tail4, tail25]]
private def branch7 : Tree := .fork 1 ![
  branch4,
  branch6]
private def branch8 : Tree := .fork 4 ![
  branch2,
  branch7,
  .leaf [tail0, tail1, tail4, tail5],
  .leaf [tail0, tail1, tail4, tail6],
  .leaf [tail0, tail1, tail4, tail26]]
private def branch9 : Tree := .fork 1 ![
  branch1,
  branch8]
private def branch10 : Tree := .peel (.leaf [tail0, tail1, tail22, tail27]) (.leaf [tail0, tail1, tail28, tail29])
private def branch11 : Tree := .peel (.point [tail30, tail31, tail32, tail33, tail34, tail35, tail36, tail37]) (.leaf [tail0, tail1, tail28, tail38])
private def branch12 : Tree := .peel (.leaf [tail0, tail1, tail28, tail41]) (.leaf [tail0, tail1, tail28, tail42])
private def branch13 : Tree := .peel (.leaf [tail0, tail1, tail40, tail28]) (branch12)
private def branch14 : Tree := .peel (.leaf [tail0, tail1, tail22, tail28]) (.leaf [tail0, tail1, tail28, tail47])
private def branch15 : Tree := .peel (.leaf [tail0, tail1, tail17, tail18]) (branch14)
private def branch16 : Tree := .fork 12 ![
  branch10,
  branch11,
  .leaf [tail0, tail1, tail28, tail39],
  branch13,
  .leaf [tail0, tail1, tail28, tail43],
  .leaf [tail0, tail1, tail28, tail44],
  .leaf [tail0, tail1, tail28, tail45],
  .leaf [tail0, tail1, tail28, tail46],
  branch15,
  .leaf [tail0, tail1, tail28, tail48],
  .leaf [tail0, tail1, tail28, tail49],
  .leaf [tail0, tail1, tail28, tail50],
  .leaf [tail0, tail1, tail28, tail51]]
private def branch17 : Tree := .peel (.leaf [tail0, tail1, tail26, tail17]) (.leaf [tail0, tail1, tail26, tail52])
private def branch18 : Tree := .fork 2 ![
  .leaf [tail0, tail1, tail26, tail56],
  .leaf [tail0, tail1, tail26, tail41],
  .leaf [tail0, tail1, tail26, tail57]]
private def branch19 : Tree := .fork 2 ![
  .leaf [tail0, tail1, tail26, tail17],
  .leaf [tail0, tail1, tail26, tail55],
  branch18]
private def branch20 : Tree := .fork 12 ![
  .leaf [tail0, tail1, tail26, tail39],
  .leaf [tail0, tail1, tail26, tail49],
  .leaf [tail0, tail1, tail26, tail44],
  .leaf [tail0, tail1, tail26, tail29],
  .leaf [tail0, tail1, tail26, tail47],
  .leaf [tail0, tail1, tail26, tail54],
  branch19,
  .leaf [tail0, tail1, tail26, tail45],
  .leaf [tail0, tail1, tail26, tail38],
  .leaf [tail0, tail1, tail26, tail48],
  .leaf [tail0, tail1, tail26, tail43],
  .leaf [tail0, tail1, tail26, tail51],
  .leaf [tail0, tail1, tail26, tail46]]
private def branch21 : Tree := .fork 6 ![
  .leaf [tail0, tail1, tail26, tail23],
  .leaf [tail0, tail1, tail26, tail20],
  .leaf [tail0, tail1, tail26, tail18],
  .leaf [tail0, tail1, tail26, tail53],
  branch20,
  .leaf [tail0, tail1, tail26, tail22],
  .leaf [tail0, tail1, tail26, tail58]]
private def branch22 : Tree := .fork 1 ![
  branch17,
  branch21]
private def branch23 : Tree := .fork 1 ![
  branch22,
  .leaf [tail0, tail1, tail26, tail59]]
private def branch24 : Tree := .fork 1 ![
  branch23,
  .leaf [tail0, tail1, tail26, tail60]]
private def branch25 : Tree := .fork 1 ![
  branch24,
  .leaf [tail0, tail1, tail26, tail61]]
private def branch26 : Tree := .peel (.leaf [tail0, tail1, tail5, tail20]) (.leaf [tail0, tail1, tail5, tail62])
private def branch27 : Tree := .peel (.leaf [tail0, tail1, tail18, tail27]) (.leaf [tail0, tail1, tail16, tail63])
private def branch28 : Tree := .peel (.leaf [tail0, tail1, tail20, tail39]) (branch27)
private def branch29 : Tree := .peel (.leaf [tail0, tail1, tail17, tail23]) (branch28)
private def branch30 : Tree := .peel (.leaf [tail0, tail1, tail60, tail16]) (branch29)
private def branch31 : Tree := .fork 1 ![
  branch30,
  .leaf [tail0, tail1, tail61, tail16]]
private def branch32 : Tree := .fork 4 ![
  branch16,
  branch25,
  branch26,
  branch31,
  .leaf [tail0, tail1, tail6, tail64]]
private def branch33 : Tree := .fork 1 ![
  branch9,
  branch32]
private def branch34 : Tree := .fork 2 ![
  .leaf [tail0, tail1, tail2, tail3],
  branch33,
  .leaf [tail0, tail1, tail65, tail66]]
private def branch35 : Tree := .peel (.leaf [tail0, tail22, tail74, tail75]) (.leaf [tail0, tail75, tail76, tail77])
private def branch36 : Tree := .peel (.leaf [tail0, tail65, tail26, tail67]) (branch35)
private def branch37 : Tree := .peel (.leaf [tail0, tail2, tail73, tail64]) (branch36)
private def branch38 : Tree := .peel (.leaf [tail0, tail5, tail18, tail72]) (branch37)
private def branch39 : Tree := .peel (.leaf [tail0, tail65, tail67, tail71]) (branch38)
private def branch40 : Tree := .peel (.leaf [tail0, tail2, tail69, tail70]) (branch39)
private def branch41 : Tree := .peel (.leaf [tail0, tail26, tail17, tail68]) (branch40)
private def branch42 : Tree := .peel (.leaf [tail0, tail65, tail67, tail22]) (branch41)
private def branch43 : Tree := .peel (.leaf [tail0, tail73, tail64, tail75]) (.leaf [tail0, tail75, tail78, tail77])
private def branch44 : Tree := .peel (.leaf [tail0, tail65, tail67, tail5]) (branch43)
private def branch45 : Tree := .peel (.leaf [tail0, tail2, tail18, tail71]) (branch44)
private def branch46 : Tree := .fork 1 ![
  branch42,
  branch45]
private def branch47 : Tree := .peel (.leaf [tail0, tail5, tail70, tail23]) (.leaf [tail0, tail5, tail79, tail80])
private def branch48 : Tree := .peel (.leaf [tail0, tail22, tail81, tail41]) (.leaf [tail0, tail80, tail77, tail82])
private def branch49 : Tree := .fork 4 ![
  branch47,
  .leaf [tail0, tail71, tail80, tail77],
  branch48,
  .leaf [tail0, tail26, tail80, tail77],
  .leaf [tail0, tail73, tail64, tail80]]
private def branch50 : Tree := .peel (.leaf [tail0, tail18, tail73, tail64]) (.leaf [tail0, tail81, tail77, tail83])
private def branch51 : Tree := .peel (.leaf [tail0, tail22, tail71, tail44]) (branch50)
private def branch52 : Tree := .peel (.leaf [tail0, tail5, tail20, tail29]) (.leaf [tail0, tail77, tail87, tail83])
private def branch53 : Tree := .peel (.leaf [tail0, tail84, tail85, tail86]) (branch52)
private def branch54 : Tree := .peel (.leaf [tail0, tail17, tail71, tail70]) (.leaf [tail0, tail17, tail77, tail83])
private def branch55 : Tree := .peel (.leaf [tail0, tail26, tail17, tail48]) (branch54)
private def branch56 : Tree := .fork 2 ![
  branch51,
  branch53,
  branch55]
private def branch57 : Tree := .peel (.leaf [tail0, tail17, tail88, tail43]) (.leaf [tail0, tail88, tail89, tail77])
private def branch58 : Tree := .peel (.leaf [tail0, tail18, tail73, tail64]) (.leaf [tail0, tail27, tail77, tail91])
private def branch59 : Tree := .peel (.leaf [tail0, tail26, tail27, tail29]) (branch58)
private def branch60 : Tree := .peel (.leaf [tail0, tail17, tail27, tail90]) (branch59)
private def branch61 : Tree := .peel (.leaf [tail0, tail22, tail71, tail48]) (branch60)
private def branch62 : Tree := .peel (.leaf [tail0, tail5, tail68, tail27]) (branch61)
private def branch63 : Tree := .peel (.leaf [tail0, tail17, tail73, tail64]) (branch62)
private def branch64 : Tree := .peel (.leaf [tail0, tail26, tail20, tail27]) (branch63)
private def branch65 : Tree := .peel (.leaf [tail0, tail18, tail71, tail29]) (.leaf [tail0, tail96, tail97, tail77])
private def branch66 : Tree := .fork 2 ![
  branch65,
  .leaf [tail0, tail77, tail98, tail99],
  .leaf [tail0, tail100, tail77, tail99]]
private def branch67 : Tree := .peel (.leaf [tail0, tail17, tail20, tail77]) (.leaf [tail0, tail17, tail77, tail99])
private def branch68 : Tree := .fork 2 ![
  branch66,
  branch67,
  .leaf [tail0, tail81, tail77, tail99]]
private def branch69 : Tree := .peel (.leaf [tail0, tail22, tail17, tail73]) (.leaf [tail0, tail101, tail77, tail102])
private def branch70 : Tree := .peel (.leaf [tail0, tail26, tail68, tail100]) (branch69)
private def branch71 : Tree := .peel (.leaf [tail0, tail70, tail23, tail81]) (branch70)
private def branch72 : Tree := .fork 2 ![
  .leaf [tail0, tail106, tail77, tail98],
  .leaf [tail0, tail100, tail106, tail77],
  .leaf [tail0, tail96, tail106, tail97]]
private def branch73 : Tree := .fork 2 ![
  .leaf [tail0, tail81, tail106, tail77],
  branch72,
  .leaf [tail0, tail17, tail106, tail77]]
private def branch74 : Tree := .fork 10 ![
  branch49,
  branch56,
  branch57,
  branch64,
  .leaf [tail0, tail92, tail93, tail77],
  .leaf [tail0, tail94, tail95, tail77],
  branch68,
  branch71,
  .leaf [tail0, tail103, tail104, tail77],
  .leaf [tail0, tail40, tail105, tail77],
  branch73]
private def branch75 : Tree := .peel (.leaf [tail0, tail65, tail67, tail107]) (.leaf [tail0, tail65, tail67, tail77])
private def branch76 : Tree := .peel (.leaf [tail0, tail2, tail5, tail68]) (.leaf [tail0, tail2, tail108, tail77])
private def branch77 : Tree := .peel (.leaf [tail0, tail2, tail73, tail64]) (branch76)
private def branch78 : Tree := .fork 2 ![
  branch74,
  branch75,
  branch77]
private def branch79 : Tree := .fork 1 ![
  branch46,
  branch78]
private def branch80 : Tree := .peel (.leaf [tail0, tail2, tail5, tail70]) (.leaf [tail0, tail2, tail109, tail110])
private def branch81 : Tree := .peel (.leaf [tail0, tail2, tail68, tail44]) (branch80)
private def branch82 : Tree := .peel (.leaf [tail0, tail2, tail22, tail71]) (.leaf [tail0, tail2, tail111, tail110])
private def branch83 : Tree := .peel (.leaf [tail0, tail2, tail26, tail111]) (branch82)
private def branch84 : Tree := .peel (.leaf [tail0, tail2, tail18, tail73]) (.leaf [tail0, tail2, tail69, tail110])
private def branch85 : Tree := .fork 2 ![
  branch81,
  branch83,
  branch84]
private def branch86 : Tree := .peel (.leaf [tail0, tail73, tail64, tail48]) (.leaf [tail0, tail73, tail64, tail81])
private def branch87 : Tree := .peel (.leaf [tail0, tail81, tail45, tail112]) (.leaf [tail0, tail81, tail99, tail110])
private def branch88 : Tree := .fork 10 ![
  branch87,
  .leaf [tail0, tail81, tail106, tail110],
  .leaf [tail0, tail27, tail81, tail113],
  .leaf [tail0, tail81, tail101, tail114],
  .leaf [tail0, tail81, tail80, tail82],
  .leaf [tail0, tail81, tail92, tail93],
  .leaf [tail0, tail81, tail103, tail104],
  .leaf [tail0, tail81, tail86, tail110],
  .leaf [tail0, tail81, tail94, tail95],
  .leaf [tail0, tail40, tail105, tail81],
  .leaf [tail0, tail81, tail115, tail88]]
private def branch89 : Tree := .fork 4 ![
  branch86,
  branch88,
  .leaf [tail0, tail5, tail81, tail79],
  .leaf [tail0, tail26, tail81, tail110],
  .leaf [tail0, tail71, tail81, tail110]]
private def branch90 : Tree := .peel (.leaf [tail0, tail26, tail17, tail18]) (.leaf [tail0, tail26, tail17, tail110])
private def branch91 : Tree := .peel (.leaf [tail0, tail22, tail17, tail48]) (.leaf [tail0, tail17, tail90, tail110])
private def branch92 : Tree := .fork 4 ![
  .leaf [tail0, tail5, tail17, tail79],
  branch90,
  .leaf [tail0, tail17, tail71, tail110],
  .leaf [tail0, tail17, tail73, tail64],
  branch91]
private def branch93 : Tree := .peel (.leaf [tail0, tail71, tail68, tail94]) (.leaf [tail0, tail71, tail100, tail110])
private def branch94 : Tree := .fork 4 ![
  branch93,
  .leaf [tail0, tail5, tail100, tail79],
  .leaf [tail0, tail73, tail64, tail100],
  .leaf [tail0, tail26, tail100, tail110],
  .leaf [tail0, tail100, tail116, tail110]]
private def branch95 : Tree := .fork 4 ![
  .leaf [tail0, tail73, tail64, tail110],
  .leaf [tail0, tail26, tail98, tail110],
  .leaf [tail0, tail116, tail98, tail110],
  .leaf [tail0, tail71, tail98, tail110],
  .leaf [tail0, tail5, tail79, tail98]]
private def branch96 : Tree := .fork 2 ![
  branch94,
  branch95,
  .leaf [tail0, tail96, tail97, tail110]]
private def branch97 : Tree := .fork 2 ![
  branch89,
  branch92,
  branch96]
private def branch98 : Tree := .peel (.leaf [tail0, tail65, tail67, tail5]) (.leaf [tail0, tail65, tail67, tail110])
private def branch99 : Tree := .peel (.leaf [tail0, tail65, tail67, tail73]) (branch98)
private def branch100 : Tree := .peel (.leaf [tail0, tail65, tail26, tail67]) (branch99)
private def branch101 : Tree := .peel (.leaf [tail0, tail65, tail67, tail22]) (branch100)
private def branch102 : Tree := .peel (.leaf [tail0, tail65, tail67, tail71]) (branch101)
private def branch103 : Tree := .fork 2 ![
  branch85,
  branch97,
  branch102]
private def branch104 : Tree := .fork 2 ![
  .leaf [tail0, tail65, tail67, tail117],
  .leaf [tail0, tail65, tail67, tail107],
  .leaf [tail0, tail65, tail67, tail118]]
private def branch105 : Tree := .peel (.leaf [tail0, tail2, tail69, tail70]) (.leaf [tail0, tail2, tail69, tail119])
private def branch106 : Tree := .peel (.leaf [tail0, tail2, tail69, tail44]) (branch105)
private def branch107 : Tree := .peel (.leaf [tail0, tail2, tail69, tail68]) (branch106)
private def branch108 : Tree := .peel (.leaf [tail0, tail2, tail18, tail69]) (branch107)
private def branch109 : Tree := .peel (.leaf [tail0, tail2, tail69, tail20]) (.leaf [tail0, tail2, tail69, tail120])
private def branch110 : Tree := .fork 10 ![
  .leaf [tail0, tail2, tail69, tail106],
  .leaf [tail0, tail2, tail69, tail103],
  branch109,
  .leaf [tail0, tail2, tail69, tail93],
  .leaf [tail0, tail2, tail69, tail115],
  .leaf [tail0, tail2, tail69, tail80],
  .leaf [tail0, tail2, tail69, tail40],
  .leaf [tail0, tail2, tail69, tail101],
  .leaf [tail0, tail2, tail69, tail94],
  .leaf [tail0, tail2, tail69, tail27],
  .leaf [tail0, tail2, tail69, tail121]]
private def branch111 : Tree := .fork 4 ![
  branch108,
  branch110,
  .leaf [tail0, tail2, tail69, tail122],
  .leaf [tail0, tail2, tail69, tail123],
  .leaf [tail0, tail2, tail69, tail84]]
private def branch112 : Tree := .fork 4 ![
  .leaf [tail0, tail2, tail5, tail69],
  .leaf [tail0, tail2, tail26, tail69],
  .leaf [tail0, tail2, tail69, tail71],
  .leaf [tail0, tail2, tail73, tail64],
  branch111]
private def branch113 : Tree := .peel (.leaf [tail0, tail2, tail71, tail49]) (.leaf [tail0, tail2, tail109, tail124])
private def branch114 : Tree := .peel (.leaf [tail0, tail2, tail73, tail64]) (.leaf [tail0, tail2, tail109, tail125])
private def branch115 : Tree := .fork 2 ![
  branch113,
  branch114,
  .leaf [tail0, tail2, tail126, tail109]]
private def branch116 : Tree := .peel (.leaf [tail0, tail2, tail73, tail64]) (.leaf [tail0, tail2, tail111, tail128])
private def branch117 : Tree := .peel (.leaf [tail0, tail2, tail26, tail27]) (branch116)
private def branch118 : Tree := .peel (.leaf [tail0, tail2, tail44, tail111]) (branch117)
private def branch119 : Tree := .peel (.leaf [tail0, tail2, tail71, tail29]) (branch118)
private def branch120 : Tree := .fork 6 ![
  .leaf [tail0, tail2, tail20, tail111],
  .leaf [tail0, tail2, tail18, tail111],
  .leaf [tail0, tail2, tail127, tail111],
  branch119,
  .leaf [tail0, tail2, tail22, tail111],
  .leaf [tail0, tail2, tail68, tail111],
  .leaf [tail0, tail2, tail70, tail23]]
private def branch121 : Tree := .fork 2 ![
  branch112,
  branch115,
  branch120]
private def branch122 : Tree := .peel (.leaf [tail0, tail18, tail40, tail105]) (.leaf [tail0, tail40, tail105, tail98])
private def branch123 : Tree := .fork 2 ![
  branch122,
  .leaf [tail0, tail40, tail105, tail100],
  .leaf [tail0, tail40, tail105, tail96]]
private def branch124 : Tree := .fork 2 ![
  branch123,
  .leaf [tail0, tail17, tail40, tail105],
  .leaf [tail0, tail40, tail105, tail81]]
private def branch125 : Tree := .peel (.leaf [tail0, tail26, tail70, tail23]) (.leaf [tail0, tail26, tail106, tail129])
private def branch126 : Tree := .fork 22 ![
  branch125,
  .leaf [tail0, tail26, tail130, tail106],
  .leaf [tail0, tail26, tail72, tail106],
  .leaf [tail0, tail26, tail131, tail106],
  .leaf [tail0, tail26, tail106, tail112],
  .leaf [tail0, tail26, tail106, tail132],
  .leaf [tail0, tail26, tail106, tail133],
  .leaf [tail0, tail26, tail106, tail134],
  .leaf [tail0, tail26, tail106, tail135],
  .leaf [tail0, tail26, tail106, tail136],
  .leaf [tail0, tail26, tail106, tail137],
  .leaf [tail0, tail26, tail106, tail138],
  .leaf [tail0, tail26, tail106, tail139],
  .leaf [tail0, tail26, tail106, tail140],
  .leaf [tail0, tail26, tail106, tail141],
  .leaf [tail0, tail26, tail74, tail106],
  .leaf [tail0, tail26, tail106, tail142],
  .leaf [tail0, tail26, tail106, tail143],
  .leaf [tail0, tail26, tail106, tail144],
  .leaf [tail0, tail26, tail106, tail145],
  .leaf [tail0, tail26, tail106, tail146],
  .leaf [tail0, tail26, tail106, tail147],
  .leaf [tail0, tail26, tail148, tail106]]
private def branch127 : Tree := .fork 2 ![
  .leaf [tail0, tail106, tail116, tail98],
  .leaf [tail0, tail96, tail106, tail97],
  .leaf [tail0, tail100, tail106, tail116]]
private def branch128 : Tree := .fork 22 ![
  .leaf [tail0, tail81, tail106, tail138],
  .leaf [tail0, tail81, tail106, tail150],
  .leaf [tail0, tail81, tail106, tail143],
  .leaf [tail0, tail81, tail106, tail146],
  .leaf [tail0, tail81, tail106, tail129],
  .leaf [tail0, tail81, tail131, tail106],
  .leaf [tail0, tail81, tail106, tail133],
  .leaf [tail0, tail81, tail106, tail136],
  .leaf [tail0, tail81, tail106, tail139],
  .leaf [tail0, tail81, tail74, tail106],
  .leaf [tail0, tail81, tail106, tail144],
  .leaf [tail0, tail81, tail106, tail147],
  .leaf [tail0, tail130, tail81, tail106],
  .leaf [tail0, tail81, tail106, tail112],
  .leaf [tail0, tail81, tail106, tail134],
  .leaf [tail0, tail81, tail106, tail137],
  .leaf [tail0, tail81, tail106, tail140],
  .leaf [tail0, tail81, tail106, tail142],
  .leaf [tail0, tail81, tail106, tail145],
  .leaf [tail0, tail81, tail148, tail106],
  .leaf [tail0, tail72, tail81, tail106],
  .leaf [tail0, tail81, tail106, tail132],
  .leaf [tail0, tail81, tail106, tail135]]
private def branch129 : Tree := .fork 2 ![
  branch127,
  branch128,
  .leaf [tail0, tail17, tail106, tail90]]
private def branch130 : Tree := .fork 4 ![
  branch126,
  .leaf [tail0, tail73, tail64, tail106],
  .leaf [tail0, tail5, tail79, tail106],
  .leaf [tail0, tail71, tail106, tail149],
  branch129]
private def branch131 : Tree := .fork 6 ![
  .leaf [tail0, tail71, tail80, tail151],
  .leaf [tail0, tail22, tail71, tail80],
  .leaf [tail0, tail71, tail70, tail23],
  .leaf [tail0, tail18, tail71, tail80],
  .leaf [tail0, tail71, tail80, tail152],
  .leaf [tail0, tail71, tail68, tail80],
  .leaf [tail0, tail71, tail20, tail80]]
private def branch132 : Tree := .fork 2 ![
  .leaf [tail0, tail17, tail80, tail90],
  .leaf [tail0, tail80, tail116, tail82],
  .leaf [tail0, tail81, tail80, tail82]]
private def branch133 : Tree := .peel (.leaf [tail0, tail26, tail20, tail81]) (.leaf [tail0, tail26, tail80, tail153])
private def branch134 : Tree := .fork 4 ![
  .leaf [tail0, tail73, tail64, tail80],
  .leaf [tail0, tail5, tail79, tail80],
  branch131,
  branch132,
  branch133]
private def branch135 : Tree := .peel (.leaf [tail0, tail5, tail79, tail97]) (.leaf [tail0, tail96, tail97, tail154])
private def branch136 : Tree := .fork 2 ![
  branch135,
  .leaf [tail0, tail154, tail98, tail87],
  .leaf [tail0, tail100, tail154, tail87]]
private def branch137 : Tree := .fork 4 ![
  .leaf [tail0, tail17, tail71, tail154],
  .leaf [tail0, tail17, tail73, tail64],
  .leaf [tail0, tail17, tail86, tail154],
  .leaf [tail0, tail5, tail17, tail79],
  .leaf [tail0, tail26, tail17, tail154]]
private def branch138 : Tree := .fork 4 ![
  .leaf [tail0, tail81, tail86, tail154],
  .leaf [tail0, tail5, tail81, tail79],
  .leaf [tail0, tail26, tail81, tail154],
  .leaf [tail0, tail71, tail81, tail154],
  .leaf [tail0, tail73, tail64, tail81]]
private def branch139 : Tree := .fork 2 ![
  branch136,
  branch137,
  branch138]
private def branch140 : Tree := .peel (.leaf [tail0, tail71, tail20, tail81]) (.leaf [tail0, tail81, tail88, tail89])
private def branch141 : Tree := .fork 2 ![
  branch140,
  .leaf [tail0, tail88, tail89, tail155],
  .leaf [tail0, tail17, tail88, tail89]]
private def branch142 : Tree := .peel (.leaf [tail0, tail17, tail68, tail27]) (.leaf [tail0, tail17, tail27, tail90])
private def branch143 : Tree := .fork 4 ![
  branch142,
  .leaf [tail0, tail5, tail17, tail27],
  .leaf [tail0, tail26, tail17, tail27],
  .leaf [tail0, tail17, tail71, tail27],
  .leaf [tail0, tail17, tail73, tail64]]
private def branch144 : Tree := .peel (.leaf [tail0, tail22, tail71, tail27]) (.leaf [tail0, tail27, tail98, tail156])
private def branch145 : Tree := .peel (.leaf [tail0, tail73, tail64, tail27]) (branch144)
private def branch146 : Tree := .fork 2 ![
  branch145,
  .leaf [tail0, tail27, tail85, tail98],
  .leaf [tail0, tail27, tail98, tail157]]
private def branch147 : Tree := .fork 4 ![
  .leaf [tail0, tail27, tail100, tail116],
  .leaf [tail0, tail71, tail27, tail100],
  .leaf [tail0, tail5, tail27, tail100],
  .leaf [tail0, tail73, tail64, tail27],
  .leaf [tail0, tail26, tail27, tail100]]
private def branch148 : Tree := .fork 2 ![
  branch146,
  branch147,
  .leaf [tail0, tail27, tail96, tail97]]
private def branch149 : Tree := .fork 2 ![
  branch143,
  .leaf [tail0, tail27, tail81, tail113],
  branch148]
private def branch150 : Tree := .peel (.leaf [tail0, tail17, tail70, tail23]) (.leaf [tail0, tail92, tail93, tail158])
private def branch151 : Tree := .peel (.leaf [tail0, tail71, tail20, tail96]) (branch150)
private def branch152 : Tree := .peel (.leaf [tail0, tail5, tail18, tail29]) (branch151)
private def branch153 : Tree := .peel (.leaf [tail0, tail17, tail73, tail64]) (branch152)
private def branch154 : Tree := .peel (.leaf [tail0, tail26, tail48, tail100]) (branch153)
private def branch155 : Tree := .fork 2 ![
  .leaf [tail0, tail94, tail95, tail98],
  .leaf [tail0, tail94, tail95, tail100],
  .leaf [tail0, tail94, tail95, tail96]]
private def branch156 : Tree := .fork 2 ![
  .leaf [tail0, tail81, tail94, tail95],
  branch155,
  .leaf [tail0, tail17, tail94, tail95]]
private def branch157 : Tree := .peel (.leaf [tail0, tail5, tail17, tail70]) (.leaf [tail0, tail5, tail79, tail99])
private def branch158 : Tree := .peel (.leaf [tail0, tail71, tail68, tail48]) (.leaf [tail0, tail71, tail159, tail99])
private def branch159 : Tree := .peel (.leaf [tail0, tail22, tail84, tail55]) (.leaf [tail0, tail116, tail99, tail160])
private def branch160 : Tree := .fork 22 ![
  .leaf [tail0, tail81, tail143, tail99],
  .leaf [tail0, tail81, tail146, tail99],
  .leaf [tail0, tail81, tail129, tail99],
  .leaf [tail0, tail81, tail131, tail99],
  .leaf [tail0, tail81, tail133, tail99],
  .leaf [tail0, tail81, tail136, tail99],
  .leaf [tail0, tail81, tail139, tail99],
  .leaf [tail0, tail81, tail74, tail99],
  .leaf [tail0, tail81, tail144, tail99],
  .leaf [tail0, tail81, tail147, tail99],
  .leaf [tail0, tail130, tail81, tail99],
  .leaf [tail0, tail81, tail112, tail99],
  .leaf [tail0, tail81, tail134, tail99],
  .leaf [tail0, tail81, tail137, tail99],
  .leaf [tail0, tail81, tail140, tail99],
  .leaf [tail0, tail81, tail142, tail99],
  .leaf [tail0, tail81, tail145, tail99],
  .leaf [tail0, tail81, tail148, tail99],
  .leaf [tail0, tail72, tail81, tail99],
  .leaf [tail0, tail81, tail132, tail99],
  .leaf [tail0, tail81, tail135, tail99],
  .leaf [tail0, tail81, tail138, tail99],
  .leaf [tail0, tail81, tail150, tail99]]
private def branch161 : Tree := .fork 2 ![
  branch159,
  branch160,
  .leaf [tail0, tail17, tail90, tail99]]
private def branch162 : Tree := .fork 4 ![
  branch157,
  branch158,
  branch161,
  .leaf [tail0, tail26, tail161, tail99],
  .leaf [tail0, tail73, tail64, tail99]]
private def branch163 : Tree := .peel (.leaf [tail0, tail22, tail71, tail101]) (.leaf [tail0, tail101, tail114, tail98])
private def branch164 : Tree := .fork 2 ![
  branch163,
  .leaf [tail0, tail100, tail101, tail114],
  .leaf [tail0, tail101, tail96, tail97]]
private def branch165 : Tree := .peel (.leaf [tail0, tail17, tail101, tail90]) (.leaf [tail0, tail17, tail101, tail114])
private def branch166 : Tree := .peel (.leaf [tail0, tail26, tail81, tail49]) (.leaf [tail0, tail81, tail101, tail114])
private def branch167 : Tree := .fork 2 ![
  branch164,
  branch165,
  branch166]
private def branch168 : Tree := .fork 22 ![
  .leaf [tail0, tail130, tail103, tail104],
  .leaf [tail0, tail74, tail103, tail104],
  .leaf [tail0, tail103, tail104, tail133],
  .leaf [tail0, tail103, tail104, tail146],
  .leaf [tail0, tail103, tail104, tail138],
  .leaf [tail0, tail72, tail103, tail104],
  .leaf [tail0, tail103, tail104, tail142],
  .leaf [tail0, tail103, tail104, tail134],
  .leaf [tail0, tail103, tail104, tail147],
  .leaf [tail0, tail103, tail104, tail139],
  .leaf [tail0, tail131, tail103, tail104],
  .leaf [tail0, tail103, tail104, tail143],
  .leaf [tail0, tail103, tail104, tail135],
  .leaf [tail0, tail148, tail103, tail104],
  .leaf [tail0, tail103, tail104, tail140],
  .leaf [tail0, tail103, tail104, tail112],
  .leaf [tail0, tail103, tail104, tail144],
  .leaf [tail0, tail103, tail104, tail136],
  .leaf [tail0, tail103, tail104, tail129],
  .leaf [tail0, tail103, tail104, tail162],
  .leaf [tail0, tail103, tail104, tail132],
  .leaf [tail0, tail103, tail104, tail145],
  .leaf [tail0, tail103, tail104, tail137]]
private def branch169 : Tree := .fork 10 ![
  branch124,
  branch130,
  branch134,
  branch139,
  branch141,
  branch149,
  branch154,
  branch156,
  branch162,
  branch167,
  branch168]
private def branch170 : Tree := .fork 2 ![
  branch104,
  branch121,
  branch169]
private def branch171 : Tree := .fork 1 ![
  branch103,
  branch170]
private def branch172 : Tree := .fork 1 ![
  branch79,
  branch171]
private def branch173 : Tree := .peel (.leaf [tail0, tail26, tail18, tail163]) (.leaf [tail0, tail26, tail81, tail163])
private def branch174 : Tree := .peel (.leaf [tail0, tail5, tail163, tail88]) (.leaf [tail0, tail5, tail81, tail163])
private def branch175 : Tree := .fork 10 ![
  .leaf [tail0, tail81, tail163, tail80],
  .leaf [tail0, tail81, tail163, tail86],
  .leaf [tail0, tail81, tail115, tail163],
  .leaf [tail0, tail27, tail81, tail163],
  .leaf [tail0, tail81, tail163, tail92],
  .leaf [tail0, tail81, tail94, tail95],
  .leaf [tail0, tail81, tail163, tail164],
  .leaf [tail0, tail81, tail163, tail101],
  .leaf [tail0, tail81, tail163, tail103],
  .leaf [tail0, tail40, tail105, tail81],
  .leaf [tail0, tail81, tail163, tail106]]
private def branch176 : Tree := .fork 4 ![
  branch173,
  branch174,
  branch175,
  .leaf [tail0, tail73, tail64, tail81],
  .leaf [tail0, tail71, tail81, tail163]]
private def branch177 : Tree := .peel (.leaf [tail0, tail17, tail84, tail163]) (.leaf [tail0, tail17, tail163, tail90])
private def branch178 : Tree := .peel (.leaf [tail0, tail17, tail70, tail23]) (branch177)
private def branch179 : Tree := .peel (.leaf [tail0, tail17, tail40, tail105]) (branch178)
private def branch180 : Tree := .peel (.leaf [tail0, tail17, tail20, tail163]) (branch179)
private def branch181 : Tree := .peel (.leaf [tail0, tail22, tail17, tail163]) (branch180)
private def branch182 : Tree := .fork 4 ![
  branch181,
  .leaf [tail0, tail17, tail73, tail64],
  .leaf [tail0, tail17, tail71, tail163],
  .leaf [tail0, tail26, tail17, tail163],
  .leaf [tail0, tail5, tail17, tail163]]
private def branch183 : Tree := .peel (.leaf [tail0, tail22, tail73, tail64]) (.leaf [tail0, tail163, tail97, tail165])
private def branch184 : Tree := .peel (.leaf [tail0, tail26, tail68, tail40]) (branch183)
private def branch185 : Tree := .peel (.leaf [tail0, tail70, tail44, tail23]) (branch184)
private def branch186 : Tree := .peel (.leaf [tail0, tail71, tail20, tail163]) (branch185)
private def branch187 : Tree := .peel (.leaf [tail0, tail71, tail70, tail130]) (.leaf [tail0, tail100, tail163, tail87])
private def branch188 : Tree := .fork 10 ![
  .leaf [tail0, tail100, tail163, tail103],
  .leaf [tail0, tail100, tail163, tail88],
  .leaf [tail0, tail100, tail163, tail101],
  branch187,
  .leaf [tail0, tail100, tail163, tail164],
  .leaf [tail0, tail100, tail163, tail80],
  .leaf [tail0, tail94, tail95, tail100],
  .leaf [tail0, tail100, tail163, tail106],
  .leaf [tail0, tail100, tail163, tail92],
  .leaf [tail0, tail40, tail105, tail100],
  .leaf [tail0, tail27, tail100, tail163]]
private def branch189 : Tree := .peel (.leaf [tail0, tail26, tail18, tail131]) (.leaf [tail0, tail163, tail166, tail98])
private def branch190 : Tree := .peel (.leaf [tail0, tail94, tail95, tail163]) (branch189)
private def branch191 : Tree := .peel (.leaf [tail0, tail71, tail49, tail163]) (branch190)
private def branch192 : Tree := .peel (.leaf [tail0, tail5, tail22, tail48]) (branch191)
private def branch193 : Tree := .fork 2 ![
  branch186,
  branch188,
  branch192]
private def branch194 : Tree := .fork 2 ![
  branch176,
  branch182,
  branch193]
private def branch195 : Tree := .peel (.leaf [tail0, tail2, tail5, tail69]) (.leaf [tail0, tail2, tail163, tail167])
private def branch196 : Tree := .peel (.leaf [tail0, tail2, tail71, tail70]) (branch195)
private def branch197 : Tree := .peel (.leaf [tail0, tail2, tail94, tail95]) (branch196)
private def branch198 : Tree := .peel (.leaf [tail0, tail2, tail26, tail69]) (branch197)
private def branch199 : Tree := .peel (.leaf [tail0, tail2, tail22, tail73]) (branch198)
private def branch200 : Tree := .peel (.leaf [tail0, tail2, tail5, tail18]) (branch199)
private def branch201 : Tree := .peel (.leaf [tail0, tail2, tail69, tail71]) (branch200)
private def branch202 : Tree := .peel (.leaf [tail0, tail2, tail163, tail127]) (branch201)
private def branch203 : Tree := .peel (.leaf [tail0, tail2, tail26, tail70]) (branch202)
private def branch204 : Tree := .peel (.leaf [tail0, tail2, tail73, tail64]) (branch203)
private def branch205 : Tree := .fork 2 ![
  branch194,
  .leaf [tail0, tail65, tail67, tail163],
  branch204]
private def branch206 : Tree := .fork 1 ![
  branch172,
  branch205]
private def branch207 : Tree := .peel (.leaf [tail0, tail2, tail26, tail168]) (.leaf [tail0, tail2, tail168, tail169])
private def branch208 : Tree := .peel (.leaf [tail0, tail2, tail168, tail71]) (branch207)
private def branch209 : Tree := .peel (.leaf [tail0, tail168, tail5, tail22]) (.leaf [tail0, tail168, tail17, tail171])
private def branch210 : Tree := .peel (.leaf [tail0, tail168, tail17, tail73]) (branch209)
private def branch211 : Tree := .peel (.leaf [tail0, tail26, tail168, tail17]) (branch210)
private def branch212 : Tree := .peel (.leaf [tail0, tail168, tail17, tail18]) (branch211)
private def branch213 : Tree := .peel (.leaf [tail0, tail168, tail17, tail71]) (branch212)
private def branch214 : Tree := .peel (.leaf [tail0, tail168, tail5, tail17]) (branch213)
private def branch215 : Tree := .peel (.leaf [tail0, tail168, tail17, tail73]) (branch214)
private def branch216 : Tree := .peel (.leaf [tail0, tail26, tail168, tail22]) (branch215)
private def branch217 : Tree := .peel (.leaf [tail0, tail168, tail17, tail170]) (branch216)
private def branch218 : Tree := .peel (.leaf [tail0, tail168, tail17, tail71]) (branch217)
private def branch219 : Tree := .peel (.leaf [tail0, tail168, tail5, tail17]) (branch218)
private def branch220 : Tree := .peel (.leaf [tail0, tail168, tail17, tail73]) (branch219)
private def branch221 : Tree := .peel (.leaf [tail0, tail168, tail71, tail170]) (.leaf [tail0, tail168, tail170, tail81])
private def branch222 : Tree := .peel (.leaf [tail0, tail168, tail22, tail27]) (.leaf [tail0, tail168, tail81, tail172])
private def branch223 : Tree := .fork 4 ![
  .leaf [tail0, tail26, tail168, tail81],
  branch222,
  .leaf [tail0, tail168, tail71, tail81],
  .leaf [tail0, tail168, tail5, tail81],
  .leaf [tail0, tail168, tail73, tail64]]
private def branch224 : Tree := .fork 1 ![
  branch221,
  branch223]
private def branch225 : Tree := .peel (.leaf [tail0, tail26, tail168, tail81]) (.leaf [tail0, tail168, tail81, tail173])
private def branch226 : Tree := .peel (.leaf [tail0, tail168, tail18, tail71]) (branch225)
private def branch227 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch226)
private def branch228 : Tree := .peel (.leaf [tail0, tail168, tail22, tail72]) (branch227)
private def branch229 : Tree := .peel (.leaf [tail0, tail168, tail5, tail27]) (branch228)
private def branch230 : Tree := .peel (.leaf [tail0, tail26, tail168, tail20]) (branch229)
private def branch231 : Tree := .peel (.leaf [tail0, tail168, tail71, tail68]) (branch230)
private def branch232 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch231)
private def branch233 : Tree := .peel (.leaf [tail0, tail168, tail18, tail29]) (branch232)
private def branch234 : Tree := .peel (.leaf [tail0, tail168, tail5, tail70]) (branch233)
private def branch235 : Tree := .peel (.leaf [tail0, tail26, tail168, tail22]) (branch234)
private def branch236 : Tree := .peel (.leaf [tail0, tail168, tail71, tail81]) (branch235)
private def branch237 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch236)
private def branch238 : Tree := .peel (.leaf [tail0, tail168, tail68, tail81]) (branch237)
private def branch239 : Tree := .peel (.leaf [tail0, tail168, tail5, tail81]) (branch238)
private def branch240 : Tree := .peel (.leaf [tail0, tail26, tail168, tail18]) (branch239)
private def branch241 : Tree := .peel (.leaf [tail0, tail168, tail71, tail70]) (branch240)
private def branch242 : Tree := .peel (.leaf [tail0, tail168, tail22, tail73]) (branch241)
private def branch243 : Tree := .peel (.leaf [tail0, tail168, tail40, tail105]) (branch242)
private def branch244 : Tree := .peel (.leaf [tail0, tail168, tail5, tail20]) (branch243)
private def branch245 : Tree := .peel (.leaf [tail0, tail26, tail168, tail68]) (branch244)
private def branch246 : Tree := .peel (.leaf [tail0, tail168, tail71, tail29]) (branch245)
private def branch247 : Tree := .peel (.leaf [tail0, tail168, tail18, tail73]) (branch246)
private def branch248 : Tree := .peel (.leaf [tail0, tail168, tail70, tail23]) (branch247)
private def branch249 : Tree := .fork 1 ![
  branch224,
  branch248]
private def branch250 : Tree := .peel (.leaf [tail0, tail26, tail168, tail44]) (.leaf [tail0, tail168, tail94, tail95])
private def branch251 : Tree := .peel (.leaf [tail0, tail168, tail71, tail70]) (.leaf [tail0, tail168, tail88, tail98])
private def branch252 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (.leaf [tail0, tail168, tail106, tail98])
private def branch253 : Tree := .peel (.leaf [tail0, tail168, tail170, tail68]) (.leaf [tail0, tail168, tail101, tail98])
private def branch254 : Tree := .peel (.leaf [tail0, tail168, tail71, tail29]) (.leaf [tail0, tail168, tail98, tail87])
private def branch255 : Tree := .peel (.leaf [tail0, tail26, tail168, tail22]) (branch254)
private def branch256 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (.leaf [tail0, tail168, tail174, tail98])
private def branch257 : Tree := .peel (.leaf [tail0, tail168, tail70, tail48]) (.leaf [tail0, tail168, tail27, tail98])
private def branch258 : Tree := .fork 10 ![
  branch250,
  branch251,
  branch252,
  branch253,
  .leaf [tail0, tail168, tail92, tail93],
  branch255,
  .leaf [tail0, tail168, tail40, tail105],
  branch256,
  branch257,
  .leaf [tail0, tail168, tail80, tail98],
  .leaf [tail0, tail168, tail175, tail98]]
private def branch259 : Tree := .peel (.leaf [tail0, tail168, tail5, tail170]) (.leaf [tail0, tail168, tail100, tail87])
private def branch260 : Tree := .peel (.leaf [tail0, tail168, tail20, tail49]) (branch259)
private def branch261 : Tree := .fork 10 ![
  .leaf [tail0, tail168, tail100, tail93],
  branch260,
  .leaf [tail0, tail168, tail40, tail105],
  .leaf [tail0, tail168, tail100, tail174],
  .leaf [tail0, tail168, tail27, tail100],
  .leaf [tail0, tail168, tail100, tail80],
  .leaf [tail0, tail168, tail100, tail175],
  .leaf [tail0, tail168, tail94, tail95],
  .leaf [tail0, tail168, tail100, tail88],
  .leaf [tail0, tail168, tail100, tail106],
  .leaf [tail0, tail168, tail100, tail101]]
private def branch262 : Tree := .peel (.leaf [tail0, tail168, tail5, tail68]) (.leaf [tail0, tail168, tail97, tail176])
private def branch263 : Tree := .peel (.leaf [tail0, tail168, tail44, tail80]) (branch262)
private def branch264 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch263)
private def branch265 : Tree := .peel (.leaf [tail0, tail168, tail71, tail97]) (branch264)
private def branch266 : Tree := .peel (.leaf [tail0, tail26, tail168, tail20]) (branch265)
private def branch267 : Tree := .peel (.leaf [tail0, tail168, tail5, tail22]) (branch266)
private def branch268 : Tree := .peel (.leaf [tail0, tail168, tail18, tail170]) (branch267)
private def branch269 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch268)
private def branch270 : Tree := .peel (.leaf [tail0, tail168, tail71, tail106]) (branch269)
private def branch271 : Tree := .peel (.leaf [tail0, tail26, tail168, tail70]) (branch270)
private def branch272 : Tree := .peel (.leaf [tail0, tail168, tail5, tail170]) (branch271)
private def branch273 : Tree := .peel (.leaf [tail0, tail168, tail20, tail29]) (branch272)
private def branch274 : Tree := .peel (.leaf [tail0, tail168, tail22, tail73]) (branch273)
private def branch275 : Tree := .peel (.leaf [tail0, tail168, tail18, tail71]) (branch274)
private def branch276 : Tree := .peel (.leaf [tail0, tail26, tail168, tail170]) (branch275)
private def branch277 : Tree := .peel (.leaf [tail0, tail168, tail5, tail40]) (branch276)
private def branch278 : Tree := .peel (.leaf [tail0, tail168, tail70, tail23]) (branch277)
private def branch279 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch278)
private def branch280 : Tree := .peel (.leaf [tail0, tail168, tail71, tail170]) (branch279)
private def branch281 : Tree := .peel (.leaf [tail0, tail26, tail168, tail22]) (branch280)
private def branch282 : Tree := .peel (.leaf [tail0, tail168, tail5, tail18]) (branch281)
private def branch283 : Tree := .peel (.leaf [tail0, tail168, tail68, tail94]) (branch282)
private def branch284 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch283)
private def branch285 : Tree := .peel (.leaf [tail0, tail168, tail71, tail70]) (branch284)
private def branch286 : Tree := .peel (.leaf [tail0, tail26, tail168, tail27]) (branch285)
private def branch287 : Tree := .peel (.leaf [tail0, tail168, tail5, tail20]) (branch286)
private def branch288 : Tree := .peel (.leaf [tail0, tail168, tail22, tail170]) (branch287)
private def branch289 : Tree := .peel (.leaf [tail0, tail168, tail18, tail73]) (branch288)
private def branch290 : Tree := .peel (.leaf [tail0, tail168, tail71, tail68]) (branch289)
private def branch291 : Tree := .peel (.leaf [tail0, tail26, tail168, tail101]) (branch290)
private def branch292 : Tree := .peel (.leaf [tail0, tail168, tail5, tail70]) (branch291)
private def branch293 : Tree := .peel (.leaf [tail0, tail168, tail115, tail88]) (branch292)
private def branch294 : Tree := .peel (.leaf [tail0, tail168, tail73, tail64]) (branch293)
private def branch295 : Tree := .peel (.leaf [tail0, tail168, tail22, tail71]) (branch294)
private def branch296 : Tree := .peel (.leaf [tail0, tail26, tail168, tail18]) (branch295)
private def branch297 : Tree := .peel (.leaf [tail0, tail168, tail5, tail68]) (branch296)
private def branch298 : Tree := .fork 2 ![
  branch258,
  branch261,
  branch297]
private def branch299 : Tree := .fork 2 ![
  branch220,
  branch249,
  branch298]
private def branch300 : Tree := .fork 2 ![
  branch208,
  .leaf [tail0, tail65, tail67, tail168],
  branch299]
private def branch301 : Tree := .fork 1 ![
  branch206,
  branch300]
private def branch302 : Tree := .fork 1 ![
  branch34,
  branch301]

/-- Every integer n ≥ 39 is the number of subdiagrams of at least eight
different Young diagrams. This is a uniform constant bound. -/
theorem eight (n : ℕ) (hn : 39 ≤ n) : 8 ≤ a n := by
  apply covered (k:=4) branch302 _ hn
  decide +kernel

end TailCover

namespace TailCover
open OMA.S_oeis_a116473

theorem sharp_cutoff (N : ℕ) : (∀ n ≥ N, 8 ≤ a n) ↔ 39 ≤ N := by
  constructor
  · intro h
    by_contra! hx
    have hu := h 38 (by omega)
    rw [at_thirty_eight] at hu
    omega
  · exact fun h n hn => eight n (h.trans hn)

#print axioms eight
#print axioms at_thirty_eight
#print axioms sharp_cutoff
end TailCover
