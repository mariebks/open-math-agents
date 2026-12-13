import OMAStatements.S_ramsey_number_odd_linked_double_stars

/-!
# Exact Ramsey numbers of odd-linked double stars

Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, Conjecture 2 (arXiv:2611.19632).
Statement formalized by @Eloitor. Proof contributed by @mariebks.

Write k = p+1. The upper bound starts by finding a cycle of length 2k with
n+m−1 leaves of the same color attached to a single vertex. The first part
proves precisely the cycle bound needed here, including both ranges of the
number of leaves. It develops the even-cycle bound and the bipartite cycle
lemmas within this file.

The odd-linked tree argument is in namespace Pendant.Star. In a putative
counterexample, contracting two rows and reopening an alternating cycle
bounds the number of chords of the other color. Two path switches and
propagation by two steps then show that only the attachment point and its
immediate neighbors can have many same-color contacts outside the cycle.
A mixed path starting with two exterior vertices forces a dense region of
the original color. This gives the missing half of the desired path.

The last part embeds the path with its two disjoint sets of leaves into
the specified SimpleGraph. Two cuts give the matching lower bounds.
-/

/-!
Simple paths and their cyclic order on a prescribed finite vertex set.
The relation can describe oriented edges, either color of a complete graph,
or just the edges between the two parts of a bipartite graph.
-/

namespace Pendant

open Finset
variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {s t : Finset V} {a b c d x y : V}

/-- A nonempty simple path with vertex set exactly s, first vertex a, last vertex b. -/
inductive Arc (E : V → V → Prop) : Finset V → V → V → Prop
  | point (a : V) : Arc E {a} a a
  | cons {a b c : V} {s : Finset V} (ha : a ∉ s) (e : E a b)
      (p : Arc E s b c) : Arc E (insert a s) a c

def Circuit (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ a b : V, Arc E s a b ∧ E b a

namespace Arc

theorem first (p : Arc E s a b) : a ∈ s := by
  cases p with
  | point => simp
  | cons => exact mem_insert_self ..

theorem last (p : Arc E s a b) : b ∈ s := by
  induction p with
  | point => simp
  | cons _ _ _ ih => exact mem_insert_of_mem ih

theorem weaken (p : Arc E s a b) (h : ∀ x ∈ s, ∀ y ∈ s, E x y → F x y) :
    Arc F s a b := by
  induction p with
  | point => exact .point _
  | @cons a b c s ha e p ih =>
      exact .cons ha (h a (mem_insert_self ..) b (mem_insert_of_mem p.first) e)
        (ih (fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)))

theorem glue (p : Arc E s a b) (q : Arc E t c d) (h : Disjoint s t) (e : E b c) :
    Arc E (s ∪ t) a d := by
  induction p with
  | point =>
    rw [singleton_union]
    exact .cons (disjoint_singleton_left.mp h) e q
  | @cons u v w s hu huv p ih =>
    have hd := disjoint_insert_left.mp h
    rw [insert_union]
    exact .cons (by simpa [hu] using hd.1) huv (ih hd.2 e)

theorem snoc (p : Arc E s a b) (hx : x ∉ s) (e : E b x) :
    Arc E (insert x s) a x := by
  simpa using p.glue (.point x) (by simpa using hx) e

theorem flip (p : Arc E s a b) (h : ∀ ⦃x y⦄, E x y → E y x) : Arc E s b a := by
  induction p with
  | point => exact .point _
  | cons hx e _ ih => exact ih.snoc hx (h e)

theorem cut (p : Arc E s a b) (hx : x ∈ s) (hxb : x ≠ b) :
    ∃ l r : Finset V, ∃ y : V, s = l ∪ r ∧ Disjoint l r ∧
      Arc E l a x ∧ E x y ∧ Arc E r y b := by
  induction p with
  | point => exact (hxb (mem_singleton.mp hx)).elim
  | @cons u v w t hu e p ih =>
    rcases mem_insert.mp hx with h | h
    · subst x
      exact ⟨{u},t,v,by simp,by simpa using hu,.point u,e,p⟩
    obtain ⟨l,r,y,ht,hd,pl,he,pr⟩ := ih h hxb
    subst t
    rw [mem_union,not_or] at hu
    exact ⟨insert u l,r,y,by rw [insert_union],disjoint_insert_left.mpr ⟨hu.2,hd⟩,
      .cons hu.1 e pl,he,pr⟩

theorem uncons (p : Arc E s a b) (h : a ≠ b) :
    ∃ t : Finset V, ∃ y : V, s = insert a t ∧ a ∉ t ∧ E a y ∧ Arc E t y b := by
  cases p with
  | point => exact (h rfl).elim
  | cons ha e q => exact ⟨_,_,rfl,ha,e,q⟩

theorem card_one (p : Arc E s a a) : s.card = 1 := by
  cases p with
  | point => simp
  | cons ha _ q => exact (ha q.last).elim

/-- Record a successor at every vertex, including the edge following the path. -/
theorem record (p : Arc E s a b) (h : E b c) :
    ∃ f : V → V, f b = c ∧ Arc (fun x y => f x = y ∧ E x y) s a b := by
  induction p with
  | point => exact ⟨fun _ => c, rfl, .point _⟩
  | @cons u v w t hu e q ih =>
    obtain ⟨f,hf,pf⟩ := ih h
    refine ⟨fun x => if x = u then v else f x, ?_, .cons hu ⟨by simp,e⟩ ?_⟩
    · simpa [show w ≠ u from ne_of_mem_of_not_mem q.last hu] using hf
    · apply pf.weaken
      intro i hi j _ hij
      simpa [show i ≠ u from ne_of_mem_of_not_mem hi hu] using hij

end Arc

/-- A directed tour. The path can be read starting immediately after any given vertex. -/
structure Tour (E : V → V → Prop) (s : Finset V) (f : V → V) : Prop where
  edge : ∀ x ∈ s, E x (f x)
  run : ∀ x ∈ s, Arc (fun i j => f i = j ∧ E i j) s (f x) x

theorem Circuit.orient (p : Circuit E s) : ∃ f, Tour E s f := by
  obtain ⟨a,b,q,e⟩ := p
  obtain ⟨f,hf,pf⟩ := q.record e
  have steps (x : V) (hx : x ∈ s) :
      E x (f x) ∧ Arc (fun i j => f i = j ∧ E i j) s (f x) x := by
    by_cases hb : x = b
    · subst x
      rw [hf]
      exact ⟨e,pf⟩
    obtain ⟨l,r,y,hs,hd,pl,⟨hy,he⟩,pr⟩ := pf.cut hx hb
    rw [hy,hs,union_comm]
    exact ⟨he,pr.glue pl hd.symm ⟨hf,e⟩⟩
  exact ⟨f,fun x hx => (steps x hx).1,fun x hx => (steps x hx).2⟩

theorem Circuit.weaken (p : Circuit E s) (h : ∀ x ∈ s, ∀ y ∈ s, E x y → F x y) :
    Circuit F s := by
  obtain ⟨u,v,q,e⟩ := p
  exact ⟨u,v,q.weaken h,h v q.last u q.first e⟩

namespace Tour
variable {f : V → V}

theorem step (p : Tour E s f) (hx : x ∈ s) : f x ∈ s := (p.run x hx).first

theorem path (p : Tour E s f) (hx : x ∈ s) : Arc E s (f x) x :=
  (p.run x hx).weaken fun _ _ _ _ h => h.2

theorem pieces (p : Tour E s f) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∃ l r : Finset V, s = l ∪ r ∧ Disjoint l r ∧ Arc E l (f x) y ∧ Arc E r (f y) x := by
  obtain ⟨l,r,z,hs,hd,pl,⟨hz,_⟩,pr⟩ := (p.run x hx).cut hy (Ne.symm hne)
  subst z
  exact ⟨l,r,hs,hd,pl.weaken (fun _ _ _ _ h => h.2),pr.weaken (fun _ _ _ _ h => h.2)⟩

theorem inj (p : Tour E s f) : Set.InjOn f ↑s := by
  intro u hu v hv h
  by_contra hne
  obtain ⟨l,r,_,hd,pl,pr⟩ := p.pieces hu hv hne
  exact disjoint_left.mp hd pl.first (h.symm ▸ pr.first : f u ∈ r)

theorem full (p : Tour E s f) : s.image f = s :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => p.step h)
    (card_image_of_injOn p.inj).ge

theorem prev (p : Tour E s f) (hx : x ∈ s) : ∃ y ∈ s, f y = x :=
  mem_image.mp (show x ∈ s.image f by rw [p.full]; exact hx)

theorem fixedFree (p : Tour E s f) (hc : 1 < s.card) (hx : x ∈ s) : f x ≠ x := by
  intro h
  have q := p.path hx
  rw [h] at q
  exact (ne_of_gt hc) q.card_one

end Tour
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
    {a b c d x y : V}

theorem circuit4 (h : ({a,b,c,d} : Finset V).card = 4)
    (hab : E a b) (hbc : E b c) (hcd : E c d) (hda : E d a) :
    Circuit E {a,b,c,d} := by
  have hb : ({b,c,d} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  have ha : a ∉ ({b,c,d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm] at h
    omega
  rw [card_insert_of_notMem ha] at h
  have hbb : b ∉ ({c,d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm] at h
    have h2 : ({c,d} : Finset V).card ≤ 2 := card_le_two
    omega
  rw [card_insert_of_notMem hbb] at h
  have hcc : c ∉ ({d} : Finset V) := by
    intro hm
    rw [insert_eq_of_mem hm, card_singleton] at h
    omega
  exact ⟨a,d,.cons ha hab (.cons hbb hbc (.cons hcc hcd (.point _))),hda⟩

namespace Tour
variable {f : V → V}

theorem across (p : Tour E s f) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hxa : E x a) (hay : E a y) (hfb : E (f x) b) (hbf : E b (f y)) :
    Circuit E (insert a (insert b s)) := by
  obtain ⟨l,r,he,hd,pl,pr⟩ := p.pieces hx hy hne
  subst s
  rw [mem_union,not_or] at ha hb
  have u := pl.snoc ha.1 (sym hay)
  have v := (pr.flip sym).snoc hb.2 (sym hbf)
  have huv : Disjoint (insert a l) (insert b r) := by
    simp [disjoint_insert_left,disjoint_insert_right,ha.2,hb.1,Ne.symm hab,hd]
  have q := u.glue v huv (sym hxa)
  rw [insert_union,union_insert] at q
  exact ⟨_,_,q,sym hfb⟩

theorem separate (p : Tour E s f) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hxa : E x a) (ha' : E a (f x)) (hyb : E y b) (hb' : E b (f y)) :
    Circuit E (insert a (insert b s)) := by
  obtain ⟨l,r,he,hd,pl,pr⟩ := p.pieces hx hy hne
  subst s
  rw [mem_union,not_or] at ha hb
  have u := Arc.cons ha.1 ha' pl
  have v := Arc.cons hb.2 hb' pr
  have huv : Disjoint (insert a l) (insert b r) := by
    simp [disjoint_insert_left,disjoint_insert_right,ha.2,hb.1,Ne.symm hab,hd]
  have q := u.glue v huv hyb
  rw [insert_union,union_insert] at q
  exact ⟨_,_,q,hxa⟩

theorem extend (p : Tour E s f) (hx : x ∈ s)
    (ha : a ∉ s) (hb : b ∉ s) (hne : a ≠ b)
    (hxa : E x a) (hab : E a b) (hbf : E b (f x)) :
    Circuit E (insert a (insert b s)) :=
  ⟨a,x,.cons (by simp [ha,hne]) hab (.cons hb hbf (p.path hx)),hxa⟩

theorem skip (p : Tour E s f) (h : 1 < s.card) (hx : x ∈ s) :
    Arc E (s.erase (f x)) (f (f x)) x := by
  have hne : f x ≠ x := p.fixedFree h hx
  obtain ⟨t,z,hs,hz,⟨hff,_⟩,q⟩ := (p.run x hx).uncons hne
  rw [hs,erase_insert hz,hff]
  exact q.weaken (fun _ _ _ _ e => e.2)

theorem replace (p : Tour E s f) (h : 1 < s.card) (hx : x ∈ s)
    (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : E x a) (eab : E a b) (ebc : E b c) (ecf : E c (f (f x))) :
    Circuit E (insert a (insert b (insert c (s.erase (f x))))) := by
  exact ⟨a,x,.cons (by simp [hab,hac,ha]) eab
    (.cons (by simp [hbc,hb]) ebc (.cons (by simp [hc]) ecf (p.skip h hx))),hxa⟩

/-- The tail of a tour starting at a given point. -/
theorem fromOrigin (p : Tour E s f) (hx : x ∈ s) :
    ∃ b, Arc E s x b ∧ E b x := by
  obtain ⟨b,hb,rfl⟩ := p.prev hx
  exact ⟨b,p.path hb,p.edge b hb⟩

end Tour
end Pendant

namespace Pendant

open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t w : Finset V}
    {a b c d x y : V} {k : ℕ}

open scoped Classical in
noncomputable def nbr (E : V → V → Prop) (a : V) (s : Finset V) : Finset V :=
  s.filter (E a)

omit [DecidableEq V] in
@[simp] theorem mem_nbr : b ∈ nbr E a s ↔ b ∈ s ∧ E a b := by
  classical
  simp [nbr]

omit [DecidableEq V] in
theorem nbr_sub : nbr E a s ⊆ s := fun _ h => (mem_nbr.mp h).1

omit [DecidableEq V] in
theorem nbr_mono (h : s ⊆ t) : nbr E a s ⊆ nbr E a t :=
  fun _ hu => mem_nbr.mpr ⟨h (mem_nbr.mp hu).1,(mem_nbr.mp hu).2⟩

theorem nbr_union : nbr E a (s ∪ t) = nbr E a s ∪ nbr E a t := by
  ext i
  simp only [mem_nbr,mem_union]
  tauto

theorem nbr_sdiff : nbr E a (s \ t) = nbr E a s \ t := by
  ext i
  simp only [mem_nbr,mem_sdiff]
  tauto

theorem nbr_parts (h : t ⊆ s) :
    (nbr E a (s \ t)).card + (nbr E a t).card = (nbr E a s).card := by
  have q : Disjoint (nbr E a (s \ t)) (nbr E a t) :=
    Disjoint.mono nbr_sub nbr_sub sdiff_disjoint
  rw [← card_union_of_disjoint q,← nbr_union,sdiff_union_of_subset h]

omit [DecidableEq V] in
theorem nbr_bound : (nbr E a s).card ≤ s.card := card_le_card nbr_sub

theorem nbr_remainder (h : t ⊆ s) (hh : k ≤ (nbr E a s).card) :
    k ≤ (nbr E a (s \ t)).card + t.card :=
  hh.trans (by rw [← nbr_parts h]; exact Nat.add_le_add_left nbr_bound _)

omit [DecidableEq V] in
theorem nbr_complement (E : V → V → Prop) (a : V) (s : Finset V) :
    (nbr E a s).card + (nbr (fun i j => ¬ E i j) a s).card = s.card := by
  classical
  simpa [nbr] using (card_filter_add_card_filter_not (s := s) (E a))

theorem union_lower (hs : s ⊆ w) (ht : t ⊆ w) :
    s.card + t.card ≤ w.card + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset hs ht)) _

theorem common (h : s.card + 2 ≤ k+k)
    (ha : k ≤ (nbr E a s).card) (hb : k ≤ (nbr E b s).card) :
    1 < (nbr E a s ∩ nbr E b s).card := by
  have q := union_lower (s:=nbr E a s) (t:=nbr E b s) (w:=s) nbr_sub nbr_sub
  omega

theorem pick_different (h : 1 < s.card) (a : V) : ∃ b ∈ s, b ≠ a := by
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp h
  by_cases he : b = a
  · exact ⟨c,hc,he ▸ Ne.symm hbc⟩
  exact ⟨b,hb,he⟩

theorem disjoint_quota (T : V → Finset V) (h : s.Nonempty) (hk : 1 ≤ k)
    (hsub : ∀ x ∈ s, T x ⊆ w) (hsize : ∀ x ∈ s, k ≤ (T x).card)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (T x) (T y)) :
    s.card + k ≤ w.card + 1 := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact (not_nonempty_empty h).elim
  | @insert x s hx ih =>
    have h0 := hsub x (mem_insert_self ..)
    have h1 := hsize x (mem_insert_self ..)
    rw [card_insert_of_notMem hx]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [card_empty]
      have := card_le_card h0
      omega
    have hs' : ∀ y ∈ s, T y ⊆ w \ T x := by
      intro y hy z hz
      exact mem_sdiff.mpr ⟨hsub y (mem_insert_of_mem hy) hz,
        fun hz' => disjoint_left.mp
          (hd x (mem_insert_self ..) y (mem_insert_of_mem hy) (ne_of_mem_of_not_mem hy hx).symm) hz' hz⟩
    have hb := ih hs hs' (fun y hy => hsize y (mem_insert_of_mem hy))
      (fun y hy z hz => hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    have := card_sdiff_add_card_eq_card h0
    omega

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

/-- Symmetric relation obtained by keeping just the specified cross edges. -/
def Cross (E : V → V → Prop) (X Y : Finset V) (x y : V) : Prop :=
  (x ∈ X ∧ y ∈ Y ∧ E x y) ∨ (y ∈ X ∧ x ∈ Y ∧ E y x)

omit [DecidableEq V] in
theorem Cross.symm (e : Cross E X Y x y) : Cross E X Y y x := Or.comm.mp e

omit [DecidableEq V] in
theorem Cross.left (h : x ∈ X) (h' : y ∈ Y) (e : E x y) : Cross E X Y x y :=
  Or.inl ⟨h,h',e⟩

omit [DecidableEq V] in
theorem Cross.right (h : x ∈ X) (h' : y ∈ Y) (e : E x y) : Cross E X Y y x :=
  Or.inr ⟨h,h',e⟩

theorem Tour.colStep (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (ht : T ⊆ Y) (hy : y ∈ T) : f y ∈ U := by
  have hy' := mem_union_right U hy
  rcases p.edge y hy' with ⟨ha,_⟩|⟨ha,_⟩
  · exact (disjoint_left.mp h ha (ht hy)).elim
  exact (mem_union.mp (p.step hy')).resolve_right fun h' => disjoint_left.mp h ha (ht h')

theorem Tour.rowStep (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (hu : U ⊆ X) (hx : x ∈ U) : f x ∈ T := by
  have hx' := mem_union_left T hx
  rcases p.edge x hx' with ⟨_,ha,_⟩|⟨_,ha,_⟩
  · exact (mem_union.mp (p.step hx')).resolve_left fun h' => disjoint_left.mp h (hu h') ha
  exact (disjoint_left.mp h (hu hx) ha).elim

theorem Tour.colPrev (p : Tour (Cross E X Y) (U ∪ T) f)
    (h : Disjoint X Y) (ht : T ⊆ Y) (hy : y ∈ T) : ∃ a ∈ U, f a = y := by
  obtain ⟨a,ha,he⟩ := p.prev (mem_union_right U hy)
  refine ⟨a,(mem_union.mp ha).resolve_right ?_,he⟩
  intro ha'
  rw [← he] at hy
  rcases p.edge a ha with hh|hh
  · exact disjoint_left.mp h hh.1 (ht ha')
  exact disjoint_left.mp h hh.1 (ht hy)

namespace Jackson

def Cover (E : V → V → Prop) (X Y U : Finset V) : Prop :=
  ∃ T ⊆ Y, T.card = U.card ∧ Circuit (Cross E X Y) (U ∪ T)

theorem start (h : Disjoint X Y) (hu : U ⊆ X) (hu2 : U.card = 2)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    Cover E X Y U := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hu2
  subst U
  have ha := hu (mem_insert_self ..)
  have hb := hu (by simp : b ∈ ({a,b} : Finset V))
  obtain ⟨c,hc,d,hdd,hcd⟩ := one_lt_card.mp (common hy (hd a ha) (hd b hb))
  simp only [mem_inter,mem_nbr] at hc hdd
  have ht : ({c,d} : Finset V) ⊆ Y := by
    exact insert_subset hc.1.1 (singleton_subset_iff.mpr hdd.1.1)
  have ht2 : ({c,d} : Finset V).card = 2 := by simp [hcd]
  have hc4 : (({a,b} : Finset V) ∪ {c,d}).card = 4 := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h),hu2,ht2]
  have he : ({a,b} : Finset V) ∪ {c,d} = {a,c,b,d} := by
    ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto
  refine ⟨{c,d},ht,ht2.trans hu2.symm,?_⟩
  rw [he] at hc4 ⊢
  exact circuit4 hc4 (.left ha hc.1.1 hc.1.2) (.right hb hc.2.1 hc.2.2)
    (.left hb hdd.2.1 hdd.2.2) (.right ha hdd.1.1 hdd.1.2)

theorem no_contact (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (hn : ¬(nbr E x T).Nonempty) : Cover E X Y (insert x U) := by
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,_,_,_⟩ := one_lt_card.mp (common hy (hd x hx) (hd a ha))
  obtain ⟨d,hdd,hdc⟩ := pick_different (common hy (hd x hx) (hd _ hb)) c
  simp only [mem_inter,mem_nbr] at hc hdd
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',hc.1.2⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',hdd.1.2⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc.1.1))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd.1.1))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc.1.1)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd.1.1)
  have q := p.replace hs hah nc nx nd hxc.symm hdc.symm hxd
    (.left ha hc.2.1 hc.2.2) (.right hx hc.1.1 hc.1.2)
    (.left hx hdd.1.1 hdd.1.2) (.right hb hdd.2.1 hdd.2.2)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc.1.1 (insert_subset hdd.1.1 (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

end Jackson
end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

namespace Jackson

theorem add_row (ht : T ⊆ Y) (htc : T.card = U.card) (hxu : x ∉ U)
    (hy : y ∈ Y \ T) (q : Circuit (Cross E X Y) (insert x (insert y (U ∪ T)))) :
    Cover E X Y (insert x U) := by
  have h := mem_sdiff.mp hy
  refine ⟨insert y T,insert_subset h.1 ht,?_,?_⟩
  · rw [card_insert_of_notMem h.2,card_insert_of_notMem hxu,htc]
  rw [insert_union,union_insert]
  exact q

theorem enlarge (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (huk : U.card < k) (htc : T.card = U.card)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f) :
    Cover E X Y (insert x U) := by
  by_cases hn : (nbr E x T).Nonempty
  · by_contra hfail
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : k - T.card ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count := disjoint_quota G hn (show 1 ≤ k - T.card by omega) hs hsize hdis
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    omega
  exact no_contact h hu ht hu2 htc hy hd hx hxu p hn

theorem cover (h : Disjoint X Y) (hu : U ⊆ X) (hu2 : 2 ≤ U.card) (huk : U.card ≤ k)
    (hy : Y.card + 2 ≤ k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    Cover E X Y U := by
  induction U using Finset.induction_on with
  | empty => simp at hu2
  | @insert x U hxu ih =>
    rcases hu2.eq_or_lt with h2|hgt
    · exact start h hu h2.symm hy hd
    have hu' : U ⊆ X := Subset.trans (subset_insert ..) hu
    rw [card_insert_of_notMem hxu] at hgt huk
    obtain ⟨T,ht,htc,q⟩ := ih hu' (by omega) (by omega)
    obtain ⟨f,p⟩ := q.orient
    exact enlarge h hu' ht (by omega) (by omega) htc hy hd
      (hu (mem_insert_self ..)) hxu p

end Jackson

/-- Jackson's bipartite cycle theorem, in the range used here. -/
theorem jackson (sym : ∀ ⦃a b⦄, E a b → E b a) (h : Disjoint X Y)
    (h2 : 2 ≤ X.card) (hk : X.card ≤ k) (hy : Y.card + 2 ≤ k+k)
    (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card) :
    ∃ T ⊆ Y, T.card = X.card ∧ Circuit E (X ∪ T) := by
  obtain ⟨T,ht,htc,q⟩ := Jackson.cover h (Subset.refl X) h2 hk hy hd
  refine ⟨T,ht,htc,q.weaken ?_⟩
  intro i _ j _ e
  exact e.elim (fun h' => h'.2.2) (fun h' => sym h'.2.2)

end Pendant

namespace Pendant
open Finset

/-- Only colors of pairs of distinct vertices will matter. -/
structure Paint (V : Type) where
  col : V → V → Bool
  swap : ∀ a b, col a b = col b a

variable {V : Type} {p : Paint V} {c : Bool} {x y : V}

def Paint.E (p : Paint V) (c : Bool) (x y : V) : Prop := p.col x y = c

theorem Paint.sym (p : Paint V) (c : Bool) ⦃x y : V⦄ (h : p.E c x y) : p.E c y x :=
  (p.swap y x).trans h

theorem Paint.opp (p : Paint V) (c : Bool) (x y : V) : p.E (!c) x y ↔ ¬ p.E c x y := by
  unfold Paint.E
  cases c <;> cases p.col x y <;> decide

variable [DecidableEq V] {S A B : Finset V} {n : ℕ}

omit [DecidableEq V] in
theorem Paint.split (p : Paint V) (c : Bool) (x : V) (A : Finset V) :
    (nbr (p.E c) x A).card + (nbr (p.E (!c)) x A).card = A.card := by
  have he : nbr (p.E (!c)) x A = nbr (fun i j => ¬ p.E c i j) x A := by
    ext i; simp only [mem_nbr,p.opp]
  rw [he]
  exact nbr_complement _ _ _

def HasCycle (E : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ∃ A ⊆ S, A.card = n ∧ Circuit E A

def ForcesCycle (p : Paint V) (S : Finset V) (n : ℕ) : Prop :=
  ∃ c, HasCycle (p.E c) S n

theorem hasCycle4 {E : V → V → Prop} {a b d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (eab : E a b) (ebd : E b d) (ede : E d e) (eea : E e a) : HasCycle E S 4 := by
  have hc : ({a,b,d,e} : Finset V).card = 4 := by simp [hab,had,hae,hbd,hbe,hde]
  exact ⟨_,insert_subset ha (insert_subset hb (insert_subset hd
    (singleton_subset_iff.mpr he))),hc,circuit4 hc eab ebd ede eea⟩

theorem monoTriangle (p : Paint V) (hs : 6 ≤ S.card) :
    ∃ c, ∃ T ⊆ S, T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → p.E c a b := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have ha : ∃ c, 3 ≤ (nbr (p.E c) x (S.erase x)).card := by
    have h := p.split false x (S.erase x)
    rw [card_erase_of_mem hx] at h
    by_cases hb : 3 ≤ (nbr (p.E false) x (S.erase x)).card
    · exact ⟨false,hb⟩
    exact ⟨!false,by omega⟩
  obtain ⟨c,hc⟩ := ha
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq hc
  have ht' : T ⊆ S := Subset.trans ht (Subset.trans nbr_sub (erase_subset ..))
  by_cases h : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ p.E c a b
  · obtain ⟨a,ha,b,hb,hab,e⟩ := h
    obtain ⟨hx',exa⟩ := mem_nbr.mp (ht ha)
    obtain ⟨hx'',exb⟩ := mem_nbr.mp (ht hb)
    have hxa := (mem_erase.mp hx').1.symm
    have hxb := (mem_erase.mp hx'').1.symm
    refine ⟨c,{x,a,b},insert_subset hx (insert_subset (ht' ha)
      (singleton_subset_iff.mpr (ht' hb))),by simp [hxa,hxb,hab],?_⟩
    intro i hi j hj he
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (he rfl).elim | assumption | apply p.sym; assumption
  exact ⟨!c,T,ht',ht3,fun a ha b hb hab =>
    (p.opp c a b).mpr (fun e => h ⟨a,ha,b,hb,hab,e⟩)⟩

theorem twoOutside (h : ¬ ForcesCycle p S 4) (hs : A ⊆ S)
    (hx : x ∈ S \ A) (hy : y ∈ S \ A) (hxy : x ≠ y) (c : Bool) :
    (nbr (p.E c) x A ∩ nbr (p.E c) y A).card ≤ 1 := by
  by_contra! hc
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  simp only [mem_inter,mem_nbr] at ha hb
  obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
  obtain ⟨hys,hya⟩ := mem_sdiff.mp hy
  exact h ⟨c,hasCycle4 hxs (hs ha.1.1) hys (hs hb.1.1)
    (ne_of_mem_of_not_mem ha.1.1 hxa).symm hxy (ne_of_mem_of_not_mem hb.1.1 hxa).symm
    (ne_of_mem_of_not_mem ha.1.1 hya) hab (ne_of_mem_of_not_mem hb.1.1 hya).symm
    ha.1.2 (p.sym c ha.2.2) hb.2.2 (p.sym c hb.1.2)⟩

theorem cycleFour (p : Paint V) (hs : 6 ≤ S.card) : ForcesCycle p S 4 := by
  by_contra h
  obtain ⟨c,A,ha,h3,htri⟩ := monoTriangle p hs
  have many (x) (hx : x ∈ S \ A) : 2 ≤ (nbr (p.E (!c)) x A).card := by
    have hc := p.split c x A
    by_contra! hf
    obtain ⟨a,haa,b,hb,hab⟩ := one_lt_card.mp (show 1 < (nbr (p.E c) x A).card by omega)
    obtain ⟨haA,exa⟩ := mem_nbr.mp haa
    obtain ⟨hbA,exb⟩ := mem_nbr.mp hb
    have hsub := insert_subset haA (singleton_subset_iff.mpr hbA)
    have hpos := card_sdiff_add_card_eq_card hsub
    rw [card_pair hab] at hpos
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (A \ {a,b}).card by omega)
    obtain ⟨hdA,hda⟩ := mem_sdiff.mp hd
    simp only [mem_insert,mem_singleton,not_or] at hda
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    exact h ⟨c,hasCycle4 hxs (ha haA) (ha hdA) (ha hbA)
      (ne_of_mem_of_not_mem haA hxa).symm (ne_of_mem_of_not_mem hdA hxa).symm
      (ne_of_mem_of_not_mem hbA hxa).symm (Ne.symm hda.1) hab hda.2 exa
      (htri _ haA _ hdA (Ne.symm hda.1)) (htri _ hdA _ hbA hda.2) (p.sym c exb)⟩
  have sep (x) (hx : x ∈ S \ A) (y) (hy : y ∈ S \ A) (hxy : x ≠ y) :
      ∃ a ∈ A, p.E c x a ∧ p.E (!c) y a := by
    by_contra hf
    have hsub : nbr (p.E (!c)) y A ⊆ nbr (p.E (!c)) x A ∩ nbr (p.E (!c)) y A := by
      intro i hi
      have hm := mem_nbr.mp hi
      exact mem_inter.mpr ⟨mem_nbr.mpr ⟨hm.1,(p.opp c _ _).mpr
        (fun e => hf ⟨_,hm.1,e,hm.2⟩)⟩,hi⟩
    exact (show ¬ (2:ℕ) ≤ 1 by decide)
      ((many y hy).trans ((card_le_card hsub).trans (twoOutside h ha hx hy hxy (!c))))
  have blue (x) (hx : x ∈ S \ A) (y) (hy : y ∈ S \ A) (hxy : x ≠ y) : p.E (!c) x y := by
    rw [p.opp]
    intro e
    obtain ⟨a,haA,exa,_⟩ := sep x hx y hy hxy
    obtain ⟨b,hbA,eyb,exb⟩ := sep y hy x hx hxy.symm
    have hab : a ≠ b := by
      intro he; subst b; exact (p.opp c _ _).mp exb exa
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    obtain ⟨hys,hya⟩ := mem_sdiff.mp hy
    exact h ⟨c,hasCycle4 hxs (ha haA) (ha hbA) hys (ne_of_mem_of_not_mem haA hxa).symm
      (ne_of_mem_of_not_mem hbA hxa).symm hxy hab (ne_of_mem_of_not_mem haA hya)
      (ne_of_mem_of_not_mem hbA hya) exa (htri a haA b hbA hab) (p.sym c eyb) (p.sym c e)⟩
  have hc := card_sdiff_add_card_eq_card ha
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq (show 3 ≤ (S \ A).card by omega)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht3
  have hx := ht (mem_insert_self ..)
  have hy := ht (by simp : y ∈ ({x,y,z} : Finset V))
  have hz := ht (by simp : z ∈ ({x,y,z} : Finset V))
  have hj := union_lower (s:=nbr (p.E (!c)) x A) (t:=nbr (p.E (!c)) y A)
    (w:=A) nbr_sub nbr_sub
  have := many x hx
  have := many y hy
  obtain ⟨a,haa⟩ := card_pos.mp (show 0 < (nbr (p.E (!c)) x A ∩
    nbr (p.E (!c)) y A).card by omega)
  simp only [mem_inter,mem_nbr] at haa
  have ne (b) (hb : b ∈ S \ A) : a ≠ b := ne_of_mem_of_not_mem haa.1.1 (mem_sdiff.mp hb).2
  exact h ⟨!c,hasCycle4 (ha haa.1.1) (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1
    (mem_sdiff.mp hy).1 (ne x hx) (ne z hz) (ne y hy) hxz hxy hyz.symm
    (p.sym _ haa.1.2) (blue x hx z hz hxz) (blue z hz y hy hyz.symm) haa.2.2⟩

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {p : Paint V} {S C X Y : Finset V}
    {k l : ℕ} {c : Bool} {x : V}

/-- A monochromatic cycle, a chosen vertex on it, and at least l same-color
neighbors off the cycle. -/
def Found (p : Paint V) (S : Finset V) (k l : ℕ) : Prop :=
  ∃ c, ∃ C ⊆ S, C.card = 2*k ∧ Circuit (p.E c) C ∧
    ∃ x ∈ C, l ≤ (nbr (p.E c) x (S \ C)).card

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

theorem Tour.twoSteps (t : Tour E C f) (hc : 2 < C.card) (ha : a ∈ C) :
    f (f a) ≠ a := by
  intro h
  have q := t.skip (by omega) ha
  rw [h] at q
  have hq := q.card_one
  rw [card_erase_of_mem (t.step ha)] at hq
  omega

theorem Arc.closed (q : Arc E C a b) (h : a ∈ A)
    (hstep : ∀ i ∈ A, ∀ j, E i j → j ∈ A) : C ⊆ A := by
  induction q with
  | point => exact singleton_subset_iff.mpr h
  | cons _ e _ ih => exact insert_subset h (ih (hstep _ h _ e))

theorem Tour.closed (t : Tour E C f) (ha : a ∈ C) (h : a ∈ A)
    (hstep : ∀ i ∈ A, f i ∈ A) : C ⊆ A :=
  (t.run a ha).closed (hstep _ h) (fun i hi _ e => e.1 ▸ hstep i hi)

theorem Tour.threeSteps (t : Tour E C f) (hc : 3 < C.card) (ha : a ∈ C) :
    f (f (f a)) ≠ a := by
  intro h
  have hsub : C ⊆ {a,f a,f (f a)} := by
    apply t.closed ha (mem_insert_self ..)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [h]
  exact (Nat.not_le_of_gt hc) ((card_le_card hsub).trans card_le_three)

theorem crossing (p : Paint V) (c : Bool) (ha : A ⊆ S) (hb : B ⊆ S)
    (hab : Disjoint A B) (h2 : 2 ≤ A.card) (he : A.card = r)
    (hbound : B.card + 2 ≤ r+r) (hd : ∀ a ∈ A, r ≤ (nbr (p.E c) a B).card) :
    ForcesCycle p S (2*r) := by
  obtain ⟨T,ht,htc,q⟩ := jackson (p.sym c) hab h2 he.le hbound hd
  refine ⟨c,_,union_subset ha (Subset.trans ht hb),?_,q⟩
  rw [card_union_of_disjoint (Disjoint.mono_right ht hab),htc,he]
  omega

/-- Data in one step of the even-cycle induction, assuming failure at the longer length. -/
structure Blocked (p : Paint V) (c : Bool) (S C Z : Finset V) (f : V → V) (r : ℕ) : Prop where
  tour : Tour (p.E c) C f
  subset : C ⊆ S
  outside : Z ⊆ S
  apart : Disjoint C Z
  size : C.card = 2*r
  extra : Z.card = r+3
  small : 2 ≤ r
  bad : ¬ ForcesCycle p S (2*(r+1))

namespace Blocked
variable (h : Blocked p c S C Z f r)
include h

theorem out (hx : x ∈ Z) : x ∉ C := disjoint_right.mp h.apart hx

theorem forbid (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (hc : Circuit (p.E c) (insert u (insert v C))) : False := by
  apply h.bad
  refine ⟨c,_,insert_subset (h.outside hu) (insert_subset (h.outside hv) h.subset),?_,hc⟩
  rw [card_insert_of_notMem (by simp [hne,h.out hu]),card_insert_of_notMem (h.out hv),h.size]
  omega

theorem insert2 (ha : a ∈ C) (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ea : p.E c u a) (euv : p.E c u v) (eb : p.E c v (f a)) : False :=
  h.forbid hu hv hne (h.tour.extend ha (h.out hu) (h.out hv) hne (p.sym c ea) euv eb)

theorem shift (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ha : a ∈ C) (hb : b ∈ C)
    (ea : p.E c u a) (ea' : p.E c v (f a))
    (eb : p.E c u b) (eb' : p.E c v (f b)) : a = b := by
  by_contra hn
  exact h.forbid hu hv hne (h.tour.across (p.sym c) ha hb hn (h.out hu) (h.out hv)
    hne (p.sym c ea) eb (p.sym c ea') eb')

theorem twinInsert (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (ha : a ∈ C) (hb : b ∈ C)
    (ea : p.E c u a) (ea' : p.E c u (f a))
    (eb : p.E c v b) (eb' : p.E c v (f b)) : a = b := by
  by_contra hn
  exact h.forbid hu hv hne (h.tour.separate ha hb hn (h.out hu) (h.out hv)
    hne (p.sym c ea) ea' (p.sym c eb) eb')

theorem gapTwo (ha : a ∈ C) (hu : u ∈ Z) (hx : x ∈ Z) (hv : v ∈ Z)
    (hux : u ≠ x) (huv : u ≠ v) (hxv : x ≠ v)
    (ea : p.E c u a) (eux : p.E c x u) (exv : p.E c x v)
    (eb : p.E c v (f (f a))) : False := by
  have hc := h.size
  have hr := h.small
  have q := h.tour.replace (by omega) ha (h.out hu) (h.out hx) (h.out hv)
    hux huv hxv (p.sym c ea) (p.sym c eux) exv eb
  apply h.bad
  refine ⟨c,_,insert_subset (h.outside hu) (insert_subset (h.outside hx)
    (insert_subset (h.outside hv) (Subset.trans (erase_subset ..) h.subset))),?_,q⟩
  rw [card_insert_of_notMem (by simp [hux,huv,h.out hu]),
    card_insert_of_notMem (by simp [hxv,h.out hx]),card_insert_of_notMem (by simp [h.out hv]),
    card_erase_of_mem (h.tour.step ha)]
  omega

theorem threeHigh :
    ∃ H ⊆ Z, 3 ≤ H.card ∧ ∀ x ∈ H, r ≤ (nbr (p.E c) x C).card := by
  classical
  let W := Z.filter fun x => r+1 ≤ (nbr (p.E (!c)) x C).card
  have hw : W ⊆ Z := filter_subset ..
  have hc := h.size
  have hr := h.small
  have low : W.card ≤ r := by
    by_contra! hl
    obtain ⟨A,ha,he⟩ := exists_subset_card_eq (show r+1 ≤ W.card by omega)
    have hsub := Subset.trans ha hw
    apply h.bad
    exact crossing p (!c) (Subset.trans hsub h.outside) h.subset
      (Disjoint.mono_left hsub h.apart.symm) (by omega) he (by omega)
      (fun x hx => (mem_filter.mp (ha hx)).2)
  have := h.extra
  refine ⟨Z \ W,sdiff_subset,by rw [card_sdiff_of_subset hw]; omega,?_⟩
  intro x hx
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hx
  have hf : ¬r+1 ≤ (nbr (p.E (!c)) x C).card := fun he => hn (mem_filter.mpr ⟨hz,he⟩)
  have := p.split c x C
  omega

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B H : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

omit [DecidableEq V] in
theorem sameKind (P : V → Prop) (h : 3 ≤ H.card) :
    ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ((P u ∧ P v) ∨ (¬P u ∧ ¬P v)) := by
  classical
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq h
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp htc
  have hi := ht (mem_insert_self ..)
  have hj := ht (by simp : j ∈ ({i,j,k} : Finset V))
  have hk := ht (by simp : k ∈ ({i,j,k} : Finset V))
  by_cases pi : P i
  · by_cases pj : P j
    · exact ⟨i,hi,j,hj,hij,.inl ⟨pi,pj⟩⟩
    by_cases pk : P k
    · exact ⟨i,hi,k,hk,hik,.inl ⟨pi,pk⟩⟩
    exact ⟨j,hj,k,hk,hjk,.inr ⟨pj,pk⟩⟩
  by_cases pj : P j
  · by_cases pk : P k
    · exact ⟨j,hj,k,hk,hjk,.inl ⟨pj,pk⟩⟩
    exact ⟨i,hi,k,hk,hik,.inr ⟨pi,pk⟩⟩
  exact ⟨i,hi,j,hj,hij,.inr ⟨pi,pj⟩⟩

structure Twins (p : Paint V) (c : Bool) (C Z : Finset V) (f : V → V) (r : ℕ)
    (u v : V) (A : Finset V) : Prop where
  left : u ∈ Z
  right : v ∈ Z
  ne : u ≠ v
  sub : A ⊆ C
  size : A.card = r
  onL : ∀ a ∈ C, p.E c u a ↔ a ∈ A
  onR : ∀ a ∈ C, p.E c v a ↔ a ∈ A
  rare : (A ∩ A.image f).card ≤ 1

namespace Blocked

variable (h : Blocked p c S C Z f r)
include h

theorem imageIn (ha : A ⊆ C) : A.image f ⊆ C :=
  image_subset_iff.mpr fun _ hi => h.tour.step (ha hi)

theorem imageSize (ha : A ⊆ C) : (A.image f).card = A.card :=
  card_image_of_injOn (fun _ hi _ hj => h.tour.inj (ha hi) (ha hj))

theorem halfBound (ha : A ⊆ C) (hrare : (A ∩ A.image f).card ≤ 1) : A.card ≤ r := by
  have h1 := union_lower ha (h.imageIn ha)
  rw [h.imageSize ha,h.size] at h1
  omega

theorem alternating (ha : A ⊆ C) (hc : r ≤ A.card) (hi : ∀ a ∈ A, f a ∉ A) :
    ∀ a ∈ C, f a ∈ A ↔ a ∉ A := by
  have he : A.image f = C \ A := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a,haa,rfl⟩ := mem_image.mp hb
      exact mem_sdiff.mpr ⟨h.tour.step (ha haa),hi a haa⟩
    rw [h.imageSize ha,card_sdiff_of_subset ha,h.size]
    omega
  intro i hic
  refine ⟨fun hf him => hi i him hf,?_⟩
  intro hn
  by_contra hf
  have hm : f i ∈ A.image f := he.symm ▸ (mem_sdiff.mpr ⟨h.tour.step hic,hf⟩ : f i ∈ C \ A)
  obtain ⟨j,hj,hij⟩ := mem_image.mp hm
  exact hn (h.tour.inj (ha hj) hic hij ▸ hj)

theorem twin_independent (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (huc : r ≤ (nbr (p.E c) u C).card) (hvc : r ≤ (nbr (p.E c) v C).card)
    (hui : ¬ ∃ a ∈ C, p.E c u a ∧ p.E c u (f a))
    (hvi : ¬ ∃ a ∈ C, p.E c v a ∧ p.E c v (f a)) :
    ∃ A, Twins p c C Z f r u v A := by
  let A := nbr (p.E c) u C
  let B := nbr (p.E c) v C
  have ha : A ⊆ C := nbr_sub
  have hb : B ⊆ C := nbr_sub
  have ia : ∀ a ∈ A, f a ∉ A := fun a hi hj =>
    hui ⟨a,ha hi,(mem_nbr.mp hi).2,(mem_nbr.mp hj).2⟩
  have ib : ∀ b ∈ B, f b ∉ B := fun b hi hj =>
    hvi ⟨b,hb hi,(mem_nbr.mp hi).2,(mem_nbr.mp hj).2⟩
  have hrare : (A ∩ A.image f).card ≤ 1 := by
    have hd : Disjoint A (A.image f) := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      exact ia j hj hi
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
    decide
  have hc : A.card = r := le_antisymm (h.halfBound ha hrare) huc
  have hab : A ⊆ B := by
    intro i hi
    by_contra hn
    have hf := (h.alternating hb hvc ib i (ha hi)).mpr hn
    have ha' := (h.alternating ha huc ia (f i) (h.tour.step (ha hi))).mpr (ia _ hi)
    have hb' := (h.alternating hb hvc ib (f (f i)) (ha ha')).mpr (ib _ hf)
    have hs := h.size
    have ht := h.small
    exact h.tour.twoSteps (by omega) (ha hi) (h.shift hu hv hne (ha hi) (ha ha')
      (mem_nbr.mp hi).2 (mem_nbr.mp hf).2 (mem_nbr.mp ha').2 (mem_nbr.mp hb').2).symm
  have he : A = B := by
    apply eq_of_subset_of_card_le hab
    have hdis : Disjoint B (B.image f) := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      exact ib j hj hi
    rw [hc]
    exact h.halfBound hb (by simp [disjoint_iff_inter_eq_empty.mp hdis])
  refine ⟨A,hu,hv,hne,ha,hc,?_,?_,hrare⟩
  · intro i hi; simp [A,hi]
  · intro i hi; rw [he]; simp [B,hi]

theorem twin_adjacent (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v)
    (huc : r ≤ (nbr (p.E c) u C).card) (hvc : r ≤ (nbr (p.E c) v C).card)
    (hui : ∃ a ∈ C, p.E c u a ∧ p.E c u (f a))
    (hvi : ∃ a ∈ C, p.E c v a ∧ p.E c v (f a)) :
    ∃ A, Twins p c C Z f r u v A := by
  obtain ⟨i,hi,eu,eu'⟩ := hui
  obtain ⟨j,hj,ev,ev'⟩ := hvi
  have hij := h.twinInsert hu hv hne hi hj eu eu' ev ev'
  subst j
  let A := nbr (p.E c) u C ∪ nbr (p.E c) v C
  have ha : A ⊆ C := union_subset nbr_sub nbr_sub
  have hrare : (A ∩ A.image f).card ≤ 1 := by
    haveI : Nonempty V := ⟨i⟩
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨f i,?_⟩
    intro z hz
    obtain ⟨hz',hi'⟩ := mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi'
    have hw' := ha hw
    suffices eq : w = i by simp [eq]
    rcases mem_union.mp hw with hw|hw <;> rcases mem_union.mp hz' with hz'|hz'
    · exact h.twinInsert hu hv hne hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 ev ev'
    · exact h.shift hu hv hne hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 eu ev'
    · exact h.shift hv hu hne.symm hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 ev eu'
    · exact h.twinInsert hv hu hne.symm hw' hi (mem_nbr.mp hw).2 (mem_nbr.mp hz').2 eu eu'
  have hc := h.halfBound ha hrare
  have hlu : nbr (p.E c) u C = A :=
    eq_of_subset_of_card_le subset_union_left (hc.trans huc)
  have hlv : nbr (p.E c) v C = A :=
    eq_of_subset_of_card_le subset_union_right (hc.trans hvc)
  refine ⟨A,hu,hv,hne,ha,le_antisymm hc (by rw [← hlu]; exact huc),?_,?_,hrare⟩
  · intro z hz; rw [← hlu]; simp [hz]
  · intro z hz; rw [← hlv]; simp [hz]

theorem twins : ∃ u v A, Twins p c C Z f r u v A := by
  obtain ⟨H,hs,hc,hh⟩ := h.threeHigh
  obtain ⟨u,hu,v,hv,hn,hx⟩ := sameKind (fun x => ∃ a ∈ C, p.E c x a ∧ p.E c x (f a)) hc
  refine ⟨u,v,?_⟩
  rcases hx with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact h.twin_adjacent (hs hu) (hs hv) hn (hh _ hu) (hh _ hv) hi hj
  exact h.twin_independent (hs hu) (hs hv) hn (hh _ hu) (hh _ hv) hi hj

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

theorem hexagon {E : V → V → Prop} {i j l d e g : V}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hd' : d ∈ B) (he : e ∈ B) (hg : g ∈ B) (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (eid : E i d) (edj : E d j) (eje : E j e) (eel : E e l) (elg : E l g) (egi : E g i) :
    HasCycle E S 6 := by
  have hn (s) (hs : s ∈ A) (t) (ht : t ∈ B) : s ≠ t :=
    ne_of_mem_of_not_mem hs (disjoint_right.mp hd ht)
  have h1 := hn i hi d hd'
  have h2 := hn i hi e he
  have h3 := hn i hi g hg
  have h4 := (hn j hj d hd').symm
  have h5 := hn j hj e he
  have h6 := hn j hj g hg
  have h7 := (hn l hl d hd').symm
  have h8 := (hn l hl e he).symm
  have h9 := hn l hl g hg
  refine ⟨{i,d,j,e,l,g},insert_subset (ha hi) (insert_subset (hb hd')
    (insert_subset (ha hj) (insert_subset (hb he)
    (insert_subset (ha hl) (singleton_subset_iff.mpr (hb hg)))))),?_,i,g,?_,egi⟩
  · simp [hij,hil,hjl,hde,hdg,heg,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact .cons (by simp [h1,h2,h3,hij,hil]) eid
    (.cons (by simp [h4,h7,hde,hdg]) edj
    (.cons (by simp [h5,h6,hjl]) eje
    (.cons (by simp [h8,heg]) eel (.cons (by simp [h9]) elg (.point _)))))

namespace Blocked
variable (h : Blocked p c S C Z f r) (t : Twins p c C Z f r u v A)
include h t

theorem spacing (hn : ∀ i ∈ A, f (f i) ∉ A) :
    r = 2 ∧ ∃ i ∈ A, f i ∈ A := by
  let B := A.image f
  have hB := h.imageIn t.sub
  have hC : A ∪ B.image f = C := by
    have hd : Disjoint A (B.image f) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hn i hi hz
    apply eq_of_subset_of_card_le (union_subset t.sub (h.imageIn hB))
    rw [card_union_of_disjoint hd,h.imageSize hB,h.imageSize t.sub,h.size,t.size]
    omega
  have hm : B ⊆ (A ∩ B) ∪ (A ∩ B).image f := by
    intro z hz
    have hzC := hB hz
    rw [← hC] at hzC
    rcases mem_union.mp hzC with hzA|hzF
    · exact mem_union_left _ (mem_inter.mpr ⟨hzA,hz⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hzF
    obtain ⟨j,hj,hij⟩ := mem_image.mp hz
    have he : j = i := h.tour.inj (t.sub hj) (hB hi) hij
    subst j
    exact mem_union_right _ (mem_image_of_mem f (mem_inter.mpr ⟨hj,hi⟩))
  have hle := (card_le_card hm).trans (card_union_le ..)
  have hc : B.card = r := (h.imageSize t.sub).trans t.size
  have hi : ((A ∩ B).image f).card ≤ (A ∩ B).card := card_image_le
  have hr : (A ∩ B).card ≤ 1 := t.rare
  have := h.small
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxb
  exact ⟨by omega,i,hi,hxa⟩

theorem exceptional (hr : r = 2) (ha : a ∈ A) (hb : f a ∈ A)
    (hx : x ∈ Z) (hxu : x ≠ u) (hxv : x ≠ v)
    (exu : p.E c x u) (exv : p.E c x v) : False := by
  subst r
  have hc : C.card = 4 := h.size
  have hca := t.sub ha
  have hcb := t.sub hb
  have hcc := h.tour.step hcb
  have hcd := h.tour.step hcc
  have hab := (h.tour.fixedFree (by omega) hca).symm
  have hac := (h.tour.twoSteps (by omega) hca).symm
  have had := (h.tour.threeSteps (by omega) hca).symm
  have hbc := (h.tour.fixedFree (by omega) hcb).symm
  have hbd := (h.tour.twoSteps (by omega) hcb).symm
  have hcd' := (h.tour.fixedFree (by omega) hcc).symm
  have hfull : ({a,f a,f (f a),f (f (f a))} : Finset V) = C := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hca (insert_subset hcb
        (insert_subset hcc (singleton_subset_iff.mpr hcd)))
    simp [hc,hab,hac,had,hbc,hbd,hcd']
  have hlast : f (f (f (f a))) = a := by
    have h4 := h.tour.step hcd
    rw [← hfull] at h4
    simp only [mem_insert,mem_singleton] at h4
    rcases h4 with he|he|he|he
    · exact he
    · exact (had (h.tour.inj hcd hca he).symm).elim
    · exact (hbd (h.tour.inj hcd hcb he).symm).elim
    exact (hcd' (h.tour.inj hcd hcc he).symm).elim
  have hA : ({a,f a} : Finset V) = A :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair hab,t.size])
  have eua := (t.onL _ hca).mpr ha
  have eub := (t.onL _ hcb).mpr hb
  have evb := (t.onR _ hcb).mpr hb
  have euc : p.E (!c) u (f (f a)) := by
    rw [p.opp,t.onL _ hcc,← hA]; simp [hac.symm,hbc.symm]
  have eud : p.E (!c) u (f (f (f a))) := by
    rw [p.opp,t.onL _ hcd,← hA]; simp [had.symm,hbd.symm]
  have exa : p.E (!c) x a := (p.opp _ _ _).mpr
    fun he => h.insert2 hca hx t.left hxu he exu eub
  have exb : p.E (!c) x (f a) := (p.opp _ _ _).mpr
    fun he => h.insert2 hca t.left hx hxu.symm eua (p.sym _ exu) he
  have exc : p.E (!c) x (f (f a)) := (p.opp _ _ _).mpr
    fun he => h.insert2 hcb t.left hx hxu.symm eub (p.sym _ exu) he
  have exd : p.E (!c) x (f (f (f a))) := (p.opp _ _ _).mpr
    fun he => h.insert2 hcd hx t.left hxu he exu (hlast.symm ▸ eua)
  have hthree : ({u,v,x} : Finset V).card ≤ 3 := card_le_three
  have := h.extra
  have hsub := insert_subset t.left (insert_subset t.right (singleton_subset_iff.mpr hx))
  have := card_sdiff_add_card_eq_card hsub
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Z \ {u,v,x}).card by omega)
  obtain ⟨hwz,hne⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at hne
  have hwu : w ≠ u := hne.1
  have hwv : w ≠ v := hne.2.1
  have hwx : w ≠ x := hne.2.2
  by_cases hw1 : p.E c w a ∧ p.E c w (f a)
  · have hdis : Disjoint (insert x C) ({u,v,w} : Finset V) := by
      rw [disjoint_insert_left]
      exact ⟨by simp [hxu,hxv,hwx.symm],Disjoint.mono_right
        (insert_subset t.left (insert_subset t.right (singleton_subset_iff.mpr hwz))) h.apart⟩
    exact h.bad ⟨c,hexagon (insert_subset (h.outside hx) h.subset)
      (insert_subset (h.outside t.left) (insert_subset (h.outside t.right)
        (singleton_subset_iff.mpr (h.outside hwz)))) hdis (mem_insert_of_mem hca)
      (mem_insert_self ..) (mem_insert_of_mem hcb) (ne_of_mem_of_not_mem hca (h.out hx))
      hab (ne_of_mem_of_not_mem hcb (h.out hx)).symm (mem_insert_self ..)
      (by simp : v ∈ ({u,v,w} : Finset V)) (by simp : w ∈ ({u,v,w} : Finset V))
      t.ne hwu.symm hwv.symm (p.sym c eua) (p.sym c exu) exv evb (p.sym c hw1.2) hw1.1⟩
  have hα : ∃ i, (i = a ∨ i = f a) ∧ p.E (!c) w i := by
    by_cases hi : p.E c w a
    · exact ⟨_,.inr rfl,(p.opp _ _ _).mpr (fun he => hw1 ⟨hi,he⟩)⟩
    exact ⟨_,.inl rfl,(p.opp _ _ _).mpr hi⟩
  have hγ : ∃ j l, ((j = f (f a) ∧ l = f (f (f a))) ∨
      (j = f (f (f a)) ∧ l = f (f a))) ∧ p.E (!c) w j := by
    by_cases hi : p.E c w (f (f a))
    · refine ⟨_,_,.inr ⟨rfl,rfl⟩,(p.opp _ _ _).mpr ?_⟩
      exact fun he => hac (h.twinInsert t.left hwz hwu.symm hca hcc eua eub hi he)
    exact ⟨_,_,.inl ⟨rfl,rfl⟩,(p.opp _ _ _).mpr hi⟩
  obtain ⟨i,hi,ewi⟩ := hα
  obtain ⟨j,l,hjl,ewj⟩ := hγ
  have aux : i ∈ C ∧ j ∈ C ∧ l ∈ C ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ p.E (!c) x i ∧
      p.E (!c) u j ∧ p.E (!c) u l ∧ p.E (!c) x l := by
    rcases hi with rfl|rfl <;> rcases hjl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [hca,hcb,hcc,hcd,hac,had,hbc,hbd,hcd',hcd'.symm,exa,exb,exc,exd,euc,eud]
  obtain ⟨hi',hj',hl',hij,hil,hjl',exi,euj,eul,exl⟩ := aux
  exact h.bad ⟨!c,hexagon h.outside h.subset h.apart.symm hx hwz t.left hwx.symm hxu hwu
    hi' hj' hl' hij hil hjl' exi (p.sym _ ewi) ewj (p.sym _ euj) eul (p.sym _ exl)⟩

end Blocked
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {S C Z A B : Finset V}
    {p : Paint V} {c : Bool} {f : V → V} {r : ℕ} {a b u v x y : V}

namespace Blocked
variable (h : Blocked p c S C Z f r) (t : Twins p c C Z f r u v A)
include h t

theorem notBoth (hx : x ∈ Z) (hxu : x ≠ u) (hxv : x ≠ v)
    (exu : p.E c x u) (exv : p.E c x v) : False := by
  have hn (a) (ha : a ∈ A) (hb : f (f a) ∈ A) : False :=
    h.gapTwo (t.sub ha) t.left hx t.right hxu.symm t.ne hxv
      ((t.onL _ (t.sub ha)).mpr ha) exu exv ((t.onR _ (t.sub hb)).mpr hb)
  obtain ⟨hr,i,hi,hfi⟩ := h.spacing t hn
  exact h.exceptional t hr hi hfi hx hxu hxv exu exv

theorem few (hx : x ∈ Z \ {u,v}) :
    (nbr (p.E c) x (insert u (insert v (A.image f)))).card ≤ 1 := by
  obtain ⟨hxz,hxn⟩ := mem_sdiff.mp hx
  simp only [mem_insert,mem_singleton,not_or] at hxn
  have hxu : x ≠ u := hxn.1
  have hxv : x ≠ v := hxn.2
  have test (y) (hy : y ∈ A.image f) (hyx : p.E c x y) : ¬p.E c x u ∧ ¬p.E c x v := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have he := t.sub ha
    exact ⟨fun e => h.insert2 he t.left hxz hxu.symm ((t.onL a he).mpr ha) (p.sym _ e) hyx,
      fun e => h.insert2 he t.right hxz hxv.symm ((t.onR a he).mpr ha) (p.sym _ e) hyx⟩
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_nbr,mem_insert] at hi hj
  obtain ⟨hi,ei⟩ := hi
  obtain ⟨hj,ej⟩ := hj
  rcases hi with rfl|rfl|hi <;> rcases hj with rfl|rfl|hj
  · rfl
  · exact (h.notBoth t hxz hxu hxv ei ej).elim
  · exact ((test _ hj ej).1 ei).elim
  · exact (h.notBoth t hxz hxu hxv ej ei).elim
  · rfl
  · exact ((test _ hj ej).2 ei).elim
  · exact ((test _ hi ei).1 ej).elim
  · exact ((test _ hi ei).2 ej).elim
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact congrArg f (h.shift t.left hxz hxu.symm (t.sub ha) (t.sub hb)
    ((t.onL _ (t.sub ha)).mpr ha) ei ((t.onL _ (t.sub hb)).mpr hb) ej)

theorem impossible : False := by
  let X := Z \ {u,v}
  let Y := insert u (insert v (A.image f))
  have hx : X ⊆ S := Subset.trans sdiff_subset h.outside
  have hb := h.imageIn t.sub
  have hy : Y ⊆ S := insert_subset (h.outside t.left)
    (insert_subset (h.outside t.right) (Subset.trans hb h.subset))
  have hxy : Disjoint X Y := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
    simp only [Y,mem_insert] at hj
    simp only [mem_insert,mem_singleton] at hno
    exact hj.elim (fun e => hno (.inl e)) (fun e => e.elim (fun a => hno (.inr a))
      (fun he => h.out hi (hb he)))
  have hr := h.small
  have hxc : X.card = r+1 := by
    have hsub := insert_subset t.left (singleton_subset_iff.mpr t.right)
    dsimp [X]
    rw [card_sdiff_of_subset hsub,card_pair t.ne,h.extra]
    omega
  have hn (i) (hi : i ∈ Z) : i ∉ A.image f := fun hh => h.out hi (hb hh)
  have hyc : Y.card = r+2 := by
    dsimp [Y]
    rw [card_insert_of_notMem (by simp [t.ne,hn _ t.left]),
      card_insert_of_notMem (hn _ t.right),h.imageSize t.sub,t.size]
  apply h.bad
  apply crossing p (!c) hx hy hxy (by omega) hxc (by omega)
  intro i hi
  have hf : (nbr (p.E c) i Y).card ≤ 1 := h.few t hi
  have hs := p.split c i Y
  omega

end Blocked

/-- The sufficient bound R(C_(2k)) ≤ 3k. -/
theorem even_cycle (p : Paint V) (hr : 2 ≤ r) (hs : 3*r ≤ S.card) :
    ForcesCycle p S (2*r) := by
  induction r,hr using Nat.le_induction with
  | base => exact cycleFour p hs
  | succ r hr ih =>
    by_contra bad
    obtain ⟨c,C,hc,hcr,q⟩ := ih (by omega)
    obtain ⟨f,t⟩ := q.orient
    have he := card_sdiff_add_card_eq_card hc
    obtain ⟨Z,hz,hzr⟩ := exists_subset_card_eq (show r+3 ≤ (S \ C).card by omega)
    have h : Blocked p c S C Z f r := ⟨t,hc,Subset.trans hz sdiff_subset,
      Disjoint.mono_right hz sdiff_disjoint.symm,hcr,hzr,hr,bad⟩
    obtain ⟨u,v,A,tw⟩ := h.twins
    exact h.impossible tw

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {p : Paint V} {S C X Y : Finset V}
    {k l : ℕ} {c : Bool} {x : V}

structure Avoids (p : Paint V) (S : Finset V) (k l : ℕ) : Prop where
  length : 3 ≤ k
  leaves : 1 ≤ l
  few : l < k
  size : S.card + 1 = 3*k+l
  bad : ¬ Found p S k l

namespace Avoids
variable (h : Avoids p S k l)
include h

theorem sparse (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C) (hx : x ∈ C) :
    (nbr (p.E c) x (S \ C)).card < l :=
  Nat.lt_of_not_le (fun he => h.bad ⟨c,C,hC,hc,q,x,hx,he⟩)

theorem second (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hX : X ⊆ C) (hs : X.card = k) :
    ∃ Y ⊆ S \ C, Y.card = k ∧ Circuit (p.E (!c)) (X ∪ Y) := by
  have hz := card_sdiff_add_card_eq_card hC
  have := h.few
  have := h.size
  have := h.length
  have hdis : Disjoint X (S \ C) := Disjoint.mono_left hX sdiff_disjoint.symm
  have hn (a) (ha : a ∈ X) : k ≤ (nbr (p.E (!c)) a (S \ C)).card := by
    have := h.sparse hC hc q (hX ha)
    have := p.split c a (S \ C)
    omega
  obtain ⟨Y,hY,hy,qq⟩ := jackson (p.sym (!c)) hdis (by omega) hs.le (by omega) hn
  exact ⟨Y,hY,hy.trans hs,qq⟩

theorem exterior (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hX : X ⊆ C) (hs : X.card = k) (hx : x ∈ X) :
    (nbr (p.E (!c)) x (C \ X)).card ≤ (nbr (p.E c) x (S \ C)).card := by
  obtain ⟨Y,hY,hy,qq⟩ := h.second hC hc q hX hs
  have hcY : Disjoint C Y := Disjoint.mono_right hY sdiff_disjoint.symm
  have hus : X ∪ Y ⊆ S :=
    union_subset (Subset.trans hX hC) (Subset.trans hY sdiff_subset)
  have huc : (X ∪ Y).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono_left hX hcY),hs,hy]
    omega
  have hb := h.sparse hus huc qq (mem_union_left Y hx)
  have hsub : (C \ X) ∪ ((S \ C) \ Y) ⊆ S \ (X ∪ Y) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    rcases hi with ⟨hi,hn⟩|⟨⟨hi,hn⟩,hy'⟩
    · exact ⟨hC hi,not_or.mpr ⟨hn,disjoint_left.mp hcY hi⟩⟩
    exact ⟨hi,not_or.mpr ⟨fun h' => hn (hX h'),hy'⟩⟩
  have hlt := (card_le_card (nbr_mono (E:=p.E (!c)) (a:=x) hsub)).trans_lt hb
  have hdis : Disjoint (C \ X) ((S \ C) \ Y) :=
    Disjoint.mono sdiff_subset sdiff_subset sdiff_disjoint.symm
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hdis)] at hlt
  have := h.size
  have := card_sdiff_add_card_eq_card hC
  have := p.split c x (S \ C)
  have := nbr_parts (E:=p.E (!c)) (a:=x) hY
  have := nbr_bound (E:=p.E (!c)) (a:=x) (s:=Y)
  omega

theorem inside (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C)
    (hx : x ∈ C) :
    (nbr (p.E (!c)) x (C.erase x)).card ≤ (nbr (p.E c) x (S \ C)).card := by
  by_contra! ho
  have := h.sparse hC hc q hx
  have := h.few
  have := h.length
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq
    (show (nbr (p.E c) x (S \ C)).card+1 ≤ (nbr (p.E (!c)) x (C.erase x)).card by omega)
  have he : k ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨D,hD,hD',hdk⟩ := exists_subsuperset_card_eq (Subset.trans hU nbr_sub)
    (show U.card ≤ k by omega) he
  have hdC := Subset.trans hD' (erase_subset ..)
  have hsc : (C \ D).card = k := by rw [card_sdiff_of_subset hdC,hc,hdk]; omega
  have hmx : x ∈ C \ D := mem_sdiff.mpr ⟨hx,fun he' => (mem_erase.mp (hD' he')).1 rfl⟩
  have hj := h.exterior hC hc q sdiff_subset hsc hmx
  have hsub : U ⊆ nbr (p.E (!c)) x (C \ (C \ D)) := by
    intro i hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hdC (hD hi),
      fun hh => (mem_sdiff.mp hh).2 (hD hi)⟩,(mem_nbr.mp (hU hi)).2⟩
  have := (card_le_card hsub).trans hj
  omega

theorem degree (hC : C ⊆ S) (hc : C.card = 2*k) (q : Circuit (p.E c) C) (hx : x ∈ C) :
    2*k ≤ (nbr (p.E c) x (S.erase x)).card + 1 := by
  have hh := h.inside hC hc q hx
  have hd : Disjoint (C.erase x) (S \ C) :=
    Disjoint.mono_left (erase_subset ..) sdiff_disjoint.symm
  have hsub : (C.erase x) ∪ (S \ C) ⊆ S.erase x := by
    intro y hy
    simp only [mem_union,mem_erase,mem_sdiff] at hy ⊢
    rcases hy with ⟨hn,hy⟩|⟨hy,hn⟩
    · exact ⟨hn,hC hy⟩
    exact ⟨ne_of_mem_of_not_mem hx hn |>.symm,hy⟩
  have hm := card_le_card (nbr_mono (E:=p.E c) (a:=x) hsub)
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd)] at hm
  have := p.split c x (C.erase x)
  rw [card_erase_of_mem hx] at this
  omega

theorem false_of_avoids : False := by
  have := h.length
  have := h.leaves
  have := h.few
  have := h.size
  obtain ⟨d,C,hC,hc,q⟩ := even_cycle (S:=S) p (r:=k) (by omega) (by omega)
  obtain ⟨U,hU,huk⟩ := exists_subset_card_eq (show k ≤ C.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨Y,hY,hy,qq⟩ := h.second hC hc q hU huk
  have hus : U ∪ Y ⊆ S :=
    union_subset (Subset.trans hU hC) (Subset.trans hY sdiff_subset)
  have huc : (U ∪ Y).card = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono hU hY sdiff_disjoint.symm),huk,hy]
    omega
  have hred := h.degree hC hc q (hU ha)
  have hblue := h.degree hus huc qq (mem_union_left Y ha)
  have hs := p.split d a (S.erase a)
  rw [card_erase_of_mem (hC (hU ha))] at hs
  omega

end Avoids

theorem upper_bound (p : Paint V) (hk : 3 ≤ k) (hl : 1 ≤ l) (hlt : l < k)
    (hs : S.card + 1 = 3*k+l) : Found p S k l :=
  Classical.byContradiction (fun hn => Avoids.false_of_avoids
    (⟨hk,hl,hlt,hs,hn⟩ : Avoids p S k l))

end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T : Finset V} {x y a b z u : V} {l : ℕ} {f : V → V}

/-- Cut two directed edges. Join their starts through a new two-vertex path,
and join their ends directly, reversing one of the two old paths. -/
theorem Tour.around (p : Tour E U f) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b)
    (hya : E y a) (e : E a b) (hbz : E b z) (hf : E (f y) (f z)) :
    Circuit E (insert a (insert b U)) := by
  obtain ⟨s,t,ht,hd,ps,pt⟩ := p.pieces hy hz hne
  subst U
  rw [mem_union,not_or] at ha hb
  have q := (ps.snoc hb.1 (sym hbz)).snoc
    (show a ∉ insert b s by simp [hab,ha.1]) (sym e)
  have hdis : Disjoint (insert a (insert b s)) t :=
    disjoint_insert_left.mpr ⟨ha.2,disjoint_insert_left.mpr ⟨hb.2,hd⟩⟩
  have r := q.glue (pt.flip sym) hdis (sym hya)
  rw [insert_union,insert_union] at r
  exact ⟨_,_,r,sym hf⟩

theorem Tour.substitute (p : Tour E U f) (h : 1 < U.card) (hy : y ∈ U)
    (hx : x ∉ U) (ey : E y x) (ef : E x (f (f y))) :
    Circuit E (insert x (U.erase (f y))) :=
  ⟨x,y,.cons (by simp [hx]) ef (p.skip h hy),ey⟩

theorem quota_two (G : V → Finset V) (h : T.Nonempty) (hl : 2 ≤ l)
    (hs : ∀ i ∈ T, G i ⊆ U) (hc : ∀ i ∈ T, l ≤ (G i).card)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i) (G j)) :
    T.card + T.card + l ≤ U.card + 2 := by
  induction T using Finset.induction_on generalizing U with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a T ha ih =>
    have h0 := hs a (mem_insert_self ..)
    have h1 := hc a (mem_insert_self ..)
    rw [card_insert_of_notMem ha]
    rcases T.eq_empty_or_nonempty with rfl|ht
    · rw [card_empty]
      have := card_le_card h0
      omega
    have sub (i) (hi : i ∈ T) : G i ⊆ U \ G a := by
      intro v hv
      exact mem_sdiff.mpr ⟨hs i (mem_insert_of_mem hi) hv,fun h' =>
        disjoint_left.mp (hd a (mem_insert_self ..) i (mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm) h' hv⟩
    have := ih ht sub (fun i hi => hc i (mem_insert_of_mem hi))
      (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have := card_sdiff_add_card_eq_card h0
    omega

namespace Jackson

def Varied (E : V → V → Prop) (U Y : Finset V) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, nbr E a Y ≠ nbr E b Y

omit [DecidableEq V] in
theorem Varied.mono {T : Finset V} (h : Varied E U Y) (hs : U ⊆ T) : Varied E T Y := by
  obtain ⟨a,ha,b,hb,hne⟩ := h
  exact ⟨a,hs ha,b,hs hb,hne⟩

/-- If all outside contacts of the new row are unusable by the old rows
and the new row sees just one cycle column, the old rows all agree. -/
theorem rigid (ht : T ⊆ Y) (hy : Y.card + 1 = l+l) (hu : U ⊆ X)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (h1 : (nbr E x T).card ≤ 1)
    (hn : ∀ a ∈ U, ∀ b ∈ Y \ T, E x b → ¬ E a b) : ¬ Varied E U Y := by
  have hc := nbr_parts (E:=E) (a:=x) ht
  have hsub : nbr E x (Y \ T) ⊆ Y := Subset.trans nbr_sub sdiff_subset
  have he := card_sdiff_add_card_eq_card hsub
  have same (a) (ha : a ∈ U) : nbr E a Y = Y \ nbr E x (Y \ T) := by
    apply eq_of_subset_of_card_le
    · intro b hb
      exact mem_sdiff.mpr ⟨nbr_sub hb,fun h => hn a ha b (nbr_sub h)
        (mem_nbr.mp h).2 (mem_nbr.mp hb).2⟩
    have := hd _ (hu ha)
    have := hd _ hx
    omega
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((same a ha).trans (same b hb).symm)

end Jackson
end Pendant

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {X Y U T : Finset V}
    {x y u v : V} {k : ℕ} {f : V → V}

namespace Jackson

theorem enlarge_contact (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (huk : U.card + 2 ≤ k) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (hv : Varied E U Y) (hn : (nbr E x T).Nonempty) :
    Cover E X Y (insert x U) := by
    by_contra hfail
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : k - T.card ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count := quota_two G hn (show 2 ≤ k - T.card by omega) hs hsize hdis
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    have h1 : (nbr E x T).card ≤ 1 := by omega
    obtain ⟨c,hc⟩ := hn
    obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
    have ha := hu (p.colStep h ht hct)
    have hcsub : T ⊆ nbr E (f c) Y := by
      have hupper := card_le_card (hs c hc)
      have := nbr_parts (E:=E) (a:=f c) ht
      have := hd _ ha
      have := nbr_bound (E:=E) (a:=f c) (s:=T)
      dsimp [G] at hupper
      have eq := eq_of_subset_of_card_le (show nbr E (f c) T ⊆ T from nbr_sub)
        (by omega)
      exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)
    apply rigid ht hy hu hd hx h1 _ hv
    intro a hau z hz exz eaz
    have hzY := (mem_sdiff.mp hz).1
    have hfa := p.rowStep h hu hau
    have hne : c ≠ a := (ne_of_mem_of_not_mem (hu hau)
      (disjoint_right.mp h (ht hct))).symm
    apply hfail
    apply add_row ht htc hxu hz
    exact p.around (fun _ _ e => e.symm) (mem_union_right _ hct)
      (mem_union_left _ hau) hne nx (outside _ hz)
      (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
      (.left hx hzY exz) (.right (hu hau) hzY eaz)
      (.left ha (ht hfa) (mem_nbr.mp (hcsub hfa)).2)

theorem overlap (hy : Y.card + 1 = k+k)
    (hx : k ≤ (nbr E x Y).card) (hu : k ≤ (nbr E u Y).card) :
    ∃ c ∈ Y, E x c ∧ E u c := by
  have := union_lower (s:=nbr E x Y) (t:=nbr E u Y) (w:=Y) nbr_sub nbr_sub
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (nbr E x Y ∩ nbr E u Y).card)
  simp only [mem_inter,mem_nbr] at hc
  exact ⟨c,hc.1.1,hc.1.2,hc.2.2⟩

theorem enlarge_varied (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (huk : U.card + 2 ≤ k) (hv : Varied E U Y) : Cover E X Y (insert x U) := by
  by_cases hn : (nbr E x T).Nonempty
  · exact enlarge_contact h hu ht huk htc hy hd hx hxu p hv hn
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,exc,eac⟩ := overlap hy (hd x hx) (hd a ha)
  obtain ⟨d,hdd,exd,ebd⟩ := overlap hy (hd x hx) (hd _ hb)
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',exc⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',exd⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd)
  by_cases hdc : d = c
  · subst d
    have q := p.substitute hs hah nc (.left ha hc eac) (.right hb hc ebd)
    have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
    have he : insert c ((U ∪ T).erase (f a)) = U ∪ insert c (T.erase (f a)) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu]
      tauto
    rw [he] at q
    obtain ⟨g,r⟩ := q.orient
    have hsub := insert_subset hc (Subset.trans (erase_subset (f a) T) ht)
    have hnum : (insert c (T.erase (f a))).card = U.card := by
      rw [card_insert_of_notMem (by simp [hct]),card_erase_of_mem hyt]
      omega
    exact enlarge_contact h hu hsub huk hnum hy hd hx hxu r hv
      ⟨c,mem_nbr.mpr ⟨mem_insert_self ..,exc⟩⟩
  have q := p.replace hs hah nc nx nd hxc.symm (Ne.symm hdc) hxd
    (.left ha hc eac) (.right hx hc exc)
    (.left hx hdd exd) (.right hb hdd ebd)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc (insert_subset hdd (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T A B : Finset V} {x y u v t : V} {k l : ℕ}

namespace Jackson

theorem start_pair (h : Disjoint X Y) (ha : x ∈ X) (hb : y ∈ X) (hab : x ≠ y)
    (hc : 1 < (nbr E x Y ∩ nbr E y Y).card) : Cover E X Y {x,y} := by
  have hu := insert_subset ha (singleton_subset_iff.mpr hb)
  have hu2 := card_pair hab
  obtain ⟨c,hc,d,hdd,hcd⟩ := one_lt_card.mp hc
  simp only [mem_inter,mem_nbr] at hc hdd
  have ht : ({c,d} : Finset V) ⊆ Y := by
    exact insert_subset hc.1.1 (singleton_subset_iff.mpr hdd.1.1)
  have ht2 : ({c,d} : Finset V).card = 2 := by simp [hcd]
  have hc4 : (({x,y} : Finset V) ∪ {c,d}).card = 4 := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h),hu2,ht2]
  have he : ({x,y} : Finset V) ∪ {c,d} = {x,c,y,d} := by
    ext z; simp only [mem_union,mem_insert,mem_singleton]; tauto
  refine ⟨{c,d},ht,ht2.trans hu2.symm,?_⟩
  rw [he] at hc4 ⊢
  exact circuit4 hc4 (.left ha hc.1.1 hc.1.2) (.right hb hc.2.1 hc.2.2)
    (.left hb hdd.2.1 hdd.2.2) (.right ha hdd.1.1 hdd.1.2)

theorem grow (h : Disjoint X Y) (hk : X.card < l) (hy : Y.card + 1 = l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hu : U ⊆ X) (hu2 : 2 ≤ U.card) (hv : Varied E U Y)
    (q : Cover E X Y U) (ht : T ⊆ X) : Cover E X Y (T ∪ U) := by
  induction T using Finset.induction_on with
  | empty => simpa using q
  | @insert a T ha ih =>
    have hT := Subset.trans (subset_insert a T) ht
    have g := ih hT
    rw [insert_union]
    by_cases hau : a ∈ T ∪ U
    · rwa [insert_eq_of_mem hau]
    have haX := ht (mem_insert_self ..)
    have hg := union_subset hT hu
    have hg' := card_le_card (insert_subset haX hg)
    rw [card_insert_of_notMem hau] at hg'
    obtain ⟨Z,hz,hzc,hq⟩ := g
    obtain ⟨f,p⟩ := hq.orient
    have hus : U ⊆ T ∪ U := subset_union_right
    exact enlarge_varied h hg hz (hu2.trans (card_le_card hus)) hzc hy hd haX hau p
      (by omega) (hv.mono hus)

theorem bad_pair (h : Disjoint X Y) (hk : X.card < l) (hy : Y.card + 1 = l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hn : ¬ Cover E X Y X) (ha : x ∈ X) (hb : y ∈ X)
    (hne : nbr E x Y ≠ nbr E y Y) : (nbr E x Y ∩ nbr E y Y).card ≤ 1 := by
  by_contra! hc
  have hxy : x ≠ y := fun he => hne (he ▸ rfl)
  have sub := insert_subset ha (singleton_subset_iff.mpr hb)
  have q := start_pair h ha hb hxy hc
  have g := grow h hk hy hd sub (card_pair hxy).ge
    ⟨x,mem_insert_self ..,y,by simp,hne⟩ q (Subset.refl X)
  rw [union_eq_left.mpr sub] at g
  exact hn g

theorem identical (h : Disjoint X Y) (h2 : 2 ≤ X.card) (hk : X.card ≤ l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hcon : ¬ Varied E X Y) :
    Cover E X Y X := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨B,hb,hl⟩ := exists_subset_card_eq (hd a ha)
  have hs := Subset.trans hb nbr_sub
  have hed (x) (hx : x ∈ X) : l ≤ (nbr E x B).card := by
    have he : nbr E x Y = nbr E a Y := Classical.byContradiction
      (fun h' => hcon ⟨x,hx,a,ha,h'⟩)
    have hb' : B ⊆ nbr E x B := by
      intro z hz
      exact mem_nbr.mpr ⟨hz,(mem_nbr.mp (show z ∈ nbr E x Y by rw [he]; exact hb hz)).2⟩
    exact hl.ge.trans (card_le_card hb')
  obtain ⟨T,ht,htc,q⟩ := cover (Disjoint.mono_right hs h) (Subset.refl X) h2 hk
    (by omega) hed
  refine ⟨T,Subset.trans ht hs,htc,q.weaken ?_⟩
  intro i _ j _ e
  rcases e with ⟨hi,hj,e⟩|⟨hj,hi,e⟩
  · exact .left hi (hs hj) e
  exact .right hj (hs hi) e

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem Arc.orientClosing (q : Arc E U a b) (e : E b a) : ∃ f, f b = a ∧ Tour E U f := by
  obtain ⟨f,hf,pf⟩ := q.record e
  have steps (x : V) (hx : x ∈ U) :
      E x (f x) ∧ Arc (fun i j => f i = j ∧ E i j) U (f x) x := by
    by_cases hb : x = b
    · subst x
      rw [hf]
      exact ⟨e,pf⟩
    obtain ⟨l,r,y,hs,hd,pl,⟨hy,he⟩,pr⟩ := pf.cut hx hb
    rw [hy,hs,union_comm]
    exact ⟨he,pr.glue pl hd.symm ⟨hf,e⟩⟩
  exact ⟨f,hf,fun x hx => (steps x hx).1,fun x hx => (steps x hx).2⟩

theorem Tour.redirect (p : Tour E U f) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z) (e : E y z) (h : E (f y) (f z)) :
    ∃ g, g y = z ∧ Tour E U g := by
  obtain ⟨L,R,eq,hd,q,r⟩ := p.pieces hy hz hne
  have u := (q.flip sym).glue r hd h
  rw [← eq] at u
  exact u.orientClosing e

/-- If there are precisely as many available places as nonempty disjoint
bins, every bin has size one. -/
theorem bins (G : V → Finset V) (hc : R.card ≤ D.card)
    (hs : ∀ i ∈ D, G i ⊆ R) (hn : ∀ i ∈ D, 1 ≤ (G i).card)
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (G i) (G j)) (hz : z ∈ D) :
    (G z).card = 1 := by
  have ht := card_sdiff_add_card_eq_card (hs z hz)
  have hz' := hn z hz
  have he := card_erase_of_mem hz
  rcases (D.erase z).eq_empty_or_nonempty with h0|h0
  · rw [h0,card_empty] at he
    have := card_pos.mpr (show D.Nonempty from ⟨z,hz⟩)
    omega
  have sub (i) (hi : i ∈ D.erase z) : G i ⊆ R \ G z := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact fun j hj => mem_sdiff.mpr ⟨hs _ hi hj,disjoint_left.mp (hd _ hi _ hz hne) hj⟩
  have := disjoint_quota G h0 (show 1 ≤ 1 from le_rfl) sub (fun i hi => hn _ (mem_erase.mp hi).2)
    (fun i hi j hj => hd i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  omega

namespace Jackson

/-- When r=k−1, failure of insertion forces each marked row to see
every old column. This holds for every orientation and every reordering
which is still a cycle. -/
theorem marked (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hc : y ∈ nbr E x T) : T ⊆ nbr E (f y) Y := by
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    let W := (Y \ T) \ nbr E x (Y \ T)
    let G := fun c => nbr E (f c) (Y \ T)
    have hs (c) (hc : c ∈ nbr E x T) : G c ⊆ W := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      intro z hz
      obtain ⟨hz',hfz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hz').1
      refine mem_sdiff.mpr ⟨hz',fun hm => hfail ?_⟩
      apply add_row ht htc hxu hz'
      exact p.extend (mem_union_right _ hct) nx (outside z hz')
        (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
        (.left hx hzY (mem_nbr.mp hm).2) (.right (hu (p.colStep h ht hct)) hzY hfz)
    have hsize (c) (hc : c ∈ nbr E x T) : 1 ≤ (G c).card := by
      have q := nbr_remainder ht (hd _ (hu (p.colStep h ht (mem_nbr.mp hc).1)))
      dsimp [G]
      omega
    have hdis (c) (hc : c ∈ nbr E x T) (d) (hc' : d ∈ nbr E x T) (hne : c ≠ d) :
        Disjoint (G c) (G d) := by
      obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
      obtain ⟨hdt,hxd⟩ := mem_nbr.mp hc'
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hzt,hcz⟩ := mem_nbr.mp hz
      have hzY := (mem_sdiff.mp hzt).1
      apply hfail
      apply add_row ht htc hxu hzt
      exact p.across (fun _ _ e => e.symm) (mem_union_right _ hct) (mem_union_right _ hdt)
        hne nx (outside z hzt) (ne_of_mem_of_not_mem hzY hxY).symm
        (.right hx (ht hct) hxc) (.left hx (ht hdt) hxd)
        (.left (hu (p.colStep h ht hct)) hzY hcz)
        (.right (hu (p.colStep h ht hdt)) hzY (mem_nbr.mp hz').2)
    have count' : W.card + (nbr E x (Y \ T)).card = (Y \ T).card :=
      card_sdiff_add_card_eq_card nbr_sub
    have := nbr_parts (E := E) (a := x) ht
    have := card_sdiff_add_card_eq_card ht
    have := hd x hx
    have hb := bins G (by omega : W.card ≤ (nbr E x T).card) hs hsize hdis hc
    have ha := hu (p.colStep h ht (mem_nbr.mp hc).1)
    have := hd _ ha
    have := nbr_parts (E:=E) (a:=f y) ht
    dsimp [G] at hb
    have eq := eq_of_subset_of_card_le (show nbr E (f y) T ⊆ T from nbr_sub) (by omega)
    exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)

/-- No outside column can be used by both x and an old row. -/
theorem privateNew (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) : ∀ a ∈ U, ∀ z ∈ Y \ T, E x z → ¬ E a z := by
    have hxY := disjoint_left.mp h hx
    have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
      (fun hm => hxY (ht hm)))
    have outside (z : V) (hz : z ∈ Y \ T) : z ∉ U ∪ T := by
      intro hh
      exact (mem_sdiff.mp hz).2 ((mem_union.mp hh).resolve_left
        (fun hm => disjoint_left.mp h (hu hm) (mem_sdiff.mp hz).1))
    obtain ⟨c,hc⟩ := hn
    have hcsub := marked h hu ht htc hk hy hd hx hxu p hfail hc
    obtain ⟨hct,hxc⟩ := mem_nbr.mp hc
    have ha := hu (p.colStep h ht hct)
    intro a hau z hz exz eaz
    have hzY := (mem_sdiff.mp hz).1
    have hfa := p.rowStep h hu hau
    have hne : c ≠ a := (ne_of_mem_of_not_mem (hu hau)
      (disjoint_right.mp h (ht hct))).symm
    apply hfail
    apply add_row ht htc hxu hz
    exact p.around (fun _ _ e => e.symm) (mem_union_right _ hct)
      (mem_union_left _ hau) hne nx (outside _ hz)
      (ne_of_mem_of_not_mem hzY hxY).symm (.right hx (ht hct) hxc)
      (.left hx hzY exz) (.right (hu hau) hzY eaz)
      (.left ha (ht hfa) (mem_nbr.mp (hcsub hfa)).2)

theorem allOld (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) (ha : a ∈ U) : T ⊆ nbr E a Y := by
  obtain ⟨c,hc,hxc,hac⟩ := overlap hy (hd _ hx) (hd _ (hu ha))
  have hct : c ∈ T := Classical.byContradiction fun h' =>
    privateNew h hu ht htc hk hy hd hx hxu p hfail hn _ ha c (mem_sdiff.mpr ⟨hc,h'⟩) hxc hac
  have hm := mem_nbr.mpr (show c ∈ T ∧ E x c from ⟨hct,hxc⟩)
  have full := marked h hu ht htc hk hy hd hx hxu p hfail hm
  have hfa := p.rowStep h hu ha
  have hne := ne_of_mem_of_not_mem hc (disjoint_left.mp h (hu ha))
  obtain ⟨g,hg,r⟩ := p.redirect (fun _ _ e => e.symm) (mem_union_right _ hct)
    (mem_union_left _ ha) hne (.right (hu ha) hc hac)
    (.left (hu (p.colStep h ht hct)) (ht hfa) (mem_nbr.mp (full hfa)).2)
  rw [← hg]
  exact marked h hu ht htc hk hy hd hx hxu r hfail hm

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

theorem rowPath (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint P A)
    (hp : P.card = A.card + 1) (he : ∀ i ∈ P, ∀ j ∈ A, E i j) (hx : x ∈ P) :
    ∃ y ∈ P, Arc E (P ∪ A) x y := by
  induction A using Finset.induction_on generalizing P x with
  | empty =>
    obtain ⟨y,hy⟩ := card_eq_one.mp (by simpa using hp)
    subst P
    have := mem_singleton.mp hx
    subst y
    exact ⟨x,hx,by rw [union_empty]; exact .point _⟩
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hp
    have hd' := disjoint_insert_right.mp hd
    have hc : (P.erase x).card = A.card + 1 := by rw [card_erase_of_mem hx]; omega
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (P.erase x).card)
    obtain ⟨y,hy,q⟩ := ih (Disjoint.mono_left (erase_subset x P) hd'.2) hc
      (fun i hi j hj => he i (mem_erase.mp hi).2 j (mem_insert_of_mem hj)) hb
    have hxA := disjoint_left.mp hd hx
    have hxA' := disjoint_left.mp hd'.2 hx
    have ha' : a ∉ P.erase x ∪ A := by simp [ha,hd'.1]
    have eq : P ∪ insert a A = insert x (insert a (P.erase x ∪ A)) := by
      rw [← union_insert,← insert_union,insert_erase hx]
    refine ⟨y,(mem_erase.mp hy).2,?_⟩
    rw [eq]
    exact .cons (by simpa [hxA'] using hxA) (he _ hx _ (mem_insert_self ..))
      (.cons ha' (sym (he _ (mem_erase.mp hb).2 _ (mem_insert_self ..))) q)

theorem gridCycle (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint P A)
    (hp : P.card = A.card) (he : ∀ i ∈ P, ∀ j ∈ A, E i j) (hn : P.Nonempty) :
    Circuit E (P ∪ A) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,ha⟩ := card_pos.mp (hp ▸ card_pos.mpr ⟨x,hx⟩ : 0 < A.card)
  have hc : P.card = (A.erase a).card + 1 := by
    have := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨y,hy,q⟩ := rowPath sym (Disjoint.mono_right (erase_subset a A) hd) hc
    (fun i hi j hj => he _ hi _ (mem_erase.mp hj).2) hx
  have hna := disjoint_right.mp hd ha
  have r := q.snoc (show a ∉ P ∪ A.erase a by simp [hna]) (he y hy a ha)
  rw [← union_insert,insert_erase ha] at r
  exact ⟨x,a,r,sym (he x hx a ha)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

/-- Cycle insertion in a complete bipartite grid via two outside
vertices, each having two neighbors on the opposite side. -/
theorem twoLinks (sym : ∀ ⦃i j⦄, E i j → E j i)
    (h : Disjoint U T) (hc : U.card = T.card) (he : ∀ i ∈ U, ∀ j ∈ T, E i j)
    (hx : x ∉ U ∪ T) (hz : z ∉ U ∪ T) (hne : x ≠ z)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (eza : E z a) (ezb : E z b)
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (exu : E x u) (exv : E x v) :
    Circuit E (insert x (insert z (U ∪ T))) := by
  let L := U.erase a
  let R := T \ {u,v}
  have hl : L ⊆ U := erase_subset ..
  have hr : R ⊆ T := sdiff_subset
  have hs : L.card = R.card + 1 := by
    have := card_sdiff_add_card_eq_card (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [card_pair huv] at this
    dsimp [L,R]
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨w,hw,q⟩ := rowPath sym (Disjoint.mono hl hr h) hs
    (fun i hi j hj => he i (hl hi) j (hr hj)) (show b ∈ L from mem_erase.mpr ⟨hab.symm,hb⟩)
  have hna : a ∉ L ∪ R :=
    fun hh => (mem_union.mp hh).elim (fun h' => (mem_erase.mp h').1 rfl)
      (fun h' => disjoint_left.mp h ha (hr h'))
  have out (i) (hi : i ∈ T) (h' : i = u ∨ i = v) : i ∉ insert a (L ∪ R) := by
    intro hm
    rcases mem_insert.mp hm with hm|hm
    · exact ne_of_mem_of_not_mem ha (disjoint_right.mp h hi) hm.symm
    rcases mem_union.mp hm with hm|hm
    · exact disjoint_right.mp h hi (hl hm)
    exact (mem_sdiff.mp hm).2 (by simpa using h')
  have hnu := out u hu (.inl rfl)
  have hnv := out v hv (.inr rfl)
  have inc := union_subset_union hl hr
  have hxv : x ≠ v := (ne_of_mem_of_not_mem (mem_union_right U hv) hx).symm
  have hzu : z ≠ u := (ne_of_mem_of_not_mem (mem_union_right U hu) hz).symm
  have hzv : z ≠ v := (ne_of_mem_of_not_mem (mem_union_right U hv) hz).symm
  have hz' : z ∉ insert a (L ∪ R) := fun hm => hz
    ((insert_subset (mem_union_left T ha) inc) hm)
  have hnz : z ∉ L ∪ R := fun h' => hz (inc h')
  have pa : a ≠ z := ne_of_mem_of_not_mem (mem_union_left T ha) hz
  have f := Arc.cons (show a ∉ insert z (L ∪ R) from fun h' =>
    (mem_insert.mp h').elim pa hna) (sym eza) (Arc.cons hnz ezb q)
  have un : u ∉ insert a (insert z (L ∪ R)) := by
    rw [insert_comm]
    exact fun hm => (mem_insert.mp hm).elim hzu.symm hnu
  have q1 := f.snoc un (he _ (hl hw) _ hu)
  have eq : insert u (insert a (insert z (L ∪ R))) =
      insert z (U ∪ (T.erase v)) := by
    have eqT : insert u R = T.erase v := by
      ext i
      simp only [mem_insert,mem_sdiff,mem_singleton,mem_erase,R]
      by_cases hi : i = u
      · subst i; simp [hu,huv]
      tauto
    rw [← eqT,union_insert,show U ∪ R = insert a (L ∪ R) by rw [← insert_union,show insert a L = U from insert_erase ha]]
    rw [insert_comm a z,insert_comm u z]
  rw [eq] at q1
  have noV : v ∉ insert z (U ∪ T.erase v) := by simp [hzv.symm,disjoint_right.mp h hv]
  have q2 := q1.snoc (show x ∉ insert z (U ∪ T.erase v) from fun h' =>
    (mem_insert.mp h').elim hne (fun hh => hx (union_subset_union (Subset.refl U)
      (erase_subset ..) hh))) (sym exu)
  have q3 := q2.snoc (show v ∉ insert x (insert z (U ∪ T.erase v)) from
    fun hm => (mem_insert.mp hm).elim hxv.symm noV) exv
  rw [insert_comm v x,insert_comm v z,← union_insert,insert_erase hv] at q3
  exact ⟨a,v,q3,sym (he _ ha _ hv)⟩

/-- Equal-sized row and column parts with a complete common core, and
one further private column for each row. -/
structure Petals (E : V → V → Prop) (X Y T : Finset V) (k : ℕ) : Prop where
  size : X.card = k
  core : T ⊆ Y
  length : T.card + 1 = k
  extras : (Y \ T).card = k
  full : ∀ i ∈ X, T ⊆ nbr E i Y
  one : ∀ i ∈ X, (nbr E i (Y \ T)).card = 1
  apart : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (nbr E i (Y \ T)) (nbr E j (Y \ T))

namespace Jackson

theorem separated (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hx : x ∈ X) (hxu : x ∉ U)
    (hfail : ¬ Cover E X Y (insert x U))
    (h2 : 1 < (nbr E x T).card) (ho : ∀ a ∈ U, T ⊆ nbr E a Y)
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    Disjoint (nbr E a (Y \ T)) (nbr E b (Y \ T)) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨u,hu',v,hv',hn⟩ := one_lt_card.mp h2
  obtain ⟨hut,hxu'⟩ := mem_nbr.mp hu'
  obtain ⟨hvt,hxv⟩ := mem_nbr.mp hv'
  obtain ⟨hzy,eaz⟩ := mem_nbr.mp hz
  have hzY := (mem_sdiff.mp hzy).1
  have hnX := disjoint_right.mp h hzY
  have hxY := disjoint_left.mp h hx
  have hnz : z ∉ U ∪ T := fun hi =>
    (mem_union.mp hi).elim (fun h' => hnX (hu h')) (mem_sdiff.mp hzy).2
  have hnx : x ∉ U ∪ T := fun hi =>
    (mem_union.mp hi).elim hxu (fun h' => hxY (ht h'))
  have he (i) (hi : i ∈ U) (j) (hj : j ∈ T) : Cross E X Y i j :=
    .left (hu hi) (ht hj) (mem_nbr.mp (ho i hi hj)).2
  apply hfail
  apply add_row ht htc hxu hzy
  exact twoLinks (fun _ _ e => e.symm) (Disjoint.mono hu ht h) htc.symm he hnx hnz
    (ne_of_mem_of_not_mem hx hnX) ha hb hab (.right (hu ha) hzY eaz)
    (.right (hu hb) hzY (mem_nbr.mp hz').2)
    hut hvt hn (.left hx (ht hut) hxu') (.left hx (ht hvt) hxv)

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Jackson

theorem bloom (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (htc : T.card = U.card) (hk : T.card + 1 = k) (hy : Y.card+1=k+k)
    (hd : ∀ i ∈ X, k ≤ (nbr E i Y).card) (hx : x ∈ X) (hxu : x ∉ U)
    (p : Tour (Cross E X Y) (U ∪ T) f) (hfail : ¬ Cover E X Y (insert x U))
    (hn : (nbr E x T).Nonempty) (hv : Varied E U Y) : Petals E (insert x U) Y T k := by
  have priv := privateNew h hu ht htc hk hy hd hx hxu p hfail hn
  have ho (a) (ha : a ∈ U) := allOld h hu ht htc hk hy hd hx hxu p hfail hn ha
  have h2 : 1 < (nbr E x T).card := Nat.lt_of_not_ge (fun hle => rigid ht hy hu hd hx hle priv hv)
  let G := fun a => nbr E a (Y \ T)
  have hs : (insert x U).card = k := by rw [card_insert_of_notMem hxu]; omega
  have hj : (Y \ T).card = k := by rw [card_sdiff_of_subset ht]; omega
  have hr := insert_subset hx hu
  have dis (a) (ha : a ∈ U) : Disjoint (G x) (G a) := by
    rw [disjoint_left]
    exact fun z hz hz' => priv _ ha _ (nbr_sub hz) (mem_nbr.mp hz).2 (mem_nbr.mp hz').2
  have pair (a) (ha : a ∈ insert x U) (b) (hb : b ∈ insert x U) (hne : a ≠ b) :
      Disjoint (G a) (G b) := by
    rcases mem_insert.mp ha with he|ha <;> rcases mem_insert.mp hb with hf|hb
    · exact (hne (he.trans hf.symm)).elim
    · subst a; exact dis _ hb
    · subst b; exact (dis _ ha).symm
    exact separated h hu ht htc hx hxu hfail h2 ho ha hb hne
  have non (i) (hi : i ∈ insert x U) : 1 ≤ (G i).card := by
    have := nbr_remainder ht (hd i (hr hi))
    dsimp [G]; omega
  have one := fun a (ha : a ∈ insert x U) =>
    bins G (show (Y \ T).card ≤ (insert x U).card by omega) (fun _ _ => nbr_sub) non pair ha
  refine ⟨hs,ht,hk,hj,?_,one,pair⟩
  intro i hi
  have hi' := one i hi
  dsimp [G] at hi'
  have := nbr_parts (E:=E) (a:=i) ht
  have := hd _ (hr hi)
  have eq := eq_of_subset_of_card_le (show nbr E i T ⊆ T from nbr_sub) (by omega)
  exact Subset.trans (le_of_eq eq.symm) (nbr_mono ht)

theorem flower (h : Disjoint X Y) (hu : U ⊆ X) (ht : T ⊆ Y)
    (hu2 : 2 ≤ U.card) (htc : T.card = U.card)
    (hy : Y.card + 1 = k+k) (hd : ∀ a ∈ X, k ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hxu : x ∉ U) (p : Tour (Cross E X Y) (U ∪ T) f)
    (huk : U.card + 1 = k) (hv : Varied E U Y)
    (hfail : ¬ Cover E X Y (insert x U)) : ∃ R, Petals E (insert x U) Y R k := by
  by_cases hn : (nbr E x T).Nonempty
  · exact ⟨T,bloom h hu ht htc (by omega) hy hd hx hxu p hfail hn hv⟩
  obtain ⟨y,hyt⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a,hau,rfl⟩ := p.colPrev h ht hyt
  have hbu := p.colStep h ht hyt
  have ha := hu hau
  have hb := hu hbu
  obtain ⟨c,hc,exc,eac⟩ := overlap hy (hd x hx) (hd a ha)
  obtain ⟨d,hdd,exd,ebd⟩ := overlap hy (hd x hx) (hd _ hb)
  have hct : c ∉ T := fun h' => hn ⟨c,mem_nbr.mpr ⟨h',exc⟩⟩
  have hdt : d ∉ T := fun h' => hn ⟨d,mem_nbr.mpr ⟨h',exd⟩⟩
  have nx : x ∉ U ∪ T := fun hh => hxu ((mem_union.mp hh).resolve_right
    (fun hm => disjoint_left.mp h hx (ht hm)))
  have nc : c ∉ U ∪ T := fun hh => hct ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hc))
  have nd : d ∉ U ∪ T := fun hh => hdt ((mem_union.mp hh).resolve_left
    (fun hm => disjoint_left.mp h (hu hm) hdd))
  have hah := mem_union_left T hau
  have hs : 1 < (U ∪ T).card := by
    rw [card_union_of_disjoint (Disjoint.mono hu ht h)]
    omega
  have hxc : x ≠ c := ne_of_mem_of_not_mem hx (disjoint_right.mp h hc)
  have hxd : x ≠ d := ne_of_mem_of_not_mem hx (disjoint_right.mp h hdd)
  by_cases hdc : d = c
  · subst d
    have q := p.substitute hs hah nc (.left ha hc eac) (.right hb hc ebd)
    have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
    have he : insert c ((U ∪ T).erase (f a)) = U ∪ insert c (T.erase (f a)) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu]
      tauto
    rw [he] at q
    obtain ⟨g,r⟩ := q.orient
    have hsub := insert_subset hc (Subset.trans (erase_subset (f a) T) ht)
    have hnum : (insert c (T.erase (f a))).card = U.card := by
      rw [card_insert_of_notMem (by simp [hct]),card_erase_of_mem hyt]
      omega
    exact ⟨_,bloom h hu hsub hnum (by omega) hy hd hx hxu r hfail
      ⟨c,mem_nbr.mpr ⟨mem_insert_self ..,exc⟩⟩ hv⟩
  have q := p.replace hs hah nc nx nd hxc.symm (Ne.symm hdc) hxd
    (.left ha hc eac) (.right hx hc exc)
    (.left hx hdd exd) (.right hb hdd ebd)
  have hfu : f a ∉ U := fun hm => disjoint_left.mp h (hu hm) (ht hyt)
  exfalso
  apply hfail
  refine ⟨insert c (insert d (T.erase (f a))), ?_, ?_, ?_⟩
  · exact insert_subset hc (insert_subset hdd (Subset.trans (erase_subset ..) ht))
  · rw [card_insert_of_notMem (by simp [Ne.symm hdc,hct]),
      card_insert_of_notMem (by simp [hdt]),card_erase_of_mem hyt,card_insert_of_notMem hxu]
    omega
  · have he : (insert x U) ∪ insert c (insert d (T.erase (f a))) =
        insert c (insert x (insert d ((U ∪ T).erase (f a)))) := by
      ext z
      simp only [mem_union,mem_insert,mem_erase]
      by_cases hza : z = f a
      · subst z; simp [hfu,or_left_comm]
      tauto
    rw [he]
    exact q

theorem criticalPair (h : Disjoint X Y) (h3 : 3 ≤ X.card) (hk : X.card ≤ l)
    (hy : Y.card+1=l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hn : ¬ Cover E X Y X) (hf : ∀ T, ¬ Petals E X Y T l)
    (ha : a ∈ X) (hb : b ∈ X) (hne : nbr E a Y ≠ nbr E b Y) :
    (nbr E a Y ∩ nbr E b Y).card ≤ 1 := by
  rcases hk.eq_or_lt with hEq|hLt
  · by_contra! hc
    have hab : a ≠ b := fun e => hne (e ▸ rfl)
    have hs := insert_subset ha (singleton_subset_iff.mpr hb)
    have hnum := card_sdiff_add_card_eq_card hs
    rw [card_pair hab] at hnum
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (X \ {a,b}).card)
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    let U := X.erase x
    have heq : insert x U = X := insert_erase hx
    have hu : U ⊆ X := erase_subset ..
    have hu2 : U.card + 1 = X.card := by
      dsimp [U]; rw [card_erase_of_mem hx]; omega
    have hsub : ({a,b} : Finset V) ⊆ U := fun i hi =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hnot,hs hi⟩
    have hv : Varied E {a,b} Y := ⟨a,mem_insert_self ..,b,by simp,hne⟩
    have haU := hsub (mem_insert_self ..)
    have hbU := hsub (by simp : b ∈ ({a,b} : Finset V))
    have hcross := Disjoint.mono_left hu h
    have g := grow hcross (by omega : U.card < l) hy (fun i hi => hd _ (hu hi)) hsub
      (card_pair hab).ge hv (start_pair hcross haU hbU hab hc) (Subset.refl U)
    rw [union_eq_left.mpr hsub] at g
    obtain ⟨T,ht,htc,q⟩ := g
    obtain ⟨f,p⟩ := q.orient
    have hp : Tour (Cross E X Y) (U ∪ T) f := by
      have inc (i j) (e : Cross E U Y i j) : Cross E X Y i j :=
        e.elim (fun he => .left (hu he.1) he.2.1 he.2.2)
          (fun he => .right (hu he.1) he.2.1 he.2.2)
      exact ⟨fun i hi => inc _ _ (p.edge i hi),
        fun i hi => (p.run i hi).weaken (fun _ _ _ _ he => ⟨he.1,inc _ _ he.2⟩)⟩
    have hfail : ¬ Cover E X Y (insert x U) := by rwa [heq]
    obtain ⟨R,r⟩ := flower h hu ht (by omega) htc hy hd hx (by simp [U]) hp
      (by omega) (hv.mono hsub) hfail
    rw [heq] at r
    exact hf R r
  exact bad_pair h hLt hy hd hn ha hb hne

end Jackson

namespace Petals
variable (g : Petals E X Y T k)
include g

theorem count (ha : a ∈ X) : (nbr E a Y).card = k := by
  have eq : nbr E a T = T := Subset.antisymm nbr_sub
    (fun i hi => mem_nbr.mpr ⟨hi,(mem_nbr.mp (g.full _ ha hi)).2⟩)
  rw [← nbr_parts g.core,eq,g.one _ ha,Nat.add_comm,g.length]

theorem edge (ha : a ∈ X) (ht : t ∈ T) : E a t := (mem_nbr.mp (g.full _ ha ht)).2

theorem owner (hz : z ∈ Y \ T) : ∃ i ∈ X, E i z := by
  by_contra! hn
  have sub (i) (hi : i ∈ X) : nbr E i (Y \ T) ⊆ (Y \ T).erase z := by
    intro j hj
    exact mem_erase.mpr ⟨fun he => hn _ hi (he ▸ (mem_nbr.mp hj).2),nbr_sub hj⟩
  have := card_pos.mpr (show (Y \ T).Nonempty from ⟨z,hz⟩)
  have := g.extras
  have := g.size
  have := card_erase_of_mem hz
  have := disjoint_quota (fun i => nbr E i (Y \ T))
    (card_pos.mp (by omega : 0 < X.card)) (show 1 ≤ 1 from le_rfl)
    sub (fun i hi => (g.one _ hi).ge) g.apart
  omega

end Petals
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y U T A B P Q : Finset V} {x y u v t : V} {k l : ℕ}

/-- Two row classes, with complementary private sets of columns and one
shared column. The first row class can be specified by naming one row. -/
structure Fork (E : V → V → Prop) (X Y P Q A B : Finset V) (t : V) (l : ℕ) : Prop where
  rows : P ∪ Q = X
  apart : Disjoint P Q
  np : P.Nonempty
  nq : Q.Nonempty
  cols : insert t (A ∪ B) = Y
  sep : Disjoint A B
  ta : t ∉ A
  tb : t ∉ B
  ca : A.card + 1 = l
  cb : B.card + 1 = l
  pa : ∀ i ∈ P, nbr E i Y = insert t A
  qb : ∀ i ∈ Q, nbr E i Y = insert t B

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem flip : Fork E X Y Q P B A t l :=
  ⟨(union_comm ..).trans g.rows,g.apart.symm,g.nq,g.np,by rw [union_comm,g.cols],
    g.sep.symm,g.tb,g.ta,g.cb,g.ca,g.qb,g.pa⟩

theorem psub : P ⊆ X := g.rows ▸ subset_union_left
theorem asub : A ⊆ Y := by rw [← g.cols]; exact Subset.trans subset_union_left (subset_insert ..)
theorem tin : t ∈ Y := by rw [← g.cols]; exact mem_insert_self ..
theorem rnum : P.card + Q.card = X.card := by rw [← card_union_of_disjoint g.apart,g.rows]
theorem p_edge (hx : x ∈ P) (hy : y ∈ A) : E x y :=
  (mem_nbr.mp (show y ∈ nbr E x Y by rw [g.pa _ hx]; exact mem_insert_of_mem hy)).2
theorem bridge (hx : x ∈ P) : E x t :=
  (mem_nbr.mp (show t ∈ nbr E x Y by rw [g.pa _ hx]; exact mem_insert_self ..)).2

theorem missing (hx : x ∈ P) (hy : y ∈ B) : ¬ E x y := by
  intro e
  have h := mem_nbr.mpr (show y ∈ Y ∧ E x y from ⟨g.flip.asub hy,e⟩)
  rw [g.pa x hx] at h
  exact disjoint_right.mp g.sep hy ((mem_insert.mp h).resolve_left (ne_of_mem_of_not_mem hy g.tb))

theorem count (hx : x ∈ P) : (nbr E x Y).card = l := by
  rw [g.pa _ hx,card_insert_of_notMem g.ta,g.ca]

end Fork

namespace Jackson

/-- If no k-subset of the rows through x can be covered, any pair of
distinct neighborhoods covers all columns and has just one column in common. -/
theorem exclusive (h : Disjoint X Y) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card)
    (hy : Y.card + 1 = l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Cover E U Y U)
    (hf : ∀ U ⊆ X, U.card = k → x ∈ U → ∀ T, ¬ Petals E U Y T l)
    (ha : u ∈ X) (hb : v ∈ X) (hne : nbr E u Y ≠ nbr E v Y) :
    (nbr E u Y ∩ nbr E v Y).card = 1 ∧
    nbr E u Y ∪ nbr E v Y = Y ∧ (nbr E u Y).card = l := by
  have hp := insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb))
  have hsize : ({x,u,v} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  obtain ⟨D,hD,hsD,he⟩ := exists_subsuperset_card_eq hp (hsize.trans h3) hs
  have hh := criticalPair (Disjoint.mono_left hsD h) (by omega) (by omega : D.card ≤ l) hy
    (fun a h' => hd a (hsD h')) (hn D hsD he (hD (mem_insert_self ..)))
    (hf D hsD he (hD (mem_insert_self ..)))
    (hD (by simp : u ∈ ({x,u,v} : Finset V))) (hD (by simp : v ∈ ({x,u,v} : Finset V))) hne
  have hc := card_union_add_card_inter (nbr E u Y) (nbr E v Y)
  have hu := hd _ ha
  have hv := hd _ hb
  have hm := union_subset (show nbr E u Y ⊆ Y from nbr_sub) (show nbr E v Y ⊆ Y from nbr_sub)
  have := card_le_card hm
  exact ⟨by omega,eq_of_subset_of_card_le hm (by omega),by omega⟩

theorem threshold (h : Disjoint X Y) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card)
    (hy : Y.card + 1 = l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card) (hx : x ∈ X)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Cover E U Y U)
    (hf : ∀ U ⊆ X, U.card = k → x ∈ U → ∀ T, ¬ Petals E U Y T l) :
    ∃ P Q A B t, Fork E X Y P Q A B t l ∧ x ∈ P := by
  classical
  have diff : ∃ y ∈ X, nbr E x Y ≠ nbr E y Y := by
    by_contra! hsame
    obtain ⟨D,hxD,hD,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (by simp; omega : ({x} : Finset V).card ≤ k) hs
    apply hn D hD he (singleton_subset_iff.mp hxD)
    apply identical (Disjoint.mono_left hD h) (by omega) (show D.card ≤ l by omega)
      (fun a ha => hd a (hD ha))
    rintro ⟨a,ha,b,hb,hne⟩
    exact hne ((hsame a (hD ha)).symm.trans (hsame b (hD hb)))
  obtain ⟨y,hyX,hne⟩ := diff
  have pair := fun {i j : V} (hi : i ∈ X) (hj : j ∈ X) (hne' : nbr E i Y ≠ nbr E j Y) =>
    exclusive h h3 hk hs hy hd hx hn hf hi hj hne'
  obtain ⟨hi,hu,hca⟩ := pair hx hyX hne
  have hcb := (pair hyX hx hne.symm).2.2
  obtain ⟨t,ht⟩ := card_eq_one.mp hi
  obtain ⟨hta,htb⟩ := mem_inter.mp (show t ∈ nbr E x Y ∩ nbr E y Y by rw [ht]; simp)
  let P := X.filter fun i => nbr E i Y = nbr E x Y
  let Q := X \ P
  let A := (nbr E x Y).erase t
  let B := (nbr E y Y).erase t
  have hxP : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
  have hyQ : y ∈ Q := mem_sdiff.mpr ⟨hyX,fun h' => hne (mem_filter.mp h').2.symm⟩
  have eqA : insert t A = nbr E x Y := insert_erase hta
  have eqB : insert t B = nbr E y Y := insert_erase htb
  have cols : insert t (A ∪ B) = Y := by
    calc
      _ = insert t A ∪ insert t B := by ext z; simp only [mem_insert,mem_union]; tauto
      _ = Y := by rw [eqA,eqB,hu]
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    have hm := mem_inter.mpr ⟨(mem_erase.mp hz).2,(mem_erase.mp hz').2⟩
    rw [ht] at hm
    exact (mem_erase.mp hz).1 (mem_singleton.mp hm)
  have sizeB : B.card + 1 = l := by rw [← hcb,← eqB,card_insert_of_notMem (by simp [B])]
  refine ⟨P,Q,A,B,t,⟨union_sdiff_of_subset (filter_subset ..),sdiff_disjoint.symm,
    ⟨x,hxP⟩,⟨y,hyQ⟩,cols,dis,by simp [A],by simp [B],?_,sizeB,?_,?_⟩,hxP⟩
  · rw [← hca,← eqA,card_insert_of_notMem (by simp [A])]
  · exact fun i h' => (mem_filter.mp h').2.trans eqA.symm
  intro i hi'
  obtain ⟨hiX,hiP⟩ := mem_sdiff.mp hi'
  have hix : nbr E x Y ≠ nbr E i Y := fun he => hiP (mem_filter.mpr ⟨hiX,he.symm⟩)
  have cover := (pair hx hiX hix).2.1
  rw [eqB]
  by_contra hiy
  have count := (pair hiX hyX hiy).1
  have sub : B ⊆ nbr E i Y ∩ nbr E y Y := by
    intro z h'
    have hz := (mem_erase.mp h').2
    have hm : z ∈ nbr E x Y ∪ nbr E i Y := by rw [cover]; exact nbr_sub hz
    refine mem_inter.mpr ⟨(mem_union.mp hm).resolve_left ?_,hz⟩
    intro hh
    have hh' := mem_inter.mpr ⟨hh,hz⟩
    rw [ht] at hh'
    exact (mem_erase.mp h').1 (mem_singleton.mp hh')
  have := card_le_card sub
  omega

end Jackson
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem pathBetween (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X T)
    (hn : X.card = T.card+1) (he : ∀ i ∈ X, ∀ j ∈ T, E i j)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) : Arc E (X ∪ T) a b := by
  have h2 := one_lt_card.mpr (show ∃ i ∈ X, ∃ j ∈ X, i ≠ j from ⟨a,ha,b,hb,hab⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
  have hc : (X.erase b).card = (T.erase z).card + 1 := by
    rw [card_erase_of_mem hb,card_erase_of_mem hz]
    omega
  obtain ⟨i,hi,q⟩ := rowPath sym (Disjoint.mono (erase_subset ..) (erase_subset ..) hd)
    hc (fun i hi j hj => he _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2)
    (mem_erase.mpr ⟨hab,ha⟩)
  have hzb := ne_of_mem_of_not_mem hz (disjoint_left.mp hd hb)
  have hnx := disjoint_right.mp hd hz
  have hnt := disjoint_left.mp hd hb
  have r := q.snoc (show z ∉ X.erase b ∪ T.erase z by simp [hnx])
    (he _ (mem_erase.mp hi).2 _ hz)
  have s := r.snoc (show b ∉ insert z (X.erase b ∪ T.erase z) by simp [hzb.symm,hnt])
    (sym (he _ hb _ hz))
  rwa [← union_insert,insert_erase hz,← insert_union,insert_erase hb] at s

/-- Replace a missing edge in a complete balanced grid by a route
with the two specified neighbors of the exceptional vertex. -/
theorem gridWithOne (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X T)
    (hn : X.card = T.card) (hx : x ∈ X)
    (he : ∀ i ∈ X, i ≠ x → ∀ j ∈ T, E i j)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (ea : E x a) (eb : E x b) :
    Circuit E (X ∪ T) := by
  have hc : T.card = (X.erase x).card + 1 := by
    have := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
    rw [card_erase_of_mem hx]; omega
  have d := Disjoint.mono_right (erase_subset x X) hd.symm
  have q := pathBetween sym d hc (fun i hi j hj =>
    sym (he j (mem_erase.mp hj).2 (mem_erase.mp hj).1 i hi)) ha hb hab
  have hnx := disjoint_left.mp hd hx
  have r := Arc.cons (show x ∉ T ∪ X.erase x by simp [hnx]) ea q
  rw [← union_insert,insert_erase hx,union_comm] at r
  exact ⟨x,b,r,sym eb⟩

theorem withTwo (ha : a ∈ X) (hb : b ∈ X) (h2 : 2 ≤ k) (hk : k ≤ X.card) :
    ∃ U ⊆ X, U.card = k ∧ a ∈ U ∧ b ∈ U := by
  obtain ⟨U,hU,hu,hc⟩ := exists_subsuperset_card_eq (insert_subset ha (singleton_subset_iff.mpr hb))
    (card_le_two.trans h2) hk
  exact ⟨U,hu,hc,hU (mem_insert_self ..),hU (by simp)⟩

theorem withThree (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (h3 : 3 ≤ k) (hk : k ≤ X.card) :
    ∃ U ⊆ X, U.card = k ∧ a ∈ U ∧ b ∈ U ∧ x ∈ U := by
  have hc : ({a,b,x} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
  obtain ⟨U,hU,hu,hs⟩ := exists_subsuperset_card_eq
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hx))) (hc.trans h3) hk
  exact ⟨U,hu,hs,hU (mem_insert_self ..),hU (by simp),hU (by simp)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

theorem Arc.closeThree (q : Arc E D x y) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (ha : a ∉ D) (hb : b ∉ D) (hu : u ∉ D)
    (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (exa : E x a) (eyb : E y b) (eua : E u a) (eub : E u b) :
    Circuit E (insert u (insert a (insert b D))) := by
  have r := q.snoc hb eyb
  exact ⟨u,b,.cons (by simp [hau.symm,hbu.symm,hu]) eua
    (.cons (by simp [hab,ha]) (sym exa) r),sym eub⟩

namespace Petals
variable (g : Petals E X Y T k)
include g

theorem unique (ha : a ∈ X) (hu : u ∈ Y \ T) (hv : v ∈ Y \ T)
    (ea : E a u) (eb : E a v) : u = v := by
  by_contra hne
  have hh := one_lt_card.mpr (show ∃ i ∈ nbr E a (Y \ T), ∃ j ∈ nbr E a (Y \ T), i ≠ j
    from ⟨u,mem_nbr.mpr ⟨hu,ea⟩,v,mem_nbr.mpr ⟨hv,eb⟩,hne⟩)
  rw [g.one _ ha] at hh
  omega

theorem mixed (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hx : x ∈ X) (hz : z ∈ T) (hu : u ∉ X) (huy : u ∉ Y)
    (hw : w ∈ T) (euw : E u w) (ha : a ∈ Y \ T) (eua : E u a) :
    ∃ D ⊆ insert u (X ∪ Y), D.card = 2*k ∧ Circuit E D ∧ x ∈ D ∧ z ∈ D := by
  obtain ⟨i,hi,ei⟩ := g.owner ha
  have := g.size
  have := g.length
  obtain ⟨P,hP,hc,hxP,hiP⟩ := withTwo hx hi (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨j,hj,hji⟩ := pick_different (by omega : 1 < P.card) i
  have hly := Subset.trans (erase_subset w T) g.core
  have sep := Disjoint.mono hP hly hd
  have hn : P.card = (T.erase w).card+1 := by rw [card_erase_of_mem hw]; omega
  have q := pathBetween sym sep hn (fun a ha b hb => g.edge (hP ha) (mem_erase.mp hb).2) hj hiP hji
  have hwY := g.core hw
  obtain ⟨haY,haT⟩ := mem_sdiff.mp ha
  have hwP := disjoint_right.mp (Disjoint.mono_left hP hd) hwY
  have haP := disjoint_right.mp (Disjoint.mono_left hP hd) haY
  have nm : w ∉ P ∪ T.erase w := by simp [hwP]
  have na : a ∉ P ∪ T.erase w := by simp [haP,haT]
  have nu : u ∉ P ∪ T.erase w := fun hh => (mem_union.mp hh).elim
    (fun h' => hu (hP h')) (fun h' => huy (hly h'))
  have hwa := ne_of_mem_of_not_mem hw haT
  have hwu := ne_of_mem_of_not_mem hwY huy
  have hau := ne_of_mem_of_not_mem haY huy
  have cyc := q.closeThree sym nm na nu hwa hwu hau (g.edge (hP hj) hw) ei euw eua
  rw [insert_comm w a,← union_insert,insert_erase hw] at cyc
  have sub := insert_subset (mem_union_right X haY) (union_subset_union hP g.core)
  refine ⟨_,insert_subset_insert u sub,?_,cyc,?_,?_⟩
  · have hno : u ∉ X ∪ Y := fun h' => (mem_union.mp h').elim hu huy
    rw [card_insert_of_notMem (fun hi => hno (sub hi)),card_insert_of_notMem (by simp [haP,haT]),
      card_union_of_disjoint (Disjoint.mono hP g.core hd)]
    omega
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hxP))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hz))

theorem extra (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hx : x ∈ X) (hz : z ∈ T) (hu : u ∉ X) (huy : u ∉ Y)
    (hdg : k ≤ (nbr E u Y).card) :
    ∃ D ⊆ insert u (X ∪ Y), D.card = 2*k ∧ Circuit E D ∧ x ∈ D ∧ z ∈ D := by
  have hc := g.length
  have hs := g.size
  have := nbr_parts (E:=E) (a:=u) g.core
  have := nbr_bound (E:=E) (a:=u) (s:=T)
  by_cases h : (nbr E u T).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nbr E u (Y \ T)).card)
    exact g.mixed sym hd hk hx hz hu huy (nbr_sub hw) (mem_nbr.mp hw).2
      (nbr_sub ha) (mem_nbr.mp ha).2
  have zero : (nbr E u T).card = 0 := Nat.eq_zero_of_not_pos (fun h' => h (card_pos.mp h'))
  have := g.extras
  have full := eq_of_subset_of_card_le
    (show nbr E u (Y \ T) ⊆ Y \ T from nbr_sub) (by omega)
  obtain ⟨i,hi,hix⟩ := pick_different (by omega : 1 < X.card) x
  obtain ⟨a,ha'⟩ := card_pos.mp (by rw [g.one _ hi]; decide : 0 < (nbr E i (Y \ T)).card)
  obtain ⟨b,hb'⟩ := card_pos.mp (by rw [g.one _ hx]; decide : 0 < (nbr E x (Y \ T)).card)
  obtain ⟨ha,ei⟩ := mem_nbr.mp ha'
  obtain ⟨hb,ej⟩ := mem_nbr.mp hb'
  have eua := (mem_nbr.mp (show a ∈ nbr E u (Y \ T) by rw [full]; exact ha)).2
  have eub := (mem_nbr.mp (show b ∈ nbr E u (Y \ T) by rw [full]; exact hb)).2
  have hab := ne_of_mem_of_not_mem ha' (disjoint_right.mp (g.apart _ hi _ hx hix) hb')
  obtain ⟨P,hP,hp,hiP,hxP⟩ := withTwo hi hx (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨L,hzL',hL,hl⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (by rw [card_singleton]; omega : ({z} : Finset V).card ≤ k-2) (by omega)
  have hzL := singleton_subset_iff.mp hzL'
  have hly := Subset.trans hL g.core
  have sep := Disjoint.mono hP hly hd
  have q := pathBetween sym sep (by omega) (fun i hi j hj => g.edge (hP hi) (hL hj))
    hiP hxP hix
  have miss (i) (hi : i ∈ Y \ T) : i ∉ P ∪ L :=
    fun hm => (mem_union.mp hm).elim
      (fun h' => disjoint_left.mp hd (hP h') (mem_sdiff.mp hi).1)
      (fun h' => (mem_sdiff.mp hi).2 (hL h'))
  have hnu : u ∉ P ∪ L := fun hm => (mem_union.mp hm).elim (fun h' => hu (hP h'))
    (fun h' => huy (hly h'))
  have hau := ne_of_mem_of_not_mem (mem_sdiff.mp ha).1 huy
  have hbu := ne_of_mem_of_not_mem (mem_sdiff.mp hb).1 huy
  have r := q.closeThree sym (miss _ ha) (miss _ hb) hnu hab hau hbu ei ej eua eub
  have inc := insert_subset (mem_union_right X (mem_sdiff.mp ha).1)
    (insert_subset (mem_union_right X (mem_sdiff.mp hb).1) (union_subset_union hP hly))
  refine ⟨_,insert_subset_insert u inc,?_,r,?_,?_⟩
  · rw [card_insert_of_notMem (fun hm => (mem_insert.mp hm).elim hau.symm
       (fun h' => (mem_insert.mp h').elim hbu.symm hnu)),
       card_insert_of_notMem (fun hm => (mem_insert.mp hm).elim hab (miss _ ha)),
       card_insert_of_notMem (miss _ hb),card_union_of_disjoint sep]
    omega
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hxP)))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hzL)))

end Petals
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem restrict (hs : D ⊆ X) (hp : (P ∩ D).Nonempty) (hq : (Q ∩ D).Nonempty) :
    Fork E D Y (P ∩ D) (Q ∩ D) A B t l := by
  have hr : P ∩ D ∪ Q ∩ D = D := by
    rw [← union_inter_distrib_right,g.rows,inter_eq_right.mpr hs]
  exact ⟨hr,Disjoint.mono inter_subset_left inter_subset_left g.apart,hp,hq,
    g.cols,g.sep,g.ta,g.tb,g.ca,g.cb,fun i hi => g.pa i (mem_inter.mp hi).1,
    fun i hi => g.qb i (mem_inter.mp hi).1⟩

theorem strand (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (hs : R ⊆ A) (hc : P.card ≤ R.card + 1) :
    ∃ J ⊆ R, J.card + 1 = P.card ∧ ∃ u ∈ P, Arc E (P ∪ J) x u := by
  have := card_pos.mpr g.np
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (by omega : P.card - 1 ≤ R.card)
  have hja := Subset.trans hJ hs
  have hnum : P.card = J.card + 1 := by omega
  exact ⟨J,hJ,hnum.symm,rowPath sym
    (Disjoint.mono g.psub (Subset.trans hja g.asub) hd) hnum
    (fun i hi j hj' => g.p_edge hi (hja hj')) hx⟩

theorem blocks (hd : Disjoint X Y) (ha : R ⊆ A) (hb : T ⊆ B) :
    Disjoint (P ∪ R) (Q ∪ T) :=
  disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨g.apart,Disjoint.mono g.psub (Subset.trans hb g.flip.asub) hd⟩,
     disjoint_union_right.mpr ⟨(Disjoint.mono g.flip.psub (Subset.trans ha g.asub) hd).symm,
       Disjoint.mono ha hb g.sep⟩⟩

/-- Two alternating paths joined at the unique shared column. -/
theorem joined (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (hy : y ∈ Q) (ha : R ⊆ A) (hb : T ⊆ B)
    (hc : P.card ≤ R.card + 1) (he : Q.card ≤ T.card + 1) :
    ∃ J ⊆ R, ∃ L ⊆ T, (insert t (J ∪ L)).card + 1 = X.card ∧
      Arc E (X ∪ insert t (J ∪ L)) x y := by
  obtain ⟨J,hJ,hj,u,hu,q⟩ := g.strand sym hd hx ha hc
  obtain ⟨L,hL,hl,v,hv,r⟩ := g.flip.strand sym hd hy hb he
  have hja := Subset.trans hJ ha
  have hlb := Subset.trans hL hb
  have hp := disjoint_right.mp hd g.tin
  have htj : t ∉ J := fun hm => g.ta (hja hm)
  have htl : t ∉ L := fun hm => g.tb (hlb hm)
  have htP : t ∉ P := fun hm => hp (g.psub hm)
  have htQ : t ∉ Q := fun hm => hp (g.flip.psub hm)
  have s := q.snoc (show t ∉ P ∪ J by simp [htj,htP]) (g.bridge hu)
  have d := disjoint_insert_left.mpr
    ⟨show t ∉ Q ∪ L by simp [htQ,htl],g.blocks hd hja hlb⟩
  have f := s.glue (r.flip sym) d (sym (g.flip.bridge hv))
  refine ⟨J,hJ,L,hL,?_,?_⟩
  · rw [card_insert_of_notMem (by simp [htj,htl]),
      card_union_of_disjoint (Disjoint.mono hja hlb g.sep)]
    have := g.rnum
    omega
  have eq : insert t (P ∪ J) ∪ (Q ∪ L) = X ∪ insert t (J ∪ L) := by
    rw [← g.rows,insert_union,union_insert,union_union_union_comm]
  rwa [eq] at f

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

def OnLoop (E : V → V → Prop) (S : Finset V) (n : ℕ) (z : V) : Prop :=
  ∃ C ⊆ S, C.card = n ∧ Circuit E C ∧ z ∈ C

def TwoEdges (E : V → V → Prop) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ u ∈ A, ∃ v ∈ B, a ≠ u ∧ b ≠ v ∧ E a b ∧ E u v

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem flanked (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (ha : a ∈ A) (hu : u ∈ A) (hne : a ≠ u) (hc : P.card + 1 ≤ A.card) :
    ∃ J ⊆ A, J.card = P.card + 1 ∧ a ∈ J ∧ Arc E (P ∪ J) a u := by
  obtain ⟨x,hx⟩ := g.np
  have hsz := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hu))
  rw [card_pair hne] at hsz
  obtain ⟨J,hJ,hj,w,hw,q⟩ := g.strand sym hd hx
    (sdiff_subset : A \ {a,u} ⊆ A) (by omega)
  have haJ : a ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (by simp)
  have huJ : u ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (by simp)
  have haP := disjoint_right.mp (Disjoint.mono g.psub g.asub hd) ha
  have huP := disjoint_right.mp (Disjoint.mono g.psub g.asub hd) hu
  refine ⟨insert a (insert u J),insert_subset ha (insert_subset hu (Subset.trans hJ sdiff_subset)),
    ?_,mem_insert_self ..,?_⟩
  · rw [card_insert_of_notMem (by simp [hne,haJ]),card_insert_of_notMem huJ]; omega
  rw [union_insert,union_insert]
  exact .cons (by simp [hne,haP,haJ]) (sym (g.p_edge hx ha))
    (q.snoc (by simp [huP,huJ]) (g.p_edge hw hu))

/-- Two disjoint edges between the private column sets close a cycle
with two more columns than rows. -/
theorem matching (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hm : TwoEdges E A B) :
    ∃ J ⊆ Y, J.card = X.card + 2 ∧ (J ∩ B).Nonempty ∧ Circuit E (X ∪ J) := by
  obtain ⟨a,ha,b,hb,u,hu,v,hv,hau,hbv,eab,euv⟩ := hm
  have := g.rnum
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := g.ca
  have := g.cb
  obtain ⟨J,hJ,hj,_,q⟩ := g.flanked sym hd ha hu hau (by omega)
  obtain ⟨K,hK,hk,hbk,r⟩ := g.flip.flanked sym hd hb hv hbv (by omega)
  have w := q.glue (r.flip sym) (g.blocks hd hJ hK) euv
  refine ⟨J ∪ K,union_subset (Subset.trans hJ g.asub) (Subset.trans hK g.flip.asub),
    ?_,⟨b,mem_inter.mpr ⟨mem_union_right _ hbk,hb⟩⟩,?_⟩
  · rw [card_union_of_disjoint (Disjoint.mono hJ hK g.sep)]
    omega
  rw [union_union_union_comm,g.rows] at w
  exact ⟨a,b,w,sym eab⟩

theorem single (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card ≤ l) (hx : x ∈ P) (hy : y ∈ Q) (hu : u ∉ X) (huy : u ∉ Y)
    (ex : E x u) (ey : E y u) :
    ∃ J ⊆ insert u Y, J.card = X.card ∧ Circuit E (X ∪ J) := by
  have := g.rnum
  have := g.ca
  have := g.cb
  obtain ⟨J,hJ,K,hK,hc,q⟩ :=
    g.joined sym hd hx hy (Subset.refl A) (Subset.refl B) (by omega) (by omega)
  have sub : insert t (J ∪ K) ⊆ Y := insert_subset g.tin
    (union_subset (Subset.trans hJ g.asub) (Subset.trans hK g.flip.asub))
  have hn : u ∉ insert t (J ∪ K) := fun hh => huy (sub hh)
  refine ⟨insert u (insert t (J ∪ K)),insert_subset_insert u sub,?_,?_⟩
  · rw [card_insert_of_notMem hn,hc]
  rw [union_insert]
  exact ⟨u,y,.cons (fun h => (mem_union.mp h).elim hu hn) (sym ex) q,ey⟩

/-- A row outside the selected set which hits both private blocks
can close a cycle through the shared column. -/
theorem extraRow (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hu : u ∉ X) (huy : u ∉ Y)
    (ha : a ∈ A) (hb : b ∈ B) (ea : E u a) (eb : E u b) :
    OnLoop E (insert u (X ∪ Y)) (2*(X.card+1)) t := by
  have := g.rnum
  have := g.ca
  have := g.cb
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := card_erase_of_mem ha
  have := card_erase_of_mem hb
  obtain ⟨x,hx⟩ := g.np
  obtain ⟨y,hy⟩ := g.nq
  obtain ⟨J,hJ,K,hK,hc,q⟩ :=
    g.joined sym hd hx hy (erase_subset a A) (erase_subset b B) (by omega) (by omega)
  let F := insert t (J ∪ K)
  have hja := Subset.trans hJ (erase_subset ..)
  have hkb := Subset.trans hK (erase_subset ..)
  have sub : F ⊆ Y := insert_subset g.tin
    (union_subset (Subset.trans hja g.asub) (Subset.trans hkb g.flip.asub))
  have haY := g.asub ha
  have hbY := g.flip.asub hb
  have haK : a ∉ K := fun h' => disjoint_left.mp g.sep ha (hkb h')
  have hbJ : b ∉ J := fun h' => disjoint_right.mp g.sep hb (hja h')
  have haJ : a ∉ J := fun h' => (mem_erase.mp (hJ h')).1 rfl
  have hbK : b ∉ K := fun h' => (mem_erase.mp (hK h')).1 rfl
  have hnA : a ∉ X ∪ F := by
    simp [F,disjoint_right.mp hd haY,ne_of_mem_of_not_mem ha g.ta,haK,haJ]
  have hnB : b ∉ X ∪ F := by
    simp [F,disjoint_right.mp hd hbY,ne_of_mem_of_not_mem hb g.tb,hbJ,hbK]
  have hnU : u ∉ X ∪ F := fun hh => huy (sub ((mem_union.mp hh).resolve_left hu))
  have hab := ne_of_mem_of_not_mem ha (disjoint_right.mp g.sep hb)
  have hau := ne_of_mem_of_not_mem haY huy
  have hub := (ne_of_mem_of_not_mem hbY huy).symm
  have ns : a ∉ insert u (insert b (X ∪ F)) := by simp [hau,hab,hnA]
  have nt : u ∉ insert b (X ∪ F) := by simp [hub,hnU]
  refine ⟨insert a (insert u (insert b (X ∪ F))),?_,?_,?_,?_⟩
  · apply insert_subset (mem_insert_of_mem (mem_union_right _ haY))
    apply insert_subset (mem_insert_self ..)
    apply insert_subset (mem_insert_of_mem (mem_union_right _ hbY))
    exact Subset.trans (union_subset_union (Subset.refl _) sub) (subset_insert ..)
  · change F.card + 1 = X.card at hc
    rw [card_insert_of_notMem ns,card_insert_of_notMem nt,card_insert_of_notMem hnB,
      card_union_of_disjoint (Disjoint.mono_right sub hd)]
    omega
  · exact ⟨a,u,.cons ns (sym (g.p_edge hx ha)) ((q.snoc hnB (g.flip.p_edge hy hb)).snoc nt
      (sym eb)),ea⟩
  · simp [F]

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

theorem OnLoop.mono (h : OnLoop E S k x) (hs : S ⊆ R) : OnLoop E R k x := by
  obtain ⟨C,hC,hc,q,hx⟩ := h
  exact ⟨C,Subset.trans hC hs,hc,q,hx⟩

theorem Jackson.Cover.circuit (h : Jackson.Cover E X Y X)
    (sym : ∀ ⦃i j⦄, E i j → E j i) :
    ∃ T ⊆ Y, T.card = X.card ∧ Circuit E (X ∪ T) := by
  obtain ⟨T,ht,hc,q⟩ := h
  exact ⟨T,ht,hc,q.weaken (fun _ _ _ _ e =>
    e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2))⟩

/-- A column incident with every selected row may be substituted for
any other column on an alternating cycle. -/
theorem Jackson.Cover.through (h : Jackson.Cover E X Y X)
    (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y) (hs : 1 ≤ X.card)
    (ht : t ∈ Y) (he : ∀ i ∈ X, E i t) : OnLoop E (X ∪ Y) (2*X.card) t := by
  obtain ⟨Z,hZ,hz,q⟩ := h
  have sc : X ∪ Z ⊆ X ∪ Y := union_subset_union (Subset.refl X) hZ
  have hc : (X ∪ Z).card = 2*X.card := by
    rw [card_union_of_disjoint (Disjoint.mono_right hZ hd)]
    omega
  by_cases hn : t ∈ X ∪ Z
  · exact ⟨_,sc,hc,q.weaken (fun _ _ _ _ e =>
      e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2)),hn⟩
  obtain ⟨a,ha⟩ := card_pos.mp hs
  obtain ⟨f,p⟩ := q.orient
  have hfa := p.rowStep hd (Subset.refl X) ha
  have hf := p.colStep hd hZ hfa
  have r := p.substitute (by omega) (mem_union_left Z ha) hn
    (.left ha ht (he _ ha)) (.right hf ht (he _ hf))
  refine ⟨_,insert_subset (mem_union_right _ ht) (Subset.trans (erase_subset ..) sc),?_,
    r.weaken (fun _ _ _ _ e => e.elim (fun e' => e'.2.2) (fun e' => sym e'.2.2)),
    mem_insert_self ..⟩
  rw [card_insert_of_notMem (by simp [hn]),card_erase_of_mem (mem_union_right _ hfa)]
  omega

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem trim (hx : x ∈ P) (h2 : 2 ≤ k) (hs : k ≤ X.card) :
    ∃ D ⊆ X, D.card = k ∧ x ∈ D ∧ Fork E D Y (P ∩ D) (Q ∩ D) A B t l := by
  obtain ⟨y,hy⟩ := g.nq
  have hsub := insert_subset (g.psub hx) (singleton_subset_iff.mpr (g.flip.psub hy))
  obtain ⟨D,hD,hDX,hd⟩ := exists_subsuperset_card_eq hsub (card_le_two.trans h2) hs
  have hxD := hD (mem_insert_self ..)
  have hyD := hD (by simp : y ∈ ({x,y} : Finset V))
  exact ⟨D,hDX,hd,hxD,g.restrict hDX ⟨x,mem_inter.mpr ⟨hx,hxD⟩⟩
    ⟨y,mem_inter.mpr ⟨hy,hyD⟩⟩⟩

theorem shortCycle (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hx : x ∈ P) (h3 : 3 ≤ k) (hk : k ≤ l) (hs : k ≤ X.card) (hm : TwoEdges E A B) :
    ∃ D ⊆ X, D.card + 1 = k ∧ x ∈ D ∧ ∃ J ⊆ Y, J.card = k+1 ∧
      (J ∩ B).Nonempty ∧ Circuit E (D ∪ J) := by
  obtain ⟨D,hD,hc,hxD,r⟩ := g.trim hx (by omega : 2 ≤ k-1) (by omega)
  obtain ⟨J,hJ,hj,hn,q⟩ := r.matching sym (Disjoint.mono_left hD hd) (by omega) hm
  exact ⟨D,hD,by omega,hxD,J,hJ,by omega,hn,q⟩

theorem rowBound (h2 : 2 ≤ k) (hk : k ≤ l)
    (hd : Disjoint X Y) (hx : x ∈ P)
    (hn : ∀ U ⊆ X, U.card = k → x ∈ U → ¬ Jackson.Cover E U Y U) :
    P.card < k := by
  by_contra! hc
  obtain ⟨D,hxD,hD,he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; omega) hc
  have hs := Subset.trans hD g.psub
  apply hn _ hs he (singleton_subset_iff.mp hxD)
  apply Jackson.identical (Disjoint.mono_left hs hd) (by omega) (he.le.trans hk)
  · exact fun _ hi => (g.count (hD hi)).ge
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((g.pa a (hD ha)).trans (g.pa b (hD hb)).symm)

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}

variable {p : Paint V} {c : Bool}

/-- If a bipartite graph has no pair of disjoint edges, deleting a
single vertex is enough to remove all its edges. -/
theorem starCut (ha : A.Nonempty) (hb : B.Nonempty) (hn : ¬ TwoEdges E A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ i ∈ A.erase a, ∀ j ∈ B.erase b, ¬ E i j := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, E a b
  · obtain ⟨a,haa,b,hbb,e⟩ := h
    refine ⟨a,haa,b,hbb,?_⟩
    intro i hi j hj e'
    exact hn ⟨a,haa,b,hbb,i,(mem_erase.mp hi).2,j,(mem_erase.mp hj).2,
      (mem_erase.mp hi).1.symm,(mem_erase.mp hj).1.symm,e,e'⟩
  obtain ⟨a,haa⟩ := ha
  obtain ⟨b,hbb⟩ := hb
  exact ⟨a,haa,b,hbb,fun i hi j hj e =>
    h ⟨i,(mem_erase.mp hi).2,j,(mem_erase.mp hj).2,e⟩⟩

omit [DecidableEq V] in
theorem sameEnd (ha : 1 < A.card) (hn : ¬ TwoEdges E A B)
    (he : ∀ i ∈ A, ∃ j ∈ B, E i j) :
    ∃ b ∈ B, ∀ i ∈ A, ∀ j ∈ B, E i j ↔ j = b := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp ha
  obtain ⟨b,hb,eub⟩ := he _ hu
  obtain ⟨a,haa,eva⟩ := he _ hv
  have hab : b = a := Classical.byContradiction
    (fun h' => hn ⟨u,hu,b,hb,v,hv,a,haa,huv,h',eub,eva⟩)
  subst a
  have unique (i) (hi : i ∈ A) (j) (hj : j ∈ B) (e : E i j) : j = b := by
    by_contra hne
    by_cases hiu : i = u
    · subst i
      exact hn ⟨u,hu,j,hj,v,hv,b,hb,huv,hne,e,eva⟩
    exact hn ⟨i,hi,j,hj,u,hu,b,hb,hiu,hne,e,eub⟩
  refine ⟨b,hb,fun i hi j hj => ⟨unique _ hi _ hj,?_⟩⟩
  rintro rfl
  obtain ⟨v,hv,ev⟩ := he _ hi
  exact unique _ hi _ hv ev ▸ ev

omit [DecidableEq V] in
theorem Paint.rev (p : Paint V) (c : Bool) (i j : V) :
    p.E c i j ↔ ¬ p.E (!c) i j := by rw [p.opp,not_not]

namespace Fork
variable (g : Fork (p.E (!c)) X Y P Q A B t l)
include g

theorem opposite (hx : x ∈ P) (hy : y ∈ B) : p.E c x y :=
  (p.rev c x y).mpr (g.missing hx hy)

/-- In the absence of two disjoint edges of the fork color, a single
edge of the original color crossing row classes yields a complete grid. -/
theorem gridAcross (hd : Disjoint X Y) (hx : x ∈ P) (hy : y ∈ Q)
    (hk : 2 ≤ k) (hl : k < l) (e : p.E c x y) (hn : ¬ TwoEdges (p.E (!c)) A B) :
    ∃ R ⊆ A, ∃ T ⊆ B, R.card + 1 = k ∧ T.card + 1 = k ∧
      Circuit (p.E c) (insert x R ∪ insert y T) := by
  have ca := g.ca
  have cb := g.cb
  obtain ⟨a,ha,b,hb,hcut⟩ := starCut (card_pos.mp (by omega : 0 < A.card))
    (card_pos.mp (by omega : 0 < B.card)) hn
  have := card_erase_of_mem ha
  have := card_erase_of_mem hb
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (by omega : k-1 ≤ (A.erase a).card)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : k-1 ≤ (B.erase b).card)
  have hra := Subset.trans hR (erase_subset ..)
  have htb := Subset.trans hT (erase_subset ..)
  have hxy := ne_of_mem_of_not_mem hx (disjoint_right.mp g.apart hy)
  have hxr := disjoint_left.mp hd (g.psub hx)
  have hyt := disjoint_left.mp hd (g.flip.psub hy)
  have hrY := Subset.trans hra g.asub
  have htY := Subset.trans htb g.flip.asub
  have hm : Disjoint (insert x R) (insert y T) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hi => (mem_insert.mp hi).elim hxy (fun h' => hxr (htY h')),
      fun hi => hyt (hrY hi),Disjoint.mono hra htb g.sep⟩
  refine ⟨R,hra,T,htb,by omega,by omega,gridCycle (p.sym _) hm ?_ ?_ (insert_nonempty ..)⟩
  · rw [card_insert_of_notMem (fun h' => hxr (hrY h')),
      card_insert_of_notMem (fun h' => hyt (htY h')),hr,ht]
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · exact e
  · exact g.opposite hx (htb hj)
  · exact p.sym _ (g.flip.opposite hy (hra hi))
  exact (p.rev _ _ _).mpr (hcut i (hR hi) j (hT hj))

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

structure Denied (p : Paint V) (S : Finset V) (k l : ℕ) : Prop where
  length : 3 ≤ k
  large : k ≤ l
  size : S.card + 1 = 2*k+2*l
  bad : ¬ Found p S k l

structure RingOn (p : Paint V) (c : Bool) (S C : Finset V) (k : ℕ) : Prop where
  sub : C ⊆ S
  card : C.card = 2*k
  circuit : Circuit (p.E c) C

namespace Denied
variable (h : Denied p S k l)
include h

theorem sparse (g : RingOn p c S C k) (hx : x ∈ C) :
    (nbr (p.E c) x (S \ C)).card < l :=
  Nat.lt_of_not_le fun hh => h.bad ⟨c,C,g.sub,g.card,g.circuit,x,hx,hh⟩

theorem out (g : RingOn p c S C k) : (S \ C).card + 1 = l+l := by
  have := h.size
  have := g.card
  have := card_sdiff_add_card_eq_card g.sub
  omega

theorem many (g : RingOn p c S C k) (x) (hx : x ∈ C) :
    l ≤ (nbr (p.E (!c)) x (S \ C)).card := by
  have := h.sparse g hx
  have := p.split c x (S \ C)
  have := h.out g
  omega

theorem fromLeaves (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (hd : Disjoint C W) (he : ∀ i ∈ W, p.E c x i) (hc : l ≤ W.card) : False := by
  have sub : W ⊆ nbr (p.E c) x (S \ C) := fun i hi =>
    mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hw hi,disjoint_right.mp hd hi⟩,he i hi⟩
  exact (h.sparse g hx).not_ge (hc.trans (card_le_card sub))

/-- Count leaves from a proposed supply W, after deducting every
cycle vertex except a known disjoint subset. -/
theorem budget (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (he : ∀ i ∈ W, p.E c x i) (hd : D ⊆ C) (hs : Disjoint D W) :
    W.card + D.card < 2*k+l := by
  have sub : W \ C ⊆ nbr (p.E c) x (S \ C) := by
    intro i hi
    obtain ⟨hiw,hic⟩ := mem_sdiff.mp hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hw hiw,hic⟩,he i hiw⟩
  have hu := (card_le_card sub).trans_lt (h.sparse g hx)
  have hh : W ∩ C ⊆ C \ D := fun i hi => mem_sdiff.mpr
    ⟨(mem_inter.mp hi).2,disjoint_right.mp hs (mem_inter.mp hi).1⟩
  have := card_le_card hh
  have := card_sdiff_add_card_eq_card hd
  have := card_sdiff_add_card_inter W C
  have := g.card
  omega

theorem pressure (g : RingOn p c S C k) (hx : x ∈ C) (hw : W ⊆ S)
    (he : ∀ i ∈ W, p.E c x i) (hnum : k+l ≤ W.card) (hd : D ⊆ C)
    (hs : Disjoint D W) (hc : k ≤ D.card) : False := by
  have := h.budget g hx hw he hd hs
  omega

end Denied

theorem ringUnion (h : X ⊆ S) (ht : T ⊆ S) (hd : Disjoint X T)
    (hc : X.card + T.card = 2*k) (q : Circuit (p.E c) (X ∪ T)) :
    RingOn p c S (X ∪ T) k :=
  ⟨union_subset h ht,(card_union_of_disjoint hd).trans hc,q⟩

omit [DecidableEq V] in
theorem inNbr (h : W ⊆ nbr E x S) : ∀ i ∈ W, E x i :=
  fun _ hi => (mem_nbr.mp (h hi)).2

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

/-- Every subset of a path's vertex set closed under forward
edges contains the entire path once it contains the first vertex. -/
theorem Arc.propagate (q : Arc E C x y) (hx : x ∈ D)
    (h : ∀ i ∈ D, ∀ j ∈ C, E i j → j ∈ D) : C ⊆ D := by
  induction q with
  | point => exact singleton_subset_iff.mpr hx
  | @cons a b c s _ e p ih =>
    exact insert_subset hx (ih (h a hx b (mem_insert_of_mem p.first) e)
      (fun i hi j hj => h i hi j (mem_insert_of_mem hj)))

theorem Circuit.exit (q : Circuit E C) (hx : x ∈ X) (hs : X ⊆ C) (hh : X.card < C.card) :
    ∃ i ∈ X, ∃ j ∈ C, j ∉ X ∧ E i j := by
  by_contra hn
  obtain ⟨f,p⟩ := q.orient
  obtain ⟨b,r,_⟩ := p.fromOrigin (hs hx)
  apply hh.not_ge
  apply card_le_card
  exact r.propagate hx (fun i hi j hj e =>
    Classical.byContradiction (fun h' => hn ⟨i,hi,j,hj,h',e⟩))

def Rooted (E : V → V → Prop) (X : Finset V) (x : V) : Prop :=
  ∀ D : Finset V, x ∈ D → (∀ i ∈ D, ∀ j ∈ X, E i j → j ∈ D) → X ⊆ D

theorem Rooted.add (h : Rooted E X x) (hi : a ∈ X) (he : E a b) :
    Rooted E (insert b X) x := by
  intro D hx hc
  have sub := h _ hx (fun i hi j hj => hc i hi j (mem_insert_of_mem hj))
  exact insert_subset (hc _ (sub hi) _ (mem_insert_self ..) he) sub

theorem Rooted.crossing (h : Rooted E X x) (hx : x ∈ P)
    (hr : P ∪ Q = X) (hd : Disjoint P Q) (hn : Q.Nonempty) :
    ∃ i ∈ P, ∃ j ∈ Q, E i j := by
  by_contra he
  have sub : X ⊆ P := by
    apply h _ hx
    intro i hi j hj e
    rw [← hr] at hj
    exact (mem_union.mp hj).resolve_right fun h' => he ⟨i,hi,j,h',e⟩
  obtain ⟨y,hy⟩ := hn
  exact disjoint_right.mp hd hy (sub (by rw [← hr]; exact mem_union_right _ hy))

theorem Circuit.grow (q : Circuit E C) (hx : x ∈ X) (hs : X ⊆ C)
    (hr : Rooted E X x) (hk : X.card ≤ k) (hc : k ≤ C.card) :
    ∃ D ⊆ C, X ⊆ D ∧ D.card = k ∧ Rooted E D x := by
  suffices aux : ∀ n : ℕ, ∀ A ⊆ C, x ∈ A → Rooted E A x → A.card + n = k →
      ∃ D ⊆ C, A ⊆ D ∧ D.card = k ∧ Rooted E D x from
    aux (k-X.card) X hs hx hr (by omega)
  intro n
  induction n with
  | zero =>
    intro A ha _ h m
    exact ⟨A,ha,Subset.refl A,by omega,h⟩
  | succ n ih =>
    intro A ha hx' h m
    obtain ⟨i,hi,j,hj,hja,e⟩ := q.exit hx' ha (by omega)
    obtain ⟨D,hD,hsD,he,hd⟩ := ih (insert j A) (insert_subset hj ha) (mem_insert_of_mem hx')
      (h.add hi e) (by rw [card_insert_of_notMem hja]; omega)
    exact ⟨D,hD,Subset.trans (subset_insert ..) hsD,he,hd⟩

/-- Grow the star at x until exactly k vertices have been selected. -/
theorem RingOn.half (g : RingOn p c S C k) (hx : x ∈ C)
    (hh : k ≤ (nbr (p.E (!c)) x (C.erase x)).card) :
    ∃ X ⊆ C, X.card = k ∧ x ∈ X ∧ Rooted (p.E c) X x ∧
      ∀ i ∈ C \ X, p.E (!c) x i := by
  let R := nbr (p.E c) x (C.erase x)
  have hsub : insert x R ⊆ C :=
    insert_subset hx (Subset.trans nbr_sub (erase_subset ..))
  have hsize : (insert x R).card ≤ k := by
    have := p.split c x (C.erase x)
    rw [card_erase_of_mem hx,g.card] at this
    have := card_insert_le x R
    dsimp [R] at *
    have := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
    have := g.card
    omega
  have hr : Rooted (p.E c) (insert x R) x := by
    intro D hD hc
    exact insert_subset hD (fun i hi => hc _ hD _ (mem_insert_of_mem hi) (mem_nbr.mp hi).2)
  obtain ⟨X,hX,hS,he,hh'⟩ := g.circuit.grow (mem_insert_self ..) hsub hr hsize
    (by rw [g.card]; omega)
  have hxX := hS (mem_insert_self ..)
  refine ⟨X,hX,he,hxX,hh',?_⟩
  intro i hi
  obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
  exact (p.opp c _ _).mpr (fun e => hni (hS (mem_insert_of_mem (mem_nbr.mpr
    ⟨mem_erase.mpr ⟨(ne_of_mem_of_not_mem hxX hni).symm,hi⟩,e⟩))))

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

/-- The half of a monochromatic cycle containing the proposed root,
when all remaining cycle vertices have the other color to the root. -/
structure Half (p : Paint V) (c : Bool) (S C X : Finset V) (k : ℕ) (x : V) : Prop where
  ring : RingOn p c S C k
  sub : X ⊆ C
  size : X.card = k
  center : x ∈ X
  reach : Rooted (p.E c) X x
  edges : ∀ i ∈ C \ X, p.E (!c) x i

namespace Half
variable (r : Half p c S C X k x)
include r

theorem inside : X ⊆ S := Subset.trans r.sub r.ring.sub
theorem sep : Disjoint X (S \ C) := Disjoint.mono_left r.sub sdiff_disjoint.symm
theorem wcard : (C \ X).card = k := by
  have := card_sdiff_add_card_eq_card r.sub
  have := r.ring.card
  have := r.size
  omega

variable (h : Denied p S k l)
include h

theorem supply : k+l ≤ (nbr (p.E (!c)) x (S \ X)).card := by
  let M := nbr (p.E (!c)) x (S \ C)
  have hd : Disjoint (C \ X) M := Disjoint.mono sdiff_subset nbr_sub sdiff_disjoint.symm
  have hs : (C \ X) ∪ M ⊆ nbr (p.E (!c)) x (S \ X) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨r.ring.sub (mem_sdiff.mp hi).1,
        (mem_sdiff.mp hi).2⟩,r.edges _ hi⟩
    obtain ⟨hi',e⟩ := mem_nbr.mp hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi').1,
      fun h' => (mem_sdiff.mp hi').2 (r.sub h')⟩,e⟩
  apply le_trans _ (card_le_card hs)
  rw [card_union_of_disjoint hd,r.wcard]
  exact Nat.add_le_add_left (h.many r.ring _ (r.sub r.center)) _

theorem impossible (q : RingOn p (!c) S D k) (hxD : x ∈ D)
    (ht : T ⊆ D) (hc : k ≤ T.card) (he : ∀ i ∈ T, i ∈ X ∨ ¬ p.E (!c) x i) : False := by
  apply h.pressure q hxD (Subset.trans nbr_sub sdiff_subset) (inNbr (Subset.refl _))
    (r.supply h) ht _ hc
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨hm,ei⟩ := mem_nbr.mp hi'
  exact (he _ hi).elim (mem_sdiff.mp hm).2 (fun hn => hn ei)

theorem whole (hj : T ⊆ S) (hd : Disjoint X T) (hc : T.card = k)
    (q : Circuit (p.E (!c)) (X ∪ T)) : False := by
  have := r.size
  have g := ringUnion r.inside hj hd (by omega : X.card+T.card = 2*k) q
  exact r.impossible h g (mem_union_left _ r.center) subset_union_left r.size.ge
    (fun _ hi => .inl hi)

variable (g : Fork (p.E (!c)) X (S \ C) P Q A B t l) (hx : x ∈ P)
include g hx

theorem noMatch : ¬ TwoEdges (p.E (!c)) A B := by
  intro hm
  have := h.length
  obtain ⟨D,hD,hc,hxd,J,hJ,hj,⟨b,hb⟩,q⟩ :=
    g.shortCycle (p.sym _) r.sep hx (by omega) h.large r.size.ge hm
  have hd := Disjoint.mono hD hJ r.sep
  have hr := ringUnion (Subset.trans hD r.inside) (Subset.trans hJ sdiff_subset)
    hd (by omega : D.card + J.card = 2*k) q
  obtain ⟨hbJ,hbB⟩ := mem_inter.mp hb
  have hbD := disjoint_right.mp hd hbJ
  apply r.impossible h hr (mem_union_left _ hxd)
    (insert_subset (mem_union_right D hbJ) subset_union_left)
    (by rw [card_insert_of_notMem hbD,hc])
  intro i hi
  rcases mem_insert.mp hi with h'|hi
  · subst i
    exact .inr (g.missing hx hbB)
  exact .inl (hD hi)

theorem farEdge (hy : y ∈ Q) (hu : u ∈ C \ X) : p.E c y u := by
  apply (p.rev _ _ _).mpr
  intro e
  have hnu := (mem_sdiff.mp hu).2
  have huc : u ∉ S \ C := fun h' => (mem_sdiff.mp h').2 (mem_sdiff.mp hu).1
  obtain ⟨J,hJ,hj,q⟩ := g.single (p.sym _) r.sep (r.size.le.trans h.large)
    hx hy hnu huc (r.edges _ hu) e
  have hjs := Subset.trans hJ (insert_subset (r.ring.sub (mem_sdiff.mp hu).1) sdiff_subset)
  have hd := Disjoint.mono_right hJ (disjoint_insert_right.mpr ⟨hnu,r.sep⟩)
  exact r.whole h hjs hd (hj.trans r.size) q

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {U L : Finset V}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
    (g : Petals (p.E (!c)) X (S \ C) T l)
include r h g

theorem redColumns (hy : y ∈ X.erase x) (hu : u ∈ C \ X) : p.E c y u := by
  apply (p.rev _ _ _).mpr
  intro e
  have hk := r.size
  have hl := g.size
  have := g.length
  have hd := Disjoint.mono_right g.core r.sep
  have q := pathBetween (p.sym _) hd (by omega) (fun i hi j hj => g.edge hi hj)
    r.center (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  obtain ⟨huc,hux⟩ := mem_sdiff.mp hu
  have hut : u ∉ T := fun hi => (mem_sdiff.mp (g.core hi)).2 huc
  have hu' : u ∉ X ∪ T := fun hi => (mem_union.mp hi).elim hux hut
  have path := q.snoc hu' e
  rw [← union_insert] at path
  exact r.whole h (insert_subset (r.ring.sub huc) (Subset.trans g.core sdiff_subset))
    (disjoint_insert_right.mpr ⟨hux,hd⟩) (by rw [card_insert_of_notMem hut]; omega)
    ⟨x,u,path,p.sym _ (r.edges _ hu)⟩

theorem noPetals : False := by
  let Z := (S \ C) \ T
  have hz : Z ⊆ S \ C := sdiff_subset
  have hs := r.size
  have hl := g.size
  have hk := h.length
  have hw := r.wcard
  have he := card_erase_of_mem r.center
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (X.erase x).card)
  have haX := (mem_erase.mp ha).2
  have hbX := (mem_erase.mp hb).2
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [g.one _ haX]; omega : 0 < (nbr (p.E (!c)) a Z).card)
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [g.one _ hbX]; omega : 0 < (nbr (p.E (!c)) b Z).card)
  have huZ := nbr_sub hu
  have hvZ := nbr_sub hv
  have huv := ne_of_mem_of_not_mem hu (disjoint_right.mp (g.apart _ haX _ hbX hab) hv)
  have miss (i) (hi : i ∈ X) (j) (hj : j ∈ X) (hij : i ≠ j)
      (z) (hzz : z ∈ nbr (p.E (!c)) j Z) : p.E c i z :=
    (p.rev _ _ _).mpr fun e => disjoint_right.mp (g.apart _ hi _ hj hij) hzz
      (mem_nbr.mpr ⟨nbr_sub hzz,e⟩)
  obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq (by omega : k-2 ≤ (C \ X).card)
  have hdis : Disjoint X L := Disjoint.mono_right hL sdiff_disjoint.symm
  have hdl := Disjoint.mono_left (erase_subset x X) hdis
  have q := pathBetween (p.sym c) hdl (by omega)
    (fun i hi j hj => r.redColumns h g hi (hL hj)) ha hb hab
  have hxc := r.sub r.center
  have hxl := disjoint_left.mp hdis r.center
  have hn : x ∉ X.erase x ∪ L := by simp [hxl]
  have sub := union_subset (Subset.trans (erase_subset x X) r.sub) (Subset.trans hL sdiff_subset)
  have hnu := (mem_sdiff.mp (hz huZ)).2
  have hnv := (mem_sdiff.mp (hz hvZ)).2
  have nU : u ∉ X.erase x ∪ L := fun hh => hnu (sub hh)
  have nV : v ∉ X.erase x ∪ L := fun hh => hnv (sub hh)
  have nux := (ne_of_mem_of_not_mem hxc hnu).symm
  have nvx := (ne_of_mem_of_not_mem hxc hnv).symm
  have cyc := q.closeThree (p.sym _) nV nU hn huv.symm nvx nux
    (miss _ haX _ hbX hab _ hv) (miss _ hbX _ haX hab.symm _ hu)
    (miss _ r.center _ hbX (mem_erase.mp hb).1.symm _ hv)
    (miss _ r.center _ haX (mem_erase.mp ha).1.symm _ hu)
  rw [insert_comm x v,insert_comm x u,← insert_union,insert_erase r.center] at cyc
  have hinc := union_subset r.sub (Subset.trans hL sdiff_subset)
  have hnu' : u ∉ X ∪ L := fun hi => hnu (hinc hi)
  have hnv' : v ∉ X ∪ L := fun hi => hnv (hinc hi)
  have rg : RingOn p c S (insert v (insert u (X ∪ L))) k := by
    refine ⟨insert_subset (mem_sdiff.mp (hz hvZ)).1 (insert_subset (mem_sdiff.mp (hz huZ)).1
      (Subset.trans hinc r.ring.sub)),?_,cyc⟩
    rw [card_insert_of_notMem (fun hi => (mem_insert.mp hi).elim huv.symm hnv'),
      card_insert_of_notMem hnu',card_union_of_disjoint hdis]
    omega
  have supply := union_subset (Subset.trans (sdiff_subset : C \ X ⊆ C) r.ring.sub)
    (Subset.trans (erase_subset u Z) (Subset.trans hz sdiff_subset))
  have supplyEdge (i) (hi : i ∈ (C \ X) ∪ Z.erase u) : p.E c a i := by
    rcases mem_union.mp hi with hi|hi
    · exact r.redColumns h g ha hi
    exact (p.rev _ _ _).mpr fun ei => (mem_erase.mp hi).1
      (g.unique haX (mem_erase.mp hi).2 huZ ei (mem_nbr.mp hu).2)
  have du : Disjoint (insert u X) ((C \ X) ∪ Z.erase u) := by
    rw [disjoint_insert_left,disjoint_union_right]
    exact ⟨fun hi => (mem_union.mp hi).elim (fun hh => hnu (mem_sdiff.mp hh).1)
        (fun hh => (mem_erase.mp hh).1 rfl),sdiff_disjoint.symm,
      Disjoint.mono r.sub (Subset.trans (erase_subset ..) hz) sdiff_disjoint.symm⟩
  have hbudget := h.budget rg
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ haX))) supply supplyEdge
    (Subset.trans (insert_subset_insert u (subset_union_left : X ⊆ X ∪ L)) (subset_insert v _)) du
  have hdz := Disjoint.mono (sdiff_subset : C \ X ⊆ C)
    (Subset.trans (erase_subset u Z) hz) sdiff_disjoint.symm
  have huX : u ∉ X := fun h' => hnu (r.sub h')
  rw [card_union_of_disjoint hdz,card_insert_of_notMem huX,card_erase_of_mem huZ] at hbudget
  have hznum : Z.card = l := g.extras
  omega

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
include r h

theorem obstruction :
    ∃ P Q A B t, Fork (p.E (!c)) X (S \ C) P Q A B t l ∧ x ∈ P := by
  have := r.size
  have := h.length
  apply Jackson.threshold r.sep (by omega) h.large r.size.ge (h.out r.ring)
    (fun i hi => h.many r.ring i (r.sub hi)) r.center
  case hf =>
    intro D hD hd _ T ht
    have he := eq_of_subset_of_card_le hD (by omega)
    subst D
    exact r.noPetals h ht
  intro D hD hd _ q
  have he := eq_of_subset_of_card_le hD (by omega)
  subst D
  obtain ⟨J,hJ,hj,q⟩ := q.circuit (p.sym _)
  exact r.whole h (Subset.trans hJ sdiff_subset) (Disjoint.mono_right hJ r.sep)
    (hj.trans r.size) q

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

/-- A cross edge and an extra point joining x to a different point of
the second private class can be used instead of a matching. -/
theorem spare (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hs : X.card < l) (hx : x ∈ P) (ha : a ∈ A) (hb : b ∈ B) (hv : v ∈ B) (hbv : b ≠ v)
    (hw : w ∉ X) (hwy : w ∉ Y) (eab : E a b) (exw : E x w) (ewv : E w v) :
    ∃ J ⊆ insert w Y, J.card = X.card + 2 ∧ v ∈ J ∧ Circuit E (X ∪ J) := by
  have := g.rnum
  have := card_pos.mpr g.np
  have := card_pos.mpr g.nq
  have := g.ca
  have := g.cb
  have := card_erase_of_mem ha
  obtain ⟨J,hJ,hj,u,hu,q⟩ :=
    g.strand sym hd hx (erase_subset a A) (by omega)
  obtain ⟨L,hL,hl,hvL,r⟩ := g.flip.flanked sym hd hv hb hbv.symm (by omega)
  have hja := Subset.trans hJ (erase_subset ..)
  have naJ : a ∉ J := fun hm => (mem_erase.mp (hJ hm)).1 rfl
  have haY := g.asub ha
  have haP := disjoint_right.mp (Disjoint.mono_left g.psub hd) haY
  have q' := q.snoc (show a ∉ P ∪ J by simp [haP,naJ]) (g.p_edge hu ha)
  rw [← union_insert] at q'
  have haJ := insert_subset ha hja
  have d := g.blocks hd haJ hL
  have p := q'.glue (r.flip sym) d eab
  rw [union_union_union_comm,g.rows] at p
  have hsub := union_subset (Subset.trans haJ g.asub) (Subset.trans hL g.flip.asub)
  have hn : w ∉ insert a J ∪ L := fun hi => hwy (hsub hi)
  refine ⟨insert w (insert a J ∪ L),insert_subset_insert w hsub,?_,
    mem_insert_of_mem (mem_union_right _ hvL),?_⟩
  · rw [card_insert_of_notMem hn,card_union_of_disjoint (Disjoint.mono haJ hL g.sep),
      card_insert_of_notMem naJ]
    omega
  rw [union_insert]
  exact ⟨w,v,.cons (fun hi => (mem_union.mp hi).elim hw hn) (sym exw) p,sym ewv⟩

end Fork

theorem starDirection (hn : ¬ TwoEdges E A B) :
    (∃ a ∈ A, ∀ i ∈ A, i ≠ a → ∀ j ∈ B, ¬ E i j) ∨
    (∀ i ∈ A, ∀ j ∈ B, ¬ E i j) ∨
    (∃ b ∈ B, ∀ j ∈ B, j ≠ b → ∀ i ∈ A, ¬ E i j) := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, E a b
  case neg => exact .inr (.inl (fun i hi j hj e => h ⟨i,hi,j,hj,e⟩))
  obtain ⟨a,ha,b,hb,e⟩ := h
  by_cases hs : ∃ i ∈ A, i ≠ a ∧ ∃ j ∈ B, E i j
  case neg =>
    exact .inl ⟨a,ha,fun i hi hne j hj e' => hs ⟨i,hi,hne,j,hj,e'⟩⟩
  obtain ⟨u,hu,hua,v,hv,f⟩ := hs
  have hvb : v = b := Classical.byContradiction
    (fun h' => hn ⟨u,hu,v,hv,a,ha,b,hb,hua,h',f,e⟩)
  subst v
  refine .inr (.inr ⟨b,hb,?_⟩)
  intro j hj hne i hi e'
  by_cases he : i = a
  · subst i; exact hn ⟨u,hu,b,hb,a,ha,j,hj,hua,hne.symm,f,e'⟩
  exact hn ⟨i,hi,j,hj,a,ha,b,hb,he,hne,e',e⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Fork

variable (g : Fork (p.E (!c)) X Y P Q A B t l)
include g

theorem crossSep (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) :
    Disjoint (insert a A) (insert b B) := by
  have hab := ne_of_mem_of_not_mem ha (disjoint_right.mp g.apart hb)
  have haB := disjoint_left.mp (Disjoint.mono g.psub g.flip.asub hd) ha
  have hbA := disjoint_left.mp (Disjoint.mono g.flip.psub g.asub hd) hb
  exact disjoint_insert_left.mpr ⟨by simp [hab,haB],disjoint_insert_right.mpr ⟨hbA,g.sep⟩⟩

theorem acrossOne (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) (e : p.E c a b)
    (hu : u ∈ A) (hv : v ∈ B) (euv : p.E c u v)
    (hn : ∀ i ∈ A, i ≠ u → ∀ j ∈ B, ¬ p.E (!c) i j) :
    Circuit (p.E c) (insert a A ∪ insert b B) := by
  have haA := disjoint_left.mp (Disjoint.mono g.psub g.asub hd) ha
  have hbB := disjoint_left.mp (Disjoint.mono g.flip.psub g.flip.asub hd) hb
  have hsize : (insert a A).card = (insert b B).card := by
    rw [card_insert_of_notMem haA,card_insert_of_notMem hbB,g.ca,g.cb]
  apply gridWithOne (p.sym _) (g.crossSep hd ha hb) hsize (mem_insert_of_mem hu) _
    (mem_insert_self ..) (mem_insert_of_mem hv) (ne_of_mem_of_not_mem hv hbB).symm
    (p.sym _ (g.flip.opposite hb hu)) euv
  intro i hi hne j hj
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · exact e
  · exact g.opposite ha hj
  · exact p.sym _ (g.flip.opposite hb hi)
  exact (p.rev _ _ _).mpr (hn i hi hne j hj)

theorem repairedGrid (hd : Disjoint X Y) (ha : a ∈ P) (hb : b ∈ Q) (e : p.E c a b)
    (hm : ¬ TwoEdges (p.E (!c)) A B) (hs : 2 ≤ l)
    (hu : ∀ i ∈ A, ∃ j ∈ B, p.E c i j) (hv : ∀ j ∈ B, ∃ i ∈ A, p.E c i j) :
    Circuit (p.E c) (insert a A ∪ insert b B) := by
  rcases starDirection hm with ⟨u,huA,hn⟩|hn|⟨v,hvB,hn⟩
  · obtain ⟨v,hvB,ev⟩ := hu _ huA
    exact g.acrossOne hd ha hb e huA hvB ev hn
  · have := g.ca
    obtain ⟨u,huA⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨v,hvB,ev⟩ := hu _ huA
    exact g.acrossOne hd ha hb e huA hvB ev (fun i hi _ => hn i hi)
  obtain ⟨u,huA,eu⟩ := hv _ hvB
  rw [union_comm]
  exact g.flip.acrossOne hd hb ha (p.sym _ e) hvB huA (p.sym _ eu)
    (fun j hj hne i hi e' => hn j hj hne i hi (p.sym _ e'))

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {w : V}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k k)
    (g : Fork (p.E (!c)) X (S \ C) P Q A B t k) (hx : x ∈ P)
include r h g hx

theorem forceRed (hu : u ∈ A) (hv : v ∈ B) (e : p.E (!c) u v) (hw : w ∈ C \ X)
    (hb : b ∈ B) (hbv : b ≠ v) : p.E c w b := by
  apply (p.rev c w b).mpr
  intro ew
  have := h.length
  have := r.size
  obtain ⟨D,hD,hc,hxd,gd⟩ := g.trim hx (by omega : 2 ≤ k-1) (by omega)
  have hwD : w ∉ D := fun hi => (mem_sdiff.mp hw).2 (hD hi)
  have hwY : w ∉ S \ C := fun hi => (mem_sdiff.mp hi).2 (mem_sdiff.mp hw).1
  obtain ⟨J,hJ,hj,hbJ,q⟩ := gd.spare (p.sym _) (Disjoint.mono_left hD r.sep) (by omega)
    (mem_inter.mpr ⟨hx,hxd⟩) hu hv hb hbv.symm hwD hwY e (r.edges w hw) ew
  have hd : Disjoint D J := Disjoint.mono_right hJ
    (disjoint_insert_right.mpr ⟨hwD,Disjoint.mono_left hD r.sep⟩)
  have hs := Subset.trans hJ (insert_subset (r.ring.sub (mem_sdiff.mp hw).1) sdiff_subset)
  have rg := ringUnion (Subset.trans hD r.inside) hs hd (by omega : D.card+J.card=2*k) q
  apply r.impossible h rg (mem_union_left _ hxd)
    (insert_subset (mem_union_right D hbJ) subset_union_left)
    (by rw [card_insert_of_notMem (disjoint_right.mp hd hbJ)]; omega)
  intro i hi
  rcases mem_insert.mp hi with he|hi
  · subst i; exact .inr (g.missing hx hb)
  exact .inl (hD hi)

theorem leftUniversal (ha : a ∈ P) (hy : y ∈ Q) (eay : p.E c a y)
    (hu : u ∈ A) (hblue : ∀ j ∈ B, p.E (!c) u j) : False := by
  have hk := h.length
  have ca := g.ca
  have cb := g.cb
  have hw := r.wcard
  obtain ⟨w,hwX⟩ := card_pos.mp (by omega : 0 < (C \ X).card)
  have red (j) (hj : j ∈ B) : p.E c w j := by
    obtain ⟨v,hv,hvj⟩ := pick_different (by omega : 1 < B.card) j
    exact r.forceRed h g hx hu hv (hblue _ hv) hwX hj hvj.symm
  have hxa := g.psub ha
  have hxy := g.flip.psub hy
  have has := r.inside hxa
  have hys := r.inside hxy
  have haC := r.sub hxa
  have hyC := r.sub hxy
  have hws := r.ring.sub (mem_sdiff.mp hwX).1
  have hwa := (mem_sdiff.mp hwX).1
  have hwn := (mem_sdiff.mp hwX).2
  have hna : a ∉ A := fun h' => (mem_sdiff.mp (g.asub h')).2 haC
  have hnb : y ∉ B := fun h' => (mem_sdiff.mp (g.flip.asub h')).2 hyC
  have hwA : w ∉ A := fun h' => (mem_sdiff.mp (g.asub h')).2 hwa
  have hwB : w ∉ B := fun h' => (mem_sdiff.mp (g.flip.asub h')).2 hwa
  have hne := ne_of_mem_of_not_mem hxa hwn
  have newA := insert_subset hws (Subset.trans (erase_subset u A) (Subset.trans g.asub sdiff_subset))
  have key : Disjoint (insert w (A.erase u)) (insert y B) := by
    rw [disjoint_insert_left]
    exact ⟨fun hh => (mem_insert.mp hh).elim (ne_of_mem_of_not_mem hxy hwn).symm hwB,
      Disjoint.mono_left (Subset.trans (erase_subset ..) (subset_insert a A))
        (g.crossSep r.sep ha hy)⟩
  have sep := disjoint_insert_left.mpr
    ⟨disjoint_left.mp (g.crossSep r.sep ha hy) (mem_insert_self ..),key⟩
  have hN : (insert a (insert w (A.erase u))).card = k := by
    rw [card_insert_of_notMem (by simp [hne,hna]),card_insert_of_notMem (by simp [hwA]),
      card_erase_of_mem hu]
    omega
  have hM : (insert y B).card = k := by rw [card_insert_of_notMem hnb,cb]
  have ed (i) (hi : i ∈ insert a (insert w (A.erase u)))
      (j) (hj : j ∈ insert y B) : p.E c i j := by
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · exact eay
      exact g.opposite ha hj
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · exact p.sym c (r.farEdge h g hx hy hwX)
      exact red _ hj
    obtain ⟨hiu,hi⟩ := mem_erase.mp hi
    rcases mem_insert.mp hj with rfl|hj
    · exact p.sym c (g.flip.opposite hy hi)
    obtain ⟨v,hv,hvj⟩ := pick_different (by omega : 1 < B.card) j
    exact (p.rev c i j).mpr fun e => r.noMatch h g hx
      ⟨i,hi,j,hj,u,hu,v,hv,hiu,hvj.symm,e,hblue v hv⟩
  have q := gridCycle (p.sym _) sep (hN.trans hM.symm) ed (insert_nonempty ..)
  have rg := ringUnion (insert_subset has newA)
    (insert_subset hys (Subset.trans g.flip.asub sdiff_subset))
    sep (by rw [hN,hM]; omega : (insert a (insert w (A.erase u))).card +
      (insert y B).card = 2*k) q
  let L := (C \ X) ∪ insert a A
  have ls : L ⊆ S := union_subset (Subset.trans sdiff_subset r.ring.sub)
    (insert_subset has (Subset.trans g.asub sdiff_subset))
  have le (i) (hi : i ∈ L) : p.E c y i := by
    rcases mem_union.mp hi with hi|hi
    · exact r.farEdge h g hx hy hi
    rcases mem_insert.mp hi with rfl|hi
    · exact p.sym _ eay
    exact g.flip.opposite hy hi
  have hdis : Disjoint (C \ X) (insert a A) :=
    disjoint_insert_right.mpr ⟨fun hh => (mem_sdiff.mp hh).2 hxa,
      Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm⟩
  have ld : Disjoint (insert y B) L := by
    apply disjoint_union_right.mpr
    exact ⟨disjoint_insert_left.mpr ⟨fun hh => (mem_sdiff.mp hh).2 hxy,
      Disjoint.mono g.flip.asub sdiff_subset sdiff_disjoint⟩,(g.crossSep r.sep ha hy).symm⟩
  apply h.pressure rg (mem_union_right _ (mem_insert_self ..)) ls le _ subset_union_right ld hM.ge
  dsimp [L]
  rw [card_union_of_disjoint hdis,card_insert_of_notMem hna]
  omega

theorem singletonQ (hv : v ∈ B) (hblue : ∀ i ∈ A, p.E (!c) i v)
    (hq : Q.card = 1) : False := by
  have := g.rnum
  have := g.ca
  have := r.size
  have := h.length
  have hs : (insert t A).card = k := by rw [card_insert_of_notMem g.ta,g.ca]
  have hvZ := g.flip.asub hv
  have hvP := disjoint_right.mp (Disjoint.mono_left g.psub r.sep) hvZ
  have hqsz : (insert v P).card = k := by rw [card_insert_of_notMem hvP]; omega
  have inc := insert_subset g.tin g.asub
  have htv := (ne_of_mem_of_not_mem hv g.tb).symm
  have hvA := disjoint_right.mp g.sep hv
  have d : Disjoint (insert t A) (insert v P) := disjoint_insert_right.mpr
    ⟨by simp [htv.symm,hvA],(Disjoint.mono g.psub inc r.sep).symm⟩
  obtain ⟨b,hb,hbx⟩ := pick_different (by omega : 1 < P.card) x
  have red (i) (hi : i ∈ insert t A) (hne : i ≠ t) (j) (hj : j ∈ insert v P) :
      p.E (!c) i j := by
    have hiA := (mem_insert.mp hi).resolve_left hne
    rcases mem_insert.mp hj with rfl|hj
    · exact hblue _ hiA
    exact p.sym _ (g.p_edge hj hiA)
  have q := gridWithOne (p.sym _) d (hs.trans hqsz.symm) (mem_insert_self ..) red
    (mem_insert_of_mem hb) (mem_insert_of_mem hx) hbx (p.sym _ (g.bridge hb)) (p.sym _ (g.bridge hx))
  have rg := ringUnion (Subset.trans inc sdiff_subset)
    (insert_subset (mem_sdiff.mp hvZ).1 (Subset.trans g.psub r.inside))
    d (by omega : (insert t A).card+(insert v P).card=2*k) q
  apply r.impossible h rg (mem_union_right _ (mem_insert_of_mem hx)) subset_union_right hqsz.ge
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact .inr (g.missing hx hv)
  exact .inl (g.psub hi)

theorem rightUniversal (ha : a ∈ P) (hy : y ∈ Q) (eay : p.E c a y)
    (hv : v ∈ B) (hblue : ∀ i ∈ A, p.E (!c) i v) : False := by
  have hk := h.length
  have ca := g.ca
  have cb := g.cb
  have := card_pos.mpr g.nq
  by_cases hq : Q.card = 1
  · exact r.singletonQ h g hx hv hblue hq
  obtain ⟨z,hz,hzy⟩ := pick_different (by omega : 1 < Q.card) y
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < A.card)
  have haX := g.psub ha
  have hyX := g.flip.psub hy
  have hzX := g.flip.psub hz
  have hza := ne_of_mem_of_not_mem hz (disjoint_left.mp g.apart ha)
  have hyB := disjoint_left.mp (Disjoint.mono_right g.flip.asub r.sep) hyX
  have hzB := disjoint_left.mp (Disjoint.mono_right g.flip.asub r.sep) hzX
  have hyW : y ∉ C \ X := fun hh => (mem_sdiff.mp hh).2 hyX
  have hzW : z ∉ C \ X := fun hh => (mem_sdiff.mp hh).2 hzX
  let D := insert z (insert y (B.erase v))
  have sub : D ⊆ S := insert_subset (r.inside hzX) (insert_subset (r.inside hyX)
    (Subset.trans (erase_subset ..) (Subset.trans g.flip.asub sdiff_subset)))
  have dc : D.card = k := by
    dsimp [D]
    rw [card_insert_of_notMem (by simp [hzy,hzB]),card_insert_of_notMem (by simp [hyB]),
      card_erase_of_mem hv]
    omega
  have dw : Disjoint D (C \ X) := disjoint_insert_left.mpr ⟨hzW,
    disjoint_insert_left.mpr ⟨hyW,Disjoint.mono (Subset.trans (erase_subset ..) g.flip.asub)
      sdiff_subset sdiff_disjoint⟩⟩
  have ed (i) (hi : i ∈ D) (w) (hw : w ∈ C \ X) : p.E c i w := by
    rcases mem_insert.mp hi with rfl|hi
    · exact r.farEdge h g hx hz hw
    rcases mem_insert.mp hi with rfl|hi
    · exact r.farEdge h g hx hy hw
    exact p.sym _ (r.forceRed h g hx hu hv (hblue _ hu) hw (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  have hyD : y ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have q := gridCycle (p.sym _) dw (dc.trans r.wcard.symm) ed ⟨y,hyD⟩
  have rg := ringUnion sub (Subset.trans sdiff_subset r.ring.sub) dw
    (by rw [dc,r.wcard]; omega : D.card+(C \ X).card=2*k) q
  have haA := disjoint_left.mp (Disjoint.mono_right g.asub r.sep) haX
  have hzA := disjoint_left.mp (Disjoint.mono_right g.asub r.sep) hzX
  have hAB := (g.crossSep r.sep ha hy).symm
  have dd : Disjoint D (insert a A) :=
    disjoint_insert_left.mpr ⟨by simp [hza,hzA], Disjoint.mono_left
      (insert_subset_insert y (erase_subset ..)) hAB⟩
  have wd : Disjoint (C \ X) (insert a A) := disjoint_insert_right.mpr
    ⟨fun hh => (mem_sdiff.mp hh).2 haX,Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm⟩
  apply h.fromLeaves rg (mem_union_left _ hyD)
    (insert_subset (r.inside haX) (Subset.trans g.asub sdiff_subset))
    (disjoint_union_left.mpr ⟨dd,wd⟩) _ (by rw [card_insert_of_notMem haA,ca])
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact p.sym _ eay
  exact g.flip.opposite hy hi

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Half
variable (r : Half p c S C X k x) (h : Denied p S k l)
include r h

variable (g : Fork (p.E (!c)) X (S \ C) P Q A B t l) (hx : x ∈ P)
include g hx

theorem contradiction : False := by
  obtain ⟨a,ha,y,hy,e⟩ := r.reach.crossing hx g.rows g.apart g.nq
  have := h.length
  have grid : ∃ R ⊆ A, ∃ T ⊆ B, R.card + 1 = k ∧ T.card + 1 = k ∧
      Circuit (p.E c) (insert a R ∪ insert y T) := by
    rcases h.large.eq_or_lt with hEq|hLt
    · subst l
      have left (i) (hi : i ∈ A) : ∃ j ∈ B, p.E c i j := by
        by_contra! hn
        exact r.leftUniversal h g hx ha hy e hi (fun j hj => (p.opp c _ _).mpr (hn j hj))
      have right (j) (hj : j ∈ B) : ∃ i ∈ A, p.E c i j := by
        by_contra! hn
        exact r.rightUniversal h g hx ha hy e hj (fun i hi => (p.opp c _ _).mpr (hn i hi))
      exact ⟨A,Subset.refl A,B,Subset.refl B,g.ca,g.cb,
        g.repairedGrid r.sep ha hy e (r.noMatch h g hx) (by omega) left right⟩
    exact g.gridAcross r.sep ha hy (by omega) hLt e (r.noMatch h g hx)
  obtain ⟨R,hR,T,hT,hr,ht,q⟩ := grid
  have hrc := Subset.trans hR g.asub
  have htc := Subset.trans hT g.flip.asub
  have haX := g.psub ha
  have hyX := g.flip.psub hy
  have haC := r.sub haX
  have hyC := r.sub hyX
  have hni : a ∉ R := fun hi => (mem_sdiff.mp (hrc hi)).2 haC
  have hnj : y ∉ T := fun hi => (mem_sdiff.mp (htc hi)).2 hyC
  have hsep : Disjoint (insert a R) (insert y T) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hi => (mem_insert.mp hi).elim
      (ne_of_mem_of_not_mem ha (disjoint_right.mp g.apart hy))
      (fun hh => (mem_sdiff.mp (htc hh)).2 haC),
      fun hi => (mem_sdiff.mp (hrc hi)).2 hyC,Disjoint.mono hR hT g.sep⟩
  have hg := ringUnion (insert_subset (r.inside haX) (Subset.trans hrc sdiff_subset))
    (insert_subset (r.inside hyX) (Subset.trans htc sdiff_subset)) hsep
    (by rw [card_insert_of_notMem hni,card_insert_of_notMem hnj]; omega :
      (insert a R).card + (insert y T).card = 2*k) q
  have wa : Disjoint (C \ X) A := Disjoint.mono sdiff_subset g.asub sdiff_disjoint.symm
  have ws := union_subset (Subset.trans (sdiff_subset : C \ X ⊆ C) r.ring.sub)
    (Subset.trans (sdiff_subset : A \ R ⊆ A) (Subset.trans g.asub sdiff_subset))
  apply h.fromLeaves hg (mem_union_right _ (mem_insert_self ..)) ws
  · rw [disjoint_left]
    intro i hi hw
    rcases mem_union.mp hw with hw|hw
    · have aux (j) (hj : j ∈ X) (U : Finset V) (hu : U ⊆ S \ C) : i ∉ insert j U := by
        intro hz
        rcases mem_insert.mp hz with h'|hz
        · subst i; exact (mem_sdiff.mp hw).2 hj
        exact (mem_sdiff.mp (hu hz)).2 (mem_sdiff.mp hw).1
      exact (mem_union.mp hi).elim (aux a haX R hrc) (aux y hyX T htc)
    obtain ⟨hiA,hiR⟩ := mem_sdiff.mp hw
    have hiC := (mem_sdiff.mp (g.asub hiA)).2
    rcases mem_union.mp hi with hi|hi
    · exact (mem_insert.mp hi).elim (ne_of_mem_of_not_mem haC hiC).symm hiR
    exact (mem_insert.mp hi).elim (ne_of_mem_of_not_mem hyC hiC).symm
      (fun hh => disjoint_left.mp g.sep hiA (hT hh))
  · intro i hi
    exact (mem_union.mp hi).elim (r.farEdge h g hx hy)
      (fun hh => g.flip.opposite hy (mem_sdiff.mp hh).1)
  rw [card_union_of_disjoint (Disjoint.mono_right sdiff_subset wa),r.wcard]
  have := g.ca
  have := card_sdiff_add_card_eq_card hR
  omega

end Half
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem nbr_erase_parts (hs : C ⊆ S) (hx : x ∈ C) :
    (nbr E x (S \ C)).card + (nbr E x (C.erase x)).card =
      (nbr E x (S.erase x)).card := by
  have hd : Disjoint (S \ C) (C.erase x) := Disjoint.mono_right (erase_subset ..) sdiff_disjoint
  have ee : (S \ C) ∪ C.erase x = S.erase x := by
    ext y
    simp only [mem_union,mem_erase,mem_sdiff]
    by_cases h : y = x
    · subst y; simp [hx]
    by_cases hy : y ∈ C
    · simp [hy,hs hy,h]
    simp [hy,h]
  rw [← card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd),← nbr_union,ee]

namespace Denied
variable (h : Denied p S k l)
include h

theorem internal (g : RingOn p c S C k) (hx : x ∈ C) :
    (nbr (p.E (!c)) x (C.erase x)).card < k := by
  by_contra! hn
  obtain ⟨D,hD,hd,hxD,hr,he⟩ := g.half hx hn
  have r : Half p c S C D k x := ⟨g,hD,hd,hxD,hr,he⟩
  obtain ⟨P,Q,A,B,t,fg,hp⟩ := r.obstruction h
  exact r.contradiction h fg hp

theorem sameSide (g : RingOn p c S C k) (hx : x ∈ C) :
    k ≤ (nbr (p.E c) x (C.erase x)).card := by
  have := h.internal g hx
  have hc := p.split c x (C.erase x)
  rw [card_erase_of_mem hx,g.card] at hc
  have := h.length
  omega

/-- Each cycle vertex has at least half its incident edges in the color
of that cycle. -/
theorem degree (g : RingOn p c S C k) (hx : x ∈ C) :
    k+l-1 ≤ (nbr (p.E c) x (S.erase x)).card := by
  have hlen := h.length
  have hlarge := h.large
  by_contra! hn
  have hc := p.split c x (S.erase x)
  rw [card_erase_of_mem (g.sub hx)] at hc
  have htotal := h.size
  have hdeg : k+l ≤ (nbr (p.E (!c)) x (S.erase x)).card := by omega
  have hmore : l < (nbr (p.E (!c)) x (S \ C)).card := by
    have := h.internal g hx
    have := nbr_erase_parts (E:=p.E (!c)) g.sub hx
    omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq (show k-1 ≤ (nbr (p.E c) x (C.erase x)).card
    from (Nat.sub_le ..).trans (h.sameSide g hx))
  have hdc := Subset.trans hD (Subset.trans nbr_sub (erase_subset ..))
  have hnd : x ∉ D := fun hi => (mem_erase.mp (mem_nbr.mp (hD hi)).1).1 rfl
  let U := insert x D
  have hu : U ⊆ C := insert_subset hx hdc
  have hxu : x ∈ U := mem_insert_self ..
  have hus : U.card = k := by
    dsimp [U]; rw [card_insert_of_notMem hnd,hd]; omega
  have hs : Disjoint U (S \ C) := Disjoint.mono_left hu sdiff_disjoint.symm
  have hsep : Disjoint U (nbr (p.E (!c)) x (S.erase x)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨hj,e⟩ := mem_nbr.mp hj
    rcases mem_insert.mp hi with he|hi
    · exact (mem_erase.mp hj).1 he
    exact (p.opp c _ _).mp e (mem_nbr.mp (hD hi)).2
  have hf (T : Finset V) (ht : T ⊆ U) (hc : T.card = k) (_ : x ∈ T) :
      ¬ Jackson.Cover (p.E (!c)) T (S \ C) T := by
    have heq := eq_of_subset_of_card_le ht (by omega)
    subst T
    intro hcov
    obtain ⟨Z,hZ,hz,q⟩ := hcov.circuit (p.sym _)
    have r := ringUnion (Subset.trans hu g.sub) (Subset.trans hZ sdiff_subset)
      (Disjoint.mono_right hZ hs) (by omega : U.card + Z.card = 2*k) q
    exact h.pressure r (mem_union_left _ hxu) (Subset.trans nbr_sub (erase_subset ..))
      (inNbr (Subset.refl _)) hdeg subset_union_left hsep hus.ge
  have nf (D : Finset V) (_ : D ⊆ U) (_ : D.card = k) (hxD : x ∈ D) (T) :
      ¬ Petals (p.E (!c)) D (S \ C) T l :=
    fun g' => hmore.ne (g'.count hxD).symm
  obtain ⟨P,Q,A,B,t,fg,hp⟩ :=
    Jackson.threshold hs (by omega) h.large hus.ge (h.out g)
      (fun i hi => h.many g i (hu hi)) hxu hf nf
  exact hmore.ne (fg.count hp).symm

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

/-- Complete a partial path of rows by the remaining rows and columns.
The remaining columns outnumber the remaining rows by one. -/
theorem aroundRows (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X A)
    (he : ∀ i ∈ X, ∀ j ∈ A, E i j) (hs : X.card = A.card + 2)
    (hr : R ⊆ X) (ht : T ⊆ A) (hc : R.card = T.card + 3)
    (ha : a ∈ R) (hb : b ∈ R) (q : Arc E (R ∪ T) a b) :
    Circuit E (X ∪ A) := by
  have h1 := card_sdiff_add_card_eq_card ht
  have h2 := card_sdiff_add_card_eq_card hr
  have hsize : (A \ T).card = (X \ R).card + 1 := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (A \ T).card)
  have d := Disjoint.mono (sdiff_subset : A \ T ⊆ A)
    (sdiff_subset : X \ R ⊆ X) hd.symm
  obtain ⟨v,hv,r⟩ := rowPath sym d hsize
    (fun i hi j hj => sym (he _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hi).1)) hu
  have sep : Disjoint (R ∪ T) ((A \ T) ∪ (X \ R)) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨Disjoint.mono hr sdiff_subset hd,sdiff_disjoint.symm⟩,
      ⟨sdiff_disjoint.symm,Disjoint.mono ht sdiff_subset hd.symm⟩⟩
  have f := q.glue r sep (he _ (hr hb) _ (mem_sdiff.mp hu).1)
  rw [union_comm (A \ T),union_union_union_comm,
    union_sdiff_of_subset hr,union_sdiff_of_subset ht] at f
  exact ⟨a,v,f,sym (he _ (hr ha) _ (mem_sdiff.mp hv).1)⟩

theorem wedgeRows (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X A)
    (he : ∀ i ∈ X, ∀ j ∈ A, E i j) (hs : X.card = A.card + 2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : z ∈ X) (hab : a ≠ b) (haz : a ≠ z)
    (hbz : b ≠ z) (eab : E a b) (ebz : E b z) : Circuit E (X ∪ A) := by
  have sub := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have q : Arc E {a,b,z} a z :=
    .cons (by simp [hab,haz]) eab (.cons (by simp [hbz]) ebz (.point z))
  exact aroundRows sym hd he hs sub (empty_subset _)
    (by simp [hab,haz,hbz]) (mem_insert_self ..) (by simp : z ∈ ({a,b,z} : Finset V)) (by simpa using q)

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}
variable {f : V → V}

namespace Fork
variable (g : Fork E X Y P Q A B t l)
include g

theorem viaEdge (sym : ∀ ⦃i j⦄, E i j → E j i) (hd : Disjoint X Y)
    (hk : 3 ≤ k) (hl : k ≤ l) (hc : k ≤ Q.card) (hx : x ∈ P)
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (eab : E a b)
    (hu : u ∈ A) (hv : v ∈ B) (euv : E u v) :
    OnLoop E (X ∪ Y) (2*k) x := by
  have := g.cb
  have := card_erase_of_mem ha
  have := card_erase_of_mem hv
  have hb' := mem_erase.mpr (show b ≠ a ∧ b ∈ Q from ⟨hab.symm,hb⟩)
  obtain ⟨D,hbD,hD,hcD⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hb')
    (by rw [card_singleton]; omega : ({b} : Finset V).card ≤ k-2) (by omega)
  obtain ⟨R,hR,hcR⟩ := exists_subset_card_eq (by omega : k-3 ≤ (B.erase v).card)
  have hdq := Subset.trans hD (erase_subset ..)
  have hrb := Subset.trans hR (erase_subset ..)
  have hdx := Subset.trans hdq g.flip.psub
  have hry := Subset.trans hrb g.flip.asub
  have hp := Disjoint.mono hdx hry hd
  obtain ⟨w,hw,q⟩ := rowPath sym hp (by omega)
    (fun i hi j hj => g.flip.p_edge (hdq hi) (hrb hj)) (singleton_subset_iff.mp hbD)
  have haD : a ∉ D := fun hh => (mem_erase.mp (hD hh)).1 rfl
  have hvR : v ∉ R := fun hh => (mem_erase.mp (hR hh)).1 rfl
  have hax := g.flip.psub ha
  have hxx := g.psub hx
  have huy := g.asub hu
  have hvy := g.flip.asub hv
  have hty := g.tin
  have htx := disjoint_right.mp hd hty
  have htR : t ∉ R := fun hh => g.tb (hrb hh)
  have htD : t ∉ D := fun hh => htx (hdx hh)
  have ht : t ∉ D ∪ R := by simp [htD,htR]
  have ha' : a ∉ insert t (D ∪ R) := by
    have haR := disjoint_left.mp (Disjoint.mono_right hry hd) hax
    simp [ne_of_mem_of_not_mem hax htx,haD,haR]
  have hv' : v ∉ insert a (insert t (D ∪ R)) := by
    have hvD := disjoint_right.mp (Disjoint.mono_left hdx hd) hvy
    simp [ne_of_mem_of_not_mem hvy (disjoint_left.mp hd hax),ne_of_mem_of_not_mem hv g.tb,hvD,hvR]
  have hu' : u ∉ insert v (insert a (insert t (D ∪ R))) := by
    have huD := disjoint_right.mp (Disjoint.mono_left hdx hd) huy
    have huR := disjoint_left.mp (Disjoint.mono_right hrb g.sep) hu
    simp [ne_of_mem_of_not_mem hu (disjoint_right.mp g.sep hv),
      ne_of_mem_of_not_mem huy (disjoint_left.mp hd hax),ne_of_mem_of_not_mem hu g.ta,huD,huR]
  have hx' : x ∉ insert u (insert v (insert a (insert t (D ∪ R)))) := by
    have hxD := disjoint_left.mp (Disjoint.mono_right hdq g.apart) hx
    have hxR := disjoint_left.mp (Disjoint.mono_right hry hd) hxx
    simp [ne_of_mem_of_not_mem hxx (disjoint_right.mp hd huy),
      ne_of_mem_of_not_mem hxx (disjoint_right.mp hd hvy),
      ne_of_mem_of_not_mem hx (disjoint_right.mp g.apart ha),
      ne_of_mem_of_not_mem hxx htx,hxD,hxR]
  have path := Arc.cons hx' (g.p_edge hx hu)
    (Arc.cons hu' euv (Arc.cons hv' (sym (g.flip.p_edge ha hv))
      (Arc.cons ha' eab (q.snoc ht (g.flip.bridge (hdq hw))))))
  have inc := insert_subset (mem_union_left Y hxx)
    (insert_subset (mem_union_right X huy) (insert_subset (mem_union_right X hvy)
      (insert_subset (mem_union_left Y hax) (insert_subset (mem_union_right X hty)
        (union_subset_union hdx hry)))))
  refine ⟨_,inc,?_,⟨x,t,path,sym (g.bridge hx)⟩,mem_insert_self ..⟩
  rw [card_insert_of_notMem hx',card_insert_of_notMem hu',card_insert_of_notMem hv',
    card_insert_of_notMem ha',card_insert_of_notMem ht,card_union_of_disjoint hp]
  omega

end Fork
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem selectAround (ha : a ∈ A) (hk : 1 ≤ k) (hc : k ≤ A.card) :
    ∃ D ⊆ A, D.card = k ∧ a ∈ D := by
  obtain ⟨D,hD,hA,hd⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha)
    (by rwa [card_singleton]) hc
  exact ⟨D,hA,hd,singleton_subset_iff.mp hD⟩

namespace Denied
variable (h : Denied p S k l) (r : RingOn p c S C k)
include h r

theorem extraCycle (hd : D ⊆ C) (hk : D.card = k) (hx : x ∈ D)
    (g : Petals (p.E (!c)) D (S \ C) T l) (hz : z ∈ T) :
    OnLoop (p.E (!c)) S (2*k) z ∧ OnLoop (p.E (!c)) S (2*k) x := by
  have := g.size
  have := h.length
  have := r.card
  have := card_sdiff_add_card_eq_card hd
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (C \ D).card)
  obtain ⟨huC,huD⟩ := mem_sdiff.mp hu
  obtain ⟨L,hL,hl,q,hxL,hzL⟩ := g.extra (p.sym _) (Disjoint.mono_left hd sdiff_disjoint.symm)
    (by omega) hx hz huD (fun he => (mem_sdiff.mp he).2 huC) (h.many r _ huC)
  have inc := Subset.trans hL
    (insert_subset (r.sub huC) (union_subset (Subset.trans hd r.sub) sdiff_subset))
  exact ⟨⟨_,inc,by omega,q,hzL⟩,⟨_,inc,by omega,q,hxL⟩⟩

theorem bluePair (g : Fork (p.E (!c)) C (S \ C) P Q A B t l) (hx : x ∈ P)
    (hp : P.card < k) (hq : k ≤ Q.card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ p.E (!c) a b := by
  have hk := h.length
  have hl := h.large
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  have someRed : ∃ a ∈ Q, p.E c x a := by
    by_contra! hn
    have sub : Q ⊆ nbr (p.E (!c)) x (C.erase x) := fun i hi =>
      mem_nbr.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hi (disjoint_left.mp g.apart hx),
        g.flip.psub hi⟩,(p.opp c _ _).mpr (hn _ hi)⟩
    exact (h.internal r (g.psub hx)).not_ge (hq.trans (card_le_card sub))
  obtain ⟨a,ha,e⟩ := someRed
  obtain ⟨D,hD,hd,hda⟩ := selectAround ha (by omega : 1 ≤ k) hq
  have hs : (insert t B).card = l := by rw [card_insert_of_notMem g.tb,g.cb]
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq (by omega : k ≤ (insert t B).card)
  have hdC := Subset.trans hD g.flip.psub
  have hlZ := Subset.trans hL (insert_subset g.tin g.flip.asub)
  have ds := Disjoint.mono hdC hlZ sep
  have ed (i) (hi : i ∈ D) (j) (hj : j ∈ L) : p.E (!c) i j :=
    (mem_nbr.mp (show j ∈ nbr (p.E (!c)) i (S \ C) by rw [g.qb _ (hD hi)]; exact hL hj)).2
  have q := gridCycle (p.sym _) ds (hd.trans hc.symm) ed ⟨a,hda⟩
  have rg := ringUnion (Subset.trans hdC r.sub) (Subset.trans hlZ sdiff_subset) ds
    (by omega : D.card+L.card=2*k) q
  have de := h.degree rg (mem_union_left _ hda)
  have ca := nbr_erase_parts (E:=p.E (!c)) r.sub (g.flip.psub ha)
  have co := g.flip.count ha
  by_contra hn
  have sub : nbr (p.E (!c)) a (C.erase a) ⊆ P.erase x := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_nbr.mp hi
    obtain ⟨hia,hi⟩ := mem_erase.mp hi
    have hix : i ≠ x := by
      intro he
      subst i
      exact (p.opp c _ _).mp (p.sym _ hi') e
    rw [← g.rows] at hi
    exact mem_erase.mpr ⟨hix,(mem_union.mp hi).resolve_right
      (fun hh => hn ⟨a,ha,i,hh,hia.symm,hi'⟩)⟩
  have := card_le_card sub
  have := card_erase_of_mem hx
  have := card_pos.mpr g.np
  omega

theorem forkAbsurd (g : Fork (p.E (!c)) C (S \ C) P Q A B t l) (hx : x ∈ P)
    (hp : P.card < k) (hn : ¬ OnLoop (p.E (!c)) S (2*k) x) : False := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  have := g.rnum
  have hq : k ≤ Q.card := by omega
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  obtain ⟨a,ha,b,hb,hab,eab⟩ := h.bluePair r g hx hp hq
  have red (u) (hu : u ∈ A) (v) (hv : v ∈ B) : p.E c u v := by
    apply (p.rev _ _ _).mpr
    intro e
    have cyc := g.viaEdge (p.sym _) sep hk hl hq hx ha hb hab eab hu hv e
    exact hn (cyc.mono (union_subset r.sub sdiff_subset))
  have ca := g.ca
  have cb := g.cb
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < B.card)
  have hvn := g.flip.asub hv
  have hvQ := disjoint_right.mp (Disjoint.mono_left g.flip.psub sep) hvn
  obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq (by omega : k-1 ≤ A.card)
  have hcL : L.card + 1 = k := by omega
  have hsep : Disjoint (insert v Q) L := disjoint_insert_left.mpr
    ⟨fun h' => disjoint_right.mp g.sep hv (hL h'),
      Disjoint.mono g.flip.psub (Subset.trans hL g.asub) sep⟩
  have he (i) (hi : i ∈ insert v Q) (j) (hj : j ∈ L) : p.E c i j := by
    rcases mem_insert.mp hi with he|hi
    · subst i
      exact p.sym _ (red _ (hL hj) _ hv)
    exact g.flip.opposite hi (hL hj)
  have cross : ∃ y ∈ Q, p.E (!c) x y := by
    by_contra! allRed
    have hxC := g.psub hx
    have nx := disjoint_left.mp g.apart hx
    have hxA := disjoint_left.mp (Disjoint.mono_right g.asub sep) hxC
    have hxL : x ∉ L := fun h' => hxA (hL h')
    have sizeX : (insert x L).card = k := by rw [card_insert_of_notMem hxL,hcL]
    obtain ⟨D,hD,hd⟩ := exists_subset_card_eq hq
    have ds : Disjoint (insert x L) Q := disjoint_insert_left.mpr
      ⟨nx,Disjoint.mono (Subset.trans hL g.asub) g.flip.psub sep.symm⟩
    have ds' := Disjoint.mono_right hD ds
    have ed (i) (hi : i ∈ insert x L) (j) (hj : j ∈ D) : p.E c i j := by
      rcases mem_insert.mp hi with he|hi
      · subst i; exact (p.rev _ _ _).mpr (allRed _ (hD hj))
      exact p.sym _ (g.flip.opposite (hD hj) (hL hi))
    have q := gridCycle (p.sym _) ds' (sizeX.trans hd.symm) ed (insert_nonempty ..)
    have rg := ringUnion
      (insert_subset (r.sub hxC) (Subset.trans hL (Subset.trans g.asub sdiff_subset)))
      (Subset.trans hD (Subset.trans g.flip.psub r.sub)) ds'
      (by omega : (insert x L).card+D.card=2*k) q
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
    have sub := union_subset (Subset.trans g.flip.psub r.sub) (Subset.trans g.flip.asub sdiff_subset)
    have leaf (i) (hi : i ∈ Q ∪ B) : p.E c u i := (mem_union.mp hi).elim
      (fun h' => p.sym _ (g.flip.opposite h' (hL hu))) (fun h' => red _ (hL hu) _ h')
    have dx : Disjoint (insert x L) (Q ∪ B) := disjoint_union_right.mpr
      ⟨ds,disjoint_insert_left.mpr
        ⟨disjoint_left.mp (Disjoint.mono_right g.flip.asub sep) hxC,
         Disjoint.mono_left hL g.sep⟩⟩
    have hsum := h.budget rg (mem_union_left _ (mem_insert_of_mem hu)) sub leaf subset_union_left dx
    rw [card_union_of_disjoint (Disjoint.mono g.flip.psub g.flip.asub sep)] at hsum
    omega
  obtain ⟨y,hy,ey⟩ := cross
  let F := nbr (p.E c) y (C.erase y)
  have hF : k ≤ F.card := h.sameSide r (g.flip.psub hy)
  have subF : F ⊆ (P.erase x) ∪ (F ∩ Q) := by
    intro i hi
    obtain ⟨hm,e⟩ := mem_nbr.mp hi
    have hix : i ≠ x := by
      intro heq; subst i; exact (p.opp _ _ _).mp ey (p.sym _ e)
    have hiC := (mem_erase.mp hm).2
    rw [← g.rows] at hiC
    rcases mem_union.mp hiC with hiP|hiQ
    · exact mem_union_left _ (mem_erase.mpr ⟨hix,hiP⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,hiQ⟩)
  have nn := (card_le_card subF).trans (card_union_le ..)
  rw [card_erase_of_mem hx] at nn
  have := card_pos.mpr g.np
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < (F ∩ Q).card)
  obtain ⟨hif,hiq⟩ := mem_inter.mp hi
  obtain ⟨hjf,hjq⟩ := mem_inter.mp hj
  obtain ⟨D,hD,hd,hiD,hyD,hjD⟩ := withThree hiq hy hjq hk hq
  have hn : v ∉ D := fun hi => hvQ (hD hi)
  have hs : (insert v D).card = L.card+2 := by rw [card_insert_of_notMem hn]; omega
  have hsub := insert_subset_insert v hD
  have q := wedgeRows (p.sym c) (Disjoint.mono_left hsub hsep) (fun i hi => he _ (hsub hi)) hs
    (mem_insert_of_mem hiD) (mem_insert_of_mem hyD) (mem_insert_of_mem hjD)
    (mem_erase.mp (nbr_sub hif)).1 hij (mem_erase.mp (nbr_sub hjf)).1.symm
    (p.sym c (mem_nbr.mp hif).2) (mem_nbr.mp hjf).2
  have hvD : v ∉ D := fun hi => hvQ (hD hi)
  have hdt := Disjoint.mono_left (insert_subset_insert v hD) hsep
  have hsD := insert_subset (mem_sdiff.mp hvn).1 (Subset.trans hD (Subset.trans g.flip.psub r.sub))
  have hsL := Subset.trans hL (Subset.trans g.asub sdiff_subset)
  have rg := ringUnion hsD hsL hdt
    (by rw [card_insert_of_notMem hvD]; omega : (insert v D).card+L.card=2*k) q
  have hv' : v ∈ insert v D ∪ L := mem_union_left _ (mem_insert_self ..)
  have sub : D ⊆ nbr (p.E (!c)) v ((insert v D ∪ L).erase v) :=
    fun i hi => mem_nbr.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hvD,
      mem_union_left _ (mem_insert_of_mem hi)⟩,p.sym _ (g.flip.p_edge (hD hi) hv)⟩
  exact (h.internal rg hv').not_ge (hd.ge.trans (card_le_card sub))

theorem dual (hx : x ∈ C) : OnLoop (p.E (!c)) S (2*k) x := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  by_contra hn
  have fail (U : Finset V) (hu : U ⊆ C) (hk : U.card = k) (hxu : x ∈ U) :
      ¬ Jackson.Cover (p.E (!c)) U (S \ C) U := by
    intro q
    obtain ⟨T,ht,he,qt⟩ := q.circuit (p.sym _)
    have rg := ringUnion (Subset.trans hu r.sub) (Subset.trans ht sdiff_subset)
      (Disjoint.mono hu ht sdiff_disjoint.symm) (by omega : U.card+T.card=2*k) qt
    exact hn ⟨_,rg.sub,rg.card,rg.circuit,mem_union_left _ hxu⟩
  have sep : Disjoint C (S \ C) := sdiff_disjoint.symm
  have nf (D : Finset V) (hD : D ⊆ C) (hd : D.card = k) (hxD : x ∈ D) T
      (g : Petals (p.E (!c)) D (S \ C) T l) : False := by
    have := g.length
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
    exact hn (h.extraCycle r hD hd hxD g hz).2
  obtain ⟨P,Q,A,B,t,g,hp⟩ := Jackson.threshold sep (by omega) hl (by omega)
    (h.out r) (h.many r) hx fail nf
  have hpnum := g.rowBound (by omega) hl sep hp fail
  exact h.forkAbsurd r g hp hpnum hn

theorem balanced (hx : x ∈ C) (e : Bool) : (nbr (p.E e) x (S.erase x)).card = k+l-1 := by
  have hc := h.degree r hx
  obtain ⟨D,hD,hd,q,hdx⟩ := h.dual r hx
  have hb := h.degree (show RingOn p (!c) S D k from ⟨hD,hd,q⟩) hdx
  have hs := p.split c x (S.erase x)
  rw [card_erase_of_mem (r.sub hx)] at hs
  have := h.size
  have := h.length
  rcases (show e = c ∨ e = !c by cases e <;> cases c <;> decide) with he|he <;>
    rw [he] <;> omega

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

namespace Denied
variable (h : Denied p S k l) (r : RingOn p c S C k)
include h r

theorem outerHalf (hz : z ∈ S \ C) (hn : ¬ OnLoop (p.E c) S (2*k) z) :
    k ≤ (nbr (p.E (!c)) z C).card := by
  obtain ⟨f,q⟩ := r.circuit.orient
  have hc := r.card
  have hk := h.length
  have hzC := (mem_sdiff.mp hz).2
  let F := fun i => f (f i)
  have sub : (nbr (p.E c) z C).image F ⊆ nbr (p.E (!c)) z C := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨hi,e⟩ := mem_nbr.mp hi
    refine mem_nbr.mpr ⟨q.step (q.step hi),(p.opp _ _ _).mpr ?_⟩
    intro e'
    have w := q.substitute (by omega) hi hzC (p.sym _ e) e'
    apply hn
    refine ⟨_,insert_subset (mem_sdiff.mp hz).1 (Subset.trans (erase_subset ..) r.sub),?_,
      w,mem_insert_self ..⟩
    rw [card_insert_of_notMem (by simp [hzC]),card_erase_of_mem (q.step hi)]
    omega
  have inj : Set.InjOn F ↑(nbr (p.E c) z C) := by
    intro a ha b hb he
    have ha' := nbr_sub (show a ∈ nbr (p.E c) z C from ha)
    have hb' := nbr_sub (show b ∈ nbr (p.E c) z C from hb)
    exact q.inj ha' hb' (q.inj (q.step ha') (q.step hb') he)
  have hle := card_le_card sub
  rw [card_image_of_injOn inj] at hle
  have := p.split c z C
  omega

theorem coverVertex (hz : z ∈ S \ C) (hn : ¬ OnLoop (p.E c) S (2*k) z) :
    OnLoop (p.E (!c)) S (2*k) z := by
  have hk := h.length
  have hl := h.large
  have hc := r.card
  let W := nbr (p.E (!c)) z C
  let Z := S \ C
  have ww : W ⊆ C := nbr_sub
  have hd : Disjoint W Z := Disjoint.mono_left ww sdiff_disjoint.symm
  have hw : k ≤ W.card := h.outerHalf r hz hn
  have touch (a) (ha : a ∈ W) : p.E (!c) a z := p.sym _ (mem_nbr.mp ha).2
  by_contra fail
  have none (D : Finset V) (hD : D ⊆ W) (hdc : D.card = k) :
      ¬ Jackson.Cover (p.E (!c)) D Z D := by
    intro q
    have qa := q.through (p.sym _) (Disjoint.mono_left hD hd) (by omega) hz
      (fun a ha => touch _ (hD ha))
    rw [hdc] at qa
    exact fail (qa.mono (union_subset (Subset.trans hD (Subset.trans ww r.sub)) sdiff_subset))
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < W.card)
  have no (u) (D : Finset V) (hD : D ⊆ W) (he : D.card = k) (_ : u ∈ D) :=
    none D hD he
  have nf (D : Finset V) (hD : D ⊆ W) (he : D.card = k) (hxD : x ∈ D) (T)
      (fg : Petals (p.E (!c)) D Z T l) : False := by
    have hz' : z ∈ T := by
      by_contra hh
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < D.card)
      have hm (i) (hi : i ∈ D) : z ∈ nbr (p.E (!c)) i (Z \ T) :=
        mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hz,hh⟩,touch _ (hD hi)⟩
      exact disjoint_left.mp (fg.apart _ ha _ hb hab) (hm _ ha) (hm _ hb)
    exact fail (h.extraCycle r (Subset.trans hD ww) he hxD fg hz').1
  obtain ⟨P,Q,A,B,t,g,hp⟩ := Jackson.threshold hd (by omega) hl hw (h.out r)
    (fun a ha => h.many r a (ww ha)) hx (no x) nf
  obtain ⟨y,hy⟩ := g.nq
  have hpc := g.rowBound (by omega) hl hd hp (no x)
  have hqc := g.flip.rowBound (by omega) hl hd hy (no y)
  have hzT : z = t := by
    have ha : z ∈ nbr (p.E (!c)) x Z := mem_nbr.mpr ⟨hz,touch _ hx⟩
    have hb : z ∈ nbr (p.E (!c)) y Z := mem_nbr.mpr ⟨hz,touch _ (g.flip.psub hy)⟩
    rw [g.pa _ hp] at ha
    rw [g.qb _ hy] at hb
    by_contra hne
    exact disjoint_left.mp g.sep ((mem_insert.mp ha).resolve_left hne)
      ((mem_insert.mp hb).resolve_left hne)
  have := g.rnum
  have := card_sdiff_add_card_eq_card ww
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (C \ W).card)
  obtain ⟨huC,huW⟩ := mem_sdiff.mp hu
  have huZ : u ∉ Z := fun h' => (mem_sdiff.mp h').2 huC
  have miss : ¬ p.E (!c) u t := by
    rw [← hzT]
    exact fun e => huW (mem_nbr.mpr ⟨huC,p.sym _ e⟩)
  have big : l ≤ (nbr (p.E (!c)) u Z).card := h.many r u huC
  have see (R T : Finset V) (hZ : insert t (R ∪ T) = Z) (hT : T.card+1 = l) :
      ∃ a ∈ R, p.E (!c) u a := by
    by_contra! hnone
    have sub : nbr (p.E (!c)) u Z ⊆ T := by
      intro i hi
      obtain ⟨hiz,ei⟩ := mem_nbr.mp hi
      rw [← hZ] at hiz
      rcases mem_insert.mp hiz with he|hi
      · subst i; exact (miss ei).elim
      exact (mem_union.mp hi).resolve_left (fun h' => hnone i h' ei)
    have := card_le_card sub
    omega
  obtain ⟨a,ha,ea⟩ := see _ _ g.cols g.cb
  obtain ⟨b,hb,eb⟩ := see _ _ g.flip.cols g.ca
  obtain ⟨D,hD,hnum,_,gd⟩ := g.trim hp (by omega : 2 ≤ k-1) (by omega)
  have q := gd.extraRow (p.sym _) (Disjoint.mono_left hD hd) (by omega)
    (fun hh => huW (hD hh)) huZ ha hb ea eb
  rw [show D.card+1=k by omega,← hzT] at q
  exact fail (q.mono (insert_subset (r.sub huC)
    (union_subset (Subset.trans hD (Subset.trans ww r.sub)) sdiff_subset)))

theorem regular (hz : z ∈ S) (e : Bool) : (nbr (p.E e) z (S.erase z)).card = k+l-1 := by
  by_cases hzC : z ∈ C
  · exact h.balanced r hzC e
  have aux (d : Bool) (q : OnLoop (p.E d) S (2*k) z) :
      (nbr (p.E e) z (S.erase z)).card = k+l-1 := by
    obtain ⟨D,hD,hd,q,hzD⟩ := q
    exact h.balanced (show RingOn p d S D k from ⟨hD,hd,q⟩) hzD e
  by_cases hn : OnLoop (p.E c) S (2*k) z
  · exact aux _ hn
  exact aux _ (h.coverVertex r (mem_sdiff.mpr ⟨hz,hzC⟩) hn)

end Denied
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- A bounded nonempty set of natural numbers contains its maximum. -/
theorem bestBelow (P : ℕ → Prop) (hn : ∃ i, P i) (hb : ∀ i, P i → i ≤ n) :
    ∃ i, P i ∧ ∀ j, P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,hi,fun j hj => (hb j hj).trans (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,hb⟩
    apply ih
    intro i hi
    have := hb _ hi
    have : i ≠ n+1 := fun e => h (e ▸ hi)
    omega

theorem nbr_insert_le (E : V → V → Prop) (a u : V) (U : Finset V) :
    (nbr E a (insert u U)).card ≤ (nbr E a U).card + 1 := by
  have sub : nbr E a (insert u U) ⊆ insert u (nbr E a U) := by
    intro i hi
    obtain ⟨hm,e⟩ := mem_nbr.mp hi
    exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun h' => mem_nbr.mpr ⟨h',e⟩)
  exact (card_le_card sub).trans (card_insert_le ..)

theorem nbr_insert_no (e : ¬ E z x) : nbr E z (insert x U) = nbr E z U := by
  ext i
  simp only [mem_nbr,mem_insert]
  constructor
  · rintro ⟨h|h,ei⟩
    · subst i; exact (e ei).elim
    exact ⟨h,ei⟩
  exact fun h => ⟨Or.inr h.1,h.2⟩

theorem nbr_erase_no (e : ¬ E z x) : nbr E z (U.erase x) = nbr E z U := by
  ext i
  simp only [mem_nbr,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => e (he ▸ h.2),h.1⟩,h.2⟩⟩

theorem Arc.prefixOf (q : Arc E U x y) (hn : 1 ≤ n) (hs : n ≤ U.card) :
    ∃ T ⊆ U, T.card = n ∧ ∃ a ∈ T, Arc E T x a := by
  induction q generalizing n with
  | point =>
    rw [card_singleton] at hs
    exact ⟨_,Subset.refl _,by rw [card_singleton]; omega,_,mem_singleton_self _,.point _⟩
  | @cons a b c s ha e q ih =>
    rw [card_insert_of_notMem ha] at hs
    by_cases h : n = 1
    · exact ⟨{a},singleton_subset_iff.mpr (mem_insert_self ..),by simp [h],a,by simp,.point a⟩
    obtain ⟨T,hT,ht,u,hu,r⟩ := ih (by omega : 1 ≤ n-1) (by omega)
    have haT : a ∉ T := fun h' => ha (hT h')
    exact ⟨insert a T,insert_subset_insert a hT,by rw [card_insert_of_notMem haT]; omega,
      u,mem_insert_of_mem hu,.cons haT e r⟩

/-- Charge a contact of z at an edge's start and a contact of w at its end.
At most one may occur on each directed edge. -/
theorem Arc.edgeCount (q : Arc E U x y)
    (h : ∀ L R a b, U = L ∪ R → Disjoint L R → Arc E L x a → E a b → Arc E R b y →
      E z a → ¬ E w b) :
    (nbr E z (U.erase y)).card + (nbr E w (U.erase x)).card + 1 ≤ U.card := by
  induction q with
  | point => simp [nbr]
  | @cons a b c s ha e q ih =>
    have hfirst := h {a} s a b (by simp) (by simpa using ha) (.point a) e q
    have htail : (nbr E z (s.erase c)).card + (nbr E w (s.erase b)).card + 1 ≤ s.card := by
      apply ih
      intro L R i j hs hd u f v
      have han : a ∉ L ∪ R := hs ▸ ha
      rw [mem_union,not_or] at han
      exact h (insert a L) R i j (by rw [insert_union,hs])
        (disjoint_insert_left.mpr ⟨han.2,hd⟩) (.cons han.1 e u) f v
    have hac := (ne_of_mem_of_not_mem q.last ha).symm
    have heq : (insert a s).erase c = insert a (s.erase c) := by
      ext i
      simp only [mem_erase,mem_insert]
      by_cases hi : i = a
      · subst i; simp [hac]
      tauto
    rw [heq,erase_insert ha,card_insert_of_notMem ha]
    by_cases hza : E z a
    · have hh := nbr_erase_no (U:=s) (hfirst hza)
      rw [hh] at htail
      have := nbr_insert_le E z a (s.erase c)
      omega
    rw [nbr_insert_no hza]
    have hh := nbr_insert_le E w b (s.erase b)
    rw [insert_erase q.first] at hh
    omega

structure Longest (E : V → V → Prop) (B T : Finset V) (x y : V) : Prop where
  sub : T ⊆ B
  run : Arc E T x y
  max : ∀ U ⊆ B, ∀ a b, Arc E U a b → U.card ≤ T.card

theorem longest (E : V → V → Prop) (h : B.Nonempty) :
    ∃ T x y, Longest E B T x y := by
  let F := fun n => ∃ T ⊆ B, T.card = n ∧ ∃ x y, Arc E T x y
  obtain ⟨i,hi⟩ := h
  have hn : ∃ n, F n :=
    ⟨1,{i},singleton_subset_iff.mpr hi,card_singleton _,i,i,.point i⟩
  have bound (n) (hf : F n) : n ≤ B.card := by
    obtain ⟨T,hT,rfl,_⟩ := hf
    exact card_le_card hT
  obtain ⟨n,⟨T,hT,rfl,x,y,q⟩,hmax⟩ := bestBelow F hn bound
  exact ⟨T,x,y,hT,q,fun U hU a b r => hmax _ ⟨U,hU,rfl,a,b,r⟩⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

namespace Longest
variable (q : Longest E B T x y)
include q

theorem pos : 0 < T.card := card_pos.mpr ⟨x,q.run.first⟩
theorem front : x ∈ B := q.sub q.run.first
theorem back : y ∈ B := q.sub q.run.last
theorem reverse (sym : ∀ ⦃a b⦄, E a b → E b a) : Longest E B T y x :=
  ⟨q.sub,q.run.flip sym,q.max⟩

theorem noLonger (hz : z ∈ B \ T) (g : Arc E (insert z T) a b) : False := by
  have := q.max _ (insert_subset (mem_sdiff.mp hz).1 q.sub) a b g
  rw [card_insert_of_notMem (mem_sdiff.mp hz).2] at this
  omega

theorem noTip (hz : z ∈ B \ T) : ¬ E z x :=
  fun e => q.noLonger hz (.cons (mem_sdiff.mp hz).2 e q.run)

theorem confined (sym : ∀ ⦃a b⦄, E a b → E b a) :
    nbr E x B = nbr E x T := by
  refine Subset.antisymm ?_ (nbr_mono q.sub)
  intro z hz
  obtain ⟨h,e⟩ := mem_nbr.mp hz
  exact mem_nbr.mpr ⟨Classical.byContradiction
    (fun hh => q.noTip (mem_sdiff.mpr ⟨h,hh⟩) (sym e)),e⟩

theorem count (sym : ∀ ⦃a b⦄, E a b → E b a) (irr : ∀ a, ¬ E a a) :
    (nbr E x B).card + 1 ≤ T.card := by
  rw [q.confined sym,← nbr_erase_no (irr x)]
  have hn := nbr_bound (E:=E) (a:=x) (s:=T.erase x)
  rw [card_erase_of_mem q.run.first] at hn
  have := q.pos
  omega

theorem half (sym : ∀ ⦃a b⦄, E a b → E b a) (hz : z ∈ B \ T) :
    2 * (nbr E z T).card + 1 ≤ T.card := by
  have step (L R : Finset V) (a b : V) (hs : T = L ∪ R) (hd : Disjoint L R)
      (u : Arc E L x a) (_ : E a b) (v : Arc E R b y) (e : E z a) (f : E z b) : False := by
    have hn := (mem_sdiff.mp hz).2
    rw [hs,mem_union,not_or] at hn
    have r := (u.snoc hn.1 (sym e)).glue v (disjoint_insert_left.mpr ⟨hn.2,hd⟩) f
    rw [insert_union,← hs] at r
    exact q.noLonger hz r
  have hc := q.run.edgeCount step
  rw [nbr_erase_no ((q.reverse sym).noTip hz),nbr_erase_no (q.noTip hz)] at hc
  omega

theorem joint (sym : ∀ ⦃a b⦄, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (hz : z ∈ B \ T) :
    (nbr E z T).card + (nbr E x B).card + 1 ≤ T.card := by
  have step (L R : Finset V) (a b : V) (hs : T = L ∪ R) (hd : Disjoint L R)
      (u : Arc E L x a) (_ : E a b) (v : Arc E R b y) (e : E z a) (f : E x b) : False := by
    have r := (u.flip sym).glue v hd f
    rw [← hs] at r
    exact q.noLonger hz (.cons (mem_sdiff.mp hz).2 e r)
  have hc := q.run.edgeCount step
  rw [nbr_erase_no ((q.reverse sym).noTip hz),nbr_erase_no (irr x),← q.confined sym] at hc
  exact hc

end Longest

/-- What the two neighborhoods of a vertex in a balanced coloring give. -/
structure Sides (E : V → V → Prop) (A B : Finset V) (d : ℕ) : Prop where
  sym : ∀ ⦃a b⦄, E a b → E b a
  irr : ∀ a, ¬ E a a
  sep : Disjoint A B
  sizeA : A.card = d
  sizeB : B.card = d
  degree : ∀ i ∈ B, (nbr E i A).card + (nbr E i B).card = d
  strong : ∃ i ∈ B, 2 ≤ (nbr E i B).card
  avoids : ∀ a ∈ A, ∃ i ∈ B, ¬ E i a

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

theorem getFresh (h : R.card < T.card) : ∃ i ∈ T, i ∉ R := by
  by_contra! hn
  exact h.not_ge (card_le_card (show T ⊆ R from fun i => hn i))

theorem outsideUnion (hd : Disjoint U T) :
    (nbr E a (U ∪ T)).card = (nbr E a U).card + (nbr E a T).card := by
  rw [nbr_union,card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hd)]

theorem outsideParts (hs : U ⊆ B) :
    (nbr E a B).card = (nbr E a U).card + (nbr E a (B \ U)).card := by
  rw [Nat.add_comm ((nbr E a U).card), nbr_parts hs]

theorem nbr_proper (irr : ∀ i, ¬ E i i) (hx : x ∈ U) :
    (nbr E x U).card + 1 ≤ U.card := by
  have hn := nbr_bound (E:=E) (a:=x) (s:=U.erase x)
  rw [nbr_erase_no (irr x),card_erase_of_mem hx] at hn
  have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
  omega

/-- An internal path is ready if it has two distinct outside neighbors
for its ends and will close at the prescribed length. -/
def Ready (E : V → V → Prop) (A B : Finset V) (k : ℕ) : Prop :=
  ∃ U ⊆ B, ∃ J ⊆ A, U.card + J.card + 3 = 2*k ∧ J.card + 3 ≤ k ∧
  ∃ x y, Arc E (U ∪ J) x y ∧
  ∃ a ∈ A \ J, ∃ b ∈ A \ J, a ≠ b ∧ E x a ∧ E y b

theorem completePath (h : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j)
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) : Arc E U x y := by
  have sub := insert_subset hx (singleton_subset_iff.mpr hy)
  suffices aux : ∀ T ⊆ U, {x,y} ⊆ T → Arc E T x y by
    exact aux U (Subset.refl _) sub
  intro T ht hxy
  suffices go : ∀ n, ∀ S ⊆ U, S.card ≤ n → ∀ a ∈ S, y ∈ S → a ≠ y → Arc E S a y by
    exact go T.card T ht le_rfl x (hxy (mem_insert_self ..)) (hxy (by simp)) hne
  intro n
  induction n with
  | zero =>
    intro S _ hs a ha
    have := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    omega
  | succ n ih =>
    intro S hs hc a ha hy' hay
    have hb := card_erase_of_mem ha
    have hc' : (S.erase a).card ≤ n := by omega
    have hm : y ∈ S.erase a := mem_erase.mpr ⟨hay.symm,hy'⟩
    rw [← insert_erase ha]
    by_cases hh : 1 < (S.erase a).card
    · obtain ⟨b,hb',hby⟩ := pick_different hh y
      have e := h a (hs ha) b (hs (mem_erase.mp hb').2) (mem_erase.mp hb').1.symm
      exact .cons (by simp) e
        (ih _ (Subset.trans (erase_subset ..) hs) hc' b hb' hm hby)
    have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega)
    rw [← heq]
    exact .cons (by simp [hay]) (h a (hs ha) y hy hay) (.point _)

namespace Sides
variable (s : Sides E A B d)
include s

theorem outer (hi : x ∈ B) : 1 ≤ (nbr E x A).card := by
  have := nbr_proper s.irr hi
  have := s.degree _ hi
  have := s.sizeB
  omega

theorem together (hi : x ∈ B) (hj : y ∈ B) :
    d ≤ (nbr E x B).card + (nbr E y B).card + (nbr E x A ∩ nbr E y A).card := by
  have := union_lower (s:=nbr E x A) (t:=nbr E y A) (w:=A) nbr_sub nbr_sub
  have := s.sizeA
  have := s.degree _ hi
  have := s.degree _ hj
  omega

theorem universal (hi : x ∈ B) (hx : (nbr E x A).card ≤ 1)
    (hy : y ∈ B) (hne : x ≠ y) : E x y := by
  have hh : nbr E x B = B.erase x := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ha,e⟩ := mem_nbr.mp ha
      exact mem_erase.mpr ⟨fun h => s.irr x (h ▸ e),ha⟩
    rw [card_erase_of_mem hi,s.sizeB]
    have := s.degree _ hi
    omega
  exact (mem_nbr.mp (show y ∈ nbr E x B by rw [hh]; exact mem_erase.mpr ⟨hne.symm,hy⟩)).2

theorem slice (hk : 3 ≤ k) (ht : T ⊆ B) (q : Arc E T x y) (hn : 2*k ≤ T.card+3)
    (hx : 1 < (nbr E x A).card) : Ready E A B k := by
  obtain ⟨U,hU,hc,b,hb,r⟩ := q.prefixOf (by omega : 1 ≤ 2*k-3) (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (s.outer (ht (hU hb)))
  obtain ⟨u,hu,huv⟩ := pick_different hx v
  exact ⟨U,Subset.trans hU ht,∅,empty_subset _,by rw [card_empty]; omega,by simp; omega,
    x,b,by rw [union_empty]; exact r,u,by simpa using nbr_sub hu,
    v,by simpa using nbr_sub hv,huv,(mem_nbr.mp hu).2,(mem_nbr.mp hv).2⟩

theorem cliqueCase (hk : 3 ≤ k) (hd : 2*k ≤ d+1)
    (hall : ∀ i ∈ B, (nbr E i A).card ≤ 1) : Ready E A B k := by
  have := s.sizeB
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨a,ha⟩ := card_pos.mp (s.outer hx)
  obtain ⟨y,hy,hey⟩ := s.avoids _ (nbr_sub ha)
  obtain ⟨b,hb⟩ := card_pos.mp (s.outer hy)
  have hxy : x ≠ y := fun he => hey (he ▸ (mem_nbr.mp ha).2)
  have hab : a ≠ b := fun he => hey (he.symm ▸ (mem_nbr.mp hb).2)
  obtain ⟨D,hD,hs,hd⟩ := exists_subsuperset_card_eq (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair hxy]; omega : ({x,y} : Finset V).card ≤ 2*k-3) (by omega)
  have r := completePath
    (fun i hi j hj e => s.universal (hs hi) (hall i (hs hi)) (hs hj) e)
    (hD (mem_insert_self ..)) (hD (by simp)) hxy
  exact ⟨D,hs,∅,empty_subset _,by rw [card_empty]; omega,by simp; omega,
    x,y,by rw [union_empty]; exact r,a,by simpa using nbr_sub ha,
    b,by simpa using nbr_sub hb,hab,(mem_nbr.mp ha).2,(mem_nbr.mp hb).2⟩

theorem longCase (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (q : Longest E B T x y)
    (hc : 2*k ≤ T.card+3) : Ready E A B k := by
  by_cases hx : 1 < (nbr E x A).card
  · exact s.slice hk q.sub q.run hc hx
  by_cases hy : 1 < (nbr E y A).card
  · exact s.slice hk q.sub (q.run.flip s.sym) hc hy
  have heq : T = B := by
    apply eq_of_subset_of_card_le q.sub
    have := q.count s.sym s.irr
    have := s.degree _ q.front
    have := s.sizeB
    omega
  subst T
  have hne : y ≠ x := by
    intro h
    subst y
    have := q.run.card_one
    omega
  have cyc : Circuit E B := ⟨x,y,q.run,s.universal q.back (by omega) q.front hne⟩
  obtain ⟨f,p⟩ := cyc.orient
  by_cases h : ∃ a ∈ B, 1 < (nbr E a A).card
  · obtain ⟨a,ha,ha'⟩ := h
    obtain ⟨b,r,_⟩ := p.fromOrigin ha
    exact s.slice hk (Subset.refl B) r hc ha'
  exact s.cliqueCase hk hd (fun i hi => Nat.le_of_not_gt (fun he => h ⟨i,hi,he⟩))

end Sides
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- A greedy prefix of m paths, with their connectors still free to be
chosen. The first edge x,w remains fixed to allow a one-vertex trim. -/
structure Chain (E : V → V → Prop) (A B U : Finset V) (d m : ℕ) (x w y : V) : Prop where
  sub : U ⊆ B
  pos : 1 ≤ m
  many : m+1 ≤ U.card
  extra : m+2 ≤ U.card
  start : x ∈ U
  next : w ∈ U
  last : y ∈ U
  first : E x w
  small : (nbr E x B).card + 1 ≤ U.card
  half : ∀ z ∈ B \ U, 2 * (nbr E z U).card + m ≤ U.card
  pair : ∀ z ∈ B \ U, (nbr E z U).card + (nbr E y B).card + m ≤ U.card
  link : ∀ R : Finset V, R.card + U.card ≤ d+1 →
    ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (U.erase x ∪ J) w y

namespace Sides
variable (s : Sides E A B d)
include s

theorem initial (q : Longest E B U x y) : ∃ w, Chain E A B U d 1 x w y := by
  obtain ⟨i,hi,hcount⟩ := s.strong
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcount
  obtain ⟨ha,eia⟩ := mem_nbr.mp ha
  obtain ⟨hb,eib⟩ := mem_nbr.mp hb
  have hai : a ≠ i := by intro h; subst a; exact s.irr _ eia
  have hib : i ≠ b := by intro h; subst b; exact s.irr _ eib
  have path : Arc E {a,i,b} a b := .cons (by simp [hai,hab]) (s.sym eia)
    (.cons (by simp [hib]) eib (.point b))
  have big := q.max _ (insert_subset ha (insert_subset hi (singleton_subset_iff.mpr hb))) a b path
  rw [show ({a,i,b} : Finset V).card = 3 by simp [hai,hab,hib]] at big
  have hh := q.count s.sym s.irr
  have hne : x ≠ y := by
    intro he
    subst y
    have := q.run.card_one
    omega
  obtain ⟨L,w,he,hx,e,r⟩ := q.run.uncons hne
  have hw : w ∈ U := by rw [he]; exact mem_insert_of_mem r.first
  refine ⟨w,q.sub,le_rfl,by omega,by omega,q.run.first,hw,q.run.last,e,hh,
    fun _ hz => q.half s.sym hz,
    fun _ hz => (q.reverse s.sym).joint s.sym s.irr hz,?_⟩
  intro R _
  exact ⟨∅,empty_subset _,by simp,by rw [he,erase_insert hx,union_empty]; exact r⟩

end Sides

namespace Chain
variable (g : Chain E A B U d m x w y)
include g

theorem firstB : x ∈ B := g.sub g.start
theorem nextB : w ∈ B := g.sub g.next
theorem lastB : y ∈ B := g.sub g.last

theorem run (s : Sides E A B d) (hR : R.card + U.card ≤ d+1) :
    ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (U ∪ J) x y := by
  obtain ⟨J,hJ,hj,r⟩ := g.link R hR
  have hn : x ∉ J := fun hi => disjoint_right.mp s.sep g.firstB (mem_sdiff.mp (hJ hi)).1
  have q := Arc.cons (show x ∉ U.erase x ∪ J by simp [hn]) g.first r
  rw [← insert_union,insert_erase g.start] at q
  exact ⟨J,hJ,hj,q⟩

theorem nextDisjoint (q : Longest E (B \ U) T a b) : Disjoint U T :=
  Disjoint.mono_right q.sub sdiff_disjoint.symm

variable (s : Sides E A B d) (q : Longest E (B \ U) T a b)
include s q

theorem contacts : d + m + 1 ≤
    (nbr E y A ∩ nbr E a A).card + U.card + T.card := by
  have := s.together g.lastB (mem_sdiff.mp q.front).1
  have := g.pair _ q.front
  have := q.count s.sym s.irr
  have := outsideParts (E:=E) (a:=a) g.sub
  omega

theorem futureCount : d + m + 2 ≤ (nbr E a A).card + U.card + T.card := by
  have := s.degree _ (mem_sdiff.mp q.front).1
  have := g.half _ q.front
  have := g.many
  have := q.count s.sym s.irr
  have := outsideParts (E:=E) (a:=a) g.sub
  omega

theorem linkNext (hR : R.card + (U ∪ T).card ≤ d+1) :
    ∃ L ⊆ A \ R, L.card + 1 = m+1 ∧ Arc E ((U ∪ T).erase x ∪ L) w b := by
  have hdt := g.nextDisjoint q
  rw [card_union_of_disjoint hdt] at hR
  have := g.contacts s q
  have := g.pos
  have := q.pos
  obtain ⟨u,hu,huR⟩ := getFresh (by omega :
    R.card < (nbr E y A ∩ nbr E a A).card)
  obtain ⟨hyu,hau⟩ := mem_inter.mp hu
  have huA := nbr_sub hyu
  have := card_insert_le u R
  obtain ⟨J,hJ,hj,r⟩ := g.link (insert u R) (by omega)
  have hja := Subset.trans hJ sdiff_subset
  have huJ : u ∉ J := fun h' => (mem_sdiff.mp (hJ h')).2 (mem_insert_self ..)
  have huB := disjoint_left.mp s.sep huA
  have huU : u ∉ U := fun h' => huB (g.sub h')
  have htb := Subset.trans q.sub sdiff_subset
  have xt := disjoint_left.mp hdt g.start
  have ht : Disjoint (insert u (U.erase x ∪ J)) T := by
    rw [disjoint_insert_left,disjoint_union_left]
    exact ⟨fun h' => huB (htb h'),Disjoint.mono_left (erase_subset ..) hdt,
      Disjoint.mono hja htb s.sep⟩
  have e := r.snoc (show u ∉ U.erase x ∪ J by simp [huU,huJ]) (mem_nbr.mp hyu).2
  have f := e.glue q.run ht (s.sym (mem_nbr.mp hau).2)
  refine ⟨insert u J,?_,by rw [card_insert_of_notMem huJ,hj],?_⟩
  · intro i hi
    rcases mem_insert.mp hi with he|hi
    · subst i; exact mem_sdiff.mpr ⟨huA,huR⟩
    exact mem_sdiff.mpr ⟨hja hi,fun h' => (mem_sdiff.mp (hJ hi)).2 (mem_insert_of_mem h')⟩
  have eq : insert u (U.erase x ∪ J) ∪ T = (U ∪ T).erase x ∪ insert u J := by
    ext i
    simp only [mem_union,mem_insert,mem_erase]
    by_cases hix : i = x
    · subst i; simp [xt,or_comm]
    tauto
  rwa [eq] at f

theorem extend : Chain E A B (U ∪ T) d (m+1) x w b := by
  have hdt := g.nextDisjoint q
  have hc := card_union_of_disjoint hdt
  have := g.extra
  have := q.pos
  have := g.small
  refine ⟨union_subset g.sub (Subset.trans q.sub sdiff_subset),by omega,by omega,
    by omega,mem_union_left _ g.start,mem_union_left _ g.next,mem_union_right _ q.run.last,
    g.first,by omega,?_,?_,fun _ hR => g.linkNext s q hR⟩
  · intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    rw [mem_union,not_or] at hn
    have hzu := mem_sdiff.mpr ⟨hz,hn.1⟩
    have := g.half _ hzu
    have := q.half s.sym (mem_sdiff.mpr ⟨hzu,hn.2⟩)
    rw [outsideUnion hdt]
    omega
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  rw [mem_union,not_or] at hn
  have hzu := mem_sdiff.mpr ⟨hz,hn.1⟩
  have := g.half _ hzu
  have := g.half _ q.back
  have := (q.reverse s.sym).joint s.sym s.irr (mem_sdiff.mpr ⟨hzu,hn.2⟩)
  rw [outsideUnion hdt,outsideParts (a:=b) g.sub]
  omega

end Chain
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

theorem reserveThree (hu : U.Nonempty) (hv : 2 ≤ T.card) (hw : 3 ≤ W.card) :
    ∃ i ∈ U, ∃ j ∈ T, ∃ r ∈ W, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj,hji⟩ := pick_different hv i
  obtain ⟨r,hr,hn⟩ := getFresh (show ({i,j} : Finset V).card < W.card from
    card_le_two.trans_lt hw)
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨i,hi,j,hj,r,hr,hji.symm,Ne.symm hn.1,Ne.symm hn.2⟩

theorem orderThree (hu : U.Nonempty) (hv : 2 ≤ T.card) (hw : W.Nonempty)
    (hl : 3 ≤ U.card ∨ 3 ≤ W.card) :
    ∃ i ∈ U, ∃ j ∈ T, ∃ r ∈ W, i ≠ j ∧ i ≠ r ∧ j ≠ r := by
  rcases hl with hl|hl
  · obtain ⟨r,hr,j,hj,i,hi,hrj,hri,hji⟩ := reserveThree hw hv hl
    exact ⟨i,hi,j,hj,r,hr,hji.symm,hri.symm,hrj.symm⟩
  exact reserveThree hu hv hl

namespace Chain
variable (g : Chain E A B U d m x w y) (s : Sides E A B d)
    (q : Longest E (B \ U) T a b)
include g s q

/-- Reserve the two exterior neighbors and the last connector. Only
then choose the remaining connectors within the earlier prefix. -/
theorem solve (hd : 2*k ≤ d+1) (hm : m+3 ≤ k) (hu : U.card+m+3 ≤ 2*k)
    (hp : P ⊆ U) (hr : D ⊆ T) (hsize : P.card + D.card + m + 3 = 2*k)
    (hi : u ∈ B) (tail : Arc E D a v)
    (rich : 3 ≤ (nbr E u A).card ∨ 3 ≤ (nbr E v A).card)
    (go : ∀ R : Finset V, R.card + U.card ≤ d+1 →
      ∃ J ⊆ A \ R, J.card + 1 = m ∧ Arc E (P ∪ J) u y) : Ready E A B k := by
  have htb := Subset.trans q.sub sdiff_subset
  have hdb := Subset.trans hr htb
  have hpb := Subset.trans hp g.sub
  have hdt := g.nextDisjoint q
  have hut := card_le_card (union_subset g.sub htb)
  rw [card_union_of_disjoint hdt,s.sizeB] at hut
  have := g.pos
  have := g.contacts s q
  obtain ⟨i,hi',j,hj',r,hr',hij,hir,hjr⟩ := orderThree (card_pos.mp (s.outer hi))
    (by omega : 2 ≤ (nbr E y A ∩ nbr E a A).card)
    (card_pos.mp (s.outer (hdb tail.last))) rich
  obtain ⟨hiA,eui⟩ := mem_nbr.mp hi'
  obtain ⟨hrA,evr⟩ := mem_nbr.mp hr'
  obtain ⟨hyj,haj⟩ := mem_inter.mp hj'
  obtain ⟨hjA,eyj⟩ := mem_nbr.mp hyj
  have h3 : ({i,j,r} : Finset V).card = 3 := by simp [hij,hir,hjr]
  obtain ⟨J,hJ,hc,p⟩ := go {i,j,r} (by omega)
  have hJa := Subset.trans hJ sdiff_subset
  have hiJ : i ∉ J := fun hi => (mem_sdiff.mp (hJ hi)).2 (by simp)
  have hjJ : j ∉ J := fun hj => (mem_sdiff.mp (hJ hj)).2 (by simp)
  have hrJ : r ∉ J := fun hr => (mem_sdiff.mp (hJ hr)).2 (by simp)
  have hjB := disjoint_left.mp s.sep hjA
  have hjp : j ∉ P ∪ J := fun h' => (mem_union.mp h').elim (fun hh => hjB (hpb hh)) hjJ
  have hpd := Disjoint.mono hp hr hdt
  have hsep := disjoint_insert_left.mpr ⟨show j ∉ D from fun h' => hjB (hdb h'),
    disjoint_union_left.mpr ⟨hpd,Disjoint.mono hJa hdb s.sep⟩⟩
  have path := (p.snoc hjp eyj).glue tail hsep (s.sym (mem_nbr.mp haj).2)
  have eq : insert j (P ∪ J) ∪ D = P ∪ D ∪ insert j J := by
    ext z
    simp only [mem_union,mem_insert]
    tauto
  rw [eq] at path
  refine ⟨P ∪ D,union_subset hpb hdb,insert j J,insert_subset hjA hJa,?_,?_,u,v,path,
    i,mem_sdiff.mpr ⟨hiA,?_⟩,r,mem_sdiff.mpr ⟨hrA,?_⟩,hir,eui,evr⟩
  · rw [card_union_of_disjoint hpd,card_insert_of_notMem hjJ]
    omega
  · rw [card_insert_of_notMem hjJ]
    omega
  · simp [hij,hiJ]
  simp [Ne.symm hjr,hrJ]

theorem finish (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (hu : U.card+m+3 ≤ 2*k)
    (hs : 2*k ≤ U.card+m+T.card+3) : Ready E A B k := by
  have hsmall := g.many
  have hpos := g.pos
  have := g.extra
  have hm : m+3 ≤ k := by omega
  by_cases h : U.card+m+3 = 2*k
  · have hc := card_le_card (union_subset g.sub (Subset.trans q.sub sdiff_subset))
    rw [card_union_of_disjoint (g.nextDisjoint q),s.sizeB] at hc
    have := g.futureCount s q
    have hnum : (U.erase x).card + ({a} : Finset V).card + m + 3 = 2*k := by
      rw [card_erase_of_mem g.start,card_singleton]
      omega
    exact g.solve s q hd hm hu (erase_subset x U) (singleton_subset_iff.mpr q.run.first)
      hnum g.nextB (.point a) (Or.inr (by omega)) g.link
  obtain ⟨D,hD,hc,v,_,r⟩ := q.run.prefixOf
    (by omega : 1 ≤ 2*k-(U.card+m+3)) (by omega)
  have := g.small
  have := s.degree _ g.firstB
  exact g.solve s q hd hm hu (Subset.refl U) hD (by omega) g.firstB r
    (Or.inl (by omega)) (fun _ hR => g.run s hR)

end Chain

theorem Sides.ready (s : Sides E A B d) (hk : 3 ≤ k) (hd : 2*k ≤ d+1) : Ready E A B k := by
  have hb := s.sizeB
  obtain ⟨U,x,y,q⟩ := longest E (card_pos.mp (by omega : 0 < B.card))
  by_cases hlong : 2*k ≤ U.card + 3
  · exact s.longCase hk hd q hlong
  obtain ⟨w,g⟩ := s.initial q
  let F := fun n => ∃ H m a b c, Chain E A B H d m a b c ∧
    H.card + m = n ∧ n+3 ≤ 2*k
  have hn : ∃ n, F n := ⟨U.card+1,U,1,x,w,y,g,rfl,by omega⟩
  have bound (n) (h : F n) : n ≤ 2*k := by
    obtain ⟨_,_,_,_,_,_,_,h'⟩ := h
    omega
  obtain ⟨n,⟨H,m,u,v,z,r,he,hs⟩,hmax⟩ := bestBelow F hn bound
  have hc := card_sdiff_add_card_eq_card r.sub
  obtain ⟨T,a,b,r'⟩ := longest E (card_pos.mp (by omega : 0 < (B \ H).card))
  apply r.finish s r' hk hd (by omega)
  by_contra! h
  have sz := card_union_of_disjoint (r.nextDisjoint r')
  have rise := r.extend s r'
  have := hmax _ ⟨H ∪ T,m+1,u,v,b,rise,rfl,by omega⟩
  omega

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {U J L M : Finset V} {d m n i j : ℕ} {w : V}

/-- Close the path through the center. Fewer than k vertices of its
neighbor set have been used. -/
theorem Ready.close (q : Ready E A B k) (sym : ∀ ⦃i j⦄, E i j → E j i)
    (hd : Disjoint A B) (hx : x ∉ A) (hy : x ∉ B) (he : ∀ a ∈ A, E x a) :
    ∃ U ⊆ B, ∃ J ⊆ A, U.card + J.card + 1 = 2*k ∧ J.card + 1 ≤ k ∧
      Circuit E (insert x (U ∪ J)) := by
  obtain ⟨U,hU,J,hJ,hc,hj,u,v,r,a,ha,b,hb,hab,eua,evb⟩ := q
  obtain ⟨ha,haJ⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hbJ⟩ := mem_sdiff.mp hb
  have haU := disjoint_left.mp (Disjoint.mono_right hU hd) ha
  have hbU := disjoint_left.mp (Disjoint.mono_right hU hd) hb
  have hsub := insert_subset ha (insert_subset hb hJ)
  have hnx : x ∉ U ∪ insert a (insert b J) :=
    fun hi => (mem_union.mp hi).elim (fun hh => hy (hU hh)) (fun hh => hx (hsub hh))
  have hnum : (insert a (insert b J)).card = J.card+2 := by
    rw [card_insert_of_notMem (by simp [hab,haJ]),card_insert_of_notMem hbJ]
  refine ⟨U,hU,insert a (insert b J),hsub,by omega,by omega,?_⟩
  rw [union_insert,union_insert] at hnx ⊢
  exact ⟨x,b,.cons hnx (he _ ha) (.cons (by simp [hab,haU,haJ]) (sym eua)
    (r.snoc (by simp [hbU,hbJ]) evb)),sym (he _ hb)⟩

end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

variable {d : ℕ}

def Adj (p : Paint V) (c : Bool) (i j : V) : Prop := i ≠ j ∧ p.E c i j
def Balanced (p : Paint V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ i ∈ S, ∀ e, (nbr (p.E e) i (S.erase i)).card = d

omit [DecidableEq V] in
theorem adjSym (p : Paint V) (c : Bool) ⦃i j : V⦄ (h : Adj p c i j) : Adj p c j i :=
  ⟨h.1.symm,p.sym _ h.2⟩

omit [DecidableEq V] in
theorem adjIrr (p : Paint V) (c : Bool) (i : V) : ¬ Adj p c i i := fun h => h.1 rfl

theorem adjNbr : nbr (Adj p c) x S = nbr (p.E c) x (S.erase x) := by
  ext i
  simp only [mem_nbr,mem_erase,Adj,ne_comm (a:=x)]
  tauto

theorem adjSides (p : Paint V) (c : Bool) (x : V) (S : Finset V) :
    nbr (Adj p c) x S ∪ nbr (Adj p (!c)) x S = S.erase x ∧
    Disjoint (nbr (Adj p c) x S) (nbr (Adj p (!c)) x S) := by
  rw [adjNbr,adjNbr,disjoint_left]
  constructor
  · ext i
    simp only [mem_union,mem_nbr,p.opp]
    tauto
  intro i hi hj
  exact (p.opp c _ _).mp (mem_nbr.mp hj).2 (mem_nbr.mp hi).2

namespace Balanced
variable (h : Balanced p S d) (hx : x ∈ S)
include h

theorem size (hy : y ∈ S) (c : Bool) : (nbr (Adj p c) y S).card = d := by
  rw [adjNbr,h _ hy c]

theorem equal (c : Bool) (hi : y ∈ nbr (Adj p (!c)) x S) :
    (nbr (Adj p c) y (nbr (Adj p c) x S)).card +
      (nbr (Adj p c) y (nbr (Adj p (!c)) x S)).card = d := by
  obtain ⟨hys,e⟩ := mem_nbr.mp hi
  have hn : ¬ Adj p c y x := fun e' => (p.opp _ _ _).mp e.2 (p.sym _ e'.2)
  obtain ⟨he,hd⟩ := adjSides p c x S
  rw [← outsideUnion hd,he,nbr_erase_no hn,h.size hys c]

include hx
theorem chooseColor (hd : 3 ≤ d) : ∃ e, ∃ i ∈ nbr (Adj p (!e)) x S,
    2 ≤ (nbr (Adj p e) i (nbr (Adj p (!e)) x S)).card := by
  let A := nbr (Adj p false) x S
  let B := nbr (Adj p true) x S
  have ca : A.card = d := h.size hx _
  have cb : B.card = d := h.size hx _
  by_cases h0 : ∃ i ∈ B, 2 ≤ (nbr (Adj p false) i B).card
  · exact ⟨false,h0⟩
  have enough (i) (hi : i ∈ B) : d ≤ (nbr (Adj p false) i A).card+1 := by
    have := h.equal false hi
    change (nbr (Adj p false) i A).card + (nbr (Adj p false) i B).card = d at this
    have : (nbr (Adj p false) i B).card < 2 :=
      Nat.lt_of_not_ge (fun hh => h0 ⟨i,hi,hh⟩)
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < B.card)
  have := enough _ hi
  have := enough _ hj
  have := union_lower (s:=nbr (Adj p false) i A) (t:=nbr (Adj p false) j A) (w:=A)
    nbr_sub nbr_sub
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nbr (Adj p false) i A ∩ nbr (Adj p false) j A).card)
  obtain ⟨hai,haj⟩ := mem_inter.mp ha
  have haA := nbr_sub hai
  have sub : nbr (Adj p true) a B ⊆ B \ {i,j} := by
    intro u hu
    obtain ⟨hu,eu⟩ := mem_nbr.mp hu
    refine mem_sdiff.mpr ⟨hu,?_⟩
    have hn := (p.opp false u a).mp (p.sym true eu.2)
    intro h'
    rcases mem_insert.mp h' with h'|h'
    · subst u; exact hn (mem_nbr.mp hai).2.2
    have he := mem_singleton.mp h'
    subst u; exact hn (mem_nbr.mp haj).2.2
  refine ⟨true,a,haA,?_⟩
  have eq : (nbr (Adj p true) a B).card + (nbr (Adj p true) a A).card = d :=
    h.equal true haA
  have hc := card_sdiff_add_card_eq_card (insert_subset hi (singleton_subset_iff.mpr hj))
  rw [card_pair hij] at hc
  have := card_le_card sub
  change 2 ≤ (nbr (Adj p true) a A).card
  omega

theorem sides (hd : 3 ≤ d) : ∃ e, Sides (Adj p e) (nbr (Adj p e) x S) (nbr (Adj p (!e)) x S) d := by
  obtain ⟨e,he⟩ := h.chooseColor hx hd
  refine ⟨e,adjSym p e,adjIrr p e,(adjSides p e x S).2,h.size hx _,h.size hx _,
    fun i hi => h.equal e hi,he,?_⟩
  intro a ha
  by_contra! hn
  have sub : insert x (nbr (Adj p (!e)) x S) ⊆ nbr (Adj p e) a S := by
    apply insert_subset (mem_nbr.mpr ⟨hx,adjSym p e (mem_nbr.mp ha).2⟩)
    exact fun i hi => mem_nbr.mpr ⟨nbr_sub hi,adjSym p e (hn i hi)⟩
  have hh := card_le_card sub
  have hnn : x ∉ nbr (Adj p (!e)) x S := fun hh => adjIrr p _ x (mem_nbr.mp hh).2
  rw [card_insert_of_notMem hnn,h.size hx _,h.size (nbr_sub ha) _] at hh
  omega

theorem found (hk : 3 ≤ k) (hd : 2*k ≤ d+1) (hl : d+1 = k+l) : Found p S k l := by
  obtain ⟨e,s⟩ := h.sides hx (by omega)
  let A := nbr (Adj p e) x S
  let B := nbr (Adj p (!e)) x S
  have hxa : x ∉ A := fun hh => adjIrr p _ _ (mem_nbr.mp hh).2
  have hxb : x ∉ B := fun hh => adjIrr p _ _ (mem_nbr.mp hh).2
  obtain ⟨U,hU,J,hJ,hc,hj,q⟩ := (s.ready hk hd).close s.sym s.sep hxa hxb
    (fun _ hi => (mem_nbr.mp hi).2)
  have hnu : x ∉ U := fun hi => hxb (hU hi)
  have hnj : x ∉ J := fun hi => hxa (hJ hi)
  have hsep := Disjoint.mono hU hJ s.sep.symm
  have hs := insert_subset hx (union_subset (Subset.trans hU nbr_sub) (Subset.trans hJ nbr_sub))
  refine ⟨e,_,hs,?_,q.weaken (fun _ _ _ _ he => he.2),x,mem_insert_self ..,?_⟩
  · rw [card_insert_of_notMem (by simp [hnu,hnj]),card_union_of_disjoint hsep,hc]
  have sub : A \ J ⊆ nbr (p.E e) x (S \ insert x (U ∪ J)) := by
    intro i hi
    obtain ⟨hi,hiJ⟩ := mem_sdiff.mp hi
    obtain ⟨hiS,he⟩ := mem_nbr.mp hi
    have hiU : i ∉ U := fun hm => disjoint_left.mp s.sep hi (hU hm)
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hiS,by simp [he.1.symm,hiU,hiJ]⟩,he.2⟩
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff_of_subset hJ,s.sizeA]
  omega

end Balanced
end Pendant

namespace Pendant
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {X Y A B P Q C S D T R H W K : Finset V} {x y u v a b t z : V} {k l : ℕ}
variable {p : Paint V} {c : Bool}

theorem Denied.absurd (h : Denied p S k l) : False := by
  have hk := h.length
  have hl := h.large
  have hn := h.size
  obtain ⟨c,C,hs,hc,q⟩ := even_cycle (S:=S) p (r:=k) (by omega) (by omega)
  have g : RingOn p c S C k := ⟨hs,hc,q⟩
  have hb : Balanced p S (k+l-1) := fun _ hz e => h.regular g hz e
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  exact h.bad (hb.found hx hk (by omega) (by omega))

theorem large_upper (p : Paint V) (hk : 3 ≤ k) (hl : k ≤ l) (hs : S.card + 1 = 2*k+2*l) :
    Found p S k l :=
  Classical.byContradiction (fun hn => Denied.absurd (⟨hk,hl,hs,hn⟩ : Denied p S k l))

end Pendant

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- In the one-extra-column case a single row of strictly larger degree
excludes the sole obstruction in the range with fewer rows than the degree. -/
theorem strictCycle (h : Disjoint X Y) (h2 : 2 ≤ X.card) (hk : X.card < l)
    (hy : Y.card < l+l) (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hx : x ∈ X) (hs : l < (nbr E x Y).card) :
    Jackson.Cover E X Y X := by
  by_cases h' : Y.card + 2 ≤ l+l
  · exact Jackson.cover h (Subset.refl X) h2 hk.le h' hd
  by_contra hn
  have same (y) (hyX : y ∈ X) : nbr E x Y = nbr E y Y := by
    by_contra hne
    have hle := Jackson.bad_pair h hk (by omega) hd hn hx hyX hne
    have := union_lower (s:=nbr E x Y) (t:=nbr E y Y) (w:=Y) nbr_sub nbr_sub
    have := hd _ hyX
    omega
  apply hn
  apply Jackson.identical h h2 hk.le hd
  rintro ⟨a,ha,b,hb,hne⟩
  exact hne ((same _ ha).symm.trans (same _ hb))

def Merged (E : V → V → Prop) (u v i j : V) : Prop :=
  E i j ∧ (i = u → E v j)

/-- Identify the two desired end rows, tracing only their common edges.
Cutting the covering cycle at that row yields the prescribed ends. -/
theorem splitRow (sym : ∀ ⦃a b⦄, E a b → E b a)
    (h : Disjoint X Y) (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hx : 3 ≤ X.card) (hl : X.card ≤ l) (hy : Y.card < l+l)
    (hd : ∀ a ∈ X, l ≤ (nbr E a Y).card)
    (hs : l < (nbr E u Y ∩ nbr E v Y).card) :
    ∃ T ⊆ Y, T.card+1 = X.card ∧ Arc E (X ∪ T) u v := by
  let W := X.erase v
  let M := Merged E u v
  have hw : W ⊆ X := erase_subset ..
  have hwu : u ∈ W := mem_erase.mpr ⟨huv,hu⟩
  have he : W.card = X.card - 1 := card_erase_of_mem hv
  have eq : nbr M u Y = nbr E u Y ∩ nbr E v Y := by
    ext i
    simp only [M,Merged,mem_nbr,mem_inter]
    tauto
  have deg (a) (ha : a ∈ W) : l ≤ (nbr M a Y).card := by
    by_cases h' : a = u
    · rw [h',eq]; exact hs.le
    have eq' : nbr M a Y = nbr E a Y := by
      ext z
      simp [M,Merged,h']
    rw [eq']
    exact hd _ (hw ha)
  obtain ⟨T,hT,hc,q⟩ := strictCycle (Disjoint.mono_left hw h) (by omega)
    (by omega : W.card < l) hy deg hwu (by rwa [eq])
  obtain ⟨f,r⟩ := q.orient
  have hu' := mem_union_left T hwu
  obtain ⟨a,ha,hfa⟩ := r.prev hu'
  have e₁ : E u (f u) := by
    rcases r.edge _ hu' with ⟨_,_,e⟩|⟨_,he',_⟩
    · exact e.1
    exact (disjoint_left.mp h hu he').elim
  have e₂ : E a v := by
    have h' := r.edge _ ha
    rw [hfa] at h'
    rcases h' with ⟨_,he',_⟩|⟨_,_,e⟩
    · exact (disjoint_left.mp h hu he').elim
    exact sym (e.2 rfl)
  have hsize : 1 < (W ∪ T).card :=
    lt_of_lt_of_le (by omega : 1 < W.card) (card_le_card subset_union_left)
  have rr := r.skip hsize ha
  rw [hfa] at rr
  have tail := rr.weaken (F:=E) (fun _ _ _ _ e => e.elim
    (fun e => e.2.2.1) (fun e => sym e.2.2.1))
  have path := Arc.cons (notMem_erase u _) e₁ tail
  rw [insert_erase hu'] at path
  have nv : v ∉ W ∪ T := by
    intro hm
    exact disjoint_left.mp h hv (hT ((mem_union.mp hm).resolve_left (notMem_erase v X)))
  have full := path.snoc nv e₂
  rw [← insert_union,show insert v W = X from insert_erase hv] at full
  exact ⟨T,hT,by omega,full⟩

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- A path with the two leaf quotas at its ends. The third inequality
accounts for the possibility of common neighbors. -/
def Linked (p : Paint V) (S : Finset V) (n m k : ℕ) : Prop :=
  ∃ c U x y, U ⊆ S ∧ U.card+1 = 2*k ∧ Arc (p.E c) U x y ∧
    n ≤ (nbr (p.E c) x (S \ U)).card ∧ m ≤ (nbr (p.E c) y (S \ U)).card ∧
    n+m ≤ (nbr (p.E c) x (S \ U) ∪ nbr (p.E c) y (S \ U)).card

theorem Linked.reverse (h : Linked p S n m k) : Linked p S m n k := by
  obtain ⟨c,U,x,y,hu,hk,q,hx,hy,hn⟩ := h
  exact ⟨c,U,y,x,hu,hk,q.flip (p.sym c),hy,hx,by rw [union_comm,Nat.add_comm]; exact hn⟩

theorem remUnion (hx : X ⊆ C) (ht : T ⊆ Z) (h : Disjoint C Z) :
    (C \ X) ∪ (Z \ T) ⊆ (C ∪ Z) \ (X ∪ T) := by
  intro i hi
  simp only [mem_sdiff,mem_union] at hi ⊢
  rcases hi with ⟨hi,hn⟩|⟨hi,hn⟩
  · exact ⟨Or.inl hi,not_or.mpr ⟨hn,fun he => disjoint_left.mp h hi (ht he)⟩⟩
  exact ⟨Or.inr hi,not_or.mpr ⟨fun he => disjoint_right.mp h hi (hx he),hn⟩⟩

theorem separateLeaves (hu : U ⊆ S) (hc : U.card+1 = 2*k) (q : Arc (p.E c) U x y)
    (ha : A ⊆ S \ U) (hb : B ⊆ S \ U) (hab : Disjoint A B)
    (hx : n ≤ (nbr (p.E c) x A).card) (hy : m ≤ (nbr (p.E c) y B).card) :
    Linked p S n m k := by
  have l := nbr_mono (E:=p.E c) (a:=x) ha
  have r := nbr_mono (E:=p.E c) (a:=y) hb
  refine ⟨c,U,x,y,hu,hc,q,hx.trans (card_le_card l),hy.trans (card_le_card r),?_⟩
  have g := card_le_card (union_subset_union l r)
  rw [card_union_of_disjoint (Disjoint.mono nbr_sub nbr_sub hab)] at g
  exact (Nat.add_le_add hx hy).trans g

/-- We use color c for the initial cycle. The exterior has size
k+n+m−2+d, with d the excess of n+m over k+1 when positive. -/
structure Frame (p : Paint V) (c : Bool) (C Z : Finset V) (n m k d : ℕ) : Prop where
  km : 3 ≤ k
  mm : 2 ≤ m
  nm : m ≤ n
  excess : n+m ≤ k+d+1
  sep : Disjoint C Z
  cycle : C.card = 2*k
  outside : Z.card+2 = k+n+m+d
  avoid : ¬ Linked p (C ∪ Z) n m k

def high (p : Paint V) (c : Bool) (Z : Finset V) (n m : ℕ) (x : V) : Prop :=
  n+m ≤ (nbr (p.E c) x Z).card+1

def low (p : Paint V) (c : Bool) (Z : Finset V) (m : ℕ) (x : V) : Prop :=
  (nbr (p.E c) x Z).card < m

def spare (p : Paint V) (c : Bool) (Z : Finset V) (m : ℕ) (x : V) : Prop :=
  (nbr (p.E c) x Z).card+2 ≤ m

omit [DecidableEq V] in
theorem spare.low (hs : spare p c Z m x) : low p c Z m x := by
  unfold spare at hs
  unfold Star.low
  omega

theorem Frame.notHigh (h : Frame p c C Z n m k d) (hx : low p c Z m x) :
    ¬ high p c Z n m x := by
  have := h.mm
  have := h.nm
  unfold low at hx
  unfold high
  omega

theorem Frame.many (h : Frame p c C Z n m k d) (hx : spare p c Z m x) :
    k+n+d ≤ (nbr (p.E (!c)) x Z).card := by
  have := h.outside
  have := p.split c x Z
  unfold spare at hx
  omega

theorem Frame.commonLow (h : Frame p c C Z n m k d)
    (hx : low p c Z m x) (hy : low p c Z m y) :
    k ≤ (nbr (p.E (!c)) x Z ∩ nbr (p.E (!c)) y Z).card := by
  have := h.outside
  have := h.nm
  have := p.split c x Z
  have := p.split c y Z
  have := union_lower (s:=nbr (p.E (!c)) x Z) (t:=nbr (p.E (!c)) y Z) (w:=Z)
    nbr_sub nbr_sub
  unfold low at hx hy
  omega

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

theorem pairCount (p : Paint V) (c : Bool) (x y : V) (Z : Finset V) :
    (nbr (p.E (!c)) x Z ∪ nbr (p.E (!c)) y Z).card +
    (nbr (p.E c) x Z ∩ nbr (p.E c) y Z).card = Z.card := by
  have he : nbr (p.E (!c)) x Z ∪ nbr (p.E (!c)) y Z =
      Z \ (nbr (p.E c) x Z ∩ nbr (p.E c) y Z) := by
    ext i
    simp only [mem_union,mem_inter,mem_sdiff,mem_nbr,p.opp]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (Subset.trans inter_subset_left nbr_sub)

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem bluePath (hX : X ⊆ C) (hxc : X.card = k)
    (hd : ∀ i ∈ X, ¬ high p c Z n m i)
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v)
    (hs : spare p c Z m u) (hl : low p c Z m v) :
    ∃ T ⊆ Z, T.card+1 = k ∧ Arc (p.E (!c)) (X ∪ T) u v := by
  have hk := h.km
  have hz := h.outside
  have hn := h.nm
  have hd' := h.excess
  rw [← hxc]
  apply splitRow (l:=k+d) (p.sym (!c)) (Disjoint.mono_left hX h.sep)
    hu hv hne (by omega) (by omega) (by omega)
  · intro a ha
    have := hd _ ha
    unfold high at this
    have := p.split c a Z
    omega
  have := h.many hs
  have := p.split c v Z
  have := union_lower (s:=nbr (p.E (!c)) u Z) (t:=nbr (p.E (!c)) v Z) (w:=Z)
    nbr_sub nbr_sub
  unfold low at hl
  omega

/-- The two row endpoints of a blue alternating path would have enough
leaves unless their shared missing columns pay for every extra contact. -/
theorem pair (hX : X ⊆ C) (hxc : X.card = k)
    (hd : ∀ i ∈ X, ¬ high p c Z n m i)
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v)
    (hs : spare p c Z m u) (hl : low p c Z m v) :
    (nbr (p.E (!c)) u (C \ X) ∪ nbr (p.E (!c)) v (C \ X)).card+d ≤
      (nbr (p.E c) u Z ∩ nbr (p.E c) v Z).card := by
  obtain ⟨T,hT,hc,q⟩ := h.bluePath hX hxc hd hu hv hne hs hl
  have hz := h.outside
  have hn := h.nm
  have hse := h.sep
  have sub := remUnion hX hT hse
  have jobs (i) (hi : low p c Z m i) :
      n ≤ (nbr (p.E (!c)) i ((C ∪ Z) \ (X ∪ T))).card := by
    apply le_trans _ (card_le_card (nbr_mono (Subset.trans subset_union_right sub)))
    have := p.split c i Z
    have := nbr_parts (E:=p.E (!c)) (a:=i) hT
    have := nbr_bound (E:=p.E (!c)) (a:=i) (s:=T)
    unfold low at hi
    omega
  have ht := union_subset_union hX hT
  have cs : (X ∪ T).card + 1 = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono hX hT hse)]
    omega
  by_contra! too
  apply h.avoid
  refine ⟨!c,X ∪ T,u,v,ht,cs,q,jobs u hs.low,hn.trans (jobs v hl),?_⟩
  apply le_trans _ (card_le_card (union_subset_union
    (nbr_mono (E:=p.E (!c)) (a:=u) sub) (nbr_mono (a:=v) sub)))
  have left : nbr (p.E (!c)) u (C \ X) ∪ nbr (p.E (!c)) v (C \ X) ⊆ C :=
    union_subset (Subset.trans nbr_sub sdiff_subset) (Subset.trans nbr_sub sdiff_subset)
  have right : nbr (p.E (!c)) u (Z \ T) ∪ nbr (p.E (!c)) v (Z \ T) ⊆ Z :=
    union_subset (Subset.trans nbr_sub sdiff_subset) (Subset.trans nbr_sub sdiff_subset)
  rw [nbr_union,nbr_union,union_union_union_comm,
    card_union_of_disjoint (Disjoint.mono left right hse)]
  have := pairCount p c u v (Z \ T)
  have := card_sdiff_add_card_eq_card hT
  have := card_le_card (inter_subset_inter (nbr_mono (E:=p.E c) (a:=u) (show Z \ T ⊆ Z from sdiff_subset))
    (nbr_mono (E:=p.E c) (a:=v) (show Z \ T ⊆ Z from sdiff_subset)))
  omega

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- Cut the cycle at x and y, omitting the successor of x. -/
theorem splitAt (r : Tour E C f) (hx : x ∈ C) (hy : y ∈ C)
    (hne : x ≠ y) (hf : f x ≠ y) :
    ∃ A B : Finset V, C.erase (f x) = A ∪ B ∧ Disjoint A B ∧
      Arc E A (f (f x)) y ∧ Arc (fun a b => f a = b ∧ E a b) B (f y) x := by
  obtain ⟨L,B,b,he,hd,q,⟨hb,_⟩,q'⟩ := (r.run x hx).cut hy hne.symm
  subst b
  obtain ⟨A,a,heA,ha,⟨he',_⟩,qA⟩ := q.uncons hf
  subst a L
  obtain ⟨hn,hd'⟩ := disjoint_insert_left.mp hd
  refine ⟨A,B,?_,hd',qA.weaken (fun _ _ _ _ e => e.2),q'⟩
  rw [he,insert_union,erase_insert (by simp [ha,hn])]

theorem chord (r : Tour E C f) (sym : ∀ ⦃a b⦄, E a b → E b a)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (hf : f x ≠ y)
    (e : E (f (f x)) (f y)) : Arc E (C.erase (f x)) x y := by
  obtain ⟨A,B,he,hd,q,q'⟩ := splitAt r hx hy hne hf
  rw [he,union_comm]
  exact ((q'.weaken (F:=E) (fun _ _ _ _ e => e.2)).flip sym).glue q hd.symm (sym e)

/-- Replace the chord with a two-edge detour through an exterior vertex. -/
theorem detour (r : Tour E C f) (sym : ∀ ⦃a b⦄, E a b → E b a)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (hf : f x ≠ y) (hg : f y ≠ x)
    (hz : z ∉ C) (e : E (f (f x)) z) (e' : E (f (f y)) z) :
    Arc E (insert z ((C.erase (f x)).erase (f y))) x y := by
  obtain ⟨A,L,he,hd,q,q'⟩ := splitAt r hx hy hne hf
  obtain ⟨B,b,heB,hb,⟨hb',_⟩,qB⟩ := q'.uncons hg
  subst b L
  obtain ⟨hn,hd'⟩ := disjoint_insert_right.mp hd
  have eq : (C.erase (f x)).erase (f y) = A ∪ B := by
    rw [he,union_insert,erase_insert (by simp [hn,hb])]
  have nz : z ∉ A ∪ B := fun h' =>
    hz (mem_of_mem_erase (mem_of_mem_erase (eq.symm ▸ h')))
  rw [mem_union,not_or] at nz
  rw [eq,union_comm,← insert_union]
  have path := (qB.weaken (F:=E) (fun _ _ _ _ e => e.2)).flip sym
  exact (path.snoc nz.2 e').glue q (disjoint_insert_left.mpr ⟨nz.1,hd'.symm⟩) (sym e)

/-- Read the same tour backwards, with inverse successor on C. -/
theorem revArc (q : Arc E U x y)
    (step : ∀ i ∈ U, ∀ j ∈ U, E i j → F j i) : Arc F U y x := by
  induction q with
  | point => exact .point _
  | @cons a b c s ha e t ih =>
    have sub := subset_insert a s
    exact (ih (fun i hi j hj => step i (sub hi) j (sub hj))).snoc ha
      (step _ (mem_insert_self ..) _ (sub t.first) e)

theorem oppositeTour (r : Tour E C f) (sym : ∀ ⦃a b⦄, E a b → E b a)
    (x : V) :
    ∃ g, Tour E C g ∧ (∀ i ∈ C, f (g i) = i) ∧ (∀ i ∈ C, g (f i) = i) := by
  classical
  let g (i : V) : V := if h : i ∈ C then Classical.choose (r.prev h) else x
  have hg (i) (hi : i ∈ C) : g i ∈ C ∧ f (g i) = i := by
    simp only [g,dif_pos hi]
    exact Classical.choose_spec (r.prev hi)
  have hf (i) (hi : i ∈ C) : g (f i) = i :=
    r.inj (hg _ (r.step hi)).1 hi (hg _ (r.step hi)).2
  refine ⟨g,⟨?_,?_⟩,fun i hi => (hg _ hi).2,hf⟩
  · intro i hi
    have e := r.edge _ (hg i hi).1
    rw [(hg i hi).2] at e
    exact sym e
  intro i hi
  have q := r.run _ (hg i hi).1
  rw [(hg i hi).2] at q
  apply revArc q
  rintro a ha b _ ⟨he,hab⟩
  subst b
  exact ⟨hf _ ha,sym hab⟩

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

/-- The path omits neighbors a,b of its ends, and uses only the columns
in T. A common omitted neighbor is enough when T is empty. -/
theorem redEnds (hx : high p c Z n m x) (ht : T ⊆ Z) (hc : T.card ≤ 1)
    (hy : m+T.card ≤ (nbr (p.E c) y Z).card+1)
    (hu : U ⊆ C ∪ T) (hk : U.card+1 = 2*k) (q : Arc (p.E c) U x y)
    (ha : a ∈ C) (hb : b ∈ C) (hna : a ∉ U) (hnb : b ∉ U)
    (ea : p.E c x a) (eb : p.E c y b) (hab : a = b → T.card = 0) :
    False := by
  let R := fun i => nbr (p.E c) i ((C ∪ Z) \ U)
  have sub : Z \ T ⊆ (C ∪ Z) \ U := by
    intro i hi
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hj,fun hm =>
      hn ((mem_union.mp (hu hm)).resolve_left (disjoint_right.mp h.sep hj))⟩
  have hax : a ∈ R x := mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ ha,hna⟩,ea⟩
  have hby : b ∈ R y := mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hb,hnb⟩,eb⟩
  have add (i j) (hi : i ∈ C) (hj : i ∈ R j) :
      (nbr (p.E c) j Z).card+1 ≤ (R j).card + T.card := by
    have b₁ := card_le_card (insert_subset hj (nbr_mono sub))
    rw [card_insert_of_notMem (fun hh =>
      disjoint_left.mp h.sep hi (sdiff_subset (nbr_sub hh)))] at b₁
    have b₂ := nbr_remainder (E:=p.E c) (a:=j) ht (le_refl _)
    omega
  have h₁ := add _ _ ha hax
  have h₂ := add _ _ hb hby
  have hm := h.mm
  unfold high at hx
  apply h.avoid
  refine ⟨c,U,x,y,Subset.trans hu (union_subset_union (Subset.refl _) ht),hk,q,?_,?_,?_⟩
  · change n ≤ (R x).card
    omega
  · change m ≤ (R y).card
    omega
  change n+m ≤ (R x ∪ R y).card
  by_cases he : a = b
  · have := hab he
    have := card_le_card (show R x ⊆ R x ∪ R y from subset_union_left)
    omega
  have b₁ := card_le_card (insert_subset (mem_union_left (R y) hax)
    (insert_subset (mem_union_right (R x) hby)
      (Subset.trans (nbr_mono sub) (show R x ⊆ R x ∪ R y from subset_union_left))))
  have d₁ : a ∉ nbr (p.E c) x (Z \ T) :=
    fun hh => disjoint_left.mp h.sep ha (sdiff_subset (nbr_sub hh))
  have d₂ : b ∉ nbr (p.E c) x (Z \ T) :=
    fun hh => disjoint_left.mp h.sep hb (sdiff_subset (nbr_sub hh))
  rw [card_insert_of_notMem (by simp [he,d₁]),card_insert_of_notMem d₂] at b₁
  have := nbr_remainder (E:=p.E c) (a:=x) ht (le_refl _)
  omega

theorem oneOmitted (hx : high p c Z n m x) (ha : a ∈ C)
    (ea : p.E c x a) (q : Arc (p.E c) (C.erase a) x y) :
    low p c Z m y ∧ (p.E c y a → spare p c Z m y) := by
  have hc : (C.erase a).card+1 = 2*k := by
    rw [card_erase_add_one ha,h.cycle]
  have sub : C.erase a ⊆ C ∪ (∅ : Finset V) := Subset.trans (erase_subset ..) subset_union_left
  constructor
  · by_contra hf
    unfold low at hf
    -- The second end has all its leaves in the exterior in this case.
    have full : Z ⊆ (C ∪ Z) \ C.erase a :=
      fun _ hz => mem_sdiff.mpr ⟨mem_union_right _ hz,
        fun hm => disjoint_right.mp h.sep hz (mem_of_mem_erase hm)⟩
    have hne : a ∉ nbr (p.E c) x Z := fun hw => disjoint_left.mp h.sep ha (nbr_sub hw)
    have hax := mem_nbr.mpr (show a ∈ (C ∪ Z) \ C.erase a ∧ p.E c x a from
      ⟨mem_sdiff.mpr ⟨mem_union_left _ ha,notMem_erase a C⟩,ea⟩)
    have bound := card_le_card (insert_subset hax (nbr_mono full))
    rw [card_insert_of_notMem hne] at bound
    unfold high at hx
    have hn := hx.trans bound
    apply h.avoid
    refine ⟨c,C.erase a,x,y,Subset.trans (erase_subset ..) subset_union_left,hc,q,
      (Nat.le_add_right ..).trans hn,(le_of_not_gt hf).trans (card_le_card (nbr_mono full)),?_⟩
    exact hn.trans (card_le_card subset_union_left)
  intro eb
  by_contra hf
  unfold spare at hf
  exact h.redEnds hx (T:=∅) (empty_subset _) (by simp) (by simp; omega) sub hc q
    ha ha (notMem_erase a C) (notMem_erase a C) ea eb (by simp)

theorem special (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : high p c Z n m x) :
    spare p c Z m (f (f x)) := by
  have := h.km
  have := h.cycle
  exact (h.oneOmitted hi (q.step hx) (q.edge _ hx)
    ((q.skip (by omega) hx).flip (p.sym c))).2 (p.sym c (q.edge _ (q.step hx)))

theorem noChord (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : high p c Z n m x)
    (hy : y ∈ C) (hn : ¬ low p c Z m y) (hne : x ≠ y) (hf : f x ≠ y) :
    p.E (!c) (f (f x)) (f y) := by
  rw [p.opp]
  intro e
  exact hn (h.oneOmitted hi (q.step hx) (q.edge _ hx)
    (chord q (p.sym c) hx hy hne hf e)).1

theorem noCommon (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : high p c Z n m x)
    (hy : y ∈ C) (hn : ¬ low p c Z m y) (hne : x ≠ y) (hf : f x ≠ y) (hg : f y ≠ x) :
    Disjoint (nbr (p.E c) (f (f x)) Z) (nbr (p.E c) (f (f y)) Z) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨hzZ,e⟩ := mem_nbr.mp hz
  have hnz := disjoint_right.mp h.sep hzZ
  have path := detour q (p.sym c) hx hy hne hf hg hnz e (mem_nbr.mp hz').2
  have ne := fun h' => hne (q.inj hx hy h')
  have mem := mem_erase.mpr ⟨Ne.symm ne,q.step hy⟩
  have c₁ := card_erase_add_one (q.step hx)
  have c₂ := card_erase_add_one mem
  have sub : (C.erase (f x)).erase (f y) ⊆ C := Subset.trans (erase_subset ..) (erase_subset ..)
  have hc : (insert z ((C.erase (f x)).erase (f y))).card+1 = 2*k := by
    have := h.cycle
    rw [card_insert_of_notMem (fun hm => hnz (sub hm))]
    omega
  have ss := insert_subset (mem_union_right C (mem_singleton_self z))
    (Subset.trans sub subset_union_left)
  unfold low at hn
  apply h.redEnds hi (singleton_subset_iff.mpr hzZ) (by simp) (by simp; omega) ss hc path
    (q.step hx) (q.step hy) _ _ (q.edge _ hx) (q.edge _ hy) (fun e => (ne e).elim)
  · simp [ne_of_mem_of_not_mem (q.step hx) hnz]
  · simp [ne_of_mem_of_not_mem (q.step hy) hnz]

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

open scoped Classical in
noncomputable def tops (p : Paint V) (c : Bool) (C Z : Finset V) (n m : ℕ) : Finset V :=
  C.filter (high p c Z n m)

omit [DecidableEq V] in
@[simp] theorem mem_tops : x ∈ tops p c C Z n m ↔ x ∈ C ∧ high p c Z n m x := by
  classical
  simp [tops]

omit [DecidableEq V] in
theorem top_sub : tops p c C Z n m ⊆ C := fun _ h => (mem_tops.mp h).1

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem charge (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v)
    (hs : spare p c Z m u) (hl : low p c Z m v)
    (hd : D ⊆ C) (hdu : u ∉ D) (hdv : v ∉ D)
    (hk : (tops p c C Z n m ∪ D).card ≤ k)
    (hb : ∀ i ∈ D, p.E (!c) u i ∨ p.E (!c) v i) :
    D.card+d ≤ (nbr (p.E c) u Z ∩ nbr (p.E c) v Z).card := by
  let H := tops p c C Z n m
  have us : u ∈ C \ (H ∪ D) := mem_sdiff.mpr ⟨hu,fun he =>
    h.notHigh hs.low (mem_tops.mp ((mem_union.mp he).resolve_right hdu)).2⟩
  have vs : v ∈ C \ (H ∪ D) := mem_sdiff.mpr ⟨hv,fun he =>
    h.notHigh hl (mem_tops.mp ((mem_union.mp he).resolve_right hdv)).2⟩
  have enough : k ≤ (C \ (H ∪ D)).card := by
    rw [card_sdiff_of_subset (union_subset top_sub hd),h.cycle]
    omega
  obtain ⟨X,hpair,hX,hc⟩ := exists_subsuperset_card_eq
    (insert_subset us (singleton_subset_iff.mpr vs)) (card_le_two.trans
      (by have := h.km; omega : 2 ≤ k)) enough
  have ht : ∀ i ∈ X, ¬ high p c Z n m i := by
    intro i hi h'
    obtain ⟨hc,hh⟩ := mem_sdiff.mp (hX hi)
    exact hh (mem_union_left _ (mem_tops.mpr ⟨hc,h'⟩))
  have bound := h.pair (Subset.trans hX sdiff_subset) hc ht
    (hpair (mem_insert_self ..)) (hpair (by simp)) hne hs hl
  apply le_trans _ bound
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  have hi' : i ∈ C \ X := mem_sdiff.mpr ⟨hd hi,fun he =>
    (mem_sdiff.mp (hX he)).2 (mem_union_right _ hi)⟩
  rcases hb _ hi with e|e
  · exact mem_union_left _ (mem_nbr.mpr ⟨hi',e⟩)
  exact mem_union_right _ (mem_nbr.mpr ⟨hi',e⟩)

theorem allowance (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v)
    (hs : spare p c Z m u) (hl : low p c Z m v)
    (hd : D ⊆ C) (hdu : u ∉ D) (hdv : v ∉ D)
    (hk : (tops p c C Z n m ∪ D).card ≤ k)
    (hb : ∀ i ∈ D, p.E (!c) u i ∨ p.E (!c) v i) :
    D.card+n+1 ≤ k ∧ D.card+d+2 ≤ m := by
  have he := h.charge hu hv hne hs hl hd hdu hdv hk hb
  have ha := he.trans (card_le_card inter_subset_left)
  have := h.excess
  unfold spare at hs
  omega

/-- If a second substantial row is not next to the first, it propagates
two steps forward. The only possible exception is when half the rows
are high and the intervening row cannot be omitted. -/
theorem propagate (q : Tour (p.E c) C f) (hx : x ∈ C) (hi : high p c Z n m x)
    (hy : y ∈ C) (hn : ¬ low p c Z m y) (hne : x ≠ y) (hf : f x ≠ y) (hg : f y ≠ x)
    (hc : (insert (f y) (tops p c C Z n m)).card ≤ k) :
    ¬ low p c Z m (f (f y)) := by
  intro hl
  have ne : f (f x) ≠ f (f y) :=
    fun he => hne (q.inj hx hy (q.inj (q.step hx) (q.step hy) he))
  have km := h.km
  have sz := h.cycle
  have ne' : f (f x) ∉ ({f y} : Finset V) := fun h' =>
    hf (q.inj (q.step hx) hy (mem_singleton.mp h'))
  have ne'' : f (f y) ∉ ({f y} : Finset V) := fun h' =>
    q.fixedFree (by omega) (q.step hy) (mem_singleton.mp h')
  have bound := h.charge (q.step (q.step hx)) (q.step (q.step hy)) ne
    (h.special q hx hi) hl (singleton_subset_iff.mpr (q.step hy)) ne' ne''
    (by rw [union_comm,singleton_union]; exact hc)
    (fun i he => Or.inl (by rw [mem_singleton.mp he]; exact h.noChord q hx hi hy hn hne hf))
  rw [disjoint_iff_inter_eq_empty.mp (h.noCommon q hx hi hy hn hne hf hg),
      card_empty,card_singleton] at bound
  omega

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem topSeparate (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    f (f x) ∉ tops p c C Z n m := by
  obtain ⟨hc,hi⟩ := mem_tops.mp hx
  exact fun hw => h.notHigh (h.special q hc hi).low (mem_tops.mp hw).2

/-- At least as many nonhigh as high rows. Equality forces the two-step
successors of the high rows to be all remaining rows. -/
theorem halfBound (q : Tour (p.E c) C f) :
    (tops p c C Z n m).card ≤ k ∧
    ((tops p c C Z n m).card = k → ∀ i ∈ C, i ∉ tops p c C Z n m →
      ∃ j ∈ tops p c C Z n m, f (f j) = i) := by
  let H := tops p c C Z n m
  let F := fun i => f (f i)
  have sub : H.image F ⊆ C \ H := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨q.step (q.step (top_sub hj)),h.topSeparate q hj⟩
  have count : (H.image F).card = H.card :=
    card_image_of_injOn (fun _ hi _ hj he =>
      q.inj (top_sub hi) (top_sub hj) (q.inj (q.step (top_sub hi)) (q.step (top_sub hj)) he))
  have size : (C \ H).card + H.card = 2*k :=
    (card_sdiff_add_card_eq_card top_sub).trans h.cycle
  have le := card_le_card sub
  change H.card ≤ k ∧ (H.card = k → ∀ i ∈ C, i ∉ H → ∃ j ∈ H, F j = i)
  refine ⟨by omega,?_⟩
  intro he i hi hn
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact mem_image.mp (show i ∈ H.image F by rw [eq]; exact mem_sdiff.mpr ⟨hi,hn⟩)

/-- Two nonadjacent high rows force the successor of the second
to be nonhigh and the half bound to be sharp. -/
theorem isolated (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ tops p c C Z n m) (hne : x ≠ y) (hf : f x ≠ y) (hg : f y ≠ x) :
    (tops p c C Z n m).card = k ∧ f y ∉ tops p c C Z n m := by
  obtain ⟨hxC,hi⟩ := mem_tops.mp hx
  obtain ⟨hyC,hj⟩ := mem_tops.mp hy
  have le := (h.halfBound q).1
  have bound : k < (insert (f y) (tops p c C Z n m)).card := by
    by_contra! h'
    exact h.propagate q hxC hi hyC (fun hl => h.notHigh hl hj) hne hf hg h'
      (h.special q hyC hj).low
  have := card_insert_le (f y) (tops p c C Z n m)
  refine ⟨by omega,fun hm => ?_⟩
  rw [insert_eq_of_mem hm] at bound
  omega

theorem adjacent (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ tops p c C Z n m) (hne : x ≠ y) :
    f x = y ∨ f y = x := by
  by_contra! hh
  obtain ⟨eq,hn⟩ := h.isolated q hx hy hne hh.1 hh.2
  have hyC := top_sub hy
  obtain ⟨j,hj,hf⟩ := (h.halfBound q).2 eq _ (q.step hyC) hn
  have hjC := top_sub hj
  have he := q.inj (q.step hjC) hyC hf
  have ne : x ≠ j := fun h' => hh.1 (by rwa [h'])
  have neq : f x ≠ j := by
    intro e
    apply h.topSeparate q hx
    rwa [e,he]
  exact (h.isolated q hx hj ne neq (he.trans_ne hne.symm)).2 (he.symm ▸ hy)

/-- There are at most two high rows. -/
theorem fewTops (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    (tops p c C Z n m).card ≤ 2 := by
  have hxC := top_sub hx
  obtain ⟨a,ha,he⟩ := q.prev hxC
  by_cases hb : a ∈ tops p c C Z n m
  · have sub : tops p c C Z n m ⊆ {x,a} := by
      intro y hy
      by_cases hn : x = y
      · exact mem_insert.mpr (Or.inl hn.symm)
      rcases h.adjacent q hx hy hn with h'|h'
      · exact (h.topSeparate q hb (by rwa [he,h'])).elim
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        (q.inj (top_sub hy) ha (h'.trans he.symm))))
    exact (card_le_card sub).trans card_le_two
  have sub : tops p c C Z n m ⊆ {x,f x} := by
    intro y hy
    by_cases hn : x = y
    · exact mem_insert.mpr (Or.inl hn.symm)
    rcases h.adjacent q hx hy hn with h'|h'
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h'.symm))
    have e := q.inj (top_sub hy) ha (h'.trans he.symm)
    exact (hb (e ▸ hy)).elim
  exact (card_le_card sub).trans card_le_two

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

theorem orbitTwo (q : Tour E C f) (hs : A ⊆ C) (ha : A.Nonempty)
    (hc : ∀ y ∈ A, f (f y) ∈ A) :
    C ⊆ A ∪ A.image f := by
  obtain ⟨x,hx⟩ := ha
  apply q.closed (hs hx) (mem_union_left _ hx)
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact mem_union_right _ (mem_image_of_mem f h)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_union_left _ (hc _ hj)

theorem notFour (q : Tour E C f) (hc : 4 < C.card) (hx : x ∈ C) :
    f (f (f (f x))) ≠ x := by
  intro he
  have sub : C ⊆ insert x {f x, f (f x), f (f (f x))} := by
    apply q.closed hx (mem_insert_self ..)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [he]
  exact (Nat.not_le_of_gt hc) ((card_le_card sub).trans
    ((card_insert_le ..).trans (Nat.succ_le_succ card_le_three)))

open scoped Classical in
noncomputable def others (p : Paint V) (c : Bool) (C Z : Finset V) (m : ℕ) (x : V) :
    Finset V := C.filter (fun y => x ≠ y ∧ ¬ low p c Z m y)

@[simp] theorem mem_others :
    y ∈ others p c C Z m x ↔ y ∈ C ∧ x ≠ y ∧ ¬ low p c Z m y := by
  classical
  simp [others]

theorem others_sub : others p c C Z m x ⊆ C := fun _ h => (mem_others.mp h).1

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem backward (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ C) (he : f (f y) = x) : spare p c Z m y := by
  subst x
  have := h.km
  have := h.cycle
  have hs := (mem_tops.mp hx).2
  exact (h.oneOmitted hs (q.step hy) (p.sym c (q.edge _ (q.step hy)))
    (q.skip (by omega) hy)).2 (q.edge _ hy)

theorem advance (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ others p c C Z m x) (hf : f x ≠ y) (hg : f y ≠ x) :
    f (f y) ∈ others p c C Z m x := by
  obtain ⟨hyC,hne,hn⟩ := mem_others.mp hy
  have hc := card_insert_le (f y) (tops p c C Z n m)
  have := h.fewTops q hx
  have := h.km
  exact mem_others.mpr ⟨q.step (q.step hyC),
    fun he => hn (h.backward q hx hyC he.symm).low,
    h.propagate q (top_sub hx) (mem_tops.mp hx).2 hyC hn hne hf hg (by omega)⟩

/-- Repeatedly advancing a nonadjacent row must reach the predecessor
of x. Otherwise the two-step closure and its image would miss x. -/
theorem reach (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ others p c C Z m x) (hf : f x ≠ y) (hg : f y ≠ x) :
    ∃ i ∈ others p c C Z m x, f (f i) ∈ others p c C Z m x ∧ f (f (f i)) = x := by
  let D := (others p c C Z m x).filter (fun i => f x ≠ i ∧ f i ≠ x)
  have hd : D ⊆ C := Subset.trans (filter_subset ..) others_sub
  have hne : D.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hf,hg⟩⟩
  by_contra hfail
  have st (i) (hi : i ∈ D) : f (f i) ∈ D := by
    obtain ⟨hi',ha,hb⟩ := mem_filter.mp hi
    have hj := h.advance q hx hi' ha hb
    refine mem_filter.mpr ⟨hj,?_,fun he => hfail ⟨i,hi',hj,he⟩⟩
    intro he
    exact hb (q.inj (q.step (hd hi)) (top_sub hx) he.symm)
  rcases mem_union.mp (orbitTwo q hd hne st (top_sub hx)) with hh|hh
  · exact (mem_others.mp (mem_filter.mp hh).1).2.1 rfl
  obtain ⟨i,hi,he⟩ := mem_image.mp hh
  exact (mem_filter.mp hi).2.2 he

/-- A nonadjacent substantial row would force at least k substantial
rows other than x, by propagation in both orientations. -/
theorem largeOrbit (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ others p c C Z m x) (hf : f x ≠ y) (hg : f y ≠ x) :
    k ≤ (others p c C Z m x).card := by
  let D := others p c C Z m x
  obtain ⟨g,r,fg,gf⟩ := oppositeTour q (p.sym c) x
  have hxC := top_sub hx
  have hyC := others_sub hy
  have hn : g x ≠ y := fun e => hg (by rw [← e,fg _ hxC])
  have hn' : g y ≠ x := fun e => hf (by rw [← e,fg _ hyC])
  obtain ⟨i,hi,h₂,h₃⟩ := h.reach r hx hy hn hn'
  have hiC := others_sub hi
  have h₁ : f x = g (g i) := by rw [← h₃,fg _ (r.step (r.step hiC))]
  have h₄ : f (f (f x)) = i := by rw [h₁,fg _ (r.step hiC),fg _ hiC]
  have step (j) (hj : j ∈ D) : f (f j) ∈ D := by
    by_cases e : f x = j
    · rw [← e,h₄]; exact hi
    by_cases e' : f j = x
    · rw [e',h₁]; exact h₂
    exact h.advance q hx hj e e'
  have hc := card_le_card (orbitTwo q (show D ⊆ C from others_sub)
    (show D.Nonempty from ⟨y,hy⟩) step)
  have := card_union_le D (D.image f)
  have := card_image_le (s:=D) (f:=f)
  have := h.cycle
  change k ≤ D.card
  omega

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

theorem eraseBudget (S : Finset V) (x : V) : S.card ≤ (S.erase x).card + 1 := by
  by_cases h : x ∈ S
  · rw [card_erase_add_one h]
  rw [erase_eq_of_notMem h]
  omega

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem twoSpecial (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    ∃ v ∈ C, spare p c Z m v ∧ f (f x) ≠ v := by
  have hxC := top_sub hx
  obtain ⟨a,ha,eq⟩ := q.prev hxC
  obtain ⟨v,hv,eq'⟩ := q.prev ha
  have he : f (f v) = x := by rw [eq',eq]
  refine ⟨v,hv,h.backward q hx hv he,?_⟩
  have := h.cycle
  have := h.km
  intro e
  exact notFour q (by omega) hxC (by rw [e,he])

/-- Too many nonlow rows would give too many distinct blue chords at
the first special vertex. -/
theorem smallOrbit (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    (others p c C Z m x).card < k := by
  let D := others p c C Z m x
  have hD : D ⊆ C := others_sub
  let R := (D.erase (f x)).image f
  have er : R.card = (D.erase (f x)).card :=
    card_image_of_injOn (fun _ ha _ hb => q.inj
      (hD (mem_of_mem_erase ha)) (hD (mem_of_mem_erase hb)))
  have hR : R ⊆ C := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact q.step (hD (mem_of_mem_erase ha))
  have hxC := top_sub hx
  have h₁ := q.step hxC
  have h₂ := q.step h₁
  have hm := h.special q hxC (mem_tops.mp hx).2
  obtain ⟨v,hv,hs,ne⟩ := h.twoSpecial q hx
  have nu : f (f x) ∉ R := by
    intro he
    obtain ⟨a,ha,ea⟩ := mem_image.mp he
    exact (mem_erase.mp ha).1 (q.inj (hD (mem_of_mem_erase ha)) h₁ ea)
  have edges (i) (hi : i ∈ R) : p.E (!c) (f (f x)) i := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨haC,hne,hl⟩ := mem_others.mp (mem_of_mem_erase ha)
    exact h.noChord q hxC (mem_tops.mp hx).2 haC hl hne (mem_erase.mp ha).1.symm
  change D.card < k
  by_contra! hd
  have km := h.km
  have n2 := h.mm.trans h.nm
  have := eraseBudget D (f x)
  have := eraseBudget R v
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show k-2 ≤ (R.erase v).card by omega)
  have ts := Subset.trans hT (erase_subset ..)
  have top := h.fewTops q hx
  have hsize := card_union_le (tops p c C Z n m) T
  have bad := (h.allowance h₂ hv ne hm hs.low (Subset.trans ts hR)
    (fun e => nu (ts e)) (fun e => (mem_erase.mp (hT e)).1 rfl) (by omega)
    (fun i hi => Or.inl (edges _ (ts hi)))).1
  omega

theorem localize (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ C) (hne : x ≠ y) (hf : f x ≠ y) (hg : f y ≠ x) :
    low p c Z m y := by
  by_contra hn
  exact Nat.not_le_of_gt (h.smallOrbit q hx)
    (h.largeOrbit q hx (mem_others.mpr ⟨hy,hne,hn⟩) hf hg)

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

open scoped Classical in
noncomputable def rows (p : Paint V) (c : Bool) (C Z : Finset V) (m : ℕ) : Finset V :=
  C.filter (low p c Z m)

omit [DecidableEq V] in
@[simp] theorem mem_rows : y ∈ rows p c C Z m ↔ y ∈ C ∧ low p c Z m y := by
  classical
  simp [rows]

omit [DecidableEq V] in
theorem row_sub : rows p c C Z m ⊆ C := fun _ h => (mem_rows.mp h).1

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem quota (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    n+1 ≤ k := by
  have hc := top_sub hx
  have h₂ := q.step (q.step hc)
  obtain ⟨v,hv,hs,ne⟩ := h.twoSpecial q hx
  have ht := h.fewTops q hx
  have hk := h.km
  have h' := (h.allowance h₂ hv ne (h.special q hc (mem_tops.mp hx).2)
    hs.low (empty_subset _) (notMem_empty _) (notMem_empty _) (by simp; omega)
    (by simp)).1
  simpa using h'

theorem extraQuota (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hy : y ∈ others p c C Z m x) (he : f y = x) : n+2 ≤ k := by
  have hxC := top_sub hx
  have hi := (mem_tops.mp hx).2
  obtain ⟨hyC,ne,hn⟩ := mem_others.mp hy
  obtain ⟨v,hv,hs,hne⟩ := h.twoSpecial q hx
  have hu := h.special q hxC hi
  have nu : f (f x) ∉ ({x} : Finset V) := fun h' =>
    h.notHigh hu.low (by rwa [mem_singleton.mp h'])
  have nv : v ∉ ({x} : Finset V) := fun h' =>
    h.notHigh hs.low (by rwa [mem_singleton.mp h'])
  have hk := h.km
  have hc := h.cycle
  have hf : f x ≠ y := fun e => q.twoSteps (by omega) hxC (by rw [e,he])
  have e := h.noChord q hxC hi hyC hn ne hf
  rw [he] at e
  have ht := h.fewTops q hx
  have h' := (h.allowance (q.step (q.step hxC)) hv hne hu hs.low
    (singleton_subset_iff.mpr hxC) nu nv
    (by rw [union_comm,singleton_union,insert_eq_of_mem hx]; omega)
    (by intro i h'; exact Or.inl (by rw [mem_singleton.mp h']; exact e))).1
  rw [card_singleton] at h'
  omega

theorem supply (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    2*m+1 ≤ (rows p c C Z m).card ∧ k+m ≤ (rows p c C Z m).card+1 := by
  let B := rows p c C Z m
  let D := others p c C Z m x
  have km := h.quota q hx
  have mn := h.nm
  have len := h.cycle
  change 2*m+1 ≤ B.card ∧ k+m ≤ B.card+1
  have free (i) (hi : i ∈ C \ B) (ne : x ≠ i) : i ∈ D := by
    obtain ⟨hC,hn⟩ := mem_sdiff.mp hi
    exact mem_others.mpr ⟨hC,ne,fun hl => hn (mem_rows.mpr ⟨hC,hl⟩)⟩
  have cnt : (C \ B).card+B.card = C.card := card_sdiff_add_card_eq_card row_sub
  by_cases hd : D.Nonempty
  · obtain ⟨y,hy⟩ := hd
    have adj (i) (hi : i ∈ D) : f x = i ∨ f i = x := by
      by_contra! hh
      obtain ⟨hiC,ne,hn⟩ := mem_others.mp hi
      exact hn (h.localize q hx hiC ne hh.1 hh.2)
    have inc : n+2 ≤ k := by
      rcases adj _ hy with e|e
      · obtain ⟨g,r,fg,gf⟩ := oppositeTour q (p.sym c) x
        exact h.extraQuota r hx hy (by rw [← e,gf _ (top_sub hx)])
      exact h.extraQuota q hx hy e
    obtain ⟨a,ha,e⟩ := q.prev (top_sub hx)
    have sub : C \ B ⊆ {x,f x,a} := by
      intro i hi
      simp only [mem_insert,mem_singleton]
      by_cases ne : x = i
      · exact Or.inl ne.symm
      rcases adj _ (free _ hi ne) with he|he
      · exact Or.inr (Or.inl he.symm)
      exact Or.inr (Or.inr (q.inj (mem_sdiff.mp hi).1 ha (he.trans e.symm)))
    have := (card_le_card sub).trans card_le_three
    omega
  have sub : C \ B ⊆ {x} := by
    intro i hi
    by_contra hn
    exact hd ⟨i,free _ hi (fun he => hn (mem_singleton.mpr he.symm))⟩
  have := card_le_card sub
  rw [card_singleton] at this
  omega

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- A proper segment starting at x with at least three vertices ends at
a row other than x and either immediate neighbor. -/
theorem middleEnd (q : Tour E C f) (hx : x ∈ C) (hk : 3 ≤ k) (hc : k < C.card) :
    ∃ U ⊆ C, U.card = k ∧ ∃ y, Arc E U x y ∧ x ≠ y ∧ f x ≠ y ∧ f y ≠ x := by
  obtain ⟨a,ha,he⟩ := q.prev hx
  have r := q.run a ha
  rw [he] at r
  obtain ⟨U,hu,hsize,y,hy,s⟩ := r.prefixOf (show 1 ≤ k by omega) hc.le
  have ne : x ≠ y := by
    intro e
    subst y
    have := s.card_one
    omega
  refine ⟨U,hu,hsize,y,s.weaken (fun _ _ _ _ e => e.2),ne,?_,?_⟩
  · obtain ⟨T,b,hT,hn,⟨hb,_⟩,t⟩ := s.uncons ne
    intro eq
    rw [← hb,eq] at t
    have := t.card_one
    rw [hT,card_insert_of_notMem hn] at hsize
    omega
  intro e
  have closed : C ⊆ U := by
    apply q.closed hx s.first
    intro i hi
    by_cases hn : i = y
    · rw [hn,e]; exact s.first
    obtain ⟨L,R,j,he,_,_,⟨hj,_⟩,t⟩ := s.cut hi hn
    rw [he,hj]
    exact mem_union_right _ t.first
  have := card_le_card closed
  omega

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

theorem endLeaves (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m)
    (hu : U ⊆ C) (hc : U.card = k) (hy : y ∈ U) (hl : low p c Z m y)
    (hv : v ∈ C) (hs : spare p c Z m v) (hn : v ≠ y) :
    m ≤ (nbr (p.E c) y (C \ U)).card := by
  let D := nbr (p.E (!c)) y (C \ U)
  have len : (C \ U).card = k := by rw [card_sdiff_of_subset hu,h.cycle,hc]; omega
  have eq := p.split c y (C \ U)
  have hm := h.mm
  have nm := h.nm
  have hk := h.quota q hx
  by_contra! bad
  change (nbr (p.E c) y (C \ U)).card + D.card = (C \ U).card at eq
  have := eraseBudget D v
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show k-n ≤ (D.erase v).card by omega)
  have sub : A ⊆ D := Subset.trans hA (erase_subset ..)
  have sc : A ⊆ C := Subset.trans sub (Subset.trans nbr_sub sdiff_subset)
  have f₁ := h.fewTops q hx
  have f₂ := card_union_le (tops p c C Z n m) A
  have bv : v ∉ A := fun e => (mem_erase.mp (hA e)).1 rfl
  have by' : y ∉ A := fun e => (mem_sdiff.mp (nbr_sub (sub e))).2 hy
  have cost := h.allowance hv (hu hy) hn hs hl sc bv by' (by omega)
    (fun i hi => Or.inr (mem_nbr.mp (sub hi)).2)
  omega

theorem insideRun (q : Tour (p.E c) C f) (hx : x ∈ tops p c C Z n m) :
    ∃ U ⊆ C, U.card = k ∧ ∃ y, Arc (p.E c) U x y ∧ m ≤ (nbr (p.E c) y (C \ U)).card := by
  have hc := h.cycle
  have hk := h.km
  obtain ⟨U,hU,hu,y,r,ne,hf,hg⟩ := middleEnd q (top_sub hx) hk (by omega)
  have hl := h.localize q hx (hU r.last) ne hf hg
  refine ⟨U,hU,hu,y,r,?_⟩
  obtain ⟨v,hv,hs,hne⟩ := h.twoSpecial q hx
  have hxC := top_sub hx
  by_cases e : v = y
  · exact h.endLeaves q hx hU hu r.last hl (q.step (q.step hxC))
      (h.special q hxC (mem_tops.mp hx).2) (by rwa [← e])
  exact h.endLeaves q hx hU hu r.last hl hv hs e

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- Append all of a clique to an initial point. -/
theorem cliqueRun (hx : x ∉ X)
    (e : ∀ i ∈ X, E x i) (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → E i j) :
    ∃ y, Arc E (insert x X) x y ∧ (X.Nonempty → y ∈ X) := by
  induction X using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simpa using (Arc.point (E:=E) x),by simp⟩
  | @insert a X ha ih =>
    have sub := subset_insert a X
    obtain ⟨y,q,hy⟩ := ih ha
      (fun i hi => h _ (mem_insert_self ..) _ (sub hi) (ne_of_mem_of_not_mem hi ha).symm)
      (fun i hi j hj => h _ (sub hi) _ (sub hj))
    exact ⟨y,.cons hx (e _ (mem_insert_self ..)) q,fun _ => q.last⟩

theorem anyOrder (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    Arc (fun _ _ => True) X a b := by
  have hb' := mem_erase.mpr ⟨ne.symm,hb⟩
  obtain ⟨y,q,_⟩ := cliqueRun (E:=fun _ _ => True)
    (notMem_erase b (X.erase a)) (by simp) (by simp)
  rw [insert_erase hb'] at q
  have r := Arc.cons (notMem_erase a X) (show True from trivial) (q.flip (by simp))
  rwa [insert_erase ha] at r

/-- Fill every gap of a prescribed order with a different common neighbor. -/
theorem weave (sym : ∀ ⦃a b⦄, E a b → E b a) (q : Arc (fun _ _ => True) X a b)
    (hsep : Disjoint X Y)
    (hc : ∀ i ∈ X, ∀ j ∈ X, X.card ≤ (nbr E i Y ∩ nbr E j Y).card+1) :
    ∃ T ⊆ Y, T.card+1 = X.card ∧ Arc E (X ∪ T) a b := by
  induction q with
  | point x => exact ⟨∅,empty_subset _,by simp,by simpa using (Arc.point (E:=E) x)⟩
  | @cons x y z S hx _ q ih =>
    have sub := subset_insert x S
    have hs := Disjoint.mono_left sub hsep
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨T,ht,he,p⟩ := ih hs (fun i hi j hj => by
      have := hc _ (sub hi) _ (sub hj)
      omega)
    have hsize := hc x (mem_insert_self ..) y (sub q.first)
    obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (nbr E x Y ∩ nbr E y Y).card by omega)
    obtain ⟨⟨hY,ex⟩,_,ey⟩ := (show (i ∈ Y ∧ E x i) ∧ (i ∈ Y ∧ E y i) by
      simpa only [mem_nbr,mem_inter] using hi)
    have hn : i ∉ S ∪ T := fun hw =>
      hni ((mem_union.mp hw).resolve_left (disjoint_right.mp hs hY))
    have hxY := disjoint_left.mp hsep (mem_insert_self x S)
    have nx : x ∉ insert i (S ∪ T) := by
      rw [mem_insert,mem_union]
      exact not_or.mpr ⟨(ne_of_mem_of_not_mem hY hxY).symm,not_or.mpr ⟨hx,fun h => hxY (ht h)⟩⟩
    refine ⟨insert i T,insert_subset hY ht,?_,?_⟩
    · rw [card_insert_of_notMem hx,card_insert_of_notMem hni,he]
    rw [insert_union,union_insert]
    exact .cons nx ex (.cons hn (sym ey) p)

theorem wovenEnds (sym : ∀ ⦃i j⦄, E i j → E j i)
    (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) (hsep : Disjoint X Y)
    (hc : ∀ i ∈ X, ∀ j ∈ X, X.card+1 ≤ (nbr E i Y ∩ nbr E j Y).card)
    (hz : z ∈ Y) (hw : w ∈ Y) (hzw : z ≠ w) (ez : E z w) (ew : E w a) :
    ∃ T ⊆ Y, T.card = X.card+1 ∧ Arc E (X ∪ T) z b := by
  let P : Finset V := {z,w}
  have hp : P ⊆ Y := insert_subset hz (singleton_subset_iff.mpr hw)
  have prem (i) (hi : i ∈ X) (j) (hj : j ∈ X) :
      X.card ≤ (nbr E i (Y \ P) ∩ nbr E j (Y \ P)).card+1 := by
    have e : nbr E i (Y \ P) ∩ nbr E j (Y \ P) = (nbr E i Y ∩ nbr E j Y) \ P := by
      ext a
      simp only [mem_inter,mem_sdiff,mem_nbr]
      tauto
    rw [e]
    have cnt := hc i hi j hj
    have hv : (nbr E i Y ∩ nbr E j Y) ⊆ ((nbr E i Y ∩ nbr E j Y) \ P) ∪ P := by
      intro a ha
      by_cases h : a ∈ P
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have := (card_le_card hv).trans (card_union_le ..)
    have hp2 : P.card ≤ 2 := card_le_two
    omega
  obtain ⟨T,hT,ht,q⟩ := weave sym (anyOrder ha hb hne)
    (Disjoint.mono_right sdiff_subset hsep) prem
  have no (i) (hi : i ∈ P) : i ∉ X ∪ T := by
    intro h
    exact (mem_sdiff.mp (hT ((mem_union.mp h).resolve_left
      (disjoint_right.mp hsep (hp hi))))).2 hi
  have nw := no w (by simp [P])
  have nz := no z (by simp [P])
  have nz' : z ∉ insert w (X ∪ T) := by simp [hzw,nz]
  have ht' : T ⊆ Y := Subset.trans hT sdiff_subset
  refine ⟨insert z (insert w T),insert_subset hz (insert_subset hw ht'),?_,?_⟩
  · have hwT : w ∉ T := fun h => nw (mem_union_right _ h)
    have hzT : z ∉ T := fun h => nz (mem_union_right _ h)
    rw [card_insert_of_notMem (by simp [hzw,hzT]),card_insert_of_notMem hwT,ht]
  rw [union_insert,union_insert]
  exact .cons nz' ez (.cons nw ew q)

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

/-- The mixed blue path starts with two consecutive exterior vertices
and ends at a spare row. Reserve the m small-star leaves first. -/
theorem mixed (hB : B ⊆ C) (hc : k+m ≤ B.card+1) (hb : ∀ i ∈ B, low p c Z m i)
    (ha : a ∈ B) (hv : v ∈ B) (hne : a ≠ v) (hs : spare p c Z m v)
    (hz : z ∈ Z) (hw : w ∈ Z) (hzw : z ≠ w) (ew : p.E (!c) w a)
    (hg : m+2 ≤ (nbr (p.E (!c)) z B).card) : p.E c z w := by
  by_contra hred
  have ez := (p.opp c z w).mpr hred
  let P : Finset V := {a,v}
  let Y := nbr (p.E (!c)) z B
  have plenty : m ≤ (Y \ P).card := by
    have sub : Y ⊆ (Y \ P) ∪ P := by
      intro i hi
      by_cases he : i ∈ P
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    have : P.card ≤ 2 := card_le_two
    change m+2 ≤ Y.card at hg
    omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq plenty
  have hDB : D ⊆ B := Subset.trans hD (Subset.trans sdiff_subset nbr_sub)
  have ps : P ⊆ B \ D := by
    intro i hi
    have sub : P ⊆ B := insert_subset ha (singleton_subset_iff.mpr hv)
    exact mem_sdiff.mpr ⟨sub hi,fun hh => (mem_sdiff.mp (hD hh)).2 hi⟩
  have km := h.km
  obtain ⟨X,hP,hX,hx⟩ := exists_subsuperset_card_eq ps
    (card_le_two.trans (by omega : 2 ≤ k-1))
    (by rw [card_sdiff_of_subset hDB]; omega)
  have hXB : X ⊆ B := Subset.trans hX sdiff_subset
  have hXC := Subset.trans hXB hB
  have quota (i) (hi : i ∈ X) (j) (hj : j ∈ X) :
      X.card+1 ≤ (nbr (p.E (!c)) i Z ∩ nbr (p.E (!c)) j Z).card :=
    le_trans (by omega) (h.commonLow (hb i (hXB hi)) (hb j (hXB hj)))
  obtain ⟨T,hT,ht,q⟩ := wovenEnds (p.sym (!c)) (hP (mem_insert_self ..)) (hP (by simp [P]))
    hne (Disjoint.mono_left hXC h.sep) quota hz hw hzw ez ew
  have sub := remUnion hXC hT h.sep
  have size : (X ∪ T).card+1 = 2*k := by
    rw [card_union_of_disjoint (Disjoint.mono hXC hT h.sep)]
    omega
  apply h.avoid
  apply separateLeaves (union_subset_union hXC hT) size (q.flip (p.sym (!c)))
    (Subset.trans subset_union_right sub) (Subset.trans subset_union_left sub)
    (Disjoint.mono sdiff_subset sdiff_subset h.sep.symm)
  · have := nbr_remainder hT (h.many hs)
    omega
  have incl : D ⊆ nbr (p.E (!c)) z (C \ X) := by
    intro i hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hB (hDB hi),fun h' => (mem_sdiff.mp (hX h')).2 hi⟩,
      (mem_nbr.mp (mem_sdiff.mp (hD hi)).1).2⟩
  exact hd.ge.trans (card_le_card incl)

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

omit [DecidableEq V] in
theorem countBoth (sym : ∀ ⦃a b⦄, E a b → E b a) (X Y : Finset V) :
    ∑ i ∈ X, (nbr E i Y).card = ∑ j ∈ Y, (nbr E j X).card := by
  classical
  have expand (i : V) (A : Finset V) :
      (nbr E i A).card = ∑ j ∈ A, if E i j then 1 else 0 := by
    rw [← sum_filter]
    exact card_eq_sum_ones _
  simp only [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [show E j i ↔ E i j from ⟨fun e => sym e,fun e => sym e⟩]

/-- Count red edges from a large family of low rows into the columns
which do not have m+2 blue contacts. -/
theorem countBad (p : Paint V) (c : Bool) (hB : 2*m+1 ≤ B.card)
    (hu : ∀ i ∈ B, low p c Z m i) (ht : T ⊆ Z)
    (hd : ∀ z ∈ T, (nbr (p.E (!c)) z B).card < m+2) :
    T.card ≤ 2*m-2 := by
  by_cases hm : m = 0
  · obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < B.card)
    have := hu i hi
    unfold low at this
    omega
  have h₁ (i) (hi : i ∈ B) : (nbr (p.E c) i T).card ≤ m-1 := by
    have := hu i hi
    unfold low at this
    exact (card_le_card (nbr_mono ht)).trans (by omega)
  have h₂ (z) (hz : z ∈ T) : B.card-(m+1) ≤ (nbr (p.E c) z B).card := by
    have := hd _ hz
    have := p.split c z B
    omega
  have le : T.card*(B.card-(m+1)) ≤ B.card*(m-1) := by
    calc
      _ = ∑ _ ∈ T, (B.card-(m+1)) := by simp
      _ ≤ ∑ i ∈ T, (nbr (p.E c) i B).card := sum_le_sum h₂
      _ = ∑ j ∈ B, (nbr (p.E c) j T).card := countBoth (p.sym c) T B
      _ ≤ ∑ _ ∈ B, (m-1) := sum_le_sum h₁
      _ = _ := by simp
  by_contra! hbad
  have cap := (Nat.mul_le_mul_right _ (show 2*m-1 ≤ T.card by omega)).trans le
  have lo := Nat.mul_le_mul_right m hB
  simp only [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,
    Nat.one_mul,Nat.mul_comm m B.card] at cap lo
  have bm : B.card ≤ B.card*m := by simpa using Nat.mul_le_mul_left B.card (by omega : 1 ≤ m)
  have mm : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ m)
  omega

theorem Frame.goodSet (h : Frame p c C Z n m k d) (hB : 2*m+1 ≤ B.card)
    (hu : ∀ i ∈ B, low p c Z m i) :
    ∃ G ⊆ Z, k ≤ G.card ∧ ∀ z ∈ G, m+2 ≤ (nbr (p.E (!c)) z B).card := by
  let G := Z.filter (fun z => m+2 ≤ (nbr (p.E (!c)) z B).card)
  have hg : G ⊆ Z := filter_subset ..
  refine ⟨G,hg,?_,fun _ hz => (mem_filter.mp hz).2⟩
  have h' := countBad p c hB hu (show Z \ G ⊆ Z from sdiff_subset) (by
    intro z hz
    obtain ⟨hzZ,hn⟩ := mem_sdiff.mp hz
    exact Nat.lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hzZ,he⟩)))
  have := card_sdiff_add_card_eq_card hg
  have := h.outside
  have := h.mm
  have := h.nm
  omega

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

namespace Frame
variable (h : Frame p c C Z n m k d)
include h

/-- A blue edge from a good column to any other column contacting a row
would complete the mixed path. -/
theorem redWall (hB : B ⊆ C) (hb : ∀ i ∈ B, low p c Z m i)
    (hs : 2*m+1 ≤ B.card) (hc : k+m ≤ B.card+1)
    (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (su : spare p c Z m u) (sv : spare p c Z m v) :
    ∃ G L : Finset V, G ⊆ L ∧ L ⊆ Z ∧ k ≤ G.card ∧ k+n+d ≤ L.card ∧
      ∀ z ∈ G, ∀ w ∈ L, z ≠ w → p.E c z w := by
  classical
  let L := Z.filter (fun w => ∃ a ∈ B, p.E (!c) w a)
  obtain ⟨G,hG,hk,eg⟩ := h.goodSet hs hb
  have hL : nbr (p.E (!c)) u Z ⊆ L := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_nbr.mp hz
    exact mem_filter.mpr ⟨hz,u,hu,p.sym (!c) e⟩
  have sub : G ⊆ L := by
    intro z hz
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < m+2) (eg _ hz))
    exact mem_filter.mpr ⟨hG hz,a,mem_nbr.mp ha⟩
  refine ⟨G,L,sub,filter_subset ..,hk,(h.many su).trans (card_le_card hL),?_⟩
  intro z hz w hw ne
  obtain ⟨hw,a,ha,e⟩ := mem_filter.mp hw
  by_cases h' : a = u
  · subst a
    exact h.mixed hB hc hb hu hv hne sv (hG hz) hw ne e (eg z hz)
  exact h.mixed hB hc hb ha hu h' su (hG hz) hw ne e (eg z hz)

/-- A high row reaches a long red run of good columns. We stop at an
endpoint that still has the whole larger leaf quota outside the run. -/
theorem exteriorRun (hx : high p c Z n m x)
    (hg : G ⊆ L) (hl : L ⊆ Z) (hk : k ≤ G.card) (hc : k+n+d ≤ L.card)
    (he : ∀ z ∈ G, ∀ w ∈ L, z ≠ w → p.E c z w) :
    ∃ T ⊆ Z, T.card+1 = k ∧ ∃ w z, p.E c x w ∧ Arc (p.E c) T w z ∧
      n ≤ (nbr (p.E c) z (Z \ T)).card := by
  have km := h.km
  have hm := h.mm
  have hn := h.nm
  have h₀ := union_lower (show nbr (p.E c) x Z ⊆ Z from nbr_sub) hl
  have hz := h.outside
  unfold high at hx
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr (p.E c) x Z ∩ L).card from by omega)
  obtain ⟨hwZ,hwL⟩ := mem_inter.mp hw
  have hwG : k-2 ≤ (G.erase w).card := by
    by_cases h' : w ∈ G
    · rw [card_erase_of_mem h']; omega
    rw [erase_eq_of_notMem h']; omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq hwG
  have dg : D ⊆ G := Subset.trans hD (erase_subset ..)
  have nw : w ∉ D := fun e => (mem_erase.mp (hD e)).1 rfl
  obtain ⟨z,q,hz'⟩ := cliqueRun nw
    (fun i hi => p.sym c (he i (dg hi) w hwL (mem_erase.mp (hD hi)).1))
    (fun i hi j hj => he i (dg hi) j (hg (dg hj)))
  have nz := hz' (card_pos.mp (by omega))
  have sub : insert w D ⊆ L := insert_subset hwL (Subset.trans dg hg)
  have ht : (insert w D).card+1 = k := by
    rw [card_insert_of_notMem nw]
    omega
  refine ⟨insert w D,Subset.trans sub hl,ht,w,z,(mem_nbr.mp hwZ).2,q,?_⟩
  have rem : L \ (insert w D) ⊆ nbr (p.E c) z (Z \ (insert w D)) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨hl hi,hn⟩,
      he _ (dg nz) _ hi (ne_of_mem_of_not_mem q.last hn)⟩
  have := card_sdiff_add_card_eq_card sub
  exact le_trans (by omega) (card_le_card rem)

end Frame

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- The mixed path forces the red run in the exterior. Join it to half
of the original cycle, with the two leaf sets in disjoint parts. -/
theorem Frame.impossible (h : Frame p c C Z n m k d) (q : Tour (p.E c) C f)
    (hx : x ∈ tops p c C Z n m) : False := by
  have hxC := top_sub hx
  have hi := (mem_tops.mp hx).2
  have hu := h.special q hxC hi
  obtain ⟨v,hv,hs,hne⟩ := h.twoSpecial q hx
  obtain ⟨cnt,cap⟩ := h.supply q hx
  obtain ⟨G,L,hg,hl,hk,hc,edges⟩ := h.redWall row_sub
    (fun i hi => (mem_rows.mp hi).2) cnt cap
    (mem_rows.mpr ⟨q.step (q.step hxC),hu.low⟩) (mem_rows.mpr ⟨hv,hs.low⟩) hne hu hs
  obtain ⟨T,hT,ht,w,z,e,r⟩ := h.exteriorRun hi hg hl hk hc edges
  obtain ⟨U,hU,hU',y,s,bound⟩ := h.insideRun q hx
  have sep := Disjoint.mono hU hT h.sep
  have path := (r.1.flip (p.sym c)).glue s sep.symm (p.sym c e)
  rw [union_comm] at path
  have size : (U ∪ T).card+1 = 2*k := by
    rw [card_union_of_disjoint sep]; omega
  have sub := remUnion hU hT h.sep
  exact h.avoid (separateLeaves (union_subset_union hU hT) size path
    (Subset.trans subset_union_right sub) (Subset.trans subset_union_left sub)
    (Disjoint.mono sdiff_subset sdiff_subset h.sep.symm) r.2 bound)

end Pendant.Star

namespace Pendant.Star
open Finset

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l : ℕ}

/-- The size conjectured for the tree is exactly the size forcing the
cycle of length 2k with n+m−1 leaves concentrated at one vertex. -/
theorem sortedUpper (p : Paint V) (hk : 3 ≤ k) (hm : 2 ≤ m) (hn : m ≤ n)
    (sz : S.card = max (2*n+2*m+2*k-3) (n+m+3*k-2)) :
    Linked p S n m k := by
  have hh : Found p S k (n+m-1) := by
    by_cases h : n+m-1 < k
    · exact upper_bound p hk (by omega) h (by omega)
    exact large_upper p hk (by omega) (by omega)
  obtain ⟨c,C,hC,hc,q,x,hx,hi⟩ := hh
  obtain ⟨f,r⟩ := q.orient
  by_contra hf
  let d := n+m-(k+1)
  have h : Frame p c C (S \ C) n m k d := by
    have := card_sdiff_add_card_eq_card hC
    refine ⟨hk,hm,hn,?_,sdiff_disjoint.symm,hc,?_,?_⟩
    · unfold d; omega
    · unfold d; omega
    rwa [union_sdiff_of_subset hC]
  exact h.impossible r (mem_tops.mpr ⟨hx,by unfold high; omega⟩)

theorem upper (p : Paint V) (hn : 2 ≤ n) (hm : 2 ≤ m) (hl : 2 ≤ l)
    (sz : S.card = max (2*n+2*m+2*l-1) (n+m+3*l+1)) :
    Linked p S n m (l+1) := by
  rcases Nat.le_total m n with le|le
  · exact sortedUpper p (by omega) hm le (by omega)
  exact (sortedUpper p (k:=l+1) (S:=S) (by omega) hn le (by omega)).reverse

end Pendant.Star

namespace Pendant
open Finset

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
    {a b : V} {k l N : ℕ}

/-- Give the vertices along a simple path their consecutive labels. -/
theorem Arc.label (q : Arc E S a b) :
    ∃ v : ℕ → V, v 0 = a ∧
      (∀ i, i+1 = S.card → v i = b) ∧
      (∀ i < S.card, v i ∈ S) ∧
      (∀ i < S.card, ∀ j < S.card, v i = v j → i = j) ∧
      (∀ i, i+1 < S.card → E (v i) (v (i+1))) := by
  induction q with
  | point x =>
    refine ⟨fun _ => x,rfl,fun _ _ => rfl,fun _ _ => mem_singleton_self _,?_,?_⟩
    · simp only [card_singleton]; omega
    · simp only [card_singleton]; omega
  | @cons x y z t hx e p ih =>
    obtain ⟨v,hv,hl,hm,hi,he⟩ := ih
    let w : ℕ → V := fun n => Nat.casesOn n x v
    have hw : w 0 = x := rfl
    have hp := card_pos.mpr (show t.Nonempty from ⟨y,p.first⟩)
    rw [card_insert_of_notMem hx]
    refine ⟨w,hw,?_,?_,?_,?_⟩
    · rintro (_|i) h
      · omega
      exact hl i (by omega)
    · rintro (_|i) h
      · exact mem_insert_self ..
      exact mem_insert_of_mem (hm i (by omega))
    · rintro (_|i) h (_|j) h' heq
      · rfl
      · change x = v j at heq
        exact (hx (heq.symm ▸ hm j (by omega) : x ∈ t)).elim
      · change v i = x at heq
        exact (hx (heq ▸ hm i (by omega) : x ∈ t)).elim
      exact congrArg Nat.succ (hi i (by omega) j (by omega) heq)
    · rintro (_|i) h
      · change E x (v 0)
        rwa [hv]
      exact he i (by omega)

end Pendant

namespace Pendant.Star
open Finset SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l N : ℕ}

/-- Allocate distinct leaves. Use neighbors available only at the first
end before drawing on the intersection. -/
theorem allocate (ha : n ≤ A.card) (hb : m ≤ B.card) (hc : n+m ≤ (A ∪ B).card) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card = n ∧ Y.card = m ∧ Disjoint X Y := by
  by_cases h : n ≤ (A \ B).card
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq h
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hb
    exact ⟨X,Subset.trans hX sdiff_subset,Y,hY,hx,hy,Disjoint.mono hX hY sdiff_disjoint⟩
  obtain ⟨X,h₀,hX,hx⟩ := exists_subsuperset_card_eq (show A \ B ⊆ A from sdiff_subset)
    (by omega : (A \ B).card ≤ n) ha
  have sub : A ∪ B ⊆ X ∪ (B \ X) := by
    intro i hi
    by_cases h' : i ∈ X
    · exact mem_union_left _ h'
    apply mem_union_right
    refine mem_sdiff.mpr ⟨?_,h'⟩
    by_contra hn
    exact h' (h₀ (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_right hn,hn⟩))
  have hsize := (card_le_card sub).trans (card_union_le ..)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show m ≤ (B \ X).card by omega)
  exact ⟨X,hX,Y,Subset.trans hY sdiff_subset,hx,hy,Disjoint.mono_right hY sdiff_disjoint.symm⟩

abbrev TreeV (n m l : ℕ) := Fin (2*l+1) ⊕ (Fin n ⊕ Fin m)

def required (n m l : ℕ) (u v : TreeV n m l) : Prop :=
  match u, v with
  | .inl i, .inl j => (pathGraph (2*l+1)).Adj i j
  | .inl i, .inr (.inl _) => i = 0
  | .inl i, .inr (.inr _) => i = Fin.last (2*l)
  | _, _ => False

theorem treeAdj {i j : TreeV n m l} :
    (oddLinkedDoubleStar n m l).Adj i j ↔
      i ≠ j ∧ (required n m l i j ∨ required n m l j i) := by
  rfl

omit [DecidableEq V] in
theorem assembly {u : Fin (2*l+1) → V} {v : Fin n → V} {w : Fin m → V}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (uv : ∀ i j, u i ≠ v j) (uw : ∀ i j, u i ≠ w j) (vw : ∀ i j, v i ≠ w j) :
    Function.Injective (Sum.elim u (Sum.elim v w)) := by
  rintro (i|i|i) (j|j|j) h
  · exact congrArg Sum.inl (hu h)
  · exact (uv _ _ h).elim
  · exact (uw _ _ h).elim
  · exact (uv _ _ h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inl (hv h))
  · exact (vw _ _ h).elim
  · exact (uw _ _ h.symm).elim
  · exact (vw _ _ h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inr (hw h))

omit [DecidableEq V] in
theorem asCopy (J : SimpleGraph V) (adj : ∀ i j, i ≠ j → p.E c i j → J.Adj i j)
    (F : TreeV n m l → V) (hf : Function.Injective F)
    (he : ∀ i j, required n m l i j → p.E c (F i) (F j)) :
    oddLinkedDoubleStar n m l ⊑ J := by
  refine ⟨⟨⟨F,?_⟩,hf⟩⟩
  intro i j h
  obtain ⟨hne,e⟩ := treeAdj.mp h
  apply adj _ _ (fun eq => hne (hf eq))
  exact e.elim (he _ _) (fun h' => p.sym c (he _ _ h'))

end Pendant.Star

namespace Pendant.Star
open Finset SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l N : ℕ}

theorem pathToTree (J : SimpleGraph V) (adj : ∀ i j, i ≠ j → p.E c i j → J.Adj i j)
    (hu : U.card+1 = 2*(l+1)) (q : Arc (p.E c) U x y)
    (ha : n ≤ (nbr (p.E c) x (S \ U)).card)
    (hb : m ≤ (nbr (p.E c) y (S \ U)).card)
    (hc : n+m ≤ (nbr (p.E c) x (S \ U) ∪ nbr (p.E c) y (S \ U)).card) :
    oddLinkedDoubleStar n m l ⊑ J := by
  obtain ⟨A,hA,B,hB,h₁,h₂,hd⟩ := allocate ha hb hc
  obtain ⟨f,hf,hend,hm,hi,he⟩ := q.label
  let v := (equivFinOfCardEq h₁).symm
  let w := (equivFinOfCardEq h₂).symm
  let F : TreeV n m l → V :=
    Sum.elim (fun i => f i.val) (Sum.elim (fun j => (v j).val) (fun j => (w j).val))
  have ha' (i) := mem_nbr.mp (hA (v i).property)
  have hb' (i) := mem_nbr.mp (hB (w i).property)
  have hin : Function.Injective F := by
    apply assembly (l:=l)
    · intro i j eq
      exact Fin.ext (hi i.val (by omega) j.val (by omega) eq)
    · exact fun _ _ e => v.injective (Subtype.ext e)
    · exact fun _ _ e => w.injective (Subtype.ext e)
    · intro i j
      exact ne_of_mem_of_not_mem (hm i.val (by omega)) (mem_sdiff.mp (ha' j).1).2
    · intro i j
      exact ne_of_mem_of_not_mem (hm i.val (by omega)) (mem_sdiff.mp (hb' j).1).2
    intro i j
    exact ne_of_mem_of_not_mem (v i).property (disjoint_right.mp hd (w j).property)
  apply asCopy J adj F hin
  rintro (i|i|i) (j|j|j) h <;> try exact False.elim h
  · change p.E c (f i.val) (f j.val)
    rcases pathGraph_adj.mp h with e|e
    · rw [← e]
      exact he i.val (by omega)
    rw [← e]
    exact p.sym c (he j.val (by omega))
  · change i = 0 at h
    change p.E c (f i.val) (v j).val
    rw [h,Fin.val_zero,hf]
    exact (ha' j).2
  change i = Fin.last (2*l) at h
  change p.E c (f i.val) (w j).val
  rw [h,Fin.val_last,hend _ (by omega)]
  exact (hb' j).2

open scoped Classical in
noncomputable def drawing (J : SimpleGraph V) : Paint V where
  col i j := if J.Adj i j then true else false
  swap i j := by simp only [show J.Adj i j ↔ J.Adj j i from ⟨Adj.symm,Adj.symm⟩]

theorem contained (J : SimpleGraph V) (h : Linked (drawing J) S n m (l+1)) :
    oddLinkedDoubleStar n m l ⊑ J ∨ oddLinkedDoubleStar n m l ⊑ Jᶜ := by
  classical
  obtain ⟨c,U,x,y,_,hu,q,ha,hb,hc⟩ := h
  cases c
  · right
    apply pathToTree Jᶜ _ hu q ha hb hc
    intro i j hij e
    exact (compl_adj J i j).mpr ⟨hij,by simpa [Paint.E,drawing] using e⟩
  left
  apply pathToTree J _ hu q ha hb hc
  intro i j _ e
  simpa [Paint.E,drawing] using e

end Pendant.Star

namespace Pendant.Star
open Finset SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l N : ℕ}

/-- In a copy whose edges all preserve sides, all vertices are on one
side. If they all change sides, the even path positions form one class
and the odd positions together with every leaf form the other. -/
theorem along (P : TreeV n m l → Prop) (R : Prop)
    (edge : ∀ i j, required n m l i j → ((P i ↔ P j) ↔ R))
    (i : Fin (2*l+1)) :
    P (.inl i) ↔ ((i.val % 2 = 0 ∨ R) ↔ P (.inl 0)) := by
  suffices h : ∀ a : ℕ, ∀ ha : a < 2*l+1, P (.inl ⟨a,ha⟩) ↔
      ((a % 2 = 0 ∨ R) ↔ P (.inl 0)) from h _ i.isLt
  intro a
  induction a with
  | zero =>
    intro ha
    rw [show (⟨0,ha⟩ : Fin (2*l+1)) = 0 from rfl]
    simp
  | succ a ih =>
    intro ha
    have hp : a < 2*l+1 := by omega
    have e := edge (.inl ⟨a,hp⟩) (.inl ⟨a+1,ha⟩) (pathGraph_adj.mpr (Or.inl rfl))
    have step := ih hp
    have : (a+1) % 2 = 0 ↔ ¬ a % 2 = 0 := by omega
    rw [this]
    tauto

theorem leafSide (P : TreeV n m l → Prop) (R : Prop)
    (edge : ∀ i j, required n m l i j → ((P i ↔ P j) ↔ R))
    (i : Fin n ⊕ Fin m) : P (.inr i) ↔ (R ↔ P (.inl 0)) := by
  cases i with
  | inl j =>
    have := edge (.inl 0) (.inr (.inl j)) (by rfl)
    tauto
  | inr j =>
    have := edge (.inl (Fin.last (2*l))) (.inr (.inr j)) (by rfl)
    have he := along P R edge (Fin.last (2*l))
    have hj : (Fin.last (2*l)).val % 2 = 0 := by rw [Fin.val_last]; omega
    rw [hj] at he
    tauto

theorem needNe {i j : TreeV n m l} (h : required n m l i j) : i ≠ j := by
  rintro rfl
  rcases i with i|i|i
  · exact (show (pathGraph (2*l+1)).Adj i i from h).ne rfl
  · exact h
  exact h

def halves (N t : ℕ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun i j => i.val < t ↔ j.val < t)

theorem halves_adj (i j : Fin N) :
    (halves N k).Adj i j ↔ i ≠ j ∧ (i.val < k ↔ j.val < k) := by
  rw [halves,fromRel_adj]
  tauto

theorem obtained (h : N ∈ ramseyOrders (oddLinkedDoubleStar n m l)) (t : ℕ) :
    ∃ F : TreeV n m l → Fin N, Function.Injective F ∧ ∃ R : Prop,
      ∀ i j, required n m l i j → (((F i).val < t ↔ (F j).val < t) ↔ R) := by
  rcases h.2 (halves N t) with hr | hr
  · let r := Classical.choice hr
    refine ⟨r.toHom,r.injective,True,?_⟩
    intro i j e
    have hj := r.toHom.map_adj (treeAdj.mpr ⟨needNe e,Or.inl e⟩)
    exact iff_true_intro (halves_adj _ _ |>.mp hj).2
  let r := Classical.choice hr
  refine ⟨r.toHom,r.injective,False,?_⟩
  intro i j e
  have hj := r.toHom.map_adj (treeAdj.mpr ⟨needNe e,Or.inl e⟩)
  obtain ⟨hne,hn⟩ := (compl_adj _ _ _).mp hj
  exact iff_false_intro (fun he => hn ((halves_adj _ _).mpr ⟨hne,he⟩))

def evens (n m l : ℕ) (i : Fin (l+1)) : TreeV n m l :=
  .inl ⟨2*i.val,by omega⟩

def odds (n m l : ℕ) (i : Fin l ⊕ (Fin n ⊕ Fin m)) : TreeV n m l :=
  Sum.elim (fun j : Fin l => Sum.inl (⟨2*j.val+1,by omega⟩ : Fin (2*l+1))) Sum.inr i

theorem evensInj : Function.Injective (evens n m l) := by
  intro i j he
  have h : 2*i.val = 2*j.val := congrArg Fin.val (Sum.inl.inj he)
  exact Fin.ext (by omega)

theorem oddsInj : Function.Injective (odds n m l) := by
  rintro (i|i) (j|j) h
  · have he : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val (Sum.inl.inj h)
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  exact congrArg Sum.inr (Sum.inr.inj h)

end Pendant.Star

namespace Pendant.Star
open Finset SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l N : ℕ}

theorem fits {α : Type} [Fintype α] (F : α → Fin N) (hf : Function.Injective F)
    (Q : Prop) (h : ∀ i, (F i).val < k ↔ Q) :
    (Q → Fintype.card α ≤ k) ∧ (¬ Q → Fintype.card α ≤ N-k) := by
  constructor
  · intro hq
    let g : α → Fin k := fun i => ⟨(F i).val,(h i).mpr hq⟩
    have hg : Function.Injective g := fun _ _ he =>
      hf (Fin.ext (congrArg (@Fin.val k) he))
    simpa using Fintype.card_le_of_injective g hg
  intro hn
  have big (i) : k ≤ (F i).val := Nat.le_of_not_gt (fun e => hn ((h i).mp e))
  let g : α → Fin (N-k) := fun i => ⟨(F i).val-k,by have := big i; omega⟩
  have hg : Function.Injective g := by
    intro i j he
    have := big i
    have := big j
    have : (F i).val-k = (F j).val-k := congrArg (@Fin.val (N-k)) he
    exact hf (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective g hg

theorem splitSize (h : N ∈ ramseyOrders (oddLinkedDoubleStar n m l)) (t : ℕ) :
    (2*l+1+(n+m) ≤ t ∨ 2*l+1+(n+m) ≤ N-t) ∨
    (l+1 ≤ t ∧ l+(n+m) ≤ N-t) ∨ (l+(n+m) ≤ t ∧ l+1 ≤ N-t) := by
  obtain ⟨F,hF,R,e⟩ := obtained h t
  let P (i : TreeV n m l) := (F i).val < t
  let Q := P (.inl 0)
  have ev (i : Fin (l+1)) : P (evens n m l i) ↔ Q := by
    have he := along P R e (⟨2*i.val,by omega⟩ : Fin (2*l+1))
    have eq : 2*i.val % 2 = 0 := by omega
    change P (evens n m l i) ↔ ((2*i.val % 2 = 0 ∨ R) ↔ Q) at he
    simpa only [eq,true_or,true_iff] using he
  have od (i : Fin l ⊕ Fin n ⊕ Fin m) : P (odds n m l i) ↔ (R ↔ Q) := by
    cases i with
    | inl i =>
      have he := along P R e (⟨2*i.val+1,by omega⟩ : Fin (2*l+1))
      have eq : (2*i.val+1) % 2 ≠ 0 := by omega
      change P (odds n m l (Sum.inl i)) ↔ (((2*i.val+1) % 2 = 0 ∨ R) ↔ Q) at he
      simpa only [eq,false_or] using he
    | inr i => exact leafSide P R e i
  by_cases hr : R
  · left
    have flat (i : TreeV n m l) : P i ↔ Q := by
      cases i with
      | inl i => simpa [hr,Q] using along P R e i
      | inr j => simpa [hr,Q] using leafSide P R e j
    have bound := fits (k:=t) F hF Q flat
    simp only [TreeV,Fintype.card_sum,Fintype.card_fin] at bound
    exact (em Q).imp bound.1 bound.2
  right
  have h₁ := fits (k:=t) (F ∘ evens n m l) (hF.comp evensInj) Q ev
  have h₂ := fits (k:=t) (F ∘ odds n m l) (hF.comp oddsInj) (R ↔ Q) od
  simp only [Fintype.card_sum,Fintype.card_fin] at h₁ h₂
  by_cases hq : Q
  · exact Or.inl ⟨h₁.1 hq,h₂.2 (fun e' => hr (e'.mpr hq))⟩
  exact Or.inr ⟨h₂.1 (iff_of_false hr hq),h₁.2 hq⟩

theorem treeLower (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : N ∈ ramseyOrders (oddLinkedDoubleStar n m l)) :
    max (2*n+2*m+2*l-1) (n+m+3*l+1) ≤ N := by
  have := splitSize h (n+m+l-1)
  have := splitSize h l
  omega

end Pendant.Star

namespace Pendant.Star
open Finset SimpleGraph OMA.S_ramsey_number_odd_linked_double_stars

variable {V : Type} [DecidableEq V] {E F : V → V → Prop}
    {p : Paint V} {c : Bool} {f g : V → V}
    {S C Z X Y U T A B G L H D : Finset V}
    {x y u v a b z w t i j : V} {n m k d l N : ℕ}

/-- Karamchedu, Karamchedu, Klawe and Vindas-Meléndez,
Conjecture 2 on odd-linked double stars. -/
theorem treeRamsey :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast (ramseyOrders (oddLinkedDoubleStar n m p))
        (max (2*n+2*m+2*p-1) (n+m+3*p+1)) := by
  intro n m l hn hm hl
  constructor
  · refine ⟨by omega,?_⟩
    intro J
    apply contained (S:=univ) J
    apply upper (drawing J) hn hm hl
    simp only [card_univ,Fintype.card_fin]
  intro N hN
  exact treeLower hn hm hN

end Pendant.Star

theorem OMA.solution : type_of% @OMA.S_ramsey_number_odd_linked_double_stars.main := by
  exact Pendant.Star.treeRamsey
