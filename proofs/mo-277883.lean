import OMAStatements.S_mo_277883

/-!
# Equal-length factorizations in class number five

For MathOverflow 277883 by Salvo Tringali.
https://mathoverflow.net/questions/277883

The count uses multisets of associate classes. Multisets of individual
prime ideals retain every label, even when several ideals have the same class.

* Blocks through Growth give the relabeling and counting bounds. Disjoint
  mixed blocks produce a fourth-power lower bound in the multiplicities
  of all but the largest label and a factorial bound in their number.
* Abundant through Normalize remove forced factors and encode all remaining
  possibilities using a bounded exceptional part and one abundant class.
* Sparse and Obstruction show the reciprocals have bounded partial sums,
  which is incompatible with attaining every positive count.
* Transfer through General transport both counts and lengths using unique
  factorization of ideals and the kernel of the class map.
* ArithmeticCore through Minus47 prove that the quadratic field of
  discriminant −47 is an example, using the ideal norm and Minkowski bound.
-/

-- Blocks
/-! Zero-sum partitions with five ideal classes. -/

namespace FiveClass
open Multiset
variable {α : Type} (c : α → ZMod 5)

def weight (s : Multiset α) : ZMod 5 := (s.map c).sum

@[simp] lemma weight_zero : weight c 0 = 0 := by simp [weight]
@[simp] lemma weight_cons (x : α) (s : Multiset α) :
    weight c (x ::ₘ s) = c x + weight c s := by simp [weight]
@[simp] lemma weight_add (s t : Multiset α) :
    weight c (s+t) = weight c s + weight c t := by simp [weight]

def Packet (s : Multiset α) : Prop :=
  s ≠ 0 ∧ weight c s = 0 ∧ ∀ t ≤ s, t ≠ 0 → weight c t = 0 → t = s

def Parts (s : Multiset α) : Set (Multiset (Multiset α)) :=
  {P | (∀ b ∈ P, Packet c b) ∧ P.sum = s}

noncomputable def ways (s : Multiset α) : ℕ := (Parts c s).ncard

def Level (s : Multiset α) : Prop :=
  ∀ P ∈ Parts c s, ∀ Q ∈ Parts c s, Multiset.card P = Multiset.card Q

variable {c} {s t : Multiset α} {P Q : Multiset (Multiset α)}

lemma parts_zero (c : α → ZMod 5) : 0 ∈ Parts c 0 :=
  ⟨by simp, by simp⟩

lemma Packet.parts (h : Packet c s) : {s} ∈ Parts c s :=
  ⟨by simpa using h, by simp⟩

lemma parts_add (hp : P ∈ Parts c s) (hq : Q ∈ Parts c t) :
    P + Q ∈ Parts c (s + t) := by
  refine ⟨fun b hb => ?_, by rw [sum_add, hp.2, hq.2]⟩
  rcases mem_add.mp hb with h|h
  · exact hp.1 b h
  · exact hq.1 b h

lemma parts_exist (hz : weight c s = 0) : ∃ P, P ∈ Parts c s := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = 0
    · subst s
      exact ⟨0, parts_zero c⟩
    by_cases ha : ∀ t ≤ s, t ≠ 0 → weight c t = 0 → t = s
    · exact ⟨{s}, Packet.parts ⟨he,hz,ha⟩⟩
    obtain ⟨t,ht⟩ := not_forall.mp ha
    obtain ⟨hts,ht⟩ := Classical.not_imp.mp ht
    obtain ⟨hne,ht⟩ := Classical.not_imp.mp ht
    obtain ⟨hw,hn⟩ := Classical.not_imp.mp ht
    obtain ⟨P,hp⟩ := ih t (lt_of_le_of_ne hts hn) hw
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hts
    obtain ⟨Q,hq⟩ := ih u (by
      rw [add_comm]
      exact lt_add_of_pos_right _ (pos_of_ne_zero hne)) (by simpa [hw] using hz)
    exact ⟨_,parts_add hp hq⟩

lemma level_sub (hl : Level c s) (hz : weight c s = 0)
    (ht : t ≤ s) (hw : weight c t = 0) : Level c t := by
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp ht
  obtain ⟨R,hR⟩ := parts_exist (c := c) (s := u) (by simpa [hw] using hz)
  intro P hp Q hq
  simpa using hl _ (parts_add hp hR) _ (parts_add hq hR)

lemma weight_eq_mul {g : ZMod 5} (h : ∀ x ∈ s, c x = g) :
    weight c s = (s.card : ZMod 5) * g := by
  rw [weight, Multiset.map_congr rfl (g := fun _ => g) h]
  simp [nsmul_eq_mul]

lemma five_cancel : ∀ a g : ZMod 5, a*g = 0 → g ≠ 0 → a = 0 := by decide

lemma packet_five {g : ZMod 5} (hg : g ≠ 0) (h : ∀ x ∈ s, c x = g)
    (hs : s.card = 5) : Packet c s := by
  refine ⟨Multiset.card_pos.mp (by omega), ?_, ?_⟩
  · rw [weight_eq_mul h, hs, ZMod.natCast_self, zero_mul]
  · intro t hle ht hz
    rw [weight_eq_mul (s := t) (fun x hx => h x (mem_of_le hle hx))] at hz
    have hd := (ZMod.natCast_eq_zero_iff t.card 5).mp
      (five_cancel _ _ hz hg)
    have hp := Multiset.card_pos.mpr ht
    exact Multiset.eq_of_le_of_card_le hle (by omega)

lemma lift_sum {β : Type} (f : α → β) {v w : Multiset β} (h : s.map f = v + w) :
    ∃ x y, s = x + y ∧ x.map f = v ∧ y.map f = w := by
  induction v using Multiset.induction_on generalizing s with
  | empty => exact ⟨0,s,by simp,by simp,by simpa using h⟩
  | cons a v ih =>
    have ha : a ∈ s.map f := by simp [h]
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    obtain ⟨s',rfl⟩ := exists_cons_of_mem hb
    have hs : s'.map f = v + w := by simpa using h
    obtain ⟨x,y,hxy,hx,hy⟩ := ih hs
    exact ⟨b ::ₘ x, y, by simp [hxy], by simp [hx], hy⟩

end FiveClass

-- Alphabet
/-! Canonical names for the prime ideals with nonzero class. -/

namespace FiveClass
open Multiset
variable {α β ι : Type}

lemma map_terms (f : α → β) (s : Finset ι) (v : ι → Multiset α) :
    (∑ i ∈ s, v i).map f = ∑ i ∈ s, (v i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma count_terms [DecidableEq α] (x : α) (s : Finset ι) (v : ι → Multiset α) :
    count x (∑ i ∈ s, v i) = ∑ i ∈ s, count x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, count_add, ih]

lemma card_terms (s : Finset ι) (v : ι → Multiset α) :
    Multiset.card (∑ i ∈ s, v i) = ∑ i ∈ s, Multiset.card (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, card_add, ih]

lemma packet_sum (s : Finset ι) (v : ι → Multiset (Multiset α)) :
    (∑ i ∈ s, v i).sum = ∑ i ∈ s, (v i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sum_add, ih]

lemma repeat_unit (n : ℕ) (x : α) : n • ({x} : Multiset α) = replicate n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,ih,add_comm,singleton_add,replicate_succ]

abbrev Minor := Fin 20 × ZMod 5
abbrev Name := ℕ ⊕ Minor
abbrev Aux := {s : Multiset Minor // s.card ≤ 20}
abbrev Code := ZMod 5 × Aux

instance finite_aux : Finite Aux := by
  let f (s : Aux) (x : Minor) : Fin 21 :=
    ⟨s.val.count x,Nat.lt_succ_of_le ((count_le_card _ _).trans s.property)⟩
  refine Finite.of_injective f fun s t h => Subtype.ext ?_
  exact Multiset.ext.mpr fun x => congrArg Fin.val (congrFun h x)

def color (g : ZMod 5) : Name → ZMod 5 := Sum.elim (fun _ => g) Prod.snd
def mainName (i : ℕ) : Name := Sum.inl i

lemma mainName_inj : Function.Injective mainName := Sum.inl_injective

def otherNames (e : Aux) : Multiset Name := e.val.map Sum.inr

def extras {k : ℕ} (t : Fin k → ℕ) (e : Aux) : Multiset Name :=
  (∑ i, replicate (t i) (mainName (i.val+1))) + otherNames e

def stock {k : ℕ} (t : Fin k → ℕ) (a : ℕ) (e : Aux) : Multiset Name :=
  replicate a (mainName 0) + extras t e

lemma extras_size {k : ℕ} (t : Fin k → ℕ) (e : Aux) :
    (extras t e).card ≤ (∑ i, t i) + 20 := by
  unfold extras otherNames
  rw [card_add,card_map,card_terms]
  simpa only [card_replicate] using Nat.add_le_add_left e.property (∑ i, t i)

noncomputable def readCode (k : ℕ) (t : Fin k → ℕ) (a : ℕ) (e : Code) : ℕ :=
  if e.1 = 0 then 1 else ways (color e.1) (stock t a e.2)

end FiveClass

-- Trim
namespace FiveClass
open Multiset
variable {α : Type} {c : α → ZMod 5} {x : α}
variable {s b : Multiset α} {P : Multiset (Multiset α)}

lemma forced (hb : Packet c b) (h : ∀ P ∈ Parts c (b+s), b ∈ P) :
    ways c (b+s) = ways c s := by
  symm
  refine Set.ncard_congr (fun P _ => b ::ₘ P) (fun P hp => ?_)
    (fun P Q _ _ he => ?_) (fun Q hq => ?_)
  · rw [← singleton_add]
    exact parts_add hb.parts hp
  · exact (Multiset.cons_inj_right _).mp he
  · obtain ⟨P, rfl⟩ := exists_cons_of_mem (h Q hq)
    have hp : P ∈ Parts c s :=
      ⟨fun a ha => hq.1 a (mem_cons_of_mem ha), by simpa using hq.2⟩
    exact ⟨P,hp,rfl⟩

lemma singleton_packet (hx : c x = 0) : Packet c {x} := by
  refine ⟨by simp,by simp [weight,hx],?_⟩
  intro t ht hn _
  exact eq_of_le_of_card_le ht (by simpa using Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr hn)))

lemma remove_trivial (c : α → ZMod 5) (s : Multiset α) :
    ∃ t ≤ s, weight c t = weight c s ∧ ways c t = ways c s ∧ ∀ x ∈ t, c x ≠ 0 := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases he : ∃ x ∈ s, c x = 0
    · obtain ⟨x,hx,hcx⟩ := he
      obtain ⟨s,rfl⟩ := exists_cons_of_mem hx
      obtain ⟨t,ht,hw,hn,htx⟩ := ih s (lt_cons_self _ _)
      refine ⟨t,ht.trans (le_cons_self _ _), by simpa [hcx] using hw, ?_,htx⟩
      rw [hn,← singleton_add]
      symm
      refine forced (singleton_packet hcx) ?_
      intro P hP
      have hxs : x ∈ P.sum := by simp [hP.2]
      obtain ⟨b,hb,hxb⟩ : ∃ b ∈ P, x ∈ b := by
        clear hP
        induction P using Multiset.induction_on with
        | empty => simp at hxs
        | cons b P ih =>
          rw [sum_cons, mem_add] at hxs
          rcases hxs with hx|hx
          · exact ⟨b,mem_cons_self _ _,hx⟩
          obtain ⟨d,hd,hxd⟩ := ih hx
          exact ⟨d,mem_cons_of_mem hd,hxd⟩
      have hpacket := singleton_packet hcx
      have heq := (hP.1 b hb).2.2 {x} (singleton_le.mpr hxb) hpacket.1 hpacket.2.1
      rwa [heq]
    · exact ⟨s,le_rfl,rfl,rfl,fun x hx h => he ⟨x,hx,h⟩⟩

lemma pure (hx : c x ≠ 0) : Packet c (replicate 5 x) := by
  exact packet_five hx (fun a ha => by rw [eq_of_mem_replicate ha]) (by simp)

section Count
variable [DecidableEq α]

private lemma bound_packet (hx : c x ≠ 0) (hb : Packet c b) (hne : b ≠ replicate 5 x) :
    5 * count x b ≤ 4 * b.card := by
  have hu : count x b < 5 := by
    by_contra hh
    have hp := pure hx
    exact hne (hb.2.2 _ (le_count_iff_replicate_le.mp (by omega)) hp.1 hp.2.1).symm
  have hlt : count x b < b.card := by
    refine lt_of_le_of_ne (count_le_card _ _) ?_
    intro h
    have H : ∀ a ∈ b, c a = c x := fun a ha => by rw [(count_eq_card.mp h a ha).symm]
    have hw := hb.2.1
    rw [weight_eq_mul H] at hw
    have hd := (ZMod.natCast_eq_zero_iff b.card 5).mp (five_cancel _ _ hw hx)
    have := card_pos.mpr hb.1
    omega
  omega

lemma many_force_pure (hx : c x ≠ 0) (hP : ∀ b ∈ P, Packet c b)
    (h : 4 * P.sum.card < 5 * count x P.sum) : replicate 5 x ∈ P := by
  by_contra hn
  suffices 5 * count x P.sum ≤ 4 * P.sum.card by omega
  clear h
  induction P using Multiset.induction_on with
  | empty => simp
  | cons b P ih =>
    simp only [mem_cons,not_or] at hn
    have hb := bound_packet hx (hP _ (mem_cons_self _ _)) (Ne.symm hn.1)
    have ht := ih (fun a ha => hP _ (mem_cons_of_mem ha)) hn.2
    rw [sum_cons,count_add,card_add]
    omega

end Count

lemma cap (hx : c x ≠ 0) (s : Multiset α) (a : ℕ) :
    ∃ b ≤ 4 * s.card + 5, ways c (replicate a x + s) = ways c (replicate b x + s) := by
  classical
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a ≤ 4 * s.card + 5
    · exact ⟨a,h,rfl⟩
    obtain ⟨b,hb,he⟩ := ih (a-5) (by omega)
    refine ⟨b,hb,Eq.trans ?_ he⟩
    conv_lhs => rw [show a = 5 + (a-5) by omega, replicate_add, add_assoc]
    refine forced (pure hx) ?_
    intro P hP
    refine many_force_pure hx hP.1 ?_
    rw [hP.2,card_add,card_replicate,card_add,card_replicate,
        count_add,count_replicate_self,count_add,count_replicate_self]
    omega

end FiveClass

-- Joints
namespace FiveClass
open Multiset

abbrev Bag := Multiset Name
abbrev Decomp := Multiset Bag

def five (i : ℕ) : Bag := replicate 5 (mainName i)

def mixed (i : ℕ) (r : Fin 4) : Bag :=
  replicate (r.val + 1) (mainName i) + replicate (4 - r.val) (mainName (i+1))

lemma name_mem {i j : ℕ} {r : Fin 4} :
    mainName j ∈ mixed i r ↔ j = i ∨ j = i+1 := by
  simp only [mixed,mem_add,mem_replicate,mainName_inj.eq_iff]
  omega

lemma mixed_ne_five (i j : ℕ) (r : Fin 4) : mixed i r ≠ five j := by
  intro he
  have hl : mainName i ∈ five j := he ▸ (name_mem.mpr (Or.inl rfl) : mainName i ∈ mixed i r)
  have hr : mainName (i+1) ∈ five j := he ▸ (name_mem.mpr (Or.inr rfl) : mainName (i+1) ∈ mixed i r)
  have := mainName_inj (eq_of_mem_replicate hl)
  have := mainName_inj (eq_of_mem_replicate hr)
  omega

lemma mixed_inj {i j : ℕ} {r v : Fin 4} (he : mixed i r = mixed j v) :
    i = j ∧ r = v := by
  have h1 : mainName i ∈ mixed j v := he ▸ (name_mem.mpr (Or.inl rfl) : mainName i ∈ mixed i r)
  have h2 : mainName (i+1) ∈ mixed j v :=
    he ▸ (name_mem.mpr (Or.inr rfl) : mainName (i+1) ∈ mixed i r)
  rw [name_mem] at h1 h2
  have hij : i = j := by omega
  subst j
  have h := congrArg (Multiset.count (mainName i)) he
  simp [mixed,count_replicate,mainName_inj.eq_iff] at h
  exact ⟨rfl, Fin.ext h⟩

lemma mixed_packet {g : ZMod 5} (hg : g ≠ 0) (i : ℕ) (r : Fin 4) :
    Packet (color g) (mixed i r) := by
  refine packet_five hg ?_ (by simp only [mixed,card_add,card_replicate]; omega)
  intro x hx
  rcases mem_add.mp hx with h|h
  · rw [eq_of_mem_replicate h]; rfl
  · rw [eq_of_mem_replicate h]; rfl

def batch (i : ℕ) (r : Fin 4) (q d : ℕ) : Decomp :=
  replicate (5*d) (mixed i r) +
  (replicate ((q-d)*(r.val+1)) (five i) + replicate ((q-d)*(4-r.val)) (five (i+1)))

lemma batch_packets {g : ZMod 5} (hg : g ≠ 0) (i : ℕ) (r : Fin 4) (q d : ℕ) :
    ∀ b ∈ batch i r q d, Packet (color g) b := by
  intro b hb
  simp only [batch,mem_add,mem_replicate] at hb
  rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact mixed_packet hg i r
  · exact pure (show color g (mainName i) ≠ 0 from hg)
  · exact pure (show color g (mainName (i+1)) ≠ 0 from hg)

lemma count_batch (i j : ℕ) (r v : Fin 4) (q d : ℕ) :
    count (mixed i r) (batch j v q d) = if i = j ∧ r = v then 5*d else 0 := by
  have h : mixed j v = mixed i r ↔ i = j ∧ r = v :=
    ⟨fun he => mixed_inj he.symm, by rintro ⟨rfl,rfl⟩; rfl⟩
  simp [batch,count_replicate,h,Ne.symm (mixed_ne_five i j r),
    Ne.symm (mixed_ne_five i (j+1) r)]

lemma copies (n m : ℕ) (x : Name) :
    n • replicate m x = replicate (n*m) x := by
  rw [← repeat_unit,← mul_smul,repeat_unit]

lemma batch_total {q d : ℕ} (hd : d ≤ q) (i : ℕ) (r : Fin 4) :
    (batch i r q d).sum =
      replicate (5*q*(r.val+1)) (mainName i) + replicate (5*q*(4-r.val)) (mainName (i+1)) := by
  have aux (n : ℕ) : 5*d*n + ((q-d)*n)*5 = 5*q*n := by
    rw [show ((q-d)*n)*5 = 5*(q-d)*n by ac_rfl,← Nat.add_mul,← Nat.mul_add,
        Nat.add_sub_of_le hd]
  simp only [batch,mixed,five,sum_add,sum_replicate,smul_add,copies]
  rw [add_add_add_comm,← replicate_add,← replicate_add,aux,aux]

end FiveClass

-- Neighbors
/-! Independent choices for the adjacent pairs in a sorted list. -/
namespace FiveClass
open Multiset

variable {k : ℕ} {t : Fin k → ℕ}

def quota (m : ℕ) : ℕ := (m-1)/100
abbrev Dial (t : Fin k → ℕ) := (i : Fin k) → Fin 4 → Fin (quota (t i) + 1)

def neighbors (u : Dial t) : Decomp :=
  ∑ i, ∑ r, batch i.val r (quota (t i)) (u i r).val

def lots (off : ℕ) (v : Fin k → ℕ) : Bag :=
  ∑ i, replicate (v i) (mainName (i.val+off))

def pairMass (t : Fin k → ℕ) : Bag :=
  lots 0 (fun i => 50*quota (t i)) + lots 1 (fun i => 50*quota (t i))

lemma mem_terms {α ι : Type} {s : Finset ι} {v : ι → Multiset α} {x : α}
    (h : x ∈ ∑ i ∈ s, v i) : ∃ i ∈ s, x ∈ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,mem_add] at h
    rcases h with h|h
    · exact ⟨i,by simp,h⟩
    obtain ⟨j,hj,hx⟩ := ih h
    exact ⟨j,Finset.mem_insert_of_mem hj,hx⟩

lemma neighbors_count (u : Dial t) (i : Fin k) (r : Fin 4) :
    count (mixed i.val r) (neighbors u) = 5 * (u i r).val := by
  unfold neighbors
  rw [count_terms, Finset.sum_eq_single i]
  · rw [count_terms, Finset.sum_eq_single r]
    · simp [count_batch]
    · intro v _ h
      simp [count_batch,Ne.symm h]
    · simp
  · intro j _ h
    rw [count_terms]
    exact Finset.sum_eq_zero (fun v _ => by
      simp [count_batch, show i.val ≠ j.val from fun e => h (Fin.ext e.symm)])
  · simp

lemma neighbors_parts {g : ZMod 5} (hg : g ≠ 0) (u : Dial t) :
    neighbors u ∈ Parts (color g) (pairMass t) := by
  constructor
  · intro b hb
    obtain ⟨i,-,hi⟩ := mem_terms hb
    obtain ⟨r,-,hr⟩ := mem_terms hi
    exact batch_packets hg _ _ _ _ b hr
  · unfold neighbors pairMass lots
    rw [packet_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [packet_sum]
    simp_rw [batch_total (Nat.le_of_lt_succ (Fin.isLt (u i _)))]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_four]
      simp only [← replicate_add]
      congr 1
      change 5 * _ * (0+1) + 5 * _ * (1+1) + 5 * _ * (2+1) + 5 * _ * (3+1) = _
      omega
    · rw [Fin.sum_univ_four]
      simp only [← replicate_add]
      congr 1
      change 5 * _ * (4-0) + 5 * _ * (4-1) + 5 * _ * (4-2) + 5 * _ * (4-3) = _
      omega

lemma lots_count (f : Fin k → ℕ) (off n : ℕ) :
    count (mainName (n+off)) (lots off f) =
      if h : n < k then f ⟨n,h⟩ else 0 := by
  rw [lots,count_terms]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨n,h⟩ : Fin k)]
    · simp
    · intro j _ hj
      have : j.val ≠ n := fun he => hj (Fin.ext he)
      simp [count_replicate,mainName_inj.eq_iff,this]
    · simp
  next h =>
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : j.val ≠ n := by omega
    simp [count_replicate,mainName_inj.eq_iff,this]

lemma lots_not (f : Fin k → ℕ) (off : ℕ) (x : Name)
    (h : ∀ i, x ≠ mainName (i+off)) : count x (lots off f) = 0 := by
  rw [lots,count_terms]
  exact Finset.sum_eq_zero fun i _ => by simp [count_replicate,Ne.symm (h i.val)]

lemma mass_bound {a : ℕ} (ht : ∀ i, 0 < t i) (hm : Antitone t) (ha : ∀ i, t i ≤ a)
    (e : Aux) : pairMass t + lots 1 (fun _ : Fin k => 1) ≤ stock t a e := by
  change _ ≤ replicate a (mainName 0) + (lots 1 t + otherNames e)
  rw [← add_assoc]
  refine le_trans ?_ (show replicate a (mainName 0) + lots 1 t ≤
      _ + otherNames e from Multiset.le_iff_exists_add.mpr ⟨_,rfl⟩)
  unfold pairMass
  refine le_iff_count.mpr fun x => ?_
  simp only [count_add]
  cases x with
  | inr b =>
    have h (off i : ℕ) : (Sum.inr b : Name) ≠ mainName (i+off) := by simp [mainName]
    rw [lots_not _ _ _ (h 0),lots_not _ _ _ (h 1),lots_not _ _ _ (h 1)]
    omega
  | inl n =>
    change count (mainName n) _ + count (mainName n) _ + count (mainName n) _ ≤
      count (mainName n) _ + count (mainName n) _
    rw [show count (mainName n) (lots 0 (fun i => 50 * quota (t i))) = _ from
        lots_count (fun i => 50 * quota (t i)) 0 n]
    cases n with
    | zero =>
      have h (i : ℕ) : mainName 0 ≠ mainName (i+1) := by simp [mainName]
      rw [lots_not _ _ _ h,lots_not _ _ _ h,count_replicate_self]
      split
      next hn =>
        have := ha ⟨0,hn⟩
        unfold quota
        omega
      next => omega
    | succ n =>
      rw [lots_count _ 1 n,lots_count _ 1 n,lots_count _ 1 n]
      by_cases h : n < k
      · simp only [dif_pos h]
        have := ht ⟨n,h⟩
        split
        next hn =>
          have := hm (show (⟨n,h⟩ : Fin k) ≤ ⟨n+1,hn⟩ from Nat.le_succ _)
          unfold quota
          omega
        next => unfold quota; omega
      · have hh : ¬ n+1 < k := by omega
        simp [h,hh]

end FiveClass

-- Matchings
/-! Five distinct labels partitioned by a permutation of the fifth positions. -/
namespace FiveClass
open Multiset

def single (i : ℕ) : Bag := {mainName (i+1)}

def hand (a b : ℕ) : Bag :=
  single (5*a) + single (5*a+1) + single (5*a+2) + single (5*a+3) + single (5*b+4)

lemma in_hand {i a b : ℕ} : mainName i ∈ hand a b ↔
    i = 5*a + 1 ∨ i = 5*a + 2 ∨ i = 5*a + 3 ∨ i = 5*a + 4 ∨ i = 5*b + 5 := by
  simp only [hand,single,mem_add,mem_singleton,mainName_inj.eq_iff]
  omega

lemma hand_ne_mixed (a b i : ℕ) (r : Fin 4) : hand a b ≠ mixed i r := by
  intro h
  have h1 : mainName (5*a+1) ∈ hand a b := in_hand.mpr (Or.inl rfl)
  have h2 : mainName (5*a+3) ∈ hand a b := in_hand.mpr (Or.inr (Or.inr (Or.inl rfl)))
  rw [h,name_mem] at h1 h2
  omega

lemma hand_inj {a b i j : ℕ} (h : hand a b = hand i j) : a = i ∧ b = j := by
  have h1 : mainName (5*a+1) ∈ hand a b := by rw [in_hand]; omega
  have h2 : mainName (5*b+5) ∈ hand a b := by rw [in_hand]; omega
  rw [h,in_hand] at h1 h2
  omega

lemma hand_packet {g : ZMod 5} (hg : g ≠ 0) (a b : ℕ) :
    Packet (color g) (hand a b) := by
  refine packet_five hg ?_ (by simp [hand,single])
  intro x hx
  simp only [hand,single,mem_add,mem_singleton] at hx
  rcases hx with (((rfl|rfl)|rfl)|rfl)|rfl <;> rfl

variable {j : ℕ}

def matching (σ : Equiv.Perm (Fin j)) : Decomp :=
  ∑ i, ({hand i.val (σ i).val} : Decomp)

def distinctMass (j : ℕ) : Bag := ∑ i : Fin j, hand i.val i.val

lemma matching_parts {g : ZMod 5} (hg : g ≠ 0) (σ : Equiv.Perm (Fin j)) :
    matching σ ∈ Parts (color g) (distinctMass j) := by
  constructor
  · intro p hp
    obtain ⟨i,-,hi⟩ := mem_terms hp
    rw [mem_singleton.mp hi]
    exact hand_packet hg _ _
  · rw [matching,packet_sum,distinctMass]
    simp only [sum_singleton,hand,Finset.sum_add_distrib]
    rw [Equiv.sum_comp σ (fun i => single (5*i.val+4))]

lemma matching_count (σ : Equiv.Perm (Fin j)) (i : ℕ) (r : Fin 4) :
    count (mixed i r) (matching σ) = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨a,-,ha⟩ := mem_terms h
  exact hand_ne_mixed _ _ _ _ (mem_singleton.mp ha).symm

lemma matching_inj : Function.Injective (matching (j := j)) := by
  intro σ τ h
  ext i
  have hh : hand i.val (σ i).val ∈ matching σ := by
    unfold matching
    have he : ∀ (s : Finset (Fin j)), i ∈ s →
        hand i.val (σ i).val ∈ ∑ l ∈ s, ({hand l.val (σ l).val} : Decomp) := by
      intro s hi
      rw [← Finset.add_sum_erase s _ hi]
      exact mem_add.mpr (Or.inl (mem_singleton.mpr rfl))
    exact he _ (Finset.mem_univ _)
  rw [h] at hh
  obtain ⟨l,-,hl⟩ := mem_terms hh
  obtain ⟨hil,heq⟩ := hand_inj (mem_singleton.mp hl)
  obtain rfl := Fin.ext hil
  exact heq

lemma distinct_bound (k : ℕ) :
    distinctMass (k/5) ≤ lots 1 (fun _ : Fin k => 1) := by
  let f (p : Fin (k/5) × Fin 5) : Fin k := ⟨5*p.1.val+p.2.val,by omega⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨i,l⟩ he
    have h : 5*a.val+b.val = 5*i.val+l.val := congrArg Fin.val he
    exact Prod.ext (show a = i from Fin.ext (by omega)) (show b = l from Fin.ext (by omega))
  let v (i : Fin k) := single i.val
  have hm : distinctMass (k/5) = ∑ p, v (f p) := by
    rw [Fintype.sum_prod_type,distinctMass]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Fin.val_zero,Fin.val_succ,v,f,hand,add_assoc]
    rfl
  rw [hm,← Finset.sum_image hf.injOn]
  change (∑ i ∈ Finset.univ.image f, v i) ≤ ∑ i, v i
  exact Multiset.le_iff_exists_add.mpr
    ⟨_,(Finset.sum_add_sum_compl (Finset.univ.image f) v).symm⟩

end FiveClass

-- Growth
namespace FiveClass
open Multiset

variable {α ι : Type} {c : α → ZMod 5} {s t : Multiset α} {P : Multiset (Multiset α)}

lemma parts_weight (h : P ∈ Parts c s) : weight c s = 0 := by
  obtain ⟨ha,rfl⟩ := h
  induction P using Multiset.induction_on with
  | empty => simp
  | cons b P ih =>
    rw [sum_cons,weight_add,(ha _ (mem_cons_self b P)).2.1,
        ih (fun x hx => ha _ (mem_cons_of_mem hx)),zero_add]

lemma family_bound [Fintype ι] [Nonempty ι] (hz : weight c s = 0) (hw : 0 < ways c s)
    (ht : t ≤ s) (f : ι → Multiset (Multiset α)) (hi : Function.Injective f)
    (hf : ∀ i, f i ∈ Parts c t) : Fintype.card ι ≤ ways c s := by
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp ht
  have ht0 := parts_weight (hf (Classical.arbitrary ι))
  obtain ⟨Q,hQ⟩ := parts_exist (s := u) (c := c) (by simpa [ht0] using hz)
  rw [← Nat.card_eq_fintype_card,← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn (fun i => f i + Q)
    (fun i _ => parts_add (hf i) hQ) (fun i _ j _ h => hi (add_right_cancel h))
    (Set.finite_of_ncard_pos hw)

variable {k : ℕ}

abbrev Choices (t : Fin k → ℕ) := Equiv.Perm (Fin (k/5)) × Dial t

def build {t : Fin k → ℕ} (p : Choices t) : Decomp := neighbors p.2 + matching p.1

lemma build_inj (t : Fin k → ℕ) : Function.Injective (build (t := t)) := by
  rintro ⟨σ,u⟩ ⟨τ,v⟩ h
  change neighbors u + matching σ = neighbors v + matching τ at h
  have huv : u = v := by
    funext i r
    have he := congrArg (count (mixed i.val r)) h
    simp only [count_add,neighbors_count,matching_count,add_zero] at he
    exact Fin.ext (by omega)
  subst v
  exact Prod.ext (matching_inj (add_left_cancel h)) rfl

lemma choices_card (t : Fin k → ℕ) :
    Fintype.card (Choices t) =
      (k / 5).factorial * ∏ i, (quota (t i)+1)^4 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  congr 1
  unfold Dial
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]

lemma growth {t : Fin k → ℕ} {g : ZMod 5} {a : ℕ} {e : Aux} (hg : g ≠ 0)
    (ht : ∀ i, 0 < t i) (hm : Antitone t) (ha : ∀ i, t i ≤ a)
    (hz : weight (color g) (stock t a e) = 0)
    (hw : 0 < ways (color g) (stock t a e)) :
    (k / 5).factorial * (∏ i, (t i)^4) ≤
      100^(4*k) * ways (color g) (stock t a e) := by
  have hmass : pairMass t + distinctMass (k/5) ≤ stock t a e :=
    (add_le_add le_rfl (distinct_bound k)).trans (mass_bound ht hm ha e)
  have hc := family_bound hz hw hmass build (build_inj t)
    (fun p => parts_add (neighbors_parts hg p.2) (matching_parts hg p.1))
  have hprod : (∏ i, (t i)^4) ≤ 100^(4*k) * ∏ i, (quota (t i)+1)^4 := by
    calc
      _ ≤ ∏ i, (100 * (quota (t i)+1))^4 := by
        exact Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (by unfold quota; omega) _
      _ = _ := by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_mul]
  rw [choices_card] at hc
  calc
    _ ≤ _ := Nat.mul_le_mul_left (k/5).factorial hprod
    _ = 100^(4*k) * ((k/5).factorial * ∏ i, (quota (t i)+1)^4) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end FiveClass

-- Abundant
namespace FiveClass
open Multiset
variable {α : Type} {c : α → ZMod 5}
variable {s : Multiset α} {P : Multiset (Multiset α)}

lemma pos_of_part (hp : P ∈ Parts c s) (hs : s ≠ 0) : 0 < P.card :=
  Multiset.card_pos.mpr (fun he => hs (by simpa [he] using hp.2.symm))

private lemma three_parts {A B D : Multiset (ZMod 5)}
    (h : s.map c = A + B + D) (ha : A.sum = 0) (hb : B.sum = 0) (hd : D.sum = 0)
    (hpa : 0 < A.card) (hpb : 0 < B.card) (hpd : 0 < D.card) :
    ∃ P ∈ Parts c s, 3 ≤ P.card := by
  obtain ⟨t,d,rfl,ht,hD⟩ := lift_sum c h
  obtain ⟨a,b,rfl,hA,hB⟩ := lift_sum c ht
  obtain ⟨P,hP⟩ := parts_exist (s := a) (c := c) (by rw [weight,hA,ha])
  obtain ⟨Q,hQ⟩ := parts_exist (s := b) (c := c) (by rw [weight,hB,hb])
  obtain ⟨R,hR⟩ := parts_exist (s := d) (c := c) (by rw [weight,hD,hd])
  have := pos_of_part hP (Multiset.card_pos.mp (by simpa [← hA] using hpa))
  have := pos_of_part hQ (Multiset.card_pos.mp (by simpa [← hB] using hpb))
  have := pos_of_part hR (Multiset.card_pos.mp (by simpa [← hD] using hpd))
  exact ⟨_,parts_add (parts_add hP hQ) hR, by simp only [card_add]; omega⟩

private lemma no_two_colors {g h : ZMod 5} (hg : g ≠ 0) (hh : h ≠ 0) (hne : g ≠ h)
    (hl : Level c s) (hs : s.map c = replicate 5 g + replicate 5 h) : False := by
  obtain ⟨a,b,hab,ha,hb⟩ := lift_sum c hs
  have hp : Packet c a := packet_five hg
    (fun x hx => eq_of_mem_replicate (ha ▸ mem_map_of_mem c hx : c x ∈ replicate 5 g))
    (by simpa using congrArg Multiset.card ha)
  have hq : Packet c b := packet_five hh
    (fun x hx => eq_of_mem_replicate (hb ▸ mem_map_of_mem c hx : c x ∈ replicate 5 h))
    (by simpa using congrArg Multiset.card hb)
  have ht : ∀ P ∈ Parts c s, 3 ≤ P.card → False := by
    intro P hP h3
    subst s
    have h2 := hl _ hP _ (parts_add hp.parts hq.parts)
    simp only [card_add,card_singleton] at h2
    omega
  let B (i j : ℕ) := replicate i g + replicate j h
  have comb (i j k l u v : ℕ) (he : i+k+u = 5) (he' : j+l+v = 5)
      (h1 : i • g + j • h = 0) (h2 : k • g + l • h = 0) (h3 : u • g + v • h = 0)
      (p1 : 0 < i+j) (p2 : 0 < k+l) (p3 : 0 < u+v) : False := by
    have eq : s.map c = B i j + B k l + B u v := by
      unfold B
      rw [hs, ← congrArg (fun n => replicate n g) he, ← congrArg (fun n => replicate n h) he']
      simp only [replicate_add]
      ac_rfl
    obtain ⟨P,hP,hcard⟩ := three_parts eq (by simpa [B] using h1) (by simpa [B] using h2)
      (by simpa [B] using h3) (by simpa [B] using p1) (by simpa [B] using p2)
      (by simpa [B] using p3)
    exact ht P hP hcard
  have cases5 : ∀ g h : ZMod 5, g ≠ 0 → h ≠ 0 → g ≠ h →
      ((1:ℕ) • g + (1:ℕ) • h = 0 ∧ (3:ℕ) • g + (3:ℕ) • h = 0) ∨
      ((3:ℕ) • g + (1:ℕ) • h = 0 ∧ (1:ℕ) • g + (2:ℕ) • h = 0) ∨
      ((1:ℕ) • g + (3:ℕ) • h = 0 ∧ (2:ℕ) • g + (1:ℕ) • h = 0) := by decide
  rcases cases5 g h hg hh hne with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact comb 1 1 1 1 3 3 rfl rfl h1 h1 h2 (by decide) (by decide) (by decide)
  · exact comb 3 1 1 2 1 2 rfl rfl h1 h2 h2 (by decide) (by decide) (by decide)
  · exact comb 1 3 2 1 2 1 rfl rfl h1 h2 h2 (by decide) (by decide) (by decide)

/-- At most one nonidentity class can occur five or more times. -/
lemma abundant (hl : Level c s) (hz : weight c s = 0) :
    ∃ g : ZMod 5, g ≠ 0 ∧ ∀ h : ZMod 5, h ≠ 0 → h ≠ g → count h (s.map c) ≤ 4 := by
  by_cases h : ∃ g : ZMod 5, g ≠ 0 ∧ 5 ≤ count g (s.map c)
  · obtain ⟨g,hg,h5⟩ := h
    refine ⟨g,hg,?_⟩
    intro v hv hvg
    by_contra h4
    have hsub : replicate 5 g + replicate 5 v ≤ s.map c := by
      refine Multiset.le_iff_count.mpr fun x => ?_
      rw [count_add,count_replicate,count_replicate]
      by_cases hx : g = x
      · subst x
        simpa [hvg] using h5
      by_cases hxx : v = x
      · subst x
        simpa [hx] using (show 5 ≤ count v (s.map c) by omega)
      simp [hx,hxx]
    obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp hsub
    obtain ⟨u,w,hu,he,-⟩ := lift_sum c ht
    have hu0 : weight c u = 0 := by
      rw [weight,he,sum_add,sum_replicate,sum_replicate]
      simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
    exact no_two_colors hg hv (Ne.symm hvg)
      (level_sub hl hz (Multiset.le_iff_exists_add.mpr ⟨w,hu⟩) hu0) he
  · exact ⟨1, by decide, fun v hv _ => Nat.lt_succ_iff.mp
      (Nat.lt_of_not_ge fun hh => h ⟨v,hv,hh⟩)⟩

end FiveClass

-- Arrange
namespace FiveClass
open Multiset

variable {α : Type}

lemma arrange (s : Finset α) (w : α → ℕ) :
    ∃ (n : ℕ) (p : Fin n → α), Function.Injective p ∧ Antitone (w ∘ p) ∧
      (∀ i, p i ∈ s) ∧ ∀ x ∈ s, ∃ i, p i = x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : s.Nonempty
    · obtain ⟨x,hx,hmax⟩ := s.exists_max_image w ht
      obtain ⟨n,p,hp,ha,hm,he⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
      have hnp : x ∉ Set.range p := by
        rintro ⟨i,hi⟩
        exact (Finset.mem_erase.mp (hm i)).1 hi
      refine ⟨n+1,Fin.cons x p, Fin.cons_injective_of_injective hnp hp, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact le_rfl
        · rename_i j
          simpa using hmax _ (Finset.mem_erase.mp (hm j)).2
        · rename_i i
          exact (Nat.not_succ_le_zero i.val hij).elim
        · rename_i i j
          simpa using ha (show i ≤ j from Nat.le_of_succ_le_succ hij)
      · intro i
        cases i using Fin.cases with
        | zero => simpa
        | succ i => simpa using (Finset.mem_erase.mp (hm i)).2
      · intro y hy
        by_cases h : y = x
        · exact ⟨0, by simp [h]⟩
        obtain ⟨i,rfl⟩ := he y (Finset.mem_erase.mpr ⟨h,hy⟩)
        exact ⟨i.succ,by simp⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨0,Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp⟩

lemma numbering (s : Multiset α) (hs : s.card ≤ 20) :
    ∃ u : α → Fin 20, Set.InjOn u {x | x ∈ s} := by
  classical
  have h : Fintype.card s.toFinset ≤ 20 := by
    rw [Fintype.card_coe]
    exact s.toFinset_card_le.trans hs
  let emb := Fintype.equivFin s.toFinset
  let u (x : α) : Fin 20 := if hx : x ∈ s.toFinset then (emb ⟨x,hx⟩).castLE h else 0
  refine ⟨u, ?_⟩
  intro x hx y hy hu
  have hx' : x ∈ s.toFinset := mem_toFinset.mpr hx
  have hy' : y ∈ s.toFinset := mem_toFinset.mpr hy
  simp only [u,dif_pos hx',dif_pos hy'] at hu
  have he : emb ⟨x,hx'⟩ = emb ⟨y,hy'⟩ := Fin.ext (congrArg (@Fin.val 20) hu)
  exact congrArg Subtype.val (emb.injective he)

lemma spread {c : α → ZMod 5} {s : Multiset α} (hs : s ≠ 0) (hz : weight c s = 0)
    (hl : Level c s) (hn : ∀ x ∈ s, c x ≠ 0) :
    ∃ (g : ZMod 5) (a r : Multiset α), g ≠ 0 ∧ s = a+r ∧ a ≠ 0 ∧
      (∀ x ∈ a, c x = g) ∧ (∀ x ∈ r, c x ≠ g) ∧ r.card ≤ 20 := by
  obtain ⟨v,hv,hb⟩ := abundant hl hz
  obtain ⟨g,hg,hg0,hg4⟩ : ∃ g, g ∈ s.map c ∧ g ≠ 0 ∧
      ∀ h : ZMod 5, h ≠ 0 → h ≠ g → (s.map c).count h ≤ 4 := by
    by_cases hh : v ∈ s.map c
    · exact ⟨v,hh,hv,hb⟩
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr hs)
    refine ⟨c x,mem_map_of_mem c hx,hn x hx,fun h hne _ => ?_⟩
    by_cases hh' : h = v
    · subst h
      simp [count_eq_zero_of_notMem hh]
    exact hb h hne hh'
  let p (x : α) := c x = g
  let a := s.filter p
  let r := s.filter (fun x => ¬p x)
  have hr : ∀ x ∈ r, c x ≠ g := fun x hx => (mem_filter.mp hx).2
  have hsum : s = a + r := (filter_add_not p s).symm
  refine ⟨g,a,r,hg0,hsum,?_,fun x hx => (mem_filter.mp hx).2,hr,?_⟩
  · obtain ⟨x,hx,hc⟩ := mem_map.mp hg
    exact card_pos.mp (card_pos_iff_exists_mem.mpr ⟨x, mem_filter.mpr ⟨hx,hc⟩⟩)
  · have hc (h : ZMod 5) : (r.map c).count h ≤ 4 := by
      by_cases hm : h ∈ r.map c
      · obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
        have hsm : r.map c ≤ s.map c := map_le_map (filter_le _ _)
        exact (le_iff_count.mp hsm (c x)).trans
          (hg4 (c x) (hn x (mem_filter.mp hx).1) (hr x hx))
      · simp [count_eq_zero_of_notMem hm]
    calc
      _ = (r.map c).card := (card_map _ _).symm
      _ = ∑ h : ZMod 5, (r.map c).count h :=
        (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).symm
      _ ≤ ∑ _h : ZMod 5, 4 := Finset.sum_le_sum fun h _ => hc h
      _ = 20 := by simp

end FiveClass

-- Names
/-! Relabeling the prime ideals on the support. -/
namespace FiveClass
open Multiset
variable {α β : Type} {c : α → ZMod 5} {d : β → ZMod 5} {s : Multiset α}
variable {P : Multiset (Multiset α)}

lemma part_le {b : Multiset α} (hp : P ∈ Parts c s) (hb : b ∈ P) : b ≤ s := by
  obtain ⟨Q,rfl⟩ := exists_cons_of_mem hb
  exact Multiset.le_iff_exists_add.mpr ⟨Q.sum, by simpa using hp.2.symm⟩

lemma map_weight (f : α → β) (h : ∀ x ∈ s, d (f x) = c x) :
    weight d (s.map f) = weight c s := by
  unfold weight
  rw [map_map, Multiset.map_congr rfl (f := d ∘ f) (g := c) (fun x hx => h x hx)]

lemma Packet.rename (hs : Packet c s) (f : α → β) (h : ∀ x ∈ s, d (f x) = c x) :
    Packet d (s.map f) := by
  refine ⟨by simpa using hs.1,(map_weight f h).trans hs.2.1,?_⟩
  intro t ht hne hwt
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp ht
  obtain ⟨a,b,hab,ha,-⟩ := lift_sum f hu
  have hal : a ≤ s := Multiset.le_iff_exists_add.mpr ⟨b,hab⟩
  have hc : ∀ x ∈ a, d (f x) = c x := fun x hx => h x (mem_of_le hal hx)
  have has : a = s := hs.2.2 a hal (by rintro rfl; simp at ha; simp [← ha] at hne)
    (by rw [← map_weight f hc,ha,hwt])
  rw [← ha, has]

lemma map_total (f : α → β) (P : Multiset (Multiset α)) :
    (P.map (Multiset.map f)).sum = P.sum.map f := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons b P ih => rw [map_cons,sum_cons,sum_cons,map_add,ih]

lemma parts_rename (hp : P ∈ Parts c s) (f : α → β) (h : ∀ x ∈ s, d (f x) = c x) :
    P.map (Multiset.map f) ∈ Parts d (s.map f) := by
  refine ⟨?_,by rw [map_total,hp.2]⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  exact (hp.1 a ha).rename f (fun x hx => h x (mem_of_le (part_le hp ha) hx))

lemma unrename (hp : P ∈ Parts c s) (f : α → β) (g : β → α)
    (h : ∀ x ∈ s, g (f x) = x) :
    (P.map (Multiset.map f)).map (Multiset.map g) = P := by
  rw [map_map]
  refine (Multiset.map_congr rfl (g := id) ?_).trans (map_id _)
  intro a ha
  change (a.map f).map g = a
  rw [map_map]
  exact (Multiset.map_congr rfl (g := id)
    (fun x hx => h x (mem_of_le (part_le hp ha) hx))).trans (map_id _)

lemma ways_rename (f : α → β) (g : β → α) (h : ∀ x ∈ s, d (f x) = c x)
    (hgf : ∀ x ∈ s, g (f x) = x) : ways c s = ways d (s.map f) := by
  refine Set.ncard_congr (fun P _ => P.map (Multiset.map f))
    (fun P hp => parts_rename hp f h) ?_ ?_
  · intro P Q hp hq he
    simpa only [unrename hp f g hgf,unrename hq f g hgf] using
      congrArg (Multiset.map (Multiset.map g)) he
  · intro Q hq
    have hc : ∀ y ∈ s.map f, c (g y) = d y := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      rw [hgf x hx,h x hx]
    have hsg : (s.map f).map g = s := by
      rw [map_map]
      exact (Multiset.map_congr rfl (g := id) hgf).trans (map_id _)
    refine ⟨_, hsg ▸ parts_rename hq g hc, unrename hq g f ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [hgf x hx]

end FiveClass

-- Normalize
namespace FiveClass
open Multiset

variable {α : Type} {c : α → ZMod 5} {g : ZMod 5}
variable {s a r : Multiset α}

private lemma relabel {k : ℕ} (p : Fin (k+1) → α)
    (hp : Function.Injective p) (hG : ∀ i, c (p i) = g)
    (hs : s = a + r) (ha : ∀ x ∈ a, ∃ i, p i = x)
    (hr : ∀ x ∈ r, c x ≠ g) (hb : r.card ≤ 20) :
    ∃ (f : α → Name) (e : Aux), (∀ i, f (p i) = mainName i.val) ∧
      r.map f = otherNames e ∧ (∀ x ∈ s, color g (f x) = c x) ∧
      Set.InjOn f {x | x ∈ s} := by
  classical
  obtain ⟨u,hu⟩ := numbering r hb
  let tag (x : α) : Minor := (u x,c x)
  let f (x : α) : Name :=
    if h : ∃ i, p i = x then mainName h.choose.val else Sum.inr (tag x)
  have fm (i) : f (p i) = mainName i.val := by
    have h : ∃ j, p j = p i := ⟨i,rfl⟩
    rw [show f (p i) = _ from dif_pos h, hp h.choose_spec]
  have fr (x) (hx : x ∈ r) : f x = Sum.inr (tag x) := by
    have h : ¬∃ i, p i = x := by
      rintro ⟨i,rfl⟩
      exact hr _ hx (hG i)
    exact dif_neg h
  let e : Aux := ⟨r.map tag,by simpa using hb⟩
  refine ⟨f,e,fm,?_,?_,?_⟩
  · unfold otherNames
    change _ = (r.map tag).map Sum.inr
    rw [map_map]
    exact Multiset.map_congr rfl fr
  · intro x hx
    rw [hs,mem_add] at hx
    rcases hx with hx|hx
    · obtain ⟨i,rfl⟩ := ha x hx
      rw [fm,hG]
      rfl
    · rw [fr x hx]
      rfl
  · intro x hx y hy he
    change x ∈ s at hx
    change y ∈ s at hy
    rw [hs,mem_add] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · obtain ⟨i,rfl⟩ := ha x hx
      obtain ⟨j,rfl⟩ := ha y hy
      rw [fm,fm] at he
      exact congrArg p (Fin.ext (mainName_inj he))
    · obtain ⟨i,rfl⟩ := ha x hx
      rw [fm,fr y hy] at he
      cases he
    · obtain ⟨j,rfl⟩ := ha y hy
      rw [fr x hx,fm] at he
      cases he
    · rw [fr x hx,fr y hy] at he
      exact hu hx hy (congrArg Prod.fst (Sum.inr.inj he))

lemma normal_form (hs : s ≠ 0) (hz : weight c s = 0) (hl : Level c s)
    (hn : ∀ x ∈ s, c x ≠ 0) :
    ∃ (g : ZMod 5) (e : Aux) (k : ℕ) (t : Fin k → ℕ) (b : ℕ),
      g ≠ 0 ∧ (∀ i, 0 < t i) ∧ Antitone t ∧ (∀ i, t i ≤ b) ∧
      weight (color g) (stock t b e) = 0 ∧ ways c s = ways (color g) (stock t b e) := by
  classical
  obtain ⟨g,a,r,hg,hsum,hane,hga,hr,hb⟩ := spread hs hz hl hn
  obtain ⟨n,p,hp,ha,hm,he⟩ := arrange a.toFinset (fun x => a.count x)
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr hane)
    obtain ⟨i,-⟩ := he x (mem_toFinset.mpr hx)
    exact Fin.elim0 i
  | succ k =>
    have ham (i) : p i ∈ a := mem_toFinset.mp (hm i)
    obtain ⟨f,e,hf,her,hc,hi⟩ := relabel p hp (fun i => hga _ (ham i)) hsum
      (fun x hx => he x (mem_toFinset.mpr hx)) hr hb
    let b := count (p 0) a
    let t (i : Fin k) := count (p i.succ) a
    have hrepr : a = ∑ i, replicate (a.count (p i)) (p i) := by
      calc
        _ = ∑ x ∈ a.toFinset, a.count x • ({x} : Multiset α) :=
          (toFinset_sum_count_nsmul_eq a).symm
        _ = _ := by
          symm
          refine Finset.sum_bij (fun i _ => p i) (fun i _ => hm i)
            (fun _ _ _ _ h => hp h) ?_ (fun i _ => (repeat_unit _ _).symm)
          intro x hx
          obtain ⟨i,rfl⟩ := he x hx
          exact ⟨i,Finset.mem_univ _,rfl⟩
    have image : s.map f = stock t b e := by
      rw [hsum,map_add,her]
      conv_lhs => lhs; rw [hrepr,map_terms]
      simp only [map_replicate,hf]
      rw [Fin.sum_univ_succ,add_assoc]
      rfl
    have : Nonempty α := ⟨p 0⟩
    refine ⟨g,e,k,t,b,hg,fun i => Multiset.count_pos.mpr (ham i.succ),
      fun i j hij => ha (show i.succ ≤ j.succ from Nat.succ_le_succ hij),
      fun i => ha (show (0 : Fin (k+1)) ≤ i.succ from Nat.zero_le _),?_,?_⟩
    · rw [← image,map_weight f hc,hz]
    · rw [← image]
      exact ways_rename f (Function.invFunOn f {x | x ∈ s}) hc (fun _ hx => hi.leftInvOn_invFunOn hx)

end FiveClass

-- Sparse
namespace FiveClass

open Finset

namespace Sparse

noncomputable def w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma w_sum : Summable w := by
  have step (x : ℝ) (hx : 1 ≤ x) : 1 / x ^ 2 + 2 / (x + 1) ≤ 2 / x := by
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
    field_simp
    nlinarith
  have bound (n : ℕ) : (∑ i ∈ range n, w (i + 1)) + 2 / ((n : ℝ) + 1) ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      simpa only [w, Nat.cast_add, Nat.cast_one] using
        step ((n : ℝ) + 1) (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := 2) (fun _ ↦ w_nonneg _) fun n ↦ ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (bound n)

lemma harmonic : ¬ Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℕ) : ℝ)
  have block (N : ℕ) (hN : 0 < N) : (1 : ℝ) / 2 ≤ ∑ i ∈ range N, f (N + i) := by
    calc
      _ = ∑ _i ∈ range N, 1 / ((N : ℝ) + N) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have hp : 0 < (N : ℝ) := by exact_mod_cast hN
        field_simp
        ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi ↦ ?_
        unfold f
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hi' := mem_range.mp hi
        exact_mod_cast (show N + i + 1 ≤ N + N by omega)
  have bound (k : ℕ) : (k : ℝ) / 2 ≤ ∑ i ∈ range (2 ^ k), f i := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_div]; exact sum_nonneg fun i _ ↦ by unfold f; positivity
    | succ k ih =>
      rw [pow_succ, mul_two, sum_range_add, Nat.cast_succ]
      linarith [block (2 ^ k) (by positivity)]
  intro hs
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ∑' n, f n)
  have hu : (k : ℝ) / 2 ≤ ∑' n, f n :=
    (bound k).trans (hs.sum_le_tsum _ (fun _ _ ↦ by positivity))
  linarith

lemma box (k : ℕ) (s : Finset (Fin k → ℕ)) :
    ∑ t ∈ s, ∏ i, w (t i) ≤ (∑' n, w n) ^ k := by
  let u := s.biUnion fun t ↦ univ.image t
  have sub : s ⊆ Fintype.piFinset (fun _ : Fin k ↦ u) := by
    intro t ht
    exact Fintype.mem_piFinset.mpr fun i ↦
      mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  calc
    _ ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin k ↦ u), ∏ i, w (t i) :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ ↦ prod_nonneg fun i _ ↦ w_nonneg _)
    _ = (∑ n ∈ u, w n) ^ k := (sum_pow' u w k).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ w_nonneg _)
      (w_sum.sum_le_tsum u (fun _ _ ↦ w_nonneg _)) _

lemma by_fives (x : ℝ) (hx : 0 ≤ x) :
    Summable fun k : ℕ ↦ x ^ k / ((k / 5).factorial : ℝ) := by
  let enc : ℕ → ℕ × Fin 5 := fun k ↦ (k / 5, ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
  have hinj : Function.Injective enc := by
    intro m n h
    have h₁ : m / 5 = n / 5 := congrArg Prod.fst h
    have h₂ : m % 5 = n % 5 := congrArg (fun p : ℕ × Fin 5 ↦ p.2.val) h
    omega
  have hfin : Summable (fun j : Fin 5 ↦ x ^ j.val) := (hasSum_fintype _).summable
  have hprod := (Real.summable_pow_div_factorial (x ^ 5)).mul_of_nonneg hfin
    (fun n ↦ div_nonneg (pow_nonneg (pow_nonneg hx _) _) (Nat.cast_nonneg _))
    (fun j ↦ pow_nonneg hx _)
  refine (hprod.comp_injective hinj).congr fun k ↦ ?_
  change (x ^ 5) ^ (k / 5) / ((k / 5).factorial : ℝ) * x ^ (k % 5) = _
  rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, Nat.div_add_mod]

abbrev Vec := Σ k : ℕ, Fin k → ℕ

noncomputable def cost (C : ℝ) (v : Vec) : ℝ :=
  C ^ v.1 / ((v.1 / 5).factorial : ℝ) * ∏ i, w (v.2 i)

lemma cost_nonneg {C : ℝ} (hC : 0 ≤ C) (v : Vec) : 0 ≤ cost C v :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ w_nonneg _)

lemma cost_sum {C : ℝ} (hC : 0 ≤ C) : Summable (cost C) := by
  have hp (k : ℕ) : 0 ≤ (fun t : Fin k → ℕ ↦ ∏ i, w (t i)) :=
    fun _ ↦ prod_nonneg fun _ _ ↦ w_nonneg _
  have hs (k : ℕ) := summable_of_sum_le (hp k) (box k)
  refine (summable_sigma_of_nonneg (cost_nonneg hC)).mpr ⟨fun k ↦ (hs k).mul_left (C ^ k / ((k / 5).factorial : ℝ)), ?_⟩
  refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun t ↦ cost_nonneg hC ⟨k,t⟩)
    (fun k ↦ ?_) (by_fives (C * ∑' n, w n) (mul_nonneg hC (tsum_nonneg w_nonneg)))
  change (∑' t : Fin k → ℕ, C ^ k / ((k / 5).factorial : ℝ) * ∏ i, w (t i)) ≤ _
  rw [tsum_mul_left, mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (hp k) (box k)) (by positivity)

-- Use the extra inverse-square weight on a+1 to pay for all possible choices of a.
lemma offset_bound {k : ℕ} (t : Fin k → ℕ) (ht : ∀ i, 0 < t i) :
    1 + ∑ i, t i ≤ 2 ^ k * ∏ i, t i := by
  have h (s : Finset (Fin k)) : 1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi]
      have hp : 1 ≤ ∏ j ∈ s, (1 + t j) := by omega
      nlinarith [Nat.mul_le_mul_left (t i) hp]
  calc
    _ ≤ ∏ i, (1 + t i) := h univ
    _ ≤ ∏ i, (2 * t i) := prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ by have := ht i; omega)
    _ = _ := by rw [prod_mul_distrib]; simp

lemma arith {A B k a m : ℕ} {t : Fin k → ℕ}
    (ht : ∀ i, 0 < t i) (ha : a ≤ A * (1 + ∑ i, t i))
    (hm : (k / 5).factorial * (∏ i, (t i)^4) ≤ B^(4*k) * m) :
    (k / 5).factorial * (∏ i, t i)^2 * (a + 1)^2 ≤
      (2^2 * B^4)^k * (A + 1)^2 * m := by
  have hq : a + 1 ≤ (A + 1) * (2 ^ k * ∏ i, t i) := by
    refine le_trans ?_ (Nat.mul_le_mul_left (A + 1) (offset_bound t ht))
    rw [add_mul, one_mul]
    omega
  rw [prod_pow] at hm
  calc
    _ ≤ (k / 5).factorial * (∏ i, t i)^2 * ((A + 1) * (2 ^ k * ∏ i, t i))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
    _ = (k / 5).factorial * (∏ i, t i)^4 * ((A + 1)^2 * (2^2)^k) := by
      rw [← pow_mul 2 2 k, Nat.mul_comm 2 k, pow_mul 2 k 2]
      ring
    _ ≤ B^(4*k) * m * ((A + 1)^2 * (2^2)^k) := Nat.mul_le_mul_right _ hm
    _ = _ := by rw [mul_pow (2^2) (B^4) k, pow_mul B]; ring

abbrev Index (E : Type) := Vec × ℕ × E

noncomputable def mass {E : Type} (A B : ℕ) (p : Index E) : ℝ :=
  cost (↑(2^2 * B^4 : ℕ)) p.1 * (w (p.2.1 + 1) * (↑(A + 1 : ℕ) : ℝ)^2)

lemma mass_sum {E : Type} [Finite E] (A B : ℕ) : Summable (mass (E := E) A B) := by
  let := Fintype.ofFinite E
  have hE : Summable (fun _ : E ↦ (↑(A + 1 : ℕ) : ℝ)^2) := (hasSum_fintype _).summable
  have hq : Summable (fun a : ℕ ↦ w (a + 1)) := w_sum.comp_injective Nat.succ_injective
  have haux := hq.mul_of_nonneg hE (fun _ ↦ w_nonneg _) (fun _ ↦ sq_nonneg _)
  have hC : (0 : ℝ) ≤ ↑(2^2 * B^4 : ℕ) := Nat.cast_nonneg _
  exact (cost_sum hC).mul_of_nonneg haux (cost_nonneg hC)
    (fun _ ↦ mul_nonneg (w_nonneg _) (sq_nonneg _))

lemma pay {E : Type} (e : E) {A B k a m : ℕ} {t : Fin k → ℕ}
    (hm₀ : 0 < m) (ht : ∀ i, 0 < t i) (ha : a ≤ A * (1 + ∑ i, t i))
    (hm : (k / 5).factorial * (∏ i, (t i)^4) ≤ B^(4*k) * m) :
    1 / (m : ℝ) ≤ mass A B (⟨k,t⟩, a, e) := by
  have hp : 0 < ∏ i, t i := prod_pos fun i _ ↦ ht i
  have hf := Nat.factorial_pos (k / 5)
  simp only [mass, cost, w, prod_div_distrib, prod_const_one, prod_pow, ← prod_natCast]
  rw [div_mul_div_comm, mul_one, one_div_mul_eq_div, div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast arith ht ha hm

end Sparse

open Sparse

/-- An injective selection of codes bounds the sum over distinct positive counts. -/
theorem sparse_sum {E : Type} [Finite E] (F : ∀ k : ℕ, (Fin k → ℕ) → ℕ → E → ℕ)
    (S : Set ℕ) (hp : ∀ m ∈ S, 0 < m)
    (h : ∀ m ∈ S, ∃ (k : ℕ) (t : Fin k → ℕ) (a : ℕ) (e : E),
      (∀ i, 0 < t i) ∧ a ≤ 100 * (1 + ∑ i, t i) ∧
      (k / 5).factorial * (∏ i, (t i)^4) ≤ 100^(4*k) * m ∧ F k t a e = m) :
    Summable (fun i : S => 1 / (i.val : ℝ)) := by
  let decode : Index E → ℕ := fun p ↦ F p.1.1 p.1.2 p.2.1 p.2.2
  have rep (i : S) : ∃ p : Index E, decode p = i.val ∧
      1 / (i.val : ℝ) ≤ mass 100 100 p := by
    obtain ⟨k,t,a,e,ht,ha,hm,he⟩ := h _ i.property
    exact ⟨(⟨k,t⟩, a, e), he, pay e (hp _ i.property) ht ha hm⟩
  let code := fun i ↦ (rep i).choose
  have eqn (i : S) : decode (code i) = i.val := (rep i).choose_spec.1
  have hle (i : S) : 1 / (i.val : ℝ) ≤ mass 100 100 (code i) := (rep i).choose_spec.2
  have hinj : Function.Injective code := by
    intro m n hmn
    exact Subtype.ext ((eqn m).symm.trans ((congrArg decode hmn).trans (eqn n)))
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
    ((mass_sum 100 100).comp_injective hinj)

lemma gaps {S : Set ℕ} (hs : Summable (fun i : S => 1 / (i.val : ℝ))) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ m ∉ S := by
  by_contra! h
  let a : ℕ → S := fun i => ⟨i + N + 1,h _ (by omega)⟩
  have ha : Function.Injective a := by
    intro i j e
    have he : i + N + 1 = j + N + 1 := congrArg Subtype.val e
    omega
  apply harmonic
  rw [← summable_nat_add_iff N]
  have hs' := hs.comp_injective ha
  exact hs'.congr (fun _ => rfl)

end FiveClass

-- Obstruction
namespace FiveClass
open Multiset

lemma ways_zero {α : Type} (c : α → ZMod 5) : ways c 0 = 1 := by
  have h : Parts c 0 = {0} := by
    ext P
    constructor
    · intro hP
      change P = 0
      by_contra h
      obtain ⟨b,hb⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr h)
      have hl : b ≤ 0 := part_le hP hb
      exact (hP.1 b hb).1 (eq_of_le_of_card_le hl (by simp))
    · rintro rfl
      exact parts_zero c
  rw [ways,h,Set.ncard_singleton]

/-- Union over all choices of labels and class maps. -/
def counts : Set ℕ := {m | 0 < m ∧ ∃ (α : Type) (c : α → ZMod 5) (s : Multiset α),
    weight c s = 0 ∧ Level c s ∧ ways c s = m}

/-- Even the union of the attainable counts has convergent reciprocal sum. -/
theorem counts_summable : Summable (fun m : counts => 1 / (m.val : ℝ)) := by
  apply sparse_sum readCode counts (fun _ h => h.1)
  intro m h
  obtain ⟨hm,α,c,s,hz,hl,hw⟩ := h
  obtain ⟨r,hr,hz',hw',hn⟩ := remove_trivial c s
  by_cases he : r = 0
  · have hm1 : m = 1 := by rw [← hw,← hw',he,ways_zero]
    rw [hm1]
    refine ⟨0,Fin.elim0,0,(0,⟨0,by simp⟩),fun i => Fin.elim0 i, Nat.zero_le _, ?_,by simp [readCode]⟩
    simp
  obtain ⟨g,e,k,t,a,hg,ht,ha,hb,h0,hways⟩ :=
    normal_form he (hz'.trans hz) (level_sub hl hz hr (hz'.trans hz)) hn
  have eq : ways (color g) (stock t a e) = m := hways.symm.trans (hw'.trans hw)
  have hgrowth := growth hg ht ha hb h0 (by rwa [eq])
  obtain ⟨b,hb',hcap⟩ := cap (show color g (mainName 0) ≠ 0 from hg) (extras t e) a
  refine ⟨k,t,b,(g,e),ht,?_,?_,?_⟩
  · have := extras_size t e
    omega
  · rwa [eq] at hgrowth
  · simpa only [readCode,if_neg hg,stock] using hcap.symm.trans eq

end FiveClass

-- Transfer
/-! Passing from ordinary factorizations to partitions of the divisor. -/

namespace FiveClass
open Multiset
variable {A P : Type} [CommMonoidWithZero A]

def factorsOf (a : A) : Set (Multiset A) :=
  {m | (∀ b ∈ m, Irreducible b) ∧ m.prod = a}

/-- A reduced monoid with a faithful divisor map into zero-sum multisets. -/
structure DivisorModel (A P : Type) [CommMonoidWithZero A] where
  c : P → ZMod 5
  D : A → Multiset P
  unit : ∀ a : A, IsUnit a ↔ a = 1
  one : D 1 = 0
  mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → D (a * b) = D a + D b
  inj : ∀ {a b}, a ≠ 0 → b ≠ 0 → D a = D b → a = b
  zero_sum : ∀ {a}, a ≠ 0 → weight c (D a) = 0
  realize : ∀ {a}, a ≠ 0 → ∀ s ≤ D a, weight c s = 0 → ∃ b, b ≠ 0 ∧ D b = s

namespace DivisorModel
variable (F : DivisorModel A P) {a : A}

lemma empty_iff [Nontrivial A] (ha : a ≠ 0) : F.D a = 0 ↔ IsUnit a := by
  rw [F.unit]
  exact ⟨fun he => F.inj ha one_ne_zero (he.trans F.one.symm),fun h => h.symm ▸ F.one⟩

section
variable [Nontrivial A] [NoZeroDivisors A]

lemma packet_iff (ha : a ≠ 0) : Irreducible a ↔ Packet F.c (F.D a) := by
  constructor
  · intro hi
    refine ⟨fun h => hi.not_isUnit ((F.empty_iff ha).mp h),F.zero_sum ha,?_⟩
    intro s hs hne hz
    obtain ⟨t,he⟩ := Multiset.le_iff_exists_add.mp hs
    obtain ⟨b,hb,eb⟩ := F.realize ha s hs hz
    have ht : t ≤ F.D a := Multiset.le_iff_exists_add.mpr ⟨s,he.trans (add_comm _ _)⟩
    have hzt : weight F.c t = 0 := by simpa [he,hz] using F.zero_sum ha
    obtain ⟨d,hd,ed⟩ := F.realize ha t ht hzt
    have e : a = b * d := F.inj ha (mul_ne_zero hb hd) (by rw [F.mul hb hd,eb,ed,he])
    rcases hi.isUnit_or_isUnit e with hu|hu
    · exact (hne (eb.symm.trans ((F.empty_iff hb).mpr hu))).elim
    · rw [he,← ed,(F.empty_iff hd).mpr hu,add_zero]
  · intro h
    refine ⟨fun hu => h.1 ((F.empty_iff ha).mpr hu),?_⟩
    intro b d he
    have hb : b ≠ 0 := fun e => ha (by rw [he,e,zero_mul])
    have hd : d ≠ 0 := fun e => ha (by rw [he,e,mul_zero])
    by_cases hu : IsUnit b
    · exact Or.inl hu
    have e := h.2.2 (F.D b) (Multiset.le_iff_exists_add.mpr
      ⟨F.D d,by rw [he,F.mul hb hd]⟩) (fun h => hu ((F.empty_iff hb).mp h)) (F.zero_sum hb)
    have ed : F.D b + F.D d = F.D b + 0 := by
      rw [← F.mul hb hd,← he,add_zero,e]
    exact Or.inr ((F.empty_iff hd).mp (add_left_cancel ed))

lemma total {m : Multiset A} (hi : ∀ b ∈ m, Irreducible b) :
    m.prod ≠ 0 ∧ (m.map F.D).sum = F.D m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp [F.one]
  | cons b m ih =>
    have hb := (hi b (mem_cons_self _ _)).ne_zero
    obtain ⟨hm,he⟩ := ih (fun x hx => hi x (mem_cons_of_mem hx))
    rw [prod_cons,map_cons,sum_cons,F.mul hb hm,he]
    exact ⟨mul_ne_zero hb hm,rfl⟩

lemma partition {m : Multiset A} (hm : m ∈ factorsOf a) :
    m.map F.D ∈ Parts F.c (F.D a) := by
  refine ⟨?_, (F.total hm.1).2.trans (congrArg F.D hm.2)⟩
  intro s hs
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hs
  exact (F.packet_iff (hm.1 b hb).ne_zero).mp (hm.1 b hb)

end

open Classical in
noncomputable def recover (s : Multiset P) : A :=
  if h : ∃ b, b ≠ 0 ∧ F.D b = s then h.choose else 1

lemma recovered {s : Multiset P} (h : ∃ b, b ≠ 0 ∧ F.D b = s) :
    F.recover s ≠ 0 ∧ F.D (F.recover s) = s := by
  rw [recover,dif_pos h]
  exact h.choose_spec

lemma invert {m : Multiset A} (hm : m ∈ factorsOf a) :
    (m.map F.D).map F.recover = m := by
  rw [map_map]
  refine (Multiset.map_congr rfl (g := id) ?_).trans (map_id _)
  intro b hb
  have ne := (hm.1 b hb).ne_zero
  obtain ⟨hn,he⟩ := F.recovered ⟨b,ne,rfl⟩
  exact F.inj hn ne he

variable [Nontrivial A] [NoZeroDivisors A]

lemma lift_parts (ha : a ≠ 0) {Q : Multiset (Multiset P)}
    (hq : Q ∈ Parts F.c (F.D a)) :
    Q.map F.recover ∈ factorsOf a ∧ (Q.map F.recover).map F.D = Q := by
  have hl : ∀ s ∈ Q, F.recover s ≠ 0 ∧ F.D (F.recover s) = s :=
    fun s hs => F.recovered (F.realize ha s (part_le hq hs) (hq.1 s hs).2.1)
  have he : (Q.map F.recover).map F.D = Q := by
    rw [map_map]
    exact (Multiset.map_congr rfl (g := id) (fun s hs => (hl s hs).2)).trans (map_id _)
  have hi : ∀ b ∈ Q.map F.recover, Irreducible b := by
    intro b hb
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hb
    apply (F.packet_iff (hl s hs).1).mpr
    rw [(hl s hs).2]
    exact hq.1 s hs
  obtain ⟨hn,hs⟩ := F.total hi
  refine ⟨⟨hi,F.inj hn ha ?_⟩,he⟩
  rw [← hs,he,hq.2]

theorem translate (ha : a ≠ 0)
    (hl : ∀ m ∈ factorsOf a, ∀ n ∈ factorsOf a, Multiset.card m = Multiset.card n) :
    Level F.c (F.D a) ∧ ways F.c (F.D a) = (factorsOf a).ncard := by
  constructor
  · intro Q hq R hr
    simpa using hl _ (F.lift_parts ha hq).1 _ (F.lift_parts ha hr).1
  · symm
    refine Set.ncard_congr (fun m _ => m.map F.D) (fun m hm => F.partition hm) ?_ ?_
    · intro m n hm hn he
      simpa only [F.invert hm,F.invert hn] using congrArg (Multiset.map F.recover) he
    · intro Q hq
      exact ⟨_,(F.lift_parts ha hq).1,(F.lift_parts ha hq).2⟩

end DivisorModel
end FiveClass

-- Coordinates
namespace FiveClass

theorem five_coordinates {G : Type} [Group G] [Fintype G] (hc : Fintype.card G = 5) :
    ∃ f : G → ZMod 5, (∀ x, f x = 0 ↔ x = 1) ∧ ∀ x y, f (x*y) = f x + f y := by
  have hn : Nat.card G = 5 := Nat.card_eq_fintype_card.trans hc
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : IsCyclic G := isCyclic_of_prime_card hn
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  have ho := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hn
  have hex : ∀ x : G, ∃! i : ZMod 5, x = g ^ i.val := by
    intro x
    exact (congrArg (fun n => ∃! i : ZMod n, x = g ^ i.val) hc).mp
      (IsCyclic.unique_zpow_zmod hg x)
  choose f hf using fun x => (hex x).exists
  refine ⟨f,fun x => ⟨fun h => by simpa [h] using hf x,fun h =>
    (hex x).unique (hf x) (by simpa using h)⟩,?_⟩
  intro x y
  apply (hex (x*y)).unique (hf _)
  have hp (n : ℕ) : g ^ (n % 5) = g ^ n := by rw [← ho,pow_mod_orderOf]
  rw [ZMod.val_add,hp,pow_add,← hf,← hf]

end FiveClass

-- IdealModel
/-! The model uses the prime ideals themselves as distinct labels. -/
namespace FiveClass
open Multiset UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- An additive class map on nonzero ideals with the principal ideals as its kernel
induces the required divisor model on associate classes. -/
noncomputable def modelOfClass (f : (Ideal R)⁰ → ZMod 5)
    (hp : ∀ J, f J = 0 ↔ J.val.IsPrincipal)
    (hm : ∀ J K, f (J*K) = f J + f K) : DivisorModel (Associates R) (Ideal R) := by
  classical
  let p : Associates R → Ideal R := fun a => (Ideal.associatesEquivIsPrincipal R a).val
  have pinj : Function.Injective p := fun _ _ e =>
    (Ideal.associatesEquivIsPrincipal R).injective (Subtype.ext e)
  have p0 : p 0 = 0 := Ideal.associatesEquivIsPrincipal_map_zero
  have p1 : p 1 = 1 := Ideal.associatesEquivIsPrincipal_map_one
  have pn : ∀ {a}, a ≠ 0 → p a ≠ 0 := fun {_} h e => h (pinj (e.trans p0.symm))
  let c := fun I : Ideal R => if h : I ≠ 0 then f ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩ else 0
  have wc : ∀ (s : Multiset (Ideal R)) (hs : s.prod ≠ 0),
      weight c s = f ⟨s.prod,mem_nonZeroDivisors_of_ne_zero hs⟩ := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro hs
      have h1 : f 1 = 0 := by simpa using (hm 1 1).symm
      rw [weight_zero,← h1]
      exact congrArg f (Subtype.ext Multiset.prod_zero.symm)
    | cons I s ih =>
      intro hs
      rw [prod_cons] at hs
      have hi : I ≠ 0 := fun e => hs (by rw [e,zero_mul])
      have ht : s.prod ≠ 0 := fun e => hs (by rw [e,mul_zero])
      rw [weight_cons,ih ht]
      have ec : c I = f ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩ := dif_pos hi
      rw [ec,← hm]
      exact congrArg f (Subtype.ext (prod_cons I s).symm)
  have w0 (s : Multiset (Ideal R)) (hs : s.prod ≠ 0) :
      weight c s = 0 ↔ s.prod.IsPrincipal := by rw [wc s hs,hp]
  refine ⟨c,fun a => normalizedFactors (p a),Associates.isUnit_iff_eq_one,
    by rw [p1,normalizedFactors_one],?_,?_,?_,?_⟩
  · intro a b ha hb
    have pm : p (a*b) = p a * p b := Ideal.associatesEquivIsPrincipal_mul a b
    rw [pm,normalizedFactors_mul (pn ha) (pn hb)]
  · intro a b ha hb e
    apply pinj
    exact (Ideal.prod_normalizedFactors_eq_self (pn ha)).symm.trans
      ((congrArg Multiset.prod e).trans (Ideal.prod_normalizedFactors_eq_self (pn hb)))
  · intro a ha
    have eq := Ideal.prod_normalizedFactors_eq_self (pn ha)
    apply (w0 _ (ne_of_eq_of_ne eq (pn ha))).mpr
    rw [eq]
    exact (Ideal.associatesEquivIsPrincipal R a).property
  · intro a ha s hs hz
    have hsub : s ⊆ normalizedFactors (p a) := fun _ h => mem_of_le hs h
    have hn := prod_ne_zero_of_subset_normalizedFactors hsub
    have hpr := (w0 s hn).mp hz
    let b := (Ideal.associatesEquivIsPrincipal R).symm ⟨s.prod,hpr⟩
    have eb : p b = s.prod := congrArg Subtype.val
      ((Ideal.associatesEquivIsPrincipal R).apply_symm_apply ⟨s.prod,hpr⟩)
    exact ⟨b,fun e => hn (by rw [← eb,e,p0]),by rw [eb,normalizedFactors_prod_eq_self_of_subset hsub]⟩

end FiveClass

-- General
namespace FiveClass
open scoped nonZeroDivisors

/-- Positive factorization counts on elements all of whose factorizations have
the same length. -/
def attained (R : Type) [CommRing R] : Set ℕ :=
  {m | 0 < m ∧ ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x ∧ (factorsOf (Associates.mk x)).ncard = m ∧
    ∀ M ∈ factorsOf (Associates.mk x), ∀ N ∈ factorsOf (Associates.mk x), M.card = N.card}

variable {R G : Type} [CommRing R] [IsDedekindDomain R] [Group G] [Fintype G]

theorem attained_subset (q : (Ideal R)⁰ →* G)
    (ker : ∀ J, q J = 1 ↔ J.val.IsPrincipal) (hc : Fintype.card G = 5) :
    attained R ⊆ counts := by
  obtain ⟨f,hf,hm⟩ := five_coordinates hc
  let F := modelOfClass (R := R) (fun I => f (q I))
    (fun I => (hf _).trans (ker I)) (fun I J => by rw [map_mul,hm])
  rintro m ⟨hpos,x,hx,-,hn,hl⟩
  have hne := Associates.mk_ne_zero.mpr hx
  obtain ⟨hl',hn'⟩ := F.translate hne hl
  exact ⟨hpos,Ideal R,F.c,_,F.zero_sum hne,hl',hn'.trans hn⟩

theorem reciprocal_sum (q : (Ideal R)⁰ →* G)
    (ker : ∀ J, q J = 1 ↔ J.val.IsPrincipal) (hc : Fintype.card G = 5) :
    Summable (fun m : attained R => 1 / (m.val : ℝ)) := by
  let f : attained R → counts := fun m => ⟨m.val,attained_subset q ker hc m.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : counts => x.val) h)
  have hs := counts_summable.comp_injective hi
  exact hs.congr (fun _ => rfl)

/-- Every such five-class domain omits infinitely many positive counts.
The same missing integers work for all these domains. -/
theorem missing_count (q : (Ideal R)⁰ →* G)
    (ker : ∀ J, q J = 1 ↔ J.val.IsPrincipal) (hc : Fintype.card G = 5) :
    ¬ ∀ m : ℕ, 1 ≤ m → ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x ∧ (factorsOf (Associates.mk x)).ncard = m ∧
      ∀ M ∈ factorsOf (Associates.mk x), ∀ N ∈ factorsOf (Associates.mk x), M.card = N.card := by
  intro hall
  obtain ⟨m,hm,hn⟩ := gaps counts_summable 0
  exact hn (attained_subset q ker hc ⟨hm,hall m hm⟩)

end FiveClass

-- ArithmeticCore
namespace FiveClass.Minus47
open NumberField Module

/-- In rank two, the determinant on (1,x) is the field discriminant
times the square of the change-of-basis determinant. -/
theorem trace_norm_matrix {K : Type} [Field K] [NumberField K]
    (b : Basis (Fin 2) ℤ (𝓞 K)) (x : 𝓞 K) :
    ∃ m : ℤ, (Algebra.trace ℤ (𝓞 K) x) ^ 2 - 4 * Algebra.norm ℤ x =
      m ^ 2 * (Algebra.traceMatrix ℤ (⇑b)).det := by
  classical
  let v : Fin 2 → 𝓞 K := ![1, x]
  refine ⟨(b.toMatrix v).det, ?_⟩
  have he := congrArg Matrix.det (Algebra.traceMatrix_of_matrix_vecMul (⇑b) (b.toMatrix v))
  rw [Basis.toMatrix_map_vecMul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at he
  have h : (Algebra.traceMatrix ℤ v).det =
      (Algebra.trace ℤ (𝓞 K) x) ^ 2 - 4 * Algebra.norm ℤ x := by
    rw [Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul,
      Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b, map_one, map_mul,
      Matrix.trace_fin_two, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, if_true]
    ring
  rw [← h,he]
  ring

/-- The discriminant −47 has no nontrivial integer square divisor. -/
lemma square_divisor {m d : ℤ} (h : -47 = m ^ 2 * d) : d = -47 := by
  have hd : d ∣ (-47 : ℤ) := ⟨m ^ 2, by linarith⟩
  have hn : d.natAbs ∣ 47 := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
  have hneg : d < 0 := by
    by_contra! h'
    linarith [mul_nonneg (sq_nonneg m) h']
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 47)).mp hn with h1|h47
  · have : d = -1 := by omega
    subst d
    have hl : -6 ≤ m := by nlinarith
    have hu : m ≤ 6 := by nlinarith
    nlinarith
  · omega

lemma no_norm_two {n m t : ℤ} (he : t ^ 2 - 4 * n = m ^ 2 * (-47)) :
    n.natAbs ≠ 2 := by
  intro h
  have hn : n ≤ 2 := by omega
  have hm0 : m = 0 := by
    by_contra h'
    have : 1 ≤ m ^ 2 := by nlinarith [sq_pos_of_ne_zero h']
    nlinarith [sq_nonneg t]
  rw [hm0] at he
  have hl : -2 ≤ t := by nlinarith
  have hu : t ≤ 2 := by nlinarith
  have hn' : n = 2 := by
    have : n ≥ 0 := by nlinarith [sq_nonneg t]
    omega
  interval_cases t <;> norm_num [hn'] at he

end FiveClass.Minus47

-- QuadraticExample
namespace FiveClass.Minus47
open NumberField Module

/-- The companion equation forces the trace and both norms, even without knowing
an integral basis explicitly. -/
lemma integral_data {K : Type} [Field K] [NumberField K] (hr : finrank ℚ K = 2)
    (y : 𝓞 K) (hy : y ^ 2 - 9 * y + 32 = 0) : Algebra.trace ℤ (𝓞 K) y = 9 ∧
      Algebra.norm ℤ y = 32 ∧ Algebra.norm ℤ (y - 2) = 18 := by
  classical
  let b := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hr)
  let M := Algebra.leftMulMatrix b y
  have hm : M ^ 2 - 9 * M + 32 = 0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      using congrArg (Algebra.leftMulMatrix b) hy
  have d := congrArg (fun U : Matrix (Fin 2) (Fin 2) ℤ => U 0 0) hm
  have e := congrArg (fun U : Matrix (Fin 2) (Fin 2) ℤ => U 0 1) hm
  norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.ofNat_apply] at d e
  have hne : M 0 1 ≠ 0 := by
    intro h
    rw [h] at d
    nlinarith [sq_nonneg (2 * M 0 0 - 9)]
  have htr : M 0 0 + M 1 1 = 9 := by
    apply mul_right_cancel₀ hne
    linear_combination e
  rw [Algebra.trace_eq_matrix_trace b,Algebra.norm_eq_matrix_det b,
      Algebra.norm_eq_matrix_det b,map_sub,map_ofNat]
  change M.trace = 9 ∧ M.det = 32 ∧ (M-2).det = 18
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.det_fin_two]
  refine ⟨htr,?_,?_⟩
  · linear_combination M 0 0 * htr - d
  · norm_num [Matrix.ofNat_apply]
    linear_combination (M 0 0 - 2) * htr - d

open Polynomial

private lemma quadratic_degree (R : Type) [CommRing R] [Nontrivial R] :
    degree (C (9 : R) * X - C 32) < ↑(2 : ℕ) := by
  apply lt_of_le_of_lt (degree_sub_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
  · exact lt_of_le_of_lt degree_C_le (by norm_num)

private noncomputable def defining : ℚ[X] := X ^ 2 - (C 9 * X - C 32)

private lemma monic_defining : defining.Monic := monic_X_pow_sub (quadratic_degree ℚ)

private lemma degree_defining : defining.natDegree = 2 := by
  apply natDegree_eq_of_degree_eq_some
  unfold defining
  rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact quadratic_degree ℚ

private lemma irreducible_defining : Irreducible defining := by
  have hn : defining ≠ 1 := by
    intro h
    have := degree_defining
    simp [h] at this
  apply (monic_defining.irreducible_iff_lt_natDegree_lt hn).mpr
  intro q hq hd hdiv
  rw [degree_defining,Finset.mem_Ioc] at hd
  have hqd : q.natDegree = 1 := by omega
  rw [hq.eq_X_add_C hqd,← sub_neg_eq_add,← C_neg] at hdiv
  have hz := dvd_iff_isRoot.mp hdiv
  simp only [IsRoot,defining,eval_sub,eval_pow,eval_X,eval_mul,eval_C] at hz
  nlinarith [sq_nonneg (2 * (-q.coeff 0) - 9)]

theorem quadratic_example :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
      ∃ y : 𝓞 K, y ^ 2 - 9 * y + 32 = 0 := by
  have : Fact (Irreducible defining) := ⟨irreducible_defining⟩
  have : Module.Finite ℚ (AdjoinRoot defining) := monic_defining.finite_adjoinRoot
  have : NumberField (AdjoinRoot defining) := NumberField.of_module_finite ℚ _
  have hr : finrank ℚ (AdjoinRoot defining) = 2 :=
    (AdjoinRoot.powerBasis' monic_defining).finrank.trans degree_defining
  let x := AdjoinRoot.root defining
  have hx : x ^ 2 - 9 * x + 32 = 0 := by
    have he : aeval x defining = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    change aeval x (X ^ 2 - (C (9 : ℚ) * X - C 32)) = 0 at he
    simp only [map_sub,map_mul,map_pow,aeval_X,map_ofNat] at he
    linear_combination he
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 2 - (C 9 * X - C 32),monic_X_pow_sub (quadratic_degree ℤ),?_⟩
    rw [← Polynomial.aeval_def]
    simp only [map_sub,map_mul,map_pow,aeval_X,map_ofNat]
    linear_combination hx
  let y : 𝓞 (AdjoinRoot defining) := ⟨x,hi⟩
  refine ⟨AdjoinRoot defining,inferInstance,this,hr,y,?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_add,map_sub,map_pow,map_mul,map_ofNat,map_ofNat,map_zero]
  exact hx

end FiveClass.Minus47

-- Arithmetic
namespace FiveClass.Minus47
open NumberField Module

/-- The quadratic example has discriminant −47 in an integral basis. No element
of its ring of integers can have norm of absolute value two. -/
theorem arithmetic :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      finrank ℚ K = 2 ∧
      (∃ b : Basis (Fin 2) ℤ (𝓞 K), (Algebra.traceMatrix ℤ (⇑b)).det = -47) ∧
      (∀ x : 𝓞 K, (Algebra.norm ℤ x).natAbs ≠ 2) ∧
      ∃ y : 𝓞 K, y ^ 2 - 9 * y + 32 = 0 ∧
        Algebra.norm ℤ y = 32 ∧ Algebra.norm ℤ (y - 2) = 18 := by
  classical
  obtain ⟨K,f,nf,hr,y,hy⟩ := quadratic_example
  obtain ⟨ht,hn,hw⟩ := integral_data hr y hy
  let b := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hr)
  obtain ⟨m,hm⟩ := trace_norm_matrix b y
  rw [ht,hn] at hm
  have hd : (Algebra.traceMatrix ℤ (⇑b)).det = -47 :=
    square_divisor (m := m) (by norm_num at hm; exact hm)
  refine ⟨K,f,nf,hr,⟨b,hd⟩,?_,y,hy,hn,hw⟩
  intro x
  obtain ⟨k,hk⟩ := trace_norm_matrix b x
  rw [hd] at hk
  exact no_norm_two hk

end FiveClass.Minus47

-- SmallNorm
namespace FiveClass.Minus47
open NumberField Ideal Module
open scoped nonZeroDivisors

/-- Properties of the absolute ideal norm used in the degree-two calculation. -/
structure NormFacts (K : Type) [Field K] [NumberField K] where
  N : Ideal (𝓞 K) →*₀ ℕ
  one : ∀ {I}, N I = 1 ↔ I = ⊤
  pos : ∀ I : (Ideal (𝓞 K))⁰, 0 < N I.val
  principal : ∀ x, N (Ideal.span {x}) = (Algebra.norm ℤ x).natAbs
  degree : ∀ p : ℕ, N (Ideal.span {(p : 𝓞 K)}) = p ^ 2
  prime : ∀ {I}, (N I).Prime → I.IsPrime
  member : ∀ I : Ideal (𝓞 K), (N I : 𝓞 K) ∈ I
  above : ∀ I, 2 ∣ N I → ∃ P : Ideal (𝓞 K), P.IsPrime ∧ 2 ∈ P ∧ I ≤ P

namespace NormFacts
variable {K : Type} [Field K] [NumberField K] (D : NormFacts K)

lemma equal_norm {I J : Ideal (𝓞 K)} (h : I ≤ J)
    (he : D.N I = D.N J) (hne : D.N J ≠ 0) : I = J := by
  obtain ⟨T,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at he
  have ht : D.N T = 1 := mul_left_cancel₀ hne (he.trans (mul_one _).symm)
  rw [D.one.mp ht, ← Ideal.one_eq_top, mul_one]

lemma divides {P : Ideal (𝓞 K)} {x : 𝓞 K} (h : x ∈ P) :
    D.N P ∣ D.N (Ideal.span {x}) :=
  map_dvd D.N (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr h))

lemma find_prime (y : 𝓞 K) (hy : Algebra.norm ℤ y = 32) (hy' : Algebra.norm ℤ (y-2) = 18) :
    ∃ P : Ideal (𝓞 K), D.N P = 2 ∧ y ∈ P := by
  obtain ⟨P,hP,h2,hle⟩ := D.above (Ideal.span {y}) (by simp [D.principal,hy])
  have hym := (Ideal.span_singleton_le_iff_mem P).mp hle
  refine ⟨P,?_,hym⟩
  have hd : D.N P ∣ 4 := by
    have h := D.divides (show ((2 : ℕ) : 𝓞 K) ∈ P by simpa using h2)
    rw [D.degree] at h
    exact h
  have h1 : D.N P ≠ 1 := fun h => hP.ne_top (D.one.mp h)
  have h18 := D.divides (P.sub_mem hym h2)
  rw [D.principal,hy'] at h18
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hd
  interval_cases i
  · exact (h1 he).elim
  · exact he
  · rw [he] at h18
    norm_num at h18

/-- The quadratic equation lifts y from P to P⁵. -/
lemma lift_five (P : Ideal (𝓞 K)) (hP : D.N P = 2)
    (y : 𝓞 K) (hy : y ^ 2 - 9 * y + 32 = 0) (hyP : y ∈ P) : y ∈ P ^ 5 := by
  have h2 : (2 : 𝓞 K) ∈ P := by simpa [hP] using D.member P
  have h8 : (8 : 𝓞 K) ∈ P := by
    convert P.mul_mem_left 4 h2 using 1
    norm_num
  have h32 : (32 : 𝓞 K) ∈ P ^ 5 := by
    convert Ideal.pow_mem_pow h2 5 using 1
    norm_num
  have hstep (n : ℕ) (hn : n ≤ 4) (h : y ∈ P ^ n) : y ∈ P ^ (n+1) := by
    have h32' : (32 : 𝓞 K) ∈ P ^ (n+1) := Ideal.pow_le_pow_right (by omega : n+1 ≤ 5) h32
    have ht : y * (y - 8) ∈ P ^ (n+1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul h (P.sub_mem hyP h8)
    have he : y = y * (y - 8) + 32 := by linear_combination -hy
    exact he.symm ▸ (P ^ (n+1)).add_mem ht h32'
  exact hstep 4 le_rfl (hstep 3 (by decide) (hstep 2 (by decide)
    (hstep 1 (by decide) (by simpa using hyP))))

lemma split_prime {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : D.N P = p) :
    ∃ Q : Ideal (𝓞 K), D.N Q = p ∧
      ∀ M : Ideal (𝓞 K), M.IsPrime → (p : 𝓞 K) ∈ M → M = P ∨ M = Q := by
  have h : Ideal.span {(p : 𝓞 K)} ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr (by rw [← hP]; exact D.member P)
  obtain ⟨Q, he⟩ := Ideal.dvd_iff_le.mpr h
  have hQ : D.N Q = p := by
    have he' := congrArg D.N he
    rw [D.degree,map_mul,hP,sq] at he'
    exact mul_left_cancel₀ hp.ne_zero he'.symm
  have hmax (I : Ideal (𝓞 K)) (hi : D.N I = p) : I.IsMaximal := by
    apply (D.prime (by rw [hi]; exact hp)).isMaximal
    intro hi0
    rw [hi0,← Ideal.zero_eq_bot,map_zero] at hi
    exact hp.ne_zero hi.symm
  refine ⟨Q, hQ, fun M hm hm' => ?_⟩
  have hle : P * Q ≤ M := he ▸ (Ideal.span_singleton_le_iff_mem M).mpr hm'
  exact (hm.mul_le.mp hle).imp (fun h => ((hmax P hP).eq_of_le hm.ne_top h).symm)
    (fun h => ((hmax Q hQ).eq_of_le hm.ne_top h).symm)

lemma prime_mem {p : ℕ} (hp : p.Prime) (I : Ideal (𝓞 K)) (hI : D.N I = p) :
    I.IsPrime ∧ (p : 𝓞 K) ∈ I := by
  rw [← hI] at hp ⊢
  exact ⟨D.prime hp,D.member I⟩

lemma norm_three :
    ∃ R T : Ideal (𝓞 K), ∀ I : Ideal (𝓞 K), D.N I = 3 → I = R ∨ I = T := by
  by_cases h : ∃ R : Ideal (𝓞 K), D.N R = 3
  · obtain ⟨R, hr⟩ := h
    obtain ⟨T, _, ht⟩ := D.split_prime Nat.prime_three R hr
    refine ⟨R, T, fun I hI => ?_⟩
    exact (D.prime_mem Nat.prime_three I hI).elim (ht I)
  · exact ⟨⊤, ⊤, fun I hi => (h ⟨I, hi⟩).elim⟩

end NormFacts
end FiveClass.Minus47

-- CardBound
namespace FiveClass.Minus47.NormFacts
open NumberField Ideal
open scoped nonZeroDivisors

variable {K G : Type} [Field K] [NumberField K] [Group G] [Fintype G]
  (D : NormFacts K) (q : (Ideal (𝓞 K))⁰ →* G)

/-- The ideal of norm two dividing (y) has class of order five. -/
theorem five_dvd (ker : ∀ J, q J = 1 ↔ J.val.IsPrincipal)
    (hno : ∀ x : 𝓞 K, (Algebra.norm ℤ x).natAbs ≠ 2)
    (P : Ideal (𝓞 K)) (hP : D.N P = 2)
    (y : 𝓞 K) (hy : y ^ 2 - 9 * y + 32 = 0)
    (hn : Algebra.norm ℤ y = 32) (hyP : y ∈ P) :
    5 ∣ Fintype.card G := by
  have hp0 : P ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero (by
    intro e
    rw [e,map_zero] at hP
    contradiction)
  let p : (Ideal (𝓞 K))⁰ := ⟨P,hp0⟩
  have hp5 : Ideal.span {y} = P ^ 5 := by
    apply D.equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr (D.lift_five P hP y hy hyP))
    · norm_num [D.principal,hn,hP]
    · norm_num [hP]
  have hne : q p ≠ 1 := by
    intro h
    obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff P).mp ((ker p).mp h)
    rw [Ideal.submodule_span_eq] at hx
    exact hno x (by rw [← D.principal,← hx,hP])
  have hpow : q p ^ 5 = 1 := by
    rw [← map_pow,ker]
    change (P ^ 5).IsPrincipal
    rw [← hp5]
    exact ⟨y,rfl⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← orderOf_eq_prime hpow hne]
  exact orderOf_dvd_card

/-- A small representative must be on a list of at most nine ideals. -/
theorem at_most_nine (small : ∀ C : G, ∃ I : (Ideal (𝓞 K))⁰, q I = C ∧ D.N I.val < 5)
    (P : Ideal (𝓞 K)) (hP : D.N P = 2) : Fintype.card G ≤ 9 := by
  classical
  obtain ⟨Q, hQ, hsplit⟩ := D.split_prime Nat.prime_two P hP
  obtain ⟨R, T, hthree⟩ := D.norm_three
  have htwo (I : Ideal (𝓞 K)) (hI : D.N I = 2) : I = P ∨ I = Q :=
    (D.prime_mem Nat.prime_two I hI).elim (hsplit I)
  let reps : List (Ideal (𝓞 K)) := [⊤, P, Q, R, T, P * P, P * Q, Q * P, Q * Q]
  have hsmall (I : Ideal (𝓞 K)) (hI : 0 < D.N I) (hle : D.N I < 5) :
      I ∈ reps := by
    rcases (by omega : D.N I = 1 ∨ D.N I = 2 ∨ D.N I = 3 ∨ D.N I = 4)
      with h | h | h | h
    · simp [reps, D.one.mp h]
    · rcases htwo I h with rfl | rfl <;> simp [reps]
    · rcases hthree I h with rfl | rfl <;> simp [reps]
    · obtain ⟨M, hM, h2, him⟩ := D.above I (by simp [h])
      have hm := hsplit M hM (by simpa using h2)
      have hm2 : D.N M = 2 := hm.elim (fun he => he ▸ hP) (fun he => he ▸ hQ)
      obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr him
      rw [map_mul, hm2] at h
      rcases htwo J (by omega) with rfl | rfl <;>
        rcases hm with rfl | rfl <;> simp [reps]
  let cl : Ideal (𝓞 K) → G :=
    fun I => if h : I ∈ (Ideal (𝓞 K))⁰ then q ⟨I,h⟩ else 1
  have hall : Finset.univ ⊆ (reps.map cl).toFinset := by
    intro C _
    obtain ⟨I, rfl, hi⟩ := small C
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨I, hsmall _ (D.pos I) hi,
      by unfold cl; rw [dif_pos I.property]⟩
  rw [← Finset.card_univ]
  exact (Finset.card_le_card hall).trans ((reps.map cl).toFinset_card_le.trans (by simp [reps]))

/-- Lagrange divisibility and the short list determine the class number. -/
theorem card_five (ker : ∀ J, q J = 1 ↔ J.val.IsPrincipal)
    (small : ∀ C : G, ∃ I : (Ideal (𝓞 K))⁰, q I = C ∧ D.N I.val < 5)
    (hno : ∀ x : 𝓞 K, (Algebra.norm ℤ x).natAbs ≠ 2)
    (y : 𝓞 K) (hy : y ^ 2 - 9 * y + 32 = 0)
    (hn : Algebra.norm ℤ y = 32) (hn' : Algebra.norm ℤ (y-2) = 18) :
    Fintype.card G = 5 := by
  obtain ⟨P,hp,hpy⟩ := D.find_prime y hn hn'
  have hd := D.five_dvd q ker hno P hp y hy hn hpy
  have hu := D.at_most_nine q small P hp
  have hl : 0 < Fintype.card G := Fintype.card_pos
  omega

end FiveClass.Minus47.NormFacts

-- MinkowskiEstimate
namespace FiveClass.Minus47

theorem estimate {n r s m : ℕ} {p : ℝ} {d : ℤ} (hp : 3 < p)
    (hr : r + 2 * s = n) (hn : n = 2) (hd : d = -47)
    (hb : (m : ℝ) ≤ (4 / p) ^ s * ((Nat.factorial n : ℝ) / (n : ℝ) ^ n * Real.sqrt |(d : ℝ)|)) :
    m < 5 := by
  have ht : (4 / p) ^ s ≤ (4 / 3 : ℝ) := by
    rcases (by omega : s = 0 ∨ s = 1) with h|h
    · norm_num [h]
    · rw [h,pow_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.le
  have hs : Real.sqrt 47 < 7 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hlt : (m : ℝ) < 5 := by
    apply hb.trans_lt
    rw [hn,hd]
    norm_num [Nat.factorial]
    nlinarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg 47)]
  exact_mod_cast hlt

end FiveClass.Minus47

-- Minus47
namespace FiveClass
open NumberField NumberField.InfinitePlace Ideal Module Minus47
open scoped nonZeroDivisors

noncomputable def idealNormFacts {K : Type} [Field K] [NumberField K]
    (hr : finrank ℚ K = 2) : NormFacts K where
  N := Ideal.absNorm
  one := Ideal.absNorm_eq_one_iff
  pos := Ideal.absNorm_pos_of_nonZeroDivisors
  principal := Ideal.absNorm_span_singleton
  degree p := by rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hr]
  prime h := Ideal.isPrime_of_irreducible_absNorm h
  member := Ideal.absNorm_mem
  above I h := by
    obtain ⟨P,hP,hu,hdiv⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' Nat.prime_two I h
    refine ⟨P,hP.isPrime,?_,Ideal.dvd_iff_le.mp hdiv⟩
    have hm : ((2 : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [hu]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hm

/-- The imaginary quadratic field of discriminant −47 has class number five. -/
theorem exists_field : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    NumberField.classNumber K = 5 := by
  obtain ⟨K,f,nf,hr,⟨b,hb⟩,hno,y,hy,hn,hn'⟩ := arithmetic
  have hd : NumberField.discr K = -47 := by
    rw [← NumberField.discr_eq_discr K b]
    exact hb
  refine ⟨K,f,nf,?_⟩
  let D := idealNormFacts hr
  let q : (Ideal (𝓞 K))⁰ →* ClassGroup (𝓞 K) := ClassGroup.mk0
  have hs : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, q I = C ∧ D.N I.val < 5 := by
    intro C
    obtain ⟨I,hi,hbnd⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    exact ⟨I,hi,estimate Real.pi_gt_three (card_add_two_mul_card_eq_rank K) hr hd hbnd⟩
  exact D.card_five q (fun J => ClassGroup.mk0_eq_one_iff J.property) hs hno y hy hn hn'

end FiveClass

open NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277883.main) := by
  intro h
  obtain ⟨K,f,nf,h5⟩ := FiveClass.exists_field
  apply FiveClass.missing_count (R := 𝓞 K) ClassGroup.mk0
    (fun J => ClassGroup.mk0_eq_one_iff J.property) h5
  exact h K (by rw [h5]; decide)
