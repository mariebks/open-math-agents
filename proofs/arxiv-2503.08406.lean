import OMAStatements.S_arxiv_2503_08406

-- On resilient hypergraphs, Frankl and Wang, Conjecture 1.4
-- Source: https://arxiv.org/abs/2503.08406
-- Credit: @mariebks

/- Fix a maximum matching avoiding a pair of maximum degree. Its triples
are called blocks. Each vertex in a block has an exterior link consisting
of the pairs of uncovered vertices that make an edge with it.

The baseline count is all triples on the covered vertices and two extra
vertices. For each covered pair, count its exterior extensions beyond two.
For each covered vertex, count its exterior link edges beyond one. Charge
these differences to missing triples on the covered vertices, with one
label for each of their pairs. A nearest matching avoiding the prescribed
vertices bounds the exterior counts. Augmentations on two or three blocks
supply the missing triples and control reuse of the labels.

The main accounting lemma is Board.conclude. Its three premises are proved
in Board.link_ok, Board.pair_ok and Board.triple_ok. Integer factors clear
denominators throughout. Valid.full handles the small cases separately. -/

/- Reading the proof

Write W for the union of the matched triples and U for its complement.
A triple must meet W. The three contributions to the desired upper bound
count triples containing respectively 3, 2 and 1 points of W.

* Best.exchange compares the matching with a nearest one avoiding a
  prescribed set D. Every old block disjoint from D still has at least
  two covered points, or a single swap would improve the overlap. Thus
  at most s + (number of blocks meeting D) points of U are covered by
  the new matching. This bounds the number qn of exterior extensions of
  a pair and the size of a vertex cover of each exterior link.

* Best.count_edges separates the three contributions. It suffices
  to bound the sum of qn - 2 over pairs in W and ell - 1 over points
  in W by the number of missing triples in W. The lemma
  count_missing_completions counts each such triple at its three pairs.
  These labels let us use different obstructions without spending any
  one label twice.

* In Board, green counts the points of each block whose exterior link
  is nonempty. Every neighbor of the chosen pair is such a point.
  This gives the extra bound on pair degree in Board.degree. The two
  functions loadA and loadB allocate the costs of larger links to pairs
  and triples of blocks. PairIneq counts missing triples meeting two
  blocks. TripleIneq counts missing transversals of three blocks.

* Sel records successive disjoint choices. A putative extra edge can
  allow more disjoint triples than the blocks that were removed. That
  contradiction forces the missing edges used in the local estimates.
  The arrays indexed by Fin 3 in the later sections record exactly
  which vertices of each matched triple participate in those choices. -/

-- Choosing a nearest matching that avoids the prescribed points

namespace TripleBound

open Finset

abbrev Part (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Part n)

variable {n s : ℕ} {E M N : Fam n} {f g D : Part n} {x : Fin n}

def Pack (E M : Fam n) : Prop :=
  M ⊆ E ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

def cov (M : Fam n) : Part n := M.biUnion id

def Best (E : Fam n) (s : ℕ) (M : Fam n) : Prop := Pack E M ∧ M.card = s

structure Valid (E : Fam n) (s : ℕ) : Prop where
  tri : ∀ f ∈ E, f.card = 3
  bound : ∀ M, Pack E M → M.card ≤ s
  avoid : ∀ D : Part n, D.card ≤ 2 → ∃ M, Best E s M ∧ Disjoint (cov M) D

def nbr (E : Fam n) (p : Part n) : Part n :=
  univ.filter (fun x => x ∉ p ∧ insert x p ∈ E)

def extNbr (E M : Fam n) (p : Part n) : Part n :=
  nbr E p \ cov M

def links (E M : Fam n) (x : Fin n) : Fam n :=
  ((cov M)ᶜ.powersetCard 2).filter (fun p => insert x p ∈ E)

lemma mem_cov : x ∈ cov M ↔ ∃ f ∈ M, x ∈ f := by
  simp [cov]

lemma sub_cov (hf : f ∈ M) : f ⊆ cov M :=
  fun _ h => mem_cov.mpr ⟨f, hf, h⟩

lemma mem_nbr : x ∈ nbr E D ↔ x ∉ D ∧ insert x D ∈ E := by
  simp [nbr]

lemma mem_extNbr :
    x ∈ extNbr E M D ↔ x ∉ D ∧ insert x D ∈ E ∧ x ∉ cov M := by
  rw [extNbr, mem_sdiff, mem_nbr, and_assoc]

lemma mem_links :
    D ∈ links E M x ↔ D.card = 2 ∧ Disjoint D (cov M) ∧ insert x D ∈ E := by
  simp only [links, mem_filter, mem_powersetCard, subset_iff, mem_compl,
    Finset.disjoint_left]
  tauto

lemma Valid.pos (h : Valid E s) (hf : f ∈ E) : f.Nonempty :=
  card_pos.mp (by rw [h.tri _ hf]; decide)

lemma Pack.mono (p : Pack E M) (sub : N ⊆ M) : Pack E N :=
  ⟨fun _ hx => p.1 (sub hx), fun a ha b hb => p.2 a (sub ha) b (sub hb)⟩

lemma Pack.ins (p : Pack E M) (hf : f ∈ E) (dis : Disjoint f (cov M)) :
    Pack E (insert f M) := by
  refine ⟨insert_subset hf p.1, ?_⟩
  intro a ha b hb ne
  rcases mem_insert.mp ha with rfl | haM
  · rcases mem_insert.mp hb with rfl | hbM
    · exact (ne rfl).elim
    · exact dis.mono_right (sub_cov hbM)
  · rcases mem_insert.mp hb with rfl | hbM
    · exact (dis.mono_right (sub_cov haM)).symm
    · exact p.2 a haM b hbM ne

lemma Pack.cov_inter (p : Pack E M) (D : Part n) :
    (cov M ∩ D).card = ∑ f ∈ M, (f ∩ D).card := by
  rw [cov, biUnion_inter]
  apply card_biUnion
  intro a ha b hb hne
  exact (p.2 a ha b hb hne).mono (inter_subset_left) (inter_subset_left)

lemma Best.size_cov (p : Best E s M) (h : Valid E s) : (cov M).card = 3 * s := by
  have dis : (M : Set (Part n)).PairwiseDisjoint id :=
    fun a ha b hb ne => p.1.2 a ha b hb ne
  rw [cov, card_biUnion dis]
  have he : ∑ f ∈ M, (id f).card = ∑ _f ∈ M, 3 :=
    sum_congr rfl fun f hf => h.tri f (p.1.1 hf)
  rw [he, sum_const, p.2, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

lemma Best.hits (p : Best E s M) (h : Valid E s) (hf : f ∈ E) :
    ¬Disjoint f (cov M) := by
  intro hd
  have hn : f ∉ M := by
    intro hm
    obtain ⟨a, ha⟩ := h.pos hf
    exact Finset.disjoint_left.mp hd ha (sub_cov hm ha)
  have hi := h.bound _ (p.1.ins hf hd)
  rw [card_insert_of_notMem hn, p.2] at hi
  omega

lemma Best.covers (p : Best E s M) (h : Valid E s) (hd : Disjoint (cov M) D) :
    nbr E D ⊆ cov M := by
  intro a ha
  by_contra hn
  exact p.hits h (mem_nbr.mp ha).2 (disjoint_insert_left.mpr ⟨hn, hd.symm⟩)

lemma Valid.degree (h : Valid E s) (hd : D.card ≤ 2) : (nbr E D).card ≤ 3 * s := by
  obtain ⟨M, p, hM⟩ := h.avoid D hd
  exact (card_le_card (p.covers h hM)).trans_eq (p.size_cov h)

def affected (M : Fam n) (D : Part n) : ℕ :=
  ∑ f ∈ M, if Disjoint f D then 0 else 1

lemma affected_le (p : Pack E M) (D : Part n) :
    affected M D ≤ (cov M ∩ D).card := by
  rw [p.cov_inter, affected]
  apply sum_le_sum
  intro a _
  by_cases h : Disjoint a D
  · simp [h]
  · rw [if_neg h]
    exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)

lemma affected_one (p : Pack E M) (hf : f ∈ M) (hd : D ⊆ f) :
    affected M D ≤ 1 := by
  calc
    affected M D ≤ ∑ a ∈ M, if a = f then 1 else 0 := by
      apply sum_le_sum
      intro a ha
      by_cases ne : a = f
      · simp [ne]; split <;> omega
      · simp [ne, (p.2 a ha f hf ne).mono_right hd]
    _ = 1 := by simp [hf]

lemma Best.nearest (_p : Best E s M) (h : Valid E s) (hd : D.card ≤ 2) :
    ∃ N, Best E s N ∧ Disjoint (cov N) D ∧
      ∀ K, Best E s K → Disjoint (cov K) D → (K ∩ M).card ≤ (N ∩ M).card := by
  classical
  let S := E.powerset.filter (fun K => Best E s K ∧ Disjoint (cov K) D)
  have hin : ∀ K, K ∈ S ↔ Best E s K ∧ Disjoint (cov K) D := by
    intro K
    unfold S
    rw [mem_filter]
    exact ⟨fun t => t.2, fun t => ⟨mem_powerset.mpr t.1.1.1, t⟩⟩
  obtain ⟨A, ha⟩ := h.avoid D hd
  obtain ⟨N, hn, hm⟩ := S.exists_max_image (fun K => (K ∩ M).card)
    ⟨A, (hin A).mpr ha⟩
  exact ⟨N, ((hin N).mp hn).1, ((hin N).mp hn).2,
    fun K hk hK => hm K ((hin K).mpr ⟨hk, hK⟩)⟩

lemma Best.common_block (p : Best E s M) (h : Valid E s)
    (b : Best E s N) (avoid : Disjoint (cov N) D)
    (opt : ∀ K, Best E s K → Disjoint (cov K) D → (K ∩ M).card ≤ (N ∩ M).card)
    (hf : f ∈ M) (good : Disjoint f D) :
    2 ≤ (f ∩ cov N).card := by
  by_contra! one
  have fe : f ∈ E := p.1.1 hf
  obtain ⟨x, xf, xn⟩ := Finset.not_disjoint_iff.mp (b.hits h fe)
  obtain ⟨g, hg, xg⟩ := mem_cov.mp xn
  have no : f ∉ N := by
    intro fn
    rw [inter_eq_left.mpr (sub_cov fn), h.tri f fe] at one
    omega
  have gn : g ∉ M := by
    intro gm
    have ng : f ≠ g := by rintro rfl; exact no hg
    exact Finset.disjoint_left.mp (p.1.2 f hf g gm ng) xf xg
  have free : Disjoint f (cov (N.erase g)) := by
    rw [cov, disjoint_biUnion_right]
    intro a ha
    obtain ⟨ne, an⟩ := mem_erase.mp ha
    change Disjoint f a
    rw [Finset.disjoint_left]
    intro y yf ya
    have eq : y = x :=
      Finset.card_le_one.mp (by omega : (f ∩ cov N).card ≤ 1)
        y (mem_inter.mpr ⟨yf, sub_cov an ya⟩)
        x (mem_inter.mpr ⟨xf, xn⟩)
    subst y
    exact Finset.disjoint_left.mp (b.1.2 a an g hg ne) ya xg
  let K := insert f (N.erase g)
  have pk : Best E s K := by
    refine ⟨(b.1.mono (erase_subset g N)).ins fe free, ?_⟩
    have fn : f ∉ N.erase g := fun t => no (mem_erase.mp t).2
    have pos : 0 < N.card := card_pos.mpr ⟨g, hg⟩
    change (insert f (N.erase g)).card = s
    rw [card_insert_of_notMem fn, card_erase_of_mem hg]
    have := b.2
    omega
  have kd : Disjoint (cov K) D := by
    rw [cov, disjoint_biUnion_left]
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact good
    · exact avoid.mono_left (sub_cov (mem_erase.mp ha).2)
  have gain : insert f (N ∩ M) ⊆ K ∩ M := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_inter.mpr ⟨mem_insert_self _ _, hf⟩
    · obtain ⟨an, am⟩ := mem_inter.mp ha
      have ag : a ≠ g := by rintro rfl; exact gn am
      exact mem_inter.mpr
        ⟨mem_insert_of_mem (mem_erase.mpr ⟨ag, an⟩), am⟩
  have absurdLe := (card_le_card gain).trans (opt K pk kd)
  rw [card_insert_of_notMem (fun t => no (mem_inter.mp t).1)] at absurdLe
  omega

lemma Best.exchange (p : Best E s M) (h : Valid E s) (hd : D.card ≤ 2) :
    ∃ N, Best E s N ∧ Disjoint (cov N) D ∧
      (cov N \ cov M).card ≤ s + affected M D := by
  obtain ⟨N, b, avoid, opt⟩ := p.nearest h hd
  refine ⟨N, b, avoid, ?_⟩
  have lower : 2 * s ≤ (cov M ∩ cov N).card + affected M D := by
    rw [p.1.cov_inter, affected, ← sum_add_distrib]
    calc
      2 * s = ∑ _a ∈ M, 2 := by rw [sum_const, p.2, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        split
        · rename_i hD
          exact le_trans (p.common_block h b avoid opt ha hD) (Nat.le_add_right _ _)
        · have pos := card_pos.mpr
            (Finset.not_disjoint_iff_nonempty_inter.mp (b.hits h (p.1.1 ha)))
          omega
  have eq := card_sdiff_add_card_inter (cov N) (cov M)
  rw [inter_comm, b.size_cov h] at eq
  omega

lemma Best.q_bound (p : Best E s M) (h : Valid E s) (hd : D.card ≤ 2) :
    (extNbr E M D).card ≤ s + affected M D := by
  obtain ⟨N, b, avoid, upper⟩ := p.exchange h hd
  apply le_trans _ upper
  apply card_le_card
  intro x hx
  obtain ⟨hxD, hxM⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨b.covers h avoid hxD, hxM⟩

end TripleBound

-- Degrees and covers of exterior link graphs

namespace TripleBound

open Finset

variable {n s d : ℕ} {E M G : Fam n} {a b t : Part n} {x y : Fin n}

lemma pair_split_at (ha : a.card = 2) (hx : x ∈ a) :
    ∃ z, x ≠ z ∧ a = {x, z} := by
  have he : (a.erase x).card = 1 := by rw [card_erase_of_mem hx, ha]
  obtain ⟨z, hz⟩ := card_eq_one.mp he
  have eq : a = {x, z} := by rw [← hz, insert_erase hx]
  rw [eq] at ha
  exact ⟨z, card_pair_eq_two_iff.mp ha, eq⟩

lemma pair_of_two_mem (ha : a.card = 2) (hx : x ∈ a) (hy : y ∈ a) (hne : x ≠ y) :
    ({x, y} : Part n) = a :=
  eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (ha.trans (card_pair hne).symm).le

lemma Valid.link_deg_le_extNbr (h : Valid E s) (M : Fam n) (x y : Fin n) :
    ((links E M x).filter (fun a => y ∈ a)).card ≤ (extNbr E M {x, y}).card := by
  have sub : (links E M x).filter (fun a => y ∈ a) ⊆
      (extNbr E M {x, y}).image (fun z => ({y, z} : Part n)) := by
    intro a ha
    obtain ⟨hl, hy⟩ := mem_filter.mp ha
    obtain ⟨hs, hd, he⟩ := mem_links.mp hl
    obtain ⟨z, hyz, rfl⟩ := pair_split_at hs hy
    have hz : z ∈ ({y, z} : Part n) := mem_insert_of_mem (mem_singleton_self _)
    have hzx : z ≠ x := by
      intro eq
      have hx : x ∈ ({y, z} : Part n) := by rw [← eq]; exact hz
      have hc := h.tri _ he
      rw [insert_eq_of_mem hx, hs] at hc
      omega
    refine mem_image.mpr ⟨z, mem_extNbr.mpr ⟨?_, ?_, Finset.disjoint_left.mp hd hz⟩, rfl⟩
    · simp [hzx, hyz.symm]
    · rw [insert_comm z x, pair_comm z y]
      exact he
  exact (card_le_card sub).trans card_image_le

lemma Best.link_deg (p : Best E s M) (h : Valid E s) (x y : Fin n) :
    ((links E M x).filter (fun a => y ∈ a)).card ≤ s + 1 := by
  by_contra! big
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨hl, hy⟩ := mem_filter.mp ha
  have out : y ∉ cov M := Finset.disjoint_left.mp (mem_links.mp hl).2.1 hy
  have sub : cov M ∩ ({x, y} : Part n) ⊆ {x} := by
    intro z hz
    obtain ⟨hm, hd⟩ := mem_inter.mp hz
    rcases mem_insert.mp hd with eq | hzy
    · exact mem_singleton.mpr eq
    · exact (out ((mem_singleton.mp hzy) ▸ hm)).elim
  have one := (affected_le p.1 _).trans (card_le_card sub)
  rw [card_singleton] at one
  exact big.not_ge ((h.link_deg_le_extNbr M x y).trans
    ((p.q_bound h (D := {x, y}) card_le_two).trans (Nat.add_le_add_left one s)))

lemma Best.link_cover (p : Best E s M) (h : Valid E s) (x : Fin n) :
    ∃ t : Part n, t.card ≤ s + 1 ∧ ∀ a ∈ links E M x, ¬Disjoint a t := by
  obtain ⟨N, b, hd, bound⟩ := p.exchange h (D := {x}) (by simp)
  have one := (affected_le p.1 {x}).trans (card_le_card inter_subset_right)
  rw [card_singleton] at one
  refine ⟨cov N \ cov M, bound.trans (Nat.add_le_add_left one s), ?_⟩
  intro a ha
  obtain ⟨_, dis, he⟩ := mem_links.mp ha
  obtain ⟨z, hz, hn⟩ := Finset.not_disjoint_iff.mp (b.hits h he)
  have ne : z ≠ x := by
    rintro rfl
    exact disjoint_singleton_right.mp hd hn
  have za := mem_of_mem_insert_of_ne hz ne
  exact Finset.not_disjoint_iff.mpr ⟨z, za, mem_sdiff.mpr ⟨hn, Finset.disjoint_left.mp dis za⟩⟩

lemma card_le_of_degree_cover (deg : ∀ y : Fin n, (G.filter (fun a => y ∈ a)).card ≤ d)
    (cover : ∀ a ∈ G, ¬Disjoint a t) : G.card ≤ t.card * d := by
  calc
    G.card ≤ (t.biUnion (fun y => G.filter (fun a => y ∈ a))).card := by
      apply card_le_card
      intro a ha
      obtain ⟨y, hy, ht⟩ := Finset.not_disjoint_iff.mp (cover a ha)
      exact mem_biUnion.mpr ⟨y, ht, mem_filter.mpr ⟨ha, hy⟩⟩
    _ ≤ ∑ y ∈ t, (G.filter (fun a => y ∈ a)).card := card_biUnion_le
    _ ≤ ∑ _y ∈ t, d := sum_le_sum fun y _ => deg y
    _ = t.card * d := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

lemma Best.link_bound (p : Best E s M) (h : Valid E s) (x : Fin n) :
    (links E M x).card ≤ (s + 1) ^ 2 := by
  obtain ⟨t, ht, cover⟩ := p.link_cover h x
  rw [pow_two]
  exact (card_le_of_degree_cover (p.link_deg h x) cover).trans (Nat.mul_le_mul_right _ ht)

lemma Best.link_avoid (p : Best E s M) (h : Valid E s) {x : Fin n} {k : ℕ} {t : Part n}
    (ht : t.card ≤ k) (hl : k * (s + 1) < (links E M x).card) :
    ∃ a ∈ links E M x, Disjoint a t := by
  by_contra no
  have cover : ∀ a ∈ links E M x, ¬Disjoint a t := fun a ha dis => no ⟨a, ha, dis⟩
  exact hl.not_ge ((card_le_of_degree_cover (p.link_deg h x) cover).trans
    (Nat.mul_le_mul_right _ ht))

lemma card_le_of_disjoint_covers (pairs : ∀ c ∈ G, c.card = 2)
    (ca : ∀ c ∈ G, ¬Disjoint c a) (cb : ∀ c ∈ G, ¬Disjoint c b) (hab : Disjoint a b) :
    G.card ≤ a.card * b.card := by
  have sub : G ⊆ image₂ (fun u v => ({u, v} : Part n)) a b := by
    intro c hc
    obtain ⟨u, hu, hua⟩ := Finset.not_disjoint_iff.mp (ca c hc)
    obtain ⟨v, hv, hvb⟩ := Finset.not_disjoint_iff.mp (cb c hc)
    have ne : u ≠ v := hab.forall_ne_finset hua hvb
    exact mem_image₂.mpr ⟨u, hua, v, hvb, pair_of_two_mem (pairs c hc) hu hv ne⟩
  exact (card_le_card sub).trans (card_image₂_le _ _ _)

lemma card_le_of_intersecting_covers (pairs : ∀ c ∈ G, c.card = 2)
    (deg : ∀ y : Fin n, (G.filter (fun c => y ∈ c)).card ≤ d)
    (ha : a.card = 2) (hb : b.card = 2) (hne : a ≠ b)
    (ca : ∀ c ∈ G, ¬Disjoint c a) (cb : ∀ c ∈ G, ¬Disjoint c b) (hab : ¬Disjoint a b) :
    G.card ≤ d + 1 := by
  obtain ⟨u, hua, hub⟩ := Finset.not_disjoint_iff.mp hab
  obtain ⟨v, _, rfl⟩ := pair_split_at ha hua
  obtain ⟨w, _, rfl⟩ := pair_split_at hb hub
  have ne : v ≠ w := by rintro rfl; exact hne rfl
  have sub : G ⊆ insert ({v, w} : Part n) (G.filter (fun c => u ∈ c)) := by
    intro c hc
    by_cases hu : u ∈ c
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hc, hu⟩)
    have hv : v ∈ c := by
      by_contra h
      exact ca c hc (disjoint_insert_right.mpr ⟨hu, disjoint_singleton_right.mpr h⟩)
    have hw : w ∈ c := by
      by_contra h
      exact cb c hc (disjoint_insert_right.mpr ⟨hu, disjoint_singleton_right.mpr h⟩)
    exact mem_insert.mpr (Or.inl (pair_of_two_mem (pairs c hc) hv hw ne).symm)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (deg u)))

lemma Best.link_intersecting_covers (p : Best E s M) (h : Valid E s)
    {x : Fin n} {a b : Part n} (ha : a.card = 2) (hb : b.card = 2) (hne : a ≠ b)
    (ca : ∀ c ∈ links E M x, ¬Disjoint c a) (cb : ∀ c ∈ links E M x, ¬Disjoint c b)
    (hab : ¬Disjoint a b) : (links E M x).card ≤ s + 2 :=
  card_le_of_intersecting_covers (G := links E M x) (d := s + 1)
    (fun _ hc => (mem_links.mp hc).1) (p.link_deg h x) ha hb hne ca cb hab

lemma Best.link_two_covers (p : Best E s M) (h : Valid E s)
    {x : Fin n} {a b : Part n} (ha : a.card = 2) (hb : b.card = 2) (hne : a ≠ b)
    (ca : ∀ c ∈ links E M x, ¬Disjoint c a) (cb : ∀ c ∈ links E M x, ¬Disjoint c b) :
    (links E M x).card ≤ max 4 (s + 2) := by
  by_cases hab : Disjoint a b
  · have bound := card_le_of_disjoint_covers (G := links E M x)
      (fun _ hc => (mem_links.mp hc).1) ca cb hab
    rw [ha, hb] at bound
    exact bound.trans (le_max_left _ _)
  · exact (p.link_intersecting_covers h ha hb hne ca cb hab).trans (le_max_right _ _)

end TripleBound

-- Counting triples by how many points are covered by the matching

namespace TripleBound

open Finset

variable {n s : ℕ} {E M : Fam n}

-- A missing completion is a missing triple with one vertex distinguished.
lemma count_missing_completions (W : Part n) (E : Fam n) :
    (∑ d ∈ W.powersetCard 2, ((W \ d).filter (fun x => insert x d ∉ E)).card) =
      (W.powersetCard 3 \ E).card * 3 := by
  let A : Finset (Σ _d : Part n, Fin n) :=
    (W.powersetCard 2).sigma (fun d => (W \ d).filter (fun x => insert x d ∉ E))
  let B : Finset (Σ _f : Part n, Fin n) :=
    (W.powersetCard 3 \ E).sigma (fun f => f)
  have eq : A.card = B.card := by
    refine card_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
      (fun b _ => ⟨b.1.erase b.2, b.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, x⟩ ha
      simp only [A, B, mem_sigma, mem_filter, mem_sdiff, mem_powersetCard] at ha ⊢
      obtain ⟨⟨hd, cd⟩, ⟨hx, hxd⟩, hn⟩ := ha
      exact ⟨⟨⟨insert_subset hx hd, by rw [card_insert_of_notMem hxd, cd]⟩, hn⟩,
        mem_insert_self _ _⟩
    · rintro ⟨f, x⟩ hb
      simp only [A, B, mem_sigma, mem_filter, mem_sdiff, mem_powersetCard] at hb ⊢
      obtain ⟨⟨⟨hf, cf⟩, hn⟩, hx⟩ := hb
      exact ⟨⟨Subset.trans (erase_subset x f) hf, by rw [card_erase_of_mem hx, cf]⟩,
        ⟨hf hx, notMem_erase x f⟩, by rwa [insert_erase hx]⟩
    · rintro ⟨d, x⟩ ha
      simp only [A, mem_sigma, mem_filter, mem_sdiff] at ha
      change (⟨(insert x d).erase x, x⟩ : Σ _d : Part n, Fin n) = ⟨d, x⟩
      rw [erase_insert ha.2.1.2]
    · rintro ⟨f, x⟩ hb
      simp only [B, mem_sigma] at hb
      change (⟨insert x (f.erase x), x⟩ : Σ _f : Part n, Fin n) = ⟨f, x⟩
      rw [insert_erase hb.2]
  simp only [A, B, card_sigma] at eq
  exact eq.trans (sum_const_nat fun f hf => (mem_powersetCard.mp (mem_sdiff.mp hf).1).2)

-- Split the edges according to whether they have three, two or one covered vertices.
lemma Best.count_edges (p : Best E s M) (h : Valid E s) :
    E.card ≤ ((cov M).powersetCard 3 ∩ E).card +
      (∑ d ∈ (cov M).powersetCard 2, (extNbr E M d).card) +
      (∑ x ∈ cov M, (links E M x).card) := by
  let I := (cov M).powersetCard 3 ∩ E
  let Q := ((cov M).powersetCard 2).biUnion
    (fun d => (extNbr E M d).image (fun x => insert x d))
  let L := (cov M).biUnion (fun x => (links E M x).image (fun d => insert x d))
  have cover : E ⊆ (I ∪ Q) ∪ L := by
    intro f hf
    have cf := h.tri f hf
    by_cases sub : f ⊆ cov M
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sub, cf⟩, hf⟩))))
    by_cases one : (f ∩ cov M).card ≤ 1
    · obtain ⟨x, hx, hW⟩ := Finset.not_disjoint_iff.mp (p.hits h hf)
      have hd : Disjoint (f.erase x) (cov M) := by
        rw [Finset.disjoint_left]
        intro y hy hyW
        obtain ⟨ne, hyf⟩ := mem_erase.mp hy
        exact ne (card_le_one.mp one y (mem_inter.mpr ⟨hyf, hyW⟩)
          x (mem_inter.mpr ⟨hx, hW⟩))
      have hl : f.erase x ∈ links E M x :=
        mem_links.mpr ⟨by rw [card_erase_of_mem hx, cf], hd, by rwa [insert_erase hx]⟩
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨x, hW, mem_image.mpr ⟨f.erase x, hl, insert_erase hx⟩⟩))
    · obtain ⟨x, hx⟩ := sdiff_nonempty.mpr sub
      obtain ⟨hxf, hxW⟩ := mem_sdiff.mp hx
      have small : (f \ cov M).card ≤ 1 := by
        have := card_sdiff_add_card_inter f (cov M)
        omega
      have hd : f.erase x ⊆ cov M := by
        intro y hy
        obtain ⟨ne, hyf⟩ := mem_erase.mp hy
        by_contra hyW
        exact ne (card_le_one.mp small y (mem_sdiff.mpr ⟨hyf, hyW⟩)
          x (mem_sdiff.mpr ⟨hxf, hxW⟩))
      have hpair : f.erase x ∈ (cov M).powersetCard 2 :=
        mem_powersetCard.mpr ⟨hd, by rw [card_erase_of_mem hxf, cf]⟩
      have hq : x ∈ extNbr E M (f.erase x) :=
        mem_extNbr.mpr ⟨notMem_erase x f, by rwa [insert_erase hxf], hxW⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨f.erase x, hpair, mem_image.mpr ⟨x, hq, insert_erase hxf⟩⟩))))
  have cq : Q.card ≤ ∑ d ∈ (cov M).powersetCard 2, (extNbr E M d).card := by
    unfold Q
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have cl : L.card ≤ ∑ x ∈ cov M, (links E M x).card := by
    unfold L
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  exact (card_le_card cover).trans ((card_union_le (I ∪ Q) L).trans
    (Nat.add_le_add ((card_union_le I Q).trans (Nat.add_le_add_left cq I.card)) cl))

lemma Best.by_deficit (p : Best E s M) (h : Valid E s)
    (balance : 3 * ((∑ d ∈ (cov M).powersetCard 2, (((extNbr E M d).card : ℤ) - 2)) +
      (∑ x ∈ cov M, (((links E M x).card : ℤ) - 1))) ≤
      (∑ d ∈ (cov M).powersetCard 2,
        (((cov M \ d).filter (fun x => insert x d ∉ E)).card : ℤ))) :
    E.card ≤ (3 * s + 2).choose 3 := by
  have edges := p.count_edges h
  have partition := card_sdiff_add_card_inter ((cov M).powersetCard 3) E
  rw [card_powersetCard, p.size_cov h] at partition
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    card_powersetCard, p.size_cov h, count_missing_completions] at balance
  change E.card ≤ ((3 * s).choose 1 + (3 * s).choose 2) +
    ((3 * s).choose 2 + (3 * s).choose 3)
  rw [Nat.choose_one_right]
  omega

end TripleBound

-- Building a disjoint family and tracking exterior points used

namespace TripleBound

open Finset

variable {n s k u : ℕ} {E M N B : Fam n} {f g D I J e : Part n} {x : Fin n}

lemma cov_insert (f : Part n) (M : Fam n) : cov (insert f M) = f ∪ cov M := by
  simp only [cov, biUnion_insert, id_eq]

lemma Pack.join (p : Pack E M) (q : Pack E N) (d : Disjoint (cov M) (cov N)) :
    Pack E (M ∪ N) := by
  refine ⟨union_subset p.1 q.1, ?_⟩
  intro a ha b hb ne
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact p.2 _ ha _ hb ne
  · exact d.mono (sub_cov ha) (sub_cov hb)
  · exact d.symm.mono (sub_cov ha) (sub_cov hb)
  · exact q.2 _ ha _ hb ne

lemma Pack.sep (p : Pack E M) (B : Fam n) :
    Disjoint (cov (M \ B)) (cov (M ∩ B)) := by
  rw [cov, cov, disjoint_biUnion_left]
  intro a ha
  rw [disjoint_biUnion_right]
  intro b hb
  obtain ⟨am, an⟩ := mem_sdiff.mp ha
  obtain ⟨bm, bb⟩ := mem_inter.mp hb
  exact p.2 a am b bm (by intro he; subst b; contradiction)

lemma Best.replace (p : Best E s M) (h : Valid E s) (q : Pack E N)
    (B : Fam n) (sub : B ⊆ M) (inside : cov N ∩ cov M ⊆ cov B) :
    N.card ≤ B.card := by
  have sep : Disjoint (cov (M \ B)) (cov B) := by
    have d := p.1.sep B
    rwa [inter_eq_right.mpr sub] at d
  have dis : Disjoint (cov (M \ B)) (cov N) := by
    rw [Finset.disjoint_left]
    intro v hv vn
    obtain ⟨a, ha, va⟩ := mem_cov.mp hv
    have vm := sub_cov (mem_sdiff.mp ha).1 va
    exact Finset.disjoint_left.mp sep hv (inside (mem_inter.mpr ⟨vn, vm⟩))
  have distinct : Disjoint (M \ B) N := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨v, va⟩ := h.pos (q.1 hb)
    exact Finset.disjoint_left.mp dis (sub_cov ha va) (sub_cov hb va)
  have bound := h.bound _ ((p.1.mono sdiff_subset).join q dis)
  rw [card_union_of_disjoint distinct] at bound
  have eq := card_sdiff_add_card_eq_card sub
  have := p.2
  omega

/- A selection records the matched vertices it can touch and an upper bound
on the number of uncovered points already used. -/
def Sel (E M : Fam n) (I : Part n) (k u : ℕ) : Prop :=
  ∃ N, Pack E N ∧ N.card = k ∧ cov N ∩ cov M ⊆ I ∧ (cov N \ cov M).card ≤ u

lemma Sel.start (E M : Fam n) : Sel E M ∅ 0 0 := by
  refine ⟨∅, ⟨empty_subset _, ?_⟩, rfl, ?_, ?_⟩ <;> simp [cov]

lemma Sel.bound (w : Sel E M I k u) (p : Best E s M) (h : Valid E s)
    (B : Fam n) (sub : B ⊆ M) (hi : I ⊆ cov B) : k ≤ B.card := by
  obtain ⟨N, q, eq, inc, _⟩ := w
  rw [← eq]
  exact p.replace h q B sub (fun _ hx => hi (inc hx))

lemma Sel.extend {v : ℕ} (w : Sel E M I k u) (h : Valid E s)
    (di : Disjoint J I)
    (pick : ∀ X : Part n, X.card ≤ u → Disjoint X (cov M) →
      ∃ a ∈ E, a ∩ cov M ⊆ J ∧ (a \ cov M).card ≤ v ∧ Disjoint a X) :
    Sel E M (J ∪ I) (k + 1) (u + v) := by
  obtain ⟨N, q, eq, inc, bound⟩ := w
  obtain ⟨a, ae, inside, cost, free⟩ := pick _ bound sdiff_disjoint
  have d : Disjoint a (cov N) := by
    rw [Finset.disjoint_left]
    intro z za zn
    by_cases zm : z ∈ cov M
    · exact Finset.disjoint_left.mp di (inside (mem_inter.mpr ⟨za, zm⟩))
        (inc (mem_inter.mpr ⟨zn, zm⟩))
    · exact Finset.disjoint_left.mp free za (mem_sdiff.mpr ⟨zn, zm⟩)
  have an : a ∉ N := by
    intro ha
    obtain ⟨z, az⟩ := h.pos ae
    exact Finset.disjoint_left.mp d az (sub_cov ha az)
  refine ⟨insert a N, q.ins ae d, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem an, eq]
  · rw [cov_insert, union_inter_distrib_right]
    exact union_subset_union inside inc
  · rw [cov_insert, union_sdiff_distrib]
    exact (card_union_le _ _).trans (by omega)

lemma Sel.internal (w : Sel E M I k u) (h : Valid E s) (ae : e ∈ E)
    (sub : e ⊆ cov M) (d : Disjoint e I) :
    Sel E M (e ∪ I) (k + 1) u := by
  apply w.extend (v := 0) h d
  intro X _ dx
  exact ⟨e, ae, inter_subset_left, by simp [sdiff_eq_empty_iff_subset.mpr sub],
    dx.symm.mono_left sub⟩

lemma Sel.rep (w : Sel E M I k u) (h : Valid E s) (sub : D ⊆ cov M)
    (d : Disjoint D I) (enough : u < (extNbr E M D).card) :
    Sel E M (D ∪ I) (k + 1) (u + 1) := by
  apply w.extend h d
  intro X b dx
  obtain ⟨z, hz, zx⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt b enough)
  obtain ⟨_, ae, zm⟩ := mem_extNbr.mp hz
  refine ⟨insert z D, ae, ?_, ?_, disjoint_insert_left.mpr ⟨zx, dx.symm.mono_left sub⟩⟩
  · intro v hv
    obtain ⟨ha, vm⟩ := mem_inter.mp hv
    rcases mem_insert.mp ha with rfl | t
    · exact (zm vm).elim
    · exact t
  · have small : insert z D \ cov M ⊆ {z} := by
      intro v hv
      obtain ⟨ha, vm⟩ := mem_sdiff.mp hv
      exact mem_singleton.mpr ((mem_insert.mp ha).resolve_right (fun t => vm (sub t)))
    simpa using card_le_card small

lemma Sel.link (w : Sel E M I k u) (h : Valid E s) (xm : x ∈ cov M)
    (d : x ∉ I) (pick : ∀ X : Part n, X.card ≤ u → Disjoint X (cov M) →
      ∃ a ∈ links E M x, Disjoint a X) :
    Sel E M ({x} ∪ I) (k + 1) (u + 2) := by
  apply w.extend h (disjoint_singleton_left.mpr d)
  intro X b dx
  obtain ⟨a, ha, free⟩ := pick X b dx
  obtain ⟨size, dis, ae⟩ := mem_links.mp ha
  refine ⟨insert x a, ae, ?_, ?_,
    disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp dx.symm xm, free⟩⟩
  · intro v hv
    obtain ⟨hi, vm⟩ := mem_inter.mp hv
    exact mem_singleton.mpr ((mem_insert.mp hi).resolve_right
      (fun t => Finset.disjoint_left.mp dis t vm))
  · have small : insert x a \ cov M ⊆ a := by
      intro v hv
      obtain ⟨hi, vm⟩ := mem_sdiff.mp hv
      exact (mem_insert.mp hi).resolve_left (by rintro rfl; exact vm xm)
    exact (card_le_card small).trans_eq size

lemma Sel.first_link (w : Sel E M I k 0) (h : Valid E s) (xm : x ∈ cov M)
    (d : x ∉ I) (ha : (links E M x).Nonempty) :
    Sel E M ({x} ∪ I) (k + 1) 2 := by
  apply w.link h xm d
  intro X b _
  obtain ⟨a, ha⟩ := ha
  exact ⟨a, ha, by rw [card_eq_zero.mp (by omega : X.card = 0)]; simp⟩

end TripleBound

-- Pairs opposite a vertex and the cases of at most one block

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {f a b : Part n} {x y : Fin n}

lemma Pack.pair (ha : a ∈ E) (hb : b ∈ E) (d : Disjoint a b) :
    Pack E {a,b} := by
  have single : Pack E {b} := by
    refine ⟨singleton_subset_iff.mpr hb, ?_⟩
    simp
  exact single.ins ha (by simpa [cov] using d)

lemma Best.cannot_pair (p : Best E s M) (h : Valid E s)
    (hf : f ∈ M) (ha : a ∈ E) (hb : b ∈ E)
    (sa : a ∩ cov M ⊆ f) (sb : b ∩ cov M ⊆ f) : ¬Disjoint a b := by
  intro d
  have ne : a ≠ b := by
    rintro rfl
    obtain ⟨z, hz⟩ := h.pos ha
    exact Finset.disjoint_left.mp d hz hz
  have inside : cov {a,b} ∩ cov M ⊆ cov {f} := by
    rw [cov_insert, union_inter_distrib_right]
    simpa only [cov, singleton_biUnion, id_eq] using union_subset sa sb
  have le := p.replace h (Pack.pair ha hb d) {f} (singleton_subset_iff.mpr hf) inside
  rw [card_pair ne, card_singleton] at le
  omega

lemma cut_link (ha : a ∈ links E M x) (hx : x ∈ f) : insert x a ∩ cov M ⊆ f := by
  intro z hz
  obtain ⟨hi, hm⟩ := mem_inter.mp hz
  rcases mem_insert.mp hi with rfl | hza
  · exact hx
  · exact (Finset.disjoint_left.mp (mem_links.mp ha).2.1 hza hm).elim

lemma cut_rep (ha : x ∈ extNbr E M a) (sub : a ⊆ f) : insert x a ∩ cov M ⊆ f := by
  intro z hz
  obtain ⟨hi, hm⟩ := mem_inter.mp hz
  exact sub ((mem_insert.mp hi).resolve_left (by rintro rfl; exact (mem_extNbr.mp ha).2.2 hm))

lemma Best.cross (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (hy : y ∈ f) (ne : x ≠ y)
    (ha : a ∈ links E M x) (hb : b ∈ links E M y) : ¬Disjoint a b := by
  intro dis
  apply p.cannot_pair h hf (mem_links.mp ha).2.2 (mem_links.mp hb).2.2
    (cut_link ha hx) (cut_link hb hy)
  rw [disjoint_insert_left, disjoint_insert_right]
  have xb := Finset.disjoint_left.mp (mem_links.mp hb).2.1.symm (sub_cov hf hx)
  have ya := Finset.disjoint_left.mp (mem_links.mp ha).2.1.symm (sub_cov hf hy)
  exact ⟨by simp [ne, xb], ya, dis⟩

lemma Best.opposite (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (ha : a ∈ links E M x) : extNbr E M (f.erase x) ⊆ a := by
  intro z hz
  by_contra no
  apply p.cannot_pair h hf (mem_links.mp ha).2.2 (mem_extNbr.mp hz).2.1
    (cut_link ha hx) (cut_rep hz (erase_subset _ _))
  have nz : x ≠ z := by rintro rfl; exact (mem_extNbr.mp hz).2.2 (sub_cov hf hx)
  rw [disjoint_insert_left, disjoint_insert_right]
  exact ⟨by simp [nz], no,
    (mem_links.mp ha).2.1.mono_right (Subset.trans (erase_subset _ _) (sub_cov hf))⟩

lemma Best.opp_le (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (ha : (links E M x).Nonempty) :
    (extNbr E M (f.erase x)).card ≤ 2 := by
  obtain ⟨a, ha⟩ := ha
  exact (card_le_card (p.opposite h hf hx ha)).trans_eq (mem_links.mp ha).1

lemma Best.opp_pos (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (hn : 0 < (extNbr E M (f.erase x)).card) :
    (links E M x).card ≤ s + 1 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hn
  have sub : links E M x ⊆ (links E M x).filter (fun a => z ∈ a) :=
    fun _ ha => mem_filter.mpr ⟨ha, p.opposite h hf hx ha hz⟩
  exact (card_le_card sub).trans (p.link_deg h x z)

lemma Best.opp_two (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (hn : 2 ≤ (extNbr E M (f.erase x)).card) :
    (links E M x).card ≤ 1 := by
  have eq : ∀ a ∈ links E M x, extNbr E M (f.erase x) = a :=
    fun a ha => eq_of_subset_of_card_le (p.opposite h hf hx ha)
      ((mem_links.mp ha).1.le.trans hn)
  exact card_le_one.mpr fun a ha b hb => (eq a ha).symm.trans (eq b hb)

lemma Best.opp_sum (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (ha : (links E M x).Nonempty)
    (hl : (links E M x).card ≤ s + 2) :
    (links E M x).card + (extNbr E M (f.erase x)).card ≤ max 3 (s + 2) := by
  have hq := p.opp_le h hf hx ha
  by_cases two : 2 ≤ (extNbr E M (f.erase x)).card
  · have := p.opp_two h hf hx two
    omega
  by_cases one : 0 < (extNbr E M (f.erase x)).card
  · have := p.opp_pos h hf hx one
    omega
  omega

lemma Best.other_link (p : Best E s M) (h : Valid E s) (hs : 2 ≤ s) (hf : f ∈ M)
    (hx : x ∈ f) (hy : y ∈ f) (ne : x ≠ y) (big : s + 2 < (links E M x).card) :
    (links E M y).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra diff
  have small := p.link_two_covers h (x := x) (mem_links.mp ha).1 (mem_links.mp hb).1 diff
    (fun _ hc => p.cross h hf hx hy ne hc ha)
    (fun _ hc => p.cross h hf hx hy ne hc hb)
  omega

lemma Best.only_link (p : Best E s M) (h : Valid E s) (hf : f ∈ M)
    (hx : x ∈ f) (hy : y ∈ f) (ne : x ≠ y) (big : 2 * (s+1) < (links E M x).card) :
    ¬(links E M y).Nonempty := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha, d⟩ := p.link_avoid h (mem_links.mp hb).1.le big
  exact p.cross h hf hx hy ne ha hb d

lemma Best.single_active (p : Best E 1 M) (h : Valid E 1) (hf : f ∈ M)
    (hx : x ∈ f) : (links E M x).Nonempty := by
  have mf : M = {f} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hf) (by rw [card_singleton, p.2])).symm
  have cf : cov M = f := by simp [mf, cov]
  have size : (f.erase x).card ≤ 2 := by
    rw [card_erase_of_mem hx, h.tri _ (p.1.1 hf)]
  obtain ⟨N, b, hd⟩ := h.avoid (f.erase x) size
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [b.2]; decide : 0 < N.card)
  have he := b.1.1 ha
  obtain ⟨z, hz, zm⟩ := Finset.not_disjoint_iff.mp (p.hits h he)
  rw [cf] at zm
  have eq : z = x := by
    by_contra hn
    exact Finset.disjoint_left.mp hd (sub_cov ha hz) (mem_erase.mpr ⟨hn, zm⟩)
  subst z
  refine ⟨a.erase x, mem_links.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [card_erase_of_mem hz, h.tri _ he]
  · rw [cf, Finset.disjoint_left]
    intro t ht tf
    exact Finset.disjoint_left.mp hd (sub_cov ha (mem_erase.mp ht).2)
      (mem_erase.mpr ⟨(mem_erase.mp ht).1, tf⟩)
  · rwa [insert_erase hz]

lemma Best.single_small (p : Best E 1 M) (h : Valid E 1) (hf : f ∈ M)
    (hx : x ∈ f) : (links E M x).card ≤ 3 := by
  by_contra! big
  have cf : cov M = f := by
    have me : M = {f} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hf)
      (by rw [card_singleton, p.2])).symm
    simp [me, cov]
  have two : (f.erase x).card = 2 := by rw [card_erase_of_mem hx, h.tri _ (p.1.1 hf)]
  obtain ⟨y, z, yz, eq⟩ := card_eq_two.mp two
  have hy := mem_erase.mp (show y ∈ f.erase x by rw [eq]; simp)
  have hz := mem_erase.mp (show z ∈ f.erase x by rw [eq]; simp)
  have agree : ∀ a ∈ links E M y, ∀ b ∈ links E M z, a = b := by
    intro a ha b hb
    by_contra ne
    exact big.not_ge (p.link_intersecting_covers h (mem_links.mp ha).1 (mem_links.mp hb).1 ne
      (fun _ hc => p.cross h hf hx hy.2 hy.1.symm hc ha)
      (fun _ hc => p.cross h hf hx hz.2 hz.1.symm hc hb)
      (p.cross h hf hy.2 hz.2 yz ha hb))
  obtain ⟨a, ay⟩ := p.single_active h hf hy.2
  obtain ⟨b, bz⟩ := p.single_active h hf hz.2
  obtain ⟨v, va⟩ := card_pos.mp (by rw [(mem_links.mp ay).1]; decide : 0 < a.card)
  obtain ⟨N, q, avoid⟩ := h.avoid {x, v} card_le_two
  obtain ⟨e, en⟩ := card_pos.mp (by rw [q.2]; decide : 0 < N.card)
  have ee := q.1.1 en
  have xe : x ∉ e := fun t =>
    Finset.disjoint_left.mp avoid (sub_cov en t) (mem_insert_self _ _)
  have ve : v ∉ e := fun t =>
    Finset.disjoint_left.mp avoid (sub_cov en t) (mem_insert_of_mem (mem_singleton_self _))
  have sub : e ∩ cov M ⊆ f.erase x := by
    intro t ht
    obtain ⟨te, tm⟩ := mem_inter.mp ht
    rw [cf] at tm
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, tm⟩
  have small : (e ∩ cov M).card ≤ 1 := by
    by_contra! ns
    have se := eq_of_subset_of_card_le sub (by omega)
    have out : (e \ cov M).card = 1 := by
      have hh := card_sdiff_add_card_inter e (cov M)
      rw [se, two, h.tri _ ee] at hh
      omega
    obtain ⟨u, hu⟩ := card_eq_one.mp out
    have hm : u ∉ cov M := (mem_sdiff.mp (hu.symm ▸ mem_singleton_self u :
      u ∈ e \ cov M)).2
    have rep : u ∈ extNbr E M (f.erase x) := by
      refine mem_extNbr.mpr ⟨fun he => hm (sub_cov hf (mem_erase.mp he).2), ?_, hm⟩
      rw [← se, ← singleton_union, ← hu, sdiff_union_inter]
      exact ee
    have := p.opp_pos h hf hx (card_pos.mpr ⟨u, rep⟩)
    omega
  obtain ⟨u, ue, um⟩ := Finset.not_disjoint_iff.mp (p.hits h ee)
  have hu : e.erase u ∈ links E M u := by
    refine mem_links.mpr ⟨by rw [card_erase_of_mem ue, h.tri _ ee], ?_, by rwa [insert_erase ue]⟩
    rw [Finset.disjoint_left]
    intro w hw wm
    obtain ⟨ne, we⟩ := mem_erase.mp hw
    exact ne (card_le_one.mp small w (mem_inter.mpr ⟨we, wm⟩) u (mem_inter.mpr ⟨ue, um⟩))
  have ueq := sub (mem_inter.mpr ⟨ue, um⟩)
  rw [eq, mem_insert, mem_singleton] at ueq
  have eq' : e.erase u = a := by
    rcases ueq with rfl | rfl
    · exact (agree _ hu _ bz).trans (agree _ ay _ bz).symm
    · exact (agree _ ay _ hu).symm
  exact ve ((erase_subset u e) (eq'.symm ▸ va))

lemma opp_reindex (hf : f.card = 3) (w : Part n → ℤ) :
    (∑ d ∈ f.powersetCard 2, w d) = ∑ x ∈ f, w (f.erase x) := by
  symm
  refine sum_bij (fun x _ => f.erase x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem ht, hf]⟩
  · intro x hx y hy eq
    by_contra ne
    have mem : x ∈ f.erase y := mem_erase.mpr ⟨ne, hx⟩
    rw [← eq] at mem
    exact notMem_erase _ _ mem
  · intro a ha
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp ha
    obtain ⟨t, ht, ta⟩ := exists_mem_notMem_of_card_lt_card (by omega : a.card < f.card)
    have se : a ⊆ f.erase t := by
      intro u hu
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, sub hu⟩
    exact ⟨t, ht, (eq_of_subset_of_card_le se (by rw [card_erase_of_mem ht, hf, sz])).symm⟩

lemma Valid.single (h : Valid E 1) : E.card ≤ (3 * 1 + 2).choose 3 := by
  obtain ⟨M, p, _⟩ := h.avoid ∅ (by simp)
  obtain ⟨f, me⟩ := card_eq_one.mp p.2
  have hf : f ∈ M := by rw [me]; simp
  have cf : cov M = f := by simp [me, cov]
  apply p.by_deficit h
  have left : ((∑ d ∈ (cov M).powersetCard 2, (((extNbr E M d).card : ℤ) - 2)) +
      (∑ x ∈ cov M, (((links E M x).card : ℤ) - 1))) ≤ 0 := by
    rw [cf, opp_reindex (h.tri _ (p.1.1 hf)), ← sum_add_distrib]
    apply sum_nonpos
    intro x hx
    have := p.opp_sum h hf hx (p.single_active h hf hx) (p.single_small h hf hx)
    omega
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by decide : 0 ≤ (3 : ℤ)) left)
    (sum_nonneg fun _ _ => Int.natCast_nonneg _)

lemma Valid.zero (h : Valid E 0) : E.card ≤ (3 * 0 + 2).choose 3 := by
  obtain ⟨M, p, _⟩ := h.avoid ∅ (by simp)
  have empty : cov M = ∅ := card_eq_zero.mp (by rw [p.size_cov h])
  have ee : E = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
    p.hits h ha (by rw [empty]; simp)
  rw [ee]
  exact Nat.zero_le _

end TripleBound

-- Reindexing by matched blocks

namespace TripleBound

open Finset

variable {n s : ℕ} {E M : Fam n}

lemma Pack.group (p : Pack E M) (w : Fin n → ℤ) :
    (∑ x ∈ cov M, w x) = ∑ f ∈ M, ∑ x ∈ f, w x := by
  have dis : (M : Set (Part n)).PairwiseDisjoint id :=
    fun a ha b hb ne => p.2 a ha b hb ne
  exact sum_biUnion (f := w) dis

-- Mark one of the two vertices of each pair, then sum first over the marked vertex.
lemma ordered_pair_sum (W : Part n) (F : Part n → ℤ) :
    2 * (∑ a ∈ W.powersetCard 2, F a) =
      ∑ i ∈ W, ∑ j ∈ W, if j ≠ i then F {i,j} else 0 := by
  calc
    2 * (∑ a ∈ W.powersetCard 2, F a) =
        ∑ a ∈ W.powersetCard 2, ∑ _i ∈ a, F a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [sum_const, (mem_powersetCard.mp ha).2, nsmul_eq_mul, Nat.cast_ofNat]
    _ = ∑ i ∈ W, ∑ a ∈ (W.powersetCard 2).filter (fun a => i ∈ a), F a := by
      refine Finset.sum_comm' (f := fun a _ => F a) ?_
      intro a i
      rw [mem_filter]
      exact ⟨fun h => ⟨h, (mem_powersetCard.mp h.1).1 h.2⟩, fun h => h.1⟩
    _ = ∑ i ∈ W, ∑ j ∈ W, if j ≠ i then F {i,j} else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, filter_ne']
      symm
      refine sum_bij (fun j _ => ({i,j} : Part n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        obtain ⟨ne, hjW⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hi (singleton_subset_iff.mpr hjW), card_pair ne.symm⟩,
          mem_insert_self _ _⟩
      · intro j hj k _ eq
        have hjk : j ∈ ({i,k} : Part n) := by rw [← eq]; simp
        exact mem_singleton.mp ((mem_insert.mp hjk).resolve_left (mem_erase.mp hj).1)
      · intro a ha
        obtain ⟨hp, hia⟩ := mem_filter.mp ha
        obtain ⟨sub, ca⟩ := mem_powersetCard.mp hp
        obtain ⟨j, hj⟩ := card_eq_one.mp
          (show (a.erase i).card = 1 by rw [card_erase_of_mem hia, ca])
        have hja : j ∈ a.erase i := by rw [hj]; exact mem_singleton_self _
        obtain ⟨ne, mem⟩ := mem_erase.mp hja
        exact ⟨j, mem_erase.mpr ⟨ne, sub mem⟩, by rw [← hj, insert_erase hia]⟩

lemma Best.group_pairs (p : Best E s M) (h : Valid E s) (F : Part n → ℤ) :
    2 * (∑ a ∈ (cov M).powersetCard 2, F a) =
      ∑ f ∈ M, (2 * (∑ i ∈ f, F (f.erase i)) +
        ∑ g ∈ M.erase f, ∑ i ∈ f, ∑ j ∈ g, F {i,j}) := by
  let w : Fin n → Fin n → ℤ := fun i j => if j ≠ i then F {i,j} else 0
  rw [ordered_pair_sum, p.1.group]
  apply sum_congr rfl
  intro f hf
  calc
    (∑ i ∈ f, ∑ j ∈ cov M, w i j) =
        ∑ i ∈ f, ∑ g ∈ M, ∑ j ∈ g, w i j :=
      sum_congr rfl fun i _ => p.1.group (w i)
    _ = ∑ g ∈ M, ∑ i ∈ f, ∑ j ∈ g, w i j := sum_comm
    _ = (∑ i ∈ f, ∑ j ∈ f, w i j) +
        ∑ g ∈ M.erase f, ∑ i ∈ f, ∑ j ∈ g, w i j :=
      (add_sum_erase M (fun g => ∑ i ∈ f, ∑ j ∈ g, w i j) hf).symm
    _ = _ := by
      refine congrArg₂ (fun a b : ℤ => a + b) ?_ ?_
      · rw [← opp_reindex (h.tri _ (p.1.1 hf)), ordered_pair_sum]
      · apply sum_congr rfl
        intro g hg
        obtain ⟨ne, gm⟩ := mem_erase.mp hg
        have dis := p.1.2 g gm f hf ne
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have diff : j ≠ i := by
          rintro rfl
          exact Finset.disjoint_left.mp dis hj hi
        exact if_pos diff

end TripleBound

-- Sums over ordered tuples of distinct blocks

namespace TripleBound

open Finset

variable {α : Type} [DecidableEq α] (M : Finset α)

def pairTotal (F : α → α → ℤ) : ℤ :=
  ∑ f ∈ M, ∑ g ∈ M.erase f, F f g

def triTotal (T : α → α → α → ℤ) : ℤ :=
  ∑ f ∈ M, ∑ g ∈ M.erase f, ∑ k ∈ (M.erase f).erase g, T f g k

lemma pairTotal_swap (F : α → α → ℤ) :
    pairTotal M (fun f g => F g f) = pairTotal M F := by
  unfold pairTotal
  apply Finset.sum_comm' (f := fun f g => F g f)
  intro f g
  simp only [mem_erase]
  exact ⟨fun ⟨hf, hgf, hg⟩ => ⟨⟨hgf.symm, hf⟩, hg⟩,
    fun ⟨⟨hfg, hf⟩, hg⟩ => ⟨hf, hfg.symm, hg⟩⟩

lemma triTotal_rot (T : α → α → α → ℤ) :
    triTotal M (fun f g k => T g k f) = triTotal M T := by
  let F := fun f g => ∑ k ∈ (M.erase f).erase g, T f k g
  calc
    triTotal M (fun f g k => T g k f) = pairTotal M (fun f g => F g f) := by
      unfold triTotal pairTotal
      refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
      exact sum_congr erase_right_comm fun _ _ => rfl
    _ = pairTotal M F := pairTotal_swap M F
    _ = triTotal M T := by
      unfold pairTotal triTotal
      exact sum_congr rfl fun f _ => pairTotal_swap (M.erase f) (T f)

lemma pairTotal_nonpos (F : α → α → ℤ)
    (h : ∀ f ∈ M, ∀ g ∈ M, f ≠ g → F f g + F g f ≤ 0) :
    pairTotal M F ≤ 0 := by
  have bound : pairTotal M F + pairTotal M (fun f g => F g f) ≤ 0 := by
    unfold pairTotal
    simp only [← sum_add_distrib]
    refine sum_nonpos fun f hf => sum_nonpos fun g hg => ?_
    obtain ⟨hgf, hgm⟩ := mem_erase.mp hg
    exact h f hf g hgm hgf.symm
  rw [pairTotal_swap M F] at bound
  omega

lemma triTotal_nonpos (T : α → α → α → ℤ)
    (h : ∀ f ∈ M, ∀ g ∈ M, ∀ k ∈ M, f ≠ g → f ≠ k → g ≠ k →
      T f g k + T g k f + T k f g ≤ 0) :
    triTotal M T ≤ 0 := by
  have bound : triTotal M T + triTotal M (fun f g k => T g k f) +
      triTotal M (fun f g k => T k f g) ≤ 0 := by
    unfold triTotal
    simp only [← sum_add_distrib]
    refine sum_nonpos fun f hf => sum_nonpos fun g hg => sum_nonpos fun k hk => ?_
    obtain ⟨hgf, hgm⟩ := mem_erase.mp hg
    obtain ⟨hkg, hkf⟩ := mem_erase.mp hk
    obtain ⟨hne, hkm⟩ := mem_erase.mp hkf
    exact h f hf g hgm k hkm hgf.symm hne.symm hkg.symm
  rw [triTotal_rot M (fun f g k => T g k f), triTotal_rot M T] at bound
  omega

end TripleBound

-- Permutation bounds for a three by three array

namespace TripleBound

open Finset

/-! Permutation estimates for the nine crossing pairs of two triples.
A permutation is given by two ordered lists of three distinct indices.
The row and column orders can be chosen independently. -/

def GridOrder (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

variable {a b c i j k : Fin 3}

lemma GridOrder.rot (p : GridOrder a b c) : GridOrder b c a :=
  ⟨p.2.2, p.1.symm, p.2.1.symm⟩

lemma GridOrder.flip (p : GridOrder a b c) : GridOrder a c b :=
  ⟨p.2.1, p.1, p.2.2.symm⟩

lemma gridOrder012 : GridOrder 0 1 2 := by unfold GridOrder; decide

lemma gridOrder_start (a : Fin 3) : ∃ b c, GridOrder a b c := by
  have aux : ∀ t : Fin 3, ∃ u v : Fin 3, t ≠ u ∧ t ≠ v ∧ u ≠ v := by decide
  exact aux a

lemma GridOrder.exhaust (p : GridOrder a b c) (t : Fin 3) :
    t = a ∨ t = b ∨ t = c := by
  have aux : ∀ x y z t : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      t = x ∨ t = y ∨ t = z := by decide
  exact aux a b c t p.1 p.2.1 p.2.2

lemma GridOrder.sum3 (p : GridOrder a b c) (f : Fin 3 → ℤ) :
    ∑ t, f t = f a + f b + f c := by
  have h : (univ : Finset (Fin 3)) = {a, b, c} := by
    ext t
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact p.exhaust t
  have ha : a ∉ ({b, c} : Finset (Fin 3)) := by simp [p.1, p.2.1]
  have hb : b ∉ ({c} : Finset (Fin 3)) := by simp [p.2.2]
  rw [h, sum_insert ha, sum_insert hb, sum_singleton, add_assoc]

def gridSum (H : Fin 3 → Fin 3 → ℤ) : ℤ := ∑ a, ∑ i, H a i

lemma gridSum_order (H : Fin 3 → Fin 3 → ℤ) (p : GridOrder a b c)
    (q : GridOrder i j k) :
    gridSum H = (H a i + H a j + H a k) + (H b i + H b j + H b k) +
      (H c i + H c j + H c k) := by
  unfold gridSum
  rw [p.sum3, q.sum3 (H a), q.sum3 (H b), q.sum3 (H c)]

lemma gridSum_const (v : ℤ) : gridSum (fun _ _ => v) = 9 * v := by
  rw [gridSum_order _ gridOrder012 gridOrder012]
  omega

lemma gridSum_mono {H m : Fin 3 → Fin 3 → ℤ} (h : ∀ a i, H a i ≤ m a i) :
    gridSum H ≤ gridSum m := by
  unfold gridSum
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

structure GridPattern (H : Fin 3 → Fin 3 → ℤ) : Prop where
  cell : ∀ a i, 0 ≤ H a i ∧ H a i ≤ 1
  perm : ∀ {a b c i j k}, GridOrder a b c → GridOrder i j k →
    H a i + H b j + H c k ≤ 2

def gridOpp (H : Fin 3 → Fin 3 → ℤ) (a i : Fin 3) : Prop :=
  ∃ b c j k, GridOrder a b c ∧ GridOrder i j k ∧ H b j = 1 ∧ H c k = 1

def gridParallel (H : Fin 3 → Fin 3 → ℤ) : Prop :=
  (∃ a, ∀ i, H a i = 0) ∨ (∃ i, ∀ a, H a i = 0)

def gridFullLine (H : Fin 3 → Fin 3 → ℤ) : Prop :=
  (∃ a, ∀ i, H a i = 1) ∨ (∃ i, ∀ a, H a i = 1)

/-- Only the two-cell estimate is needed for a single high or a full line.
The stronger opposite-cell estimate is supplied separately. -/
structure GridWeights (H m : Fin 3 → Fin 3 → ℤ) (z : ℤ) : Prop where
  nonneg : ∀ a i, 0 ≤ m a i
  pair : ∀ {a b c i j k}, GridOrder a b c → GridOrder i j k →
    H a i = 1 → z ≤ m b j + m c k

variable {H m : Fin 3 → Fin 3 → ℤ} {z : ℤ}

lemma GridPattern.six (P : GridPattern H) : gridSum H ≤ 6 := by
  have q := gridOrder012
  rw [gridSum_order _ q q]
  have := P.perm q q
  have h₁ := P.perm q q.rot
  have h₂ := P.perm q q.rot.rot
  omega

lemma GridPattern.hit (P : GridPattern H) (h : 0 < gridSum H) :
    ∃ a i, H a i = 1 := by
  by_contra! hn
  have e : gridSum H ≤ gridSum (fun _ _ => 0) := by
    apply gridSum_mono
    intro x y
    have bound := P.cell x y
    have ne := hn x y
    omega
  rw [gridSum_const] at e
  omega

lemma GridPattern.zero (P : GridPattern H) : ∃ a i, H a i = 0 := by
  by_contra! hn
  have e : gridSum (fun _ _ => 1) ≤ gridSum H := by
    apply gridSum_mono
    intro x y
    have bound := P.cell x y
    have ne := hn x y
    omega
  rw [gridSum_const] at e
  have := P.six
  omega

lemma GridPattern.noOpp (P : GridPattern H) (p : GridOrder a b c)
    (q : GridOrder i j k) (hn : ¬gridOpp H a i) : H b j + H c k ≤ 1 := by
  have hb := P.cell b j
  have hc := P.cell c k
  by_contra! h
  exact hn ⟨b, c, j, k, p, q, by omega, by omega⟩

lemma GridPattern.opp_zero (P : GridPattern H) (ho : gridOpp H a i) :
    H a i = 0 := by
  obtain ⟨b, c, j, k, p, q, hb, hc⟩ := ho
  have := P.perm p q
  have ha := P.cell a i
  omega

lemma GridPattern.four_opp (P : GridPattern H) (h : 4 ≤ gridSum H) :
    ∃ a i, gridOpp H a i := by
  by_contra! hn
  have small : ∀ {a b c i j k}, GridOrder a b c → GridOrder i j k →
      H a i + H b j + H c k ≤ 1 := by
    intro a b c i j k p q
    have ha := P.noOpp p q (hn _ _)
    have hb := P.noOpp p.rot q.rot (hn _ _)
    have hc := P.noOpp p.rot.rot q.rot.rot (hn _ _)
    omega
  have q := gridOrder012
  rw [gridSum_order _ q q] at h
  have h₀ := small q q
  have h₁ := small q q.rot
  have h₂ := small q q.rot.rot
  omega

lemma GridPattern.line_of_noOpp (P : GridPattern H) (h : 3 ≤ gridSum H)
    (hn : ∀ a i, ¬gridOpp H a i) : gridFullLine H := by
  obtain ⟨a, i, ha⟩ := P.hit (by omega)
  obtain ⟨b, c, p⟩ := gridOrder_start a
  obtain ⟨j, k, q⟩ := gridOrder_start i
  rw [gridSum_order H p q] at h
  have bj := P.noOpp p.rot.rot q.rot.rot (hn _ _)
  have bk := P.noOpp p.rot.rot q.flip.rot.rot (hn _ _)
  have cj := P.noOpp p.rot q.flip.rot (hn _ _)
  have ck := P.noOpp p.rot q.rot (hn _ _)
  have jb := P.noOpp p.rot.rot q.rot.rot.flip (hn _ _)
  have jc := P.noOpp p.rot q.flip.rot.flip (hn _ _)
  have kb := P.noOpp p.rot.rot q.flip.rot.rot.flip (hn _ _)
  have kc := P.noOpp p.rot q.rot.flip (hn _ _)
  have aj := P.cell a j
  have ak := P.cell a k
  have bi := P.cell b i
  have ci := P.cell c i
  by_cases e : H a j = 1
  · left
    refine ⟨a, ?_⟩
    intro t
    rcases q.exhaust t with rfl | rfl | rfl <;> omega
  · right
    refine ⟨i, ?_⟩
    intro t
    rcases p.exhaust t with rfl | rfl | rfl <;> omega

/-- Each of the three permutations of the other parity contains one
of the displayed cells. If all three are zero and none is opposite,
each of those permutations contains at most one high. -/
lemma GridPattern.four_meets (P : GridPattern H) (h : 4 ≤ gridSum H)
    (p : GridOrder a b c) (q : GridOrder i j k)
    (ha : H a i ≠ 1) (hb : H b j ≠ 1) (hc : H c k ≠ 1) :
    gridOpp H a i ∨ gridOpp H b j ∨ gridOpp H c k := by
  by_contra! hn
  have h₀ := P.noOpp p q.flip hn.1
  have h₁ := P.noOpp p.rot q.rot.flip hn.2.1
  have h₂ := P.noOpp p.rot.rot q.rot.rot.flip hn.2.2
  have ba := P.cell a i
  have bb := P.cell b j
  have bc := P.cell c k
  rw [gridSum_order H p q] at h
  omega

lemma GridWeights.single (W : GridWeights H m z) (hh : H a i = 1) :
    2 * z ≤ gridSum m := by
  obtain ⟨b, c, p⟩ := gridOrder_start a
  obtain ⟨j, k, q⟩ := gridOrder_start i
  rw [gridSum_order _ p q]
  have ha := W.nonneg a i
  have hb := W.nonneg a j
  have hc := W.nonneg a k
  have hd := W.nonneg b i
  have he := W.nonneg c i
  have h₀ := W.pair p q hh
  have h₁ := W.pair p q.flip hh
  omega

lemma GridWeights.fullLine (W : GridWeights H m z) (hl : gridFullLine H) :
    3 * z ≤ gridSum m := by
  rcases hl with ⟨a, ha⟩ | ⟨i, hi⟩
  · obtain ⟨b, c, p⟩ := gridOrder_start a
    have q := gridOrder012
    rw [gridSum_order _ p q]
    have na := W.nonneg a 0
    have nb := W.nonneg a 1
    have nc := W.nonneg a 2
    have h₀ := W.pair p q (ha _)
    have h₁ := W.pair p q.rot (ha _)
    have h₂ := W.pair p q.rot.rot (ha _)
    omega
  · obtain ⟨j, k, q⟩ := gridOrder_start i
    have p := gridOrder012
    rw [gridSum_order _ p q]
    have na := W.nonneg 0 i
    have nb := W.nonneg 1 i
    have nc := W.nonneg 2 i
    have h₀ := W.pair p q (hi _)
    have h₁ := W.pair p.rot q (hi _)
    have h₂ := W.pair p.rot.rot q (hi _)
    omega

lemma GridWeights.four (W : GridWeights H m z) (P : GridPattern H)
    (opp : ∀ a i, gridOpp H a i → z ≤ m a i) (h : 4 ≤ gridSum H) :
    3 * z ≤ gridSum m := by
  have line : ∀ {a b c i j k}, GridOrder a b c → GridOrder i j k →
      z ≤ m a i + m b j + m c k := by
    intro a b c i j k p q
    have na := W.nonneg a i
    have nb := W.nonneg b j
    have nc := W.nonneg c k
    by_cases ha : H a i = 1
    · have := W.pair p q ha
      omega
    by_cases hb : H b j = 1
    · have := W.pair p.rot q.rot hb
      omega
    by_cases hc : H c k = 1
    · have := W.pair p.rot.rot q.rot.rot hc
      omega
    rcases P.four_meets h p q ha hb hc with h₀ | h₁ | h₂
    · have := opp _ _ h₀
      omega
    · have := opp _ _ h₁
      omega
    · have := opp _ _ h₂
      omega
  have q := gridOrder012
  rw [gridSum_order _ q q]
  have h₀ := line q q
  have h₁ := line q q.rot
  have h₂ := line q q.rot.rot
  omega

lemma GridPattern.rowpos (P : GridPattern H) (hn : ¬gridParallel H)
    (a : Fin 3) (q : GridOrder i j k) : 1 ≤ H a i + H a j + H a k := by
  have hi := P.cell a i
  have hj := P.cell a j
  have hk := P.cell a k
  by_contra! h
  apply hn
  left
  refine ⟨a, ?_⟩
  intro t
  rcases q.exhaust t with rfl | rfl | rfl <;> omega

lemma GridPattern.colpos (P : GridPattern H) (hn : ¬gridParallel H)
    (p : GridOrder a b c) (i : Fin 3) : 1 ≤ H a i + H b i + H c i := by
  have ha := P.cell a i
  have hb := P.cell b i
  have hc := P.cell c i
  by_contra! h
  apply hn
  right
  refine ⟨i, ?_⟩
  intro t
  rcases p.exhaust t with rfl | rfl | rfl <;> omega

/-- If the two permutations through a zero each contain at most k - 4
highs, the other four permutations are saturated. An adjacent zero
would then force an empty row or column. -/
lemma GridPattern.dense_zero (P : GridPattern H) (h : 5 ≤ gridSum H)
    (hn : ¬gridParallel H) (ha : H a i = 0) :
    gridSum H = 5 ∧ gridOpp H a i := by
  obtain ⟨b, c, p⟩ := gridOrder_start a
  obtain ⟨j, k, q⟩ := gridOrder_start i
  by_contra bad
  have small : ∀ {u v}, GridOrder i u v →
      H b u + H c v ≤ gridSum H - 4 := by
    intro u v r
    by_cases e : gridSum H = 5
    · have := P.noOpp p r (fun ho => bad ⟨e, ho⟩)
      omega
    · have := P.perm p r
      omega
  have d₁ := small q
  have d₂ := small q.flip
  clear small bad
  have s₁ := P.perm p q.rot
  have s₂ := P.perm p q.rot.rot
  have s₃ := P.perm p q.flip.rot
  have s₄ := P.perm p q.flip.rot.rot
  have sum := gridSum_order H p q
  have e₁ : H a j + H b k + H c i = 2 := by omega
  have e₂ : H a k + H b i + H c j = 2 := by omega
  have e₃ : H a k + H b j + H c i = 2 := by omega
  have e₄ : H a j + H b i + H c k = 2 := by omega
  clear s₁ s₂ s₃ s₄ d₁ d₂
  have ai := P.rowpos hn a q
  have bi := P.rowpos hn b q
  have ci := P.rowpos hn c q
  have ia := P.colpos hn p i
  have ja := P.colpos hn p j
  have ka := P.colpos hn p k
  have bj := (P.cell b j).2
  have bk := (P.cell b k).2
  have cj := (P.cell c j).2
  have ck := (P.cell c k).2
  have aj : 1 ≤ H a j := by omega
  have ak : 1 ≤ H a k := by omega
  have ib : 1 ≤ H b i := by omega
  have ic : 1 ≤ H c i := by omega
  omega

/-- In the parallel case the unused row or column consists of opposite cells. -/
lemma GridPattern.empty_opp (P : GridPattern H) (h : 5 ≤ gridSum H)
    (he : (∀ t, H a t = 0) ∨ (∀ t, H t i = 0)) : gridOpp H a i := by
  obtain ⟨b, c, p⟩ := gridOrder_start a
  obtain ⟨j, k, q⟩ := gridOrder_start i
  by_contra hn
  have d₁ := P.noOpp p q hn
  have d₂ := P.noOpp p q.flip hn
  rw [gridSum_order H p q] at h
  rcases he with he | he
  · rw [he i, he j, he k] at h
    have hb := P.cell b i
    have hc := P.cell c i
    omega
  · rw [he a, he b, he c] at h
    have hj := P.cell a j
    have hk := P.cell a k
    omega

/-- Outside the parallel case there are exactly four zeros, all opposite.
Weights can be measured in arbitrary integral units. -/
lemma GridPattern.dense_mass (P : GridPattern H) (h : 5 ≤ gridSum H)
    (hn : ¬gridParallel H) (nm : ∀ a i, 0 ≤ m a i)
    (opp : ∀ a i, gridOpp H a i → z ≤ m a i) :
    gridSum H = 5 ∧ 4 * z ≤ gridSum m := by
  obtain ⟨a, i, ha⟩ := P.zero
  have eq := (P.dense_zero h hn ha).1
  refine ⟨eq, ?_⟩
  have mass : gridSum (fun a i => z - z * H a i) ≤ gridSum m := by
    apply gridSum_mono
    intro b j
    have hb := P.cell b j
    by_cases e : H b j = 0
    · rw [e, mul_zero, sub_zero]
      exact opp _ _ (P.dense_zero h hn e).2
    · rw [show H b j = 1 by omega, mul_one, sub_self]
      exact nm b j
  have tot : gridSum (fun a i => z - z * H a i) =
      gridSum (fun _ _ => z) - z * gridSum H := by
    unfold gridSum
    simp only [sum_sub_distrib, mul_sum]
  rw [tot, gridSum_const, eq] at mass
  omega

lemma GridPattern.five_mass (P : GridPattern H) (h : 5 ≤ gridSum H)
    (nm : ∀ a i, 0 ≤ m a i) (nz : 0 ≤ z)
    (opp : ∀ a i, gridOpp H a i → z ≤ m a i) : 3 * z ≤ gridSum m := by
  by_cases hp : gridParallel H
  · rcases hp with ⟨a, ha⟩ | ⟨i, hi⟩
    · obtain ⟨b, c, p⟩ := gridOrder_start a
      have r : ∀ i, z ≤ m a i := fun i => opp a i (P.empty_opp h (Or.inl ha))
      rw [gridSum_order m p gridOrder012]
      have h₀ := r 0
      have h₁ := r 1
      have h₂ := r 2
      have b₀ := nm b 0
      have b₁ := nm b 1
      have b₂ := nm b 2
      have c₀ := nm c 0
      have c₁ := nm c 1
      have c₂ := nm c 2
      omega
    · obtain ⟨j, k, q⟩ := gridOrder_start i
      have r : ∀ a, z ≤ m a i := fun a => opp a i (P.empty_opp h (Or.inr hi))
      rw [gridSum_order m gridOrder012 q]
      have h₀ := r 0
      have h₁ := r 1
      have h₂ := r 2
      have j₀ := nm 0 j
      have j₁ := nm 1 j
      have j₂ := nm 2 j
      have k₀ := nm 0 k
      have k₁ := nm 1 k
      have k₂ := nm 2 k
      omega
  · have := (P.dense_mass h hp nm opp).2
    omega

open scoped Classical

lemma GridPattern.five_opp (P : GridPattern H) (h : 5 ≤ gridSum H) :
    3 ≤ gridSum (fun a i => if gridOpp H a i then 1 else 0) := by
  have e := P.five_mass (m := fun a i => if gridOpp H a i then 1 else 0)
    (z := 1) h (by
      intro a i
      split <;> decide) (by decide)
    (fun _ _ ho => by simp [ho])
  simpa using e

lemma GridWeights.bound (W : GridWeights H m z) (P : GridPattern H)
    (hz : z = 2 ∨ z = 3) (opp : ∀ a i, gridOpp H a i → z ≤ m a i) :
    gridSum H ≤ 6 ∧ ((z - 1) * gridSum H ≤ gridSum m ∨
      (z = 3 ∧ gridParallel H ∧ 5 ≤ gridSum H)) := by
  have cap := P.six
  refine ⟨cap, ?_⟩
  by_cases h : 4 ≤ gridSum H
  · have mass := W.four P opp h
    rcases hz with rfl | rfl
    · left
      norm_num
      omega
    by_cases five : 5 ≤ gridSum H
    · by_cases hp : gridParallel H
      · exact Or.inr ⟨rfl, hp, five⟩
      · have := P.dense_mass five hp W.nonneg opp
        left
        norm_num
        omega
    · left
      norm_num
      omega
  · left
    by_cases pos : 0 < gridSum H
    · obtain ⟨a, i, ha⟩ := P.hit pos
      have := W.single ha
      rcases hz with rfl | rfl <;> norm_num <;> omega
    · have nm : gridSum (fun _ _ => 0) ≤ gridSum m := gridSum_mono W.nonneg
      rw [gridSum_const] at nm
      rcases hz with rfl | rfl <;> norm_num <;> omega

end TripleBound

-- Local costs and the choice of a matching avoiding a pair of maximum degree

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {f g b a : Part n} {x y : Fin n}

def ell (E M : Fam n) (i : Fin n) : ℤ := (links E M i).card
def qn (E M : Fam n) (a : Part n) : ℤ := (extNbr E M a).card
def active (E M : Fam n) (i : Fin n) : ℤ := if ell E M i = 0 then 0 else 1
def green (E M : Fam n) (f : Part n) : ℤ := ∑ i ∈ f, active E M i
def dead (E M : Fam n) (f : Part n) : ℤ := 3 - green E M f

structure Board (E M : Fam n) (s : ℕ) : Prop where
  ok : Valid E s
  best : Best E s M
  large : 2 ≤ s
  degree : ∀ a : Part n, a.card = 2 →
    ((nbr E a).card : ℤ) + (∑ f ∈ M, dead E M f) ≤ 3 * (s : ℤ)

def light (q : ℤ) : ℤ := if q ≤ 2 then 1 else 0
def bothEmpty (a b : ℤ) : ℤ := if a = 0 ∧ b = 0 then 1 else 0
def high (a b q : ℤ) : ℤ := if 4 + bothEmpty a b ≤ q then 1 else 0

def miss (E : Fam n) (a : Part n) (x : Fin n) : ℤ :=
  if x ∉ a ∧ insert x a ∉ E then 1 else 0

def missing (E : Fam n) (a f : Part n) : ℤ := ∑ x ∈ f, miss E a x

def leftCost (E M : Fam n) (a : Part n) : ℤ :=
  9 * (qn E M a - 2) - 3 * missing E a (cov M)

def linkCost (E M : Fam n) (i : Fin n) : ℤ := 9 * (ell E M i - 1)

def localLink (s : ℕ) (a q l : ℤ) : ℤ :=
  if l = 0 ∨ l + q ≤ 3 then 0
  else if 2 * ((s : ℤ) + 1) < l then 5
  else if l ≤ (s : ℤ) + 2 then 1
  else if l = 2 * ((s : ℤ) + 1) ∧ a = 3 then 3 else 2

def loadA (E M : Fam n) (s : ℕ) (f : Part n) (i : Fin n) : ℤ :=
  localLink s (green E M f) (qn E M (f.erase i)) (ell E M i)

def loadB (E M : Fam n) (s : ℕ) (f : Part n) : ℤ :=
  ∑ i ∈ f, if 5 * (s : ℤ) < ell E M i then 1 else 0

def oppCharge (a b q : ℤ) : ℤ :=
  if 4 ≤ q then b - 1 else if q = 3 then max 0 (a + b - 4) else 0

def crossCharge (a b q : ℤ) : ℤ :=
  if 4 ≤ q then a + b - 2 else if q = 3 then max 0 (a + b - 4) else 3 * (q - 2)

def oneBill (E M : Fam n) (s : ℕ) (f g : Part n) : ℤ :=
  ∑ i ∈ f, (3 * loadA E M s f i +
    oppCharge (green E M f) (green E M g) (qn E M (f.erase i)) -
    light (qn E M (f.erase i)) * missing E (f.erase i) g)

def bothCell (E M : Fam n) (f g a : Part n) : ℤ :=
  if green E M f = 0 ∧ green E M g = 0 then 0
  else crossCharge (green E M f) (green E M g) (qn E M a) -
    light (qn E M a) * (missing E a f + missing E a g)

def bothBill (E M : Fam n) (f g : Part n) : ℤ :=
  ∑ i ∈ f, ∑ j ∈ g, bothCell E M f g {i,j}

def thirdCell (E M : Fam n) (f g b a : Part n) : ℤ :=
  let j := bothEmpty (green E M f) (green E M g)
  let k := high (green E M f) (green E M g) (qn E M a)
  3 * (green E M b - 1) * k - j * (1-k) * dead E M b -
    (3 - j) * light (qn E M a) * missing E a b

def thirdBill (E M : Fam n) (f g b : Part n) : ℤ :=
  ∑ i ∈ f, ∑ j ∈ g, thirdCell E M f g b {i,j}

def pairBill (E M : Fam n) (s : ℕ) (f g : Part n) : ℤ :=
  6 * oneBill E M s f g + 3 * bothBill E M f g

def tripleBill (E M : Fam n) (s : ℕ) (f g b : Part n) : ℤ :=
  thirdBill E M f g b + 18 * loadB E M s f

def PairIneq (E M : Fam n) (s : ℕ) (f g : Part n) : Prop :=
  oneBill E M s f g + oneBill E M s g f + bothBill E M f g ≤ 0

def TripleIneq (E M : Fam n) (s : ℕ) (f g b : Part n) : Prop :=
  tripleBill E M s f g b + tripleBill E M s g b f + tripleBill E M s b f g ≤ 0

lemma qn_nonneg (E M : Fam n) (a : Part n) : 0 ≤ qn E M a :=
  Int.natCast_nonneg _
lemma ell_nonneg (E M : Fam n) (i : Fin n) : 0 ≤ ell E M i :=
  Int.natCast_nonneg _
lemma act_range (E M : Fam n) (i : Fin n) : 0 ≤ active E M i ∧ active E M i ≤ 1 := by
  unfold active
  split <;> omega

lemma active_iff : active E M x = 1 ↔ (links E M x).Nonempty := by
  rw [← card_pos]
  unfold active ell
  split <;> omega

lemma Board.card (h : Board E M s) (hf : f ∈ M) : f.card = 3 :=
  h.ok.tri f (h.best.1.1 hf)

lemma Board.green_bounds (h : Board E M s) (hf : f ∈ M) :
    0 ≤ green E M f ∧ green E M f ≤ 3 := by
  unfold green
  refine ⟨sum_nonneg (fun i _ => (act_range E M i).1), ?_⟩
  calc
    _ ≤ ∑ _i ∈ f, (1 : ℤ) := sum_le_sum fun i _ => (act_range E M i).2
    _ = _ := by simp [h.card hf]

lemma Board.dead_nonneg (h : Board E M s) (hf : f ∈ M) : 0 ≤ dead E M f :=
  sub_nonneg.mpr (h.green_bounds hf).2

lemma missing_eq (E : Fam n) (a f : Part n) :
    missing E a f = (((f \ a).filter (fun x => insert x a ∉ E)).card : ℤ) := by
  have eq : f.filter (fun x => x ∉ a ∧ insert x a ∉ E) =
      (f \ a).filter (fun x => insert x a ∉ E) := by
    ext x
    simp only [mem_filter, mem_sdiff, and_assoc]
  rw [← eq]
  simp [missing, miss]

lemma missing_nonneg (E : Fam n) (a f : Part n) : 0 ≤ missing E a f := by
  rw [missing_eq]
  exact Int.natCast_nonneg _

lemma Pack.split_miss (p : Pack E M) (a : Part n) :
    missing E a (cov M) = ∑ f ∈ M, missing E a f := by
  have dis : (M : Set (Part n)).PairwiseDisjoint id :=
    fun f hf g hg ne => p.2 f hf g hg ne
  unfold missing cov
  exact sum_biUnion dis

lemma Board.self_miss (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f) :
    missing E (f.erase x) f = 0 := by
  unfold missing
  apply sum_eq_zero
  intro y hy
  by_cases eq : y = x
  · subst y
    simp [miss, insert_erase hx, h.best.1.1 hf]
  · simp [miss, mem_erase.mpr ⟨eq, hy⟩]

lemma Board.miss_lower (h : Board E M s) (size : a.card = 2) (sub : a ⊆ cov M) :
    qn E M a - 2 + (∑ f ∈ M, dead E M f) ≤ missing E a (cov M) := by
  have dst := h.degree a size
  have iden : ((cov M \ a).filter (fun x => insert x a ∈ E)) =
      nbr E a ∩ cov M := by
    ext z
    simp only [mem_inter, mem_nbr, mem_filter, mem_sdiff]
    tauto
  have partition := card_filter_add_card_filter_not (s := cov M \ a)
    (p := fun x => insert x a ∈ E)
  rw [iden] at partition
  have sizeW := h.best.size_cov h.ok
  have rem := card_sdiff_add_card_eq_card sub
  have splitn := card_sdiff_add_card_inter (nbr E a) (cov M)
  rw [missing_eq]
  unfold qn extNbr
  omega

lemma Board.opp_q (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f) :
    qn E M (f.erase x) ≤ (s : ℤ) + 1 := by
  have size : (f.erase x).card ≤ 2 := by rw [card_erase_of_mem hx, h.card hf]
  have bound := h.best.q_bound h.ok size
  have one := affected_one h.best.1 hf (erase_subset x f)
  unfold qn
  omega

lemma Board.pair_q (h : Board E M s) (a : Part n) (size : a.card ≤ 2) :
    qn E M a ≤ (s : ℤ) + 2 := by
  have bound := h.best.q_bound h.ok size
  have two := (affected_le h.best.1 a).trans ((card_le_card inter_subset_right).trans size)
  unfold qn
  omega

lemma Valid.board (h : Valid E s) (large : 2 ≤ s) :
    ∃ M, Board E M s := by
  obtain ⟨A, p, _⟩ := h.avoid ∅ (by simp)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by rw [p.2]; omega : 0 < A.card)
  obtain ⟨x, hx⟩ := h.pos (p.1.1 hf)
  let pairs := (univ : Part n).powersetCard 2
  have two : (f.erase x).card = 2 := by rw [card_erase_of_mem hx, h.tri _ (p.1.1 hf)]
  have ok : f.erase x ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _, two⟩
  obtain ⟨D, hd, mx⟩ := pairs.exists_max_image (fun a => (nbr E a).card) ⟨_, ok⟩
  have size := (mem_powersetCard.mp hd).2
  obtain ⟨M, b, out⟩ := h.avoid D size.le
  have sub := b.covers h out
  have active_n : ∀ z ∈ nbr E D, active E M z = 1 := by
    intro z hz
    exact active_iff.mpr ⟨D, mem_links.mpr ⟨size, out.symm, (mem_nbr.mp hz).2⟩⟩
  have lower : ((nbr E D).card : ℤ) ≤ ∑ t ∈ M, green E M t := by
    calc
      ((nbr E D).card : ℤ) = ∑ _i ∈ nbr E D, (1 : ℤ) := by simp
      _ = ∑ i ∈ nbr E D, active E M i :=
        sum_congr rfl (fun i hi => (active_n i hi).symm)
      _ ≤ ∑ i ∈ cov M, active E M i :=
        sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (act_range E M i).1)
      _ = ∑ t ∈ M, green E M t := b.1.group _
  refine ⟨M, h, b, large, ?_⟩
  intro a ha
  have most := mx a (mem_powersetCard.mpr ⟨subset_univ _, ha⟩)
  change (nbr E a).card ≤ (nbr E D).card at most
  simp only [dead, sum_sub_distrib, sum_const, nsmul_eq_mul, b.2]
  omega

lemma bothBill_swap (E M : Fam n) (f g : Part n) :
    bothBill E M f g = bothBill E M g f := by
  unfold bothBill
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [bothCell, pair_comm i j, and_comm (a := green E M f = 0),
    add_comm (missing E {j,i} f) (missing E {j,i} g), crossCharge,
    add_comm (green E M f) (green E M g)]

lemma bothEmpty_flip (a b : ℤ) : bothEmpty a b = bothEmpty b a := by
  unfold bothEmpty
  split_ifs <;> omega

lemma thirdBill_swap (E M : Fam n) (f g b : Part n) :
    thirdBill E M f g b = thirdBill E M g f b := by
  unfold thirdBill
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [thirdCell, high, pair_comm i j,
    bothEmpty_flip (green E M f) (green E M g)]

lemma Board.from_cost (h : Board E M s)
    (paid : (∑ a ∈ (cov M).powersetCard 2, leftCost E M a) +
      (∑ i ∈ cov M, linkCost E M i) ≤ 0) :
    E.card ≤ (3 * s + 2).choose 3 := by
  apply h.best.by_deficit h.ok
  simp only [leftCost, linkCost, qn, ell, sum_sub_distrib, missing_eq, ← mul_sum] at paid
  simp only [sum_sub_distrib]
  linarith only [paid]

end TripleBound

-- From three local inequalities to the global bound

namespace TripleBound

open Finset

variable {n s : ℕ} {E M : Fam n} {f g a : Part n} {x y : Fin n}

def baseLink (E M : Fam n) (f : Part n) (x : Fin n) : ℤ :=
  linkCost E M x + if qn E M (f.erase x) ≤ 2 then 9 * (qn E M (f.erase x) - 2) else 0

def LinkIneq (E M : Fam n) (s : ℕ) (f : Part n) : Prop :=
  (∑ x ∈ f, baseLink E M f x) ≤
    9 * ((s : ℤ) - 1) * (∑ x ∈ f, loadA E M s f x) +
    9 * ((s : ℤ) - 1) * ((s : ℤ) - 2) * loadB E M s f

lemma green_sum (E M : Fam n) (F : Fam n) :
    (∑ f ∈ F, (green E M f - 1)) =
      2 * (F.card : ℤ) - ∑ f ∈ F, dead E M f := by
  simp only [dead, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

lemma Board.size_drop (h : Board E M s) (hf : f ∈ M) :
    ((M.erase f).card : ℤ) = (s : ℤ) - 1 := by
  rw [card_erase_of_mem hf, h.best.2]
  have := h.large
  omega

lemma Board.size_drop₂ (h : Board E M s) (hf : f ∈ M) (hg : g ∈ M.erase f) :
    (((M.erase f).erase g).card : ℤ) = (s : ℤ) - 2 := by
  rw [card_erase_of_mem hg, card_erase_of_mem hf, h.best.2]
  have := h.large
  omega

lemma Board.middle_opp (h : Board E M s) (hf : f ∈ M) :
    2 - (∑ t ∈ M, dead E M t) ≤
      ∑ t ∈ M.erase f, max (0 : ℤ) (green E M f + green E M t - 4) := by
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (M.erase f).card by
    have := h.size_drop hf
    have := h.large
    omega)
  have a : dead E M g ≤ ∑ t ∈ M.erase f, dead E M t :=
    single_le_sum (fun t ht => h.dead_nonneg (mem_erase.mp ht).2) hg
  have b := add_sum_erase M (dead E M) hf
  have d : max 0 (green E M f + green E M g - 4) ≤
      ∑ t ∈ M.erase f, max (0 : ℤ) (green E M f + green E M t - 4) :=
    single_le_sum (f := fun t => max (0 : ℤ) (green E M f + green E M t - 4))
      (fun _ _ => le_max_left _ _) hg
  apply le_trans _ d
  unfold dead at a b ⊢
  omega

lemma Board.inside_cost (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f) :
    leftCost E M (f.erase x) + linkCost E M x ≤ baseLink E M f x +
      3 * (∑ g ∈ M.erase f,
        (oppCharge (green E M f) (green E M g) (qn E M (f.erase x)) -
         light (qn E M (f.erase x)) * missing E (f.erase x) g)) := by
  have sz : (f.erase x).card = 2 := by rw [card_erase_of_mem hx, h.card hf]
  have lower := h.miss_lower sz (Subset.trans (erase_subset x f) (sub_cov hf))
  have dc := h.dead_nonneg hf
  have ds := add_sum_erase M (dead E M) hf
  have msum := add_sum_erase M (missing E (f.erase x)) hf
  rw [h.self_miss hf hx, zero_add, ← h.best.1.split_miss] at msum
  have up := h.opp_q hf hx
  unfold leftCost baseLink
  by_cases li : qn E M (f.erase x) ≤ 2
  · have nh : ¬ 4 ≤ qn E M (f.erase x) := by omega
    have nm : qn E M (f.erase x) ≠ 3 := by omega
    simp only [li, light, oppCharge, if_true, if_neg nh, if_neg nm, one_mul,
      zero_sub, sum_neg_distrib, msum]
    omega
  have nl : light (qn E M (f.erase x)) = 0 := if_neg li
  by_cases hi : 4 ≤ qn E M (f.erase x)
  · simp only [nl, zero_mul, sub_zero, if_neg li, oppCharge, if_pos hi]
    rw [green_sum, h.size_drop hf]
    omega
  · have me : qn E M (f.erase x) = 3 := by omega
    simp only [nl, zero_mul, sub_zero, if_neg li, oppCharge, if_neg hi, if_pos me]
    have cost := h.middle_opp hf
    omega

lemma Board.cross_cost (h : Board E M s) (hf : f ∈ M) (hg : g ∈ M.erase f)
    (hi : x ∈ f) (hj : y ∈ g) :
    leftCost E M {x,y} ≤ 3 * bothCell E M f g {x,y} +
      ∑ t ∈ (M.erase f).erase g, thirdCell E M f g t {x,y} := by
  have gm := (mem_erase.mp hg).2
  have fg := (mem_erase.mp hg).1.symm
  have ne := (h.best.1.2 f hf g gm fg).forall_ne_finset hi hj
  let a : Part n := {x,y}
  have sz : a.card = 2 := card_pair ne
  have sub : a ⊆ cov M := insert_subset (sub_cov hf hi)
    (singleton_subset_iff.mpr (sub_cov gm hj))
  have lo := h.miss_lower sz sub
  have up := h.pair_q a sz.le
  have ds := add_sum_erase M (dead E M) hf
  rw [← add_sum_erase (M.erase f) (dead E M) hg] at ds
  have ms := h.best.1.split_miss a
  rw [← add_sum_erase M (missing E a) hf,
    ← add_sum_erase (M.erase f) (missing E a) hg] at ms
  have dn : 0 ≤ ∑ t ∈ (M.erase f).erase g, dead E M t :=
    sum_nonneg (fun _ ht => h.dead_nonneg (mem_erase.mp (mem_erase.mp ht).2).2)
  have df : dead E M f = 3 - green E M f := rfl
  have dg : dead E M g = 3 - green E M g := rfl
  have df0 := h.dead_nonneg hf
  have dg0 := h.dead_nonneg gm
  have extra := missing_nonneg E a (cov M)
  have gs := green_sum E M ((M.erase f).erase g)
  rw [h.size_drop₂ hf hg] at gs
  change leftCost E M a ≤ 3 * bothCell E M f g a +
    ∑ t ∈ (M.erase f).erase g, thirdCell E M f g t a
  unfold leftCost bothCell thirdCell
  by_cases emp : green E M f = 0 ∧ green E M g = 0
  · have ef := emp.1
    have eg := emp.2
    by_cases hk : 4 + (1 : ℤ) ≤ qn E M a
    · have nl : ¬ qn E M a ≤ 2 := by omega
      simp only [if_pos emp, high, bothEmpty, light, if_pos hk, if_neg nl,
        zero_mul, mul_zero, mul_one, sub_self, sub_zero, zero_add, ← mul_sum]
      omega
    · by_cases li : qn E M a ≤ 2
      · have mf := missing_nonneg E a f
        have mg := missing_nonneg E a g
        simp only [if_pos emp, high, bothEmpty, light, if_neg hk, if_pos li,
          mul_zero, sub_zero, one_mul, mul_one, zero_sub,
          sum_sub_distrib, sum_neg_distrib, ← mul_sum]
        omega
      · simp only [if_pos emp, high, bothEmpty, light, if_neg hk, if_neg li,
          mul_zero, zero_mul, sub_zero, one_mul, zero_sub, sum_neg_distrib]
        omega
  · by_cases hk : 4 ≤ qn E M a
    · have nl : ¬ qn E M a ≤ 2 := by omega
      simp only [if_neg emp, high, bothEmpty, light, crossCharge, add_zero,
        if_pos hk, if_neg nl, zero_mul, mul_zero, mul_one, sub_zero, ← mul_sum]
      omega
    · by_cases li : qn E M a ≤ 2
      · have ne3 : qn E M a ≠ 3 := by omega
        simp only [if_neg emp, high, bothEmpty, light, crossCharge, add_zero,
          if_neg hk, if_pos li, if_neg ne3, zero_mul, mul_zero, mul_one, sub_zero,
          one_mul, zero_sub, sum_neg_distrib, ← mul_sum]
        omega
      · have me : qn E M a = 3 := by omega
        simp only [if_neg emp, high, bothEmpty, light, crossCharge, add_zero,
          if_neg hk, if_neg li, if_pos me, zero_mul, mul_zero, sub_zero,
          sum_const_zero]
        omega

lemma Board.group_inside (h : Board E M s) (hf : f ∈ M)
    (budget : LinkIneq E M s f) :
    2 * (∑ i ∈ f, leftCost E M (f.erase i)) + 2 * (∑ i ∈ f, linkCost E M i) ≤
    (∑ g ∈ M.erase f, 6 * oneBill E M s f g) +
    ∑ g ∈ M.erase f, ∑ _t ∈ (M.erase f).erase g, 18 * loadB E M s f := by
  let W := fun (i : Fin n) (g : Part n) =>
      oppCharge (green E M f) (green E M g) (qn E M (f.erase i)) -
      light (qn E M (f.erase i)) * missing E (f.erase i) g
  have pay : (∑ i ∈ f, (leftCost E M (f.erase i) + linkCost E M i)) ≤
      (∑ i ∈ f, baseLink E M f i) + 3 * ∑ g ∈ M.erase f, ∑ i ∈ f, W i g := by
    rw [sum_comm (s := M.erase f) (t := f), mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => h.inside_cost hf hi
  have eq : (∑ g ∈ M.erase f, 6 * oneBill E M s f g) =
      18 * ((s : ℤ)-1) * (∑ i ∈ f, loadA E M s f i) +
      6 * (∑ g ∈ M.erase f, ∑ i ∈ f, W i g) := by
    have row : ∀ g, oneBill E M s f g =
        3 * (∑ i ∈ f, loadA E M s f i) + (∑ i ∈ f, W i g) := by
      intro g
      unfold oneBill W
      simp only [add_sub_assoc, sum_add_distrib, ← mul_sum]
    simp only [row, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, h.size_drop hf]
    ring
  have const : (∑ g ∈ M.erase f, ∑ _t ∈ (M.erase f).erase g, 18 * loadB E M s f) =
      18 * ((s : ℤ)-1) * ((s : ℤ)-2) * loadB E M s f := by
    calc
      _ = ∑ _g ∈ M.erase f, ((s : ℤ)-2) * (18 * loadB E M s f) := by
        refine sum_congr rfl fun g hg => ?_
        rw [sum_const, nsmul_eq_mul, h.size_drop₂ hf hg]
      _ = _ := by rw [sum_const, nsmul_eq_mul, h.size_drop hf]; ring
  rw [eq, const]
  rw [sum_add_distrib] at pay
  unfold LinkIneq at budget
  linarith only [pay, budget]

lemma Board.group_cross (h : Board E M s) (hf : f ∈ M) (hg : g ∈ M.erase f) :
    (∑ i ∈ f, ∑ j ∈ g, leftCost E M {i,j}) ≤
      3 * bothBill E M f g + ∑ t ∈ (M.erase f).erase g, thirdBill E M f g t := by
  let F := (M.erase f).erase g
  have eq : (∑ t ∈ F, thirdBill E M f g t) =
      ∑ i ∈ f, ∑ j ∈ g, ∑ t ∈ F, thirdCell E M f g t {i,j} := by
    unfold thirdBill
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold bothBill
  rw [eq, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j hj => h.cross_cost hf hg hi hj

lemma Board.row_bound (h : Board E M s) (hf : f ∈ M)
    (budget : LinkIneq E M s f) :
    (2 * (∑ i ∈ f, leftCost E M (f.erase i)) +
      ∑ g ∈ M.erase f, ∑ i ∈ f, ∑ j ∈ g, leftCost E M {i,j}) +
      2 * (∑ i ∈ f, linkCost E M i) ≤
    (∑ g ∈ M.erase f, pairBill E M s f g) +
    ∑ g ∈ M.erase f, ∑ t ∈ (M.erase f).erase g, tripleBill E M s f g t := by
  have hi := h.group_inside hf budget
  have hc : (∑ g ∈ M.erase f, ∑ i ∈ f, ∑ j ∈ g, leftCost E M {i,j}) ≤
      ∑ g ∈ M.erase f, (3 * bothBill E M f g +
        ∑ t ∈ (M.erase f).erase g, thirdBill E M f g t) :=
    sum_le_sum fun _ hg => h.group_cross hf hg
  rw [sum_add_distrib] at hc
  simp only [pairBill, tripleBill, sum_add_distrib]
  linarith only [hi, hc]

lemma Board.conclude (h : Board E M s)
    (bl : ∀ f ∈ M, LinkIneq E M s f)
    (bp : ∀ f ∈ M, ∀ g ∈ M, f ≠ g → PairIneq E M s f g)
    (bt : ∀ f ∈ M, ∀ g ∈ M, ∀ b ∈ M, f ≠ g → f ≠ b → g ≠ b →
      TripleIneq E M s f g b) : E.card ≤ (3 * s + 2).choose 3 := by
  have pp : pairTotal M (pairBill E M s) ≤ 0 := by
    apply pairTotal_nonpos
    intro f hf g hg ne
    have be := bp f hf g hg ne
    unfold PairIneq at be
    unfold pairBill
    rw [bothBill_swap E M g f]
    omega
  have tt := triTotal_nonpos M (tripleBill E M s) bt
  have paid : 2 * (∑ a ∈ (cov M).powersetCard 2, leftCost E M a) +
      2 * (∑ i ∈ cov M, linkCost E M i) ≤
      pairTotal M (pairBill E M s) + triTotal M (tripleBill E M s) := by
    rw [h.best.group_pairs h.ok, h.best.1.group, mul_sum, ← sum_add_distrib,
      pairTotal, triTotal, ← sum_add_distrib]
    exact sum_le_sum fun f hf => h.row_bound hf (bl f hf)
  apply h.from_cost
  omega

end TripleBound

-- The first inequality. Charging the links in a single block

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {f g : Part n} {x y : Fin n}

def Regular (E M : Fam n) (s : ℕ) (f : Part n) : Prop :=
  ∀ x ∈ f, ell E M x ≤ 2 * ((s : ℤ) + 1)

lemma active_pos : active E M x = 1 ↔ 0 < ell E M x := by
  have := ell_nonneg E M x
  unfold active
  split <;> omega

lemma Board.active_le_green (_h : Board E M s) (_hf : f ∈ M) (hx : x ∈ f) :
    active E M x ≤ green E M f :=
  single_le_sum (f := active E M) (fun i _ => (act_range E M i).1) hx

lemma Board.active_ge (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f) :
    green E M f - 2 ≤ active E M x := by
  have bound : (∑ i ∈ f.erase x, active E M i) ≤ 2 :=
    calc
      _ ≤ ∑ _i ∈ f.erase x, (1 : ℤ) := sum_le_sum fun i _ => (act_range E M i).2
      _ = 2 := by simp [card_erase_of_mem hx, h.card hf]
  unfold green
  have := add_sum_erase f (active E M) hx
  omega

lemma Board.opposite_light (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (ha : active E M x = 1) : qn E M (f.erase x) ≤ 2 := by
  have := h.best.opp_le h.ok hf hx (active_iff.mp ha)
  unfold qn
  omega

lemma Board.ell_large (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (hy : y ∈ f) (ne : x ≠ y) (big : (s : ℤ) + 2 < ell E M x) :
    ell E M y ≤ 1 := by
  unfold ell at *
  have := h.best.other_link h.ok h.large hf hx hy ne (by omega)
  omega

lemma Board.exceptional (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (big : 2 * ((s : ℤ) + 1) < ell E M x) :
    green E M f = 1 ∧ ∀ y ∈ f, y ≠ x → active E M y = 0 := by
  have only : ∀ y ∈ f, y ≠ x → active E M y = 0 := by
    intro y hy ne
    unfold ell at big
    have := h.best.only_link h.ok hf hx hy ne.symm (by omega)
    rw [← active_iff] at this
    have := act_range E M y
    omega
  refine ⟨?_, only⟩
  rw [green, sum_eq_single_of_mem x hx only]
  exact active_pos.mpr (by omega)

lemma Board.link_opp (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (big : (s : ℤ) + 1 < ell E M x) : qn E M (f.erase x) = 0 := by
  unfold ell at big
  unfold qn
  by_contra hn
  have := h.best.opp_pos h.ok hf hx (by omega)
  omega

lemma Board.link_active_small (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (pos : 0 < ell E M x) (small : ell E M x ≤ (s : ℤ) + 2) :
    ell E M x + qn E M (f.erase x) ≤ (s : ℤ) + 2 := by
  have ne := active_iff.mp (active_pos.mpr pos)
  unfold ell at small ⊢
  unfold qn
  have := h.best.opp_sum h.ok hf hx ne (by omega)
  have := h.large
  omega

def rebate (E M : Fam n) (s : ℕ) (f : Part n) (x : Fin n) : ℤ :=
  if 2 * ((s : ℤ) + 1) ≤ ell E M x then 9 * dead E M f else 0

lemma Board.rebate_le (h : Board E M s) (hf : f ∈ M) :
    (∑ x ∈ f, rebate E M s f x) ≤ 9 * dead E M f := by
  by_cases ex : ∃ x ∈ f, 2 * ((s : ℤ) + 1) ≤ ell E M x
  · obtain ⟨x, hx, big⟩ := ex
    rw [sum_eq_single_of_mem x hx, rebate, if_pos big]
    intro y hy ne
    have hs := h.large
    have := h.ell_large hf hx hy ne.symm (by omega)
    rw [rebate, if_neg (by omega)]
  · unfold rebate
    rw [sum_eq_zero (f := fun x => if 2 * ((s : ℤ) + 1) ≤ ell E M x then 9 * dead E M f else 0) (fun x hx => if_neg (show ¬2 * ((s : ℤ) + 1) ≤ ell E M x from
        fun hh => ex ⟨x, hx, hh⟩))]
    have := h.dead_nonneg hf
    omega

lemma Board.ellex_ineq (h : Board E M s) (x : Fin n) :
    9 * (ell E M x - 5) ≤
      9 * ((s : ℤ) - 1) * 5 + 9 * ((s : ℤ) - 1) * ((s : ℤ) - 2) *
        (if 5 * (s : ℤ) < ell E M x then 1 else 0) := by
  split
  · have bd : ell E M x ≤ ((s : ℤ) + 1) ^ 2 := by
      unfold ell
      exact_mod_cast h.best.link_bound h.ok x
    linarith only [bd]
  · rw [mul_zero]
    omega

lemma Board.point_cost (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f) :
    baseLink E M f x ≤ 9 * ((s : ℤ) - 1) * loadA E M s f x +
      9 * ((s : ℤ) - 1) * ((s : ℤ) - 2) *
        (if 5 * (s : ℤ) < ell E M x then 1 else 0) +
      9 * (active E M x - 1) + rebate E M s f x := by
  have hs := h.large
  have hn := ell_nonneg E M x
  unfold baseLink linkCost loadA localLink rebate
  by_cases z : ell E M x = 0
  · simp only [z, true_or, if_true, active, if_neg (by omega : ¬ 5 * (s : ℤ) < 0),
      if_neg (by omega : ¬ 2 * ((s : ℤ) + 1) ≤ 0), mul_zero]
    split <;> omega
  have pos : 0 < ell E M x := by omega
  have ac := active_pos.mpr pos
  rw [ac, if_pos (h.opposite_light hf hx ac)]
  simp only [z, false_or]
  by_cases big : 2 * ((s : ℤ) + 1) < ell E M x
  · have q := h.link_opp hf hx (by omega)
    have g := (h.exceptional hf hx big).1
    rw [q, if_neg (by omega : ¬ ell E M x + 0 ≤ 3), if_pos big, if_pos big.le, dead, g]
    have := h.ellex_ineq x
    omega
  rw [if_neg (by omega : ¬5 * (s : ℤ) < ell E M x), mul_zero]
  by_cases small : ell E M x ≤ (s : ℤ) + 2
  · have := h.link_active_small hf hx pos small
    rw [if_neg (show ¬ 2 * ((s : ℤ) + 1) ≤ ell E M x by omega)]
    rw [if_neg big, if_pos small]
    split <;> omega
  have q := h.link_opp hf hx (by omega)
  have sg := h.green_bounds hf
  rw [if_neg (show ¬ ell E M x + qn E M (f.erase x) ≤ 3 by omega), if_neg big,
    if_neg small]
  unfold dead
  split <;> split <;> omega

lemma Board.link_ok (h : Board E M s) (hf : f ∈ M) : LinkIneq E M s f := by
  have pay := sum_le_sum (s := f) (fun x hx => h.point_cost hf hx)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, h.card hf] at pay
  have total := h.rebate_le hf
  unfold LinkIneq loadB
  unfold dead green at total
  omega

lemma Board.A_zero (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (sm : ell E M x ≤ 1) : loadA E M s f x = 0 := by
  have hn := ell_nonneg E M x
  unfold loadA localLink
  apply if_pos
  by_cases a : ell E M x = 0
  · exact Or.inl a
  have := h.opposite_light hf hx (active_pos.mpr (by omega))
  exact Or.inr (by omega)

lemma loadA_nonneg (E M : Fam n) (s : ℕ) (f : Part n) (i : Fin n) :
    0 ≤ loadA E M s f i := by
  unfold loadA localLink
  split_ifs <;> omega

lemma loadA_pos (ha : 0 < loadA E M s f x) :
    active E M x = 1 ∧ 3 < ell E M x + qn E M (f.erase x) := by
  have := ell_nonneg E M x
  unfold loadA localLink at ha
  split at ha
  · omega
  · exact ⟨active_pos.mpr (by omega), by omega⟩

lemma Regular.A_bound (reg : Regular E M s f) (hx : x ∈ f) :
    loadA E M s f x ≤ 3 ∧
      (loadA E M s f x ≥ 2 → (s : ℤ) + 2 < ell E M x) ∧
      (loadA E M s f x = 3 → ell E M x = 2 * ((s : ℤ) + 1) ∧ green E M f = 3) := by
  unfold loadA localLink
  have := reg x hx
  split_ifs <;> omega

lemma Board.A_sum (h : Board E M s) (hf : f ∈ M) (reg : Regular E M s f)
    (hx : x ∈ f) (hy : y ∈ f) (ne : x ≠ y) :
    loadA E M s f x + loadA E M s f y ≤ 2 ∨
    (loadA E M s f x + loadA E M s f y = 3 ∧
      (loadA E M s f x = 3 ∨ loadA E M s f y = 3)) := by
  obtain ⟨bx, ux, _⟩ := reg.A_bound hx
  obtain ⟨by', uy, _⟩ := reg.A_bound hy
  by_cases p : loadA E M s f x ≥ 2
  · have := h.A_zero hf hy (h.ell_large hf hx hy ne (ux p))
    omega
  by_cases q : loadA E M s f y ≥ 2
  · have := h.A_zero hf hx (h.ell_large hf hy hx ne.symm (uy q))
    omega
  omega

lemma Board.B_zero (h : Board E M s) (_hf : f ∈ M)
    (reg : Regular E M s f) : loadB E M s f = 0 := by
  apply sum_eq_zero
  intro i hi
  have := reg i hi
  have := h.large
  exact if_neg (by omega)

lemma Board.B_one (h : Board E M s) (hf : f ∈ M) (hx : x ∈ f)
    (big : 5 * (s : ℤ) < ell E M x) : loadB E M s f = 1 := by
  have hs := h.large
  unfold loadB
  rw [sum_eq_single_of_mem x hx, if_pos big]
  intro j hj ne
  have := h.ell_large hf hx hj ne.symm (by omega)
  exact if_neg (by omega)

lemma Board.B_split (h : Board E M s) (hf : f ∈ M) :
    loadB E M s f = 0 ∨
      (loadB E M s f = 1 ∧ green E M f = 1 ∧ ∃ x ∈ f, 5 * (s : ℤ) < ell E M x) := by
  by_cases ex : ∃ x ∈ f, 5 * (s : ℤ) < ell E M x
  · obtain ⟨x, hx, big⟩ := ex
    have hs := h.large
    exact Or.inr ⟨h.B_one hf hx big, (h.exceptional hf hx (by omega)).1, x, hx, big⟩
  left
  exact sum_eq_zero (fun x hx => if_neg (fun p => ex ⟨x, hx, p⟩))

end TripleBound

-- Indexing each matched block by Fin 3

namespace TripleBound

open Finset

variable {n s u k : ℕ} {E M : Fam n} {f I : Part n}
  {a b c i j l : Fin 3}

structure Face (M : Fam n) where
  pts : Part n
  mem : pts ∈ M
  lab : Fin 3 ≃ ↥pts

variable {F G H : Face M}

lemma Board.face (h : Board E M s) (hf : f ∈ M) : ∃ F : Face M, F.pts = f :=
  ⟨⟨f, hf, (Finset.equivFinOfCardEq (h.card hf)).symm⟩, rfl⟩

def Face.v (F : Face M) (a : Fin 3) : Fin n := (F.lab a).val

@[simp] lemma Face.has (F : Face M) (i : Fin 3) : F.v i ∈ F.pts := (F.lab i).property
@[simp] lemma Face.covered (F : Face M) (i : Fin 3) : F.v i ∈ cov M := sub_cov F.mem (F.has i)

@[simp] lemma Face.eqv (F : Face M) : F.v i = F.v j ↔ i = j :=
  ⟨fun h => F.lab.injective (Subtype.ext h), fun h => congrArg F.v h⟩

lemma Face.hit (F : Face M) (x : Fin n) (hx : x ∈ F.pts) : ∃ i, F.v i = x := by
  refine ⟨F.lab.symm ⟨x, hx⟩, ?_⟩
  simp [Face.v]

lemma Face.reindex (F : Face M) (w : Fin n → ℤ) :
    (∑ x ∈ F.pts, w x) = ∑ a, w (F.v a) := by
  symm
  refine sum_bij (fun i _ => F.v i) (fun i _ => F.has i)
    (fun _ _ _ _ e => F.eqv.mp e) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨i, eq⟩ := F.hit x hx
  exact ⟨i, mem_univ i, eq⟩

lemma Face.erase (F : Face M) (p : GridOrder a b c) :
    F.pts.erase (F.v a) = {F.v b, F.v c} := by
  ext x
  simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨ne, hx⟩
    obtain ⟨i, rfl⟩ := F.hit x hx
    rcases p.exhaust i with rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨fun e => p.1 (F.eqv.mp e).symm, F.has b⟩
    · exact ⟨fun e => p.2.1 (F.eqv.mp e).symm, F.has c⟩

lemma gridComplete (ne : a ≠ b) : ∃ c, GridOrder a b c := by
  have p : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨c, ac, bc⟩ := p a b ne
  exact ⟨c, ne, ac, bc⟩

lemma GridOrder.turn (p : GridOrder a b c) : GridOrder b a c := p.rot.flip
lemma GridOrder.rev (p : GridOrder a b c) : GridOrder c b a := p.flip.rot

def Apart (F G : Face M) : Prop := Disjoint F.pts G.pts

lemma Board.apart (h : Board E M s) (ne : F.pts ≠ G.pts) : Apart F G :=
  h.best.1.2 _ F.mem _ G.mem ne

lemma Apart.symm (d : Apart F G) : Apart G F := Disjoint.symm d

lemma Apart.ne (d : Apart F G) (a i : Fin 3) : F.v a ≠ G.v i :=
  fun eq => Finset.disjoint_left.mp d (F.has a) (eq.symm ▸ G.has i)

abbrev Face.g (F : Face M) (E : Fam n) := green E M F.pts
abbrev Face.live (F : Face M) (E : Fam n) (a : Fin 3) := active E M (F.v a)
abbrev Face.A (F : Face M) (E : Fam n) (s : ℕ) (a : Fin 3) := loadA E M s F.pts (F.v a)
abbrev Face.B (F : Face M) (E : Fam n) (s : ℕ) := loadB E M s F.pts
abbrev Face.opp (F : Face M) (E : Fam n) (a : Fin 3) := qn E M (F.pts.erase (F.v a))
abbrev cell (E : Fam n) (F G : Face M) (a i : Fin 3) := qn E M {F.v a, G.v i}

lemma cell_flip (E : Fam n) (F G : Face M) (a i : Fin 3) :
    cell E F G a i = cell E G F i a := by
  unfold cell
  rw [pair_comm]

lemma Face.live_sum (E : Fam n) (F : Face M) :
    (∑ a, F.live E a) = F.g E := (F.reindex _).symm

lemma Face.g_sum (E : Fam n) (F : Face M) (p : GridOrder a b c) :
    F.g E = F.live E a + F.live E b + F.live E c :=
  (F.live_sum E).symm.trans (p.sum3 _)

lemma Face.has_live (F : Face M) (p : 1 ≤ F.g E) : ∃ a, F.live E a = 1 := by
  by_contra no
  rw [F.g_sum E gridOrder012] at p
  have z : ∀ a, F.live E a = 0 := by
    intro a
    have ha : F.live E a ≠ 1 := fun h => no ⟨a, h⟩
    have hv : 0 ≤ F.live E a ∧ F.live E a ≤ 1 := act_range E M (F.v a)
    omega
  simp [z] at p

lemma Face.other_live (F : Face M) (p : 2 ≤ F.g E) (a : Fin 3) :
    ∃ b, b ≠ a ∧ F.live E b = 1 := by
  obtain ⟨b, c, order⟩ := gridOrder_start a
  rw [F.g_sum E order] at p
  have ra := act_range E M (F.v a)
  have rb := act_range E M (F.v b)
  have rc := act_range E M (F.v c)
  by_cases h : F.live E b = 1
  · exact ⟨b, order.1.symm, h⟩
  exact ⟨c, order.2.1.symm, by unfold Face.live at *; omega⟩

lemma Board.all_live (h : Board E M s) (p : F.g E = 3) (a : Fin 3) : F.live E a = 1 := by
  have := h.active_ge F.mem (F.has a)
  have := act_range E M (F.v a)
  unfold Face.g at p
  unfold Face.live
  omega

lemma Sel.endPair (w : Sel E M I 3 u) (h : Board E M s) (F G : Face M)
    (sub : I ⊆ F.pts ∪ G.pts) : False := by
  have d : ({F.pts, G.pts} : Fam n) ⊆ M := by
    simp [insert_subset_iff, singleton_subset_iff, F.mem, G.mem]
  have e := w.bound h.best h.ok _ d (by simpa [cov] using sub)
  exact (show 3 > 2 by decide).not_ge (e.trans card_le_two)

lemma Sel.endTriple (w : Sel E M I 4 u) (h : Board E M s) (F G H : Face M)
    (sub : I ⊆ F.pts ∪ (G.pts ∪ H.pts)) : False := by
  have d : ({F.pts, G.pts, H.pts} : Fam n) ⊆ M := by
    simp [insert_subset_iff, singleton_subset_iff, F.mem, G.mem, H.mem]
  have e := w.bound h.best h.ok _ d (by simpa [cov] using sub)
  have cap := card_insert_le F.pts ({G.pts,H.pts} : Fam n)
  have two : ({G.pts,H.pts} : Fam n).card ≤ 2 := card_le_two
  omega

@[simp] lemma sub_insert_iff {a : Fin n} {S T : Part n} :
    insert a S ⊆ T ↔ a ∈ T ∧ S ⊆ T := insert_subset_iff

@[simp] lemma sub_singleton_iff {a : Fin n} {T : Part n} :
    ({a} : Part n) ⊆ T ↔ a ∈ T := singleton_subset_iff

lemma Sel.xy (w : Sel E M I k u) (h : Board E M s) (q : (u : ℤ) < cell E F G a i)
    (d : F.v a ∉ I ∧ G.v i ∉ I) :
    Sel E M ({F.v a,G.v i} ∪ I) (k+1) (u+1) := by
  unfold cell qn at q
  apply w.rep h.ok (by simp) (by simp [disjoint_insert_left, d.1, d.2])
  omega

lemma Sel.op (w : Sel E M I k u) (h : Board E M s) (q : (u : ℤ) < F.opp E a)
    (d : Disjoint (F.pts.erase (F.v a)) I) :
    Sel E M (F.pts.erase (F.v a) ∪ I) (k+1) (u+1) := by
  unfold Face.opp qn at q
  exact w.rep h.ok (Subset.trans (erase_subset _ _) (sub_cov F.mem)) d (by omega)

lemma Sel.live (w : Sel E M I k 0) (h : Board E M s) (ha : F.live E a = 1)
    (d : F.v a ∉ I) : Sel E M ({F.v a} ∪ I) (k+1) 2 :=
  w.first_link h.ok (F.covered a) d (active_iff.mp ha)

lemma Sel.rich (w : Sel E M I k u) (h : Board E M s)
    (ha : (u : ℤ) * ((s : ℤ) + 1) < ell E M (F.v a))
    (d : F.v a ∉ I) : Sel E M ({F.v a} ∪ I) (k+1) (u+2) := by
  apply w.link h.ok (F.covered a) d
  intro X b _
  unfold ell at ha
  exact h.best.link_avoid h.ok b (by exact_mod_cast ha)

def on3 (E : Fam n) (F G H : Face M) (a i j : Fin 3) : Prop :=
  {F.v a, G.v i, H.v j} ∈ E

lemma Sel.third (w : Sel E M I k u) (h : Board E M s) (ha : on3 E F G H a i j)
    (d : F.v a ∉ I ∧ G.v i ∉ I ∧ H.v j ∉ I) :
    Sel E M ({F.v a, G.v i, H.v j} ∪ I) (k+1) u :=
  w.internal h.ok ha (by simp)
    (by simp [disjoint_insert_left, d.1, d.2.1, d.2.2])

lemma on3.rot (ha : on3 E F G H a i j) : on3 E G H F i j a := by
  unfold on3 at *
  rwa [pair_comm _ (F.v a), insert_comm]

lemma on3.swap (ha : on3 E F G H a i j) : on3 E G F H i a j := by
  unfold on3 at *
  rwa [insert_comm]

def on2 (E : Fam n) (F G : Face M) (a i : Fin 3) : Prop :=
  insert (F.v a) (G.pts.erase (G.v i)) ∈ E

lemma Sel.mixed (w : Sel E M I k u) (h : Board E M s) (ha : on2 E F G a i)
    (d : F.v a ∉ I ∧ Disjoint (G.pts.erase (G.v i)) I) :
    Sel E M (insert (F.v a) (G.pts.erase (G.v i)) ∪ I) (k+1) u :=
  w.internal h.ok ha (insert_subset (F.covered a)
    (Subset.trans (erase_subset _ _) (sub_cov G.mem))) (disjoint_insert_left.mpr d)

lemma Sel.fresh (h : Board E M s) (F : Face M) (a : Fin 3) (ha : F.live E a = 1) :
    Sel E M {F.v a} 1 2 := by
  simpa using (Sel.start E M).live h ha (by simp)

end TripleBound

-- Transversals and their missing completions

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

structure Trio (E M : Fam n) (s : ℕ) (F G H : Face M) : Prop extends Board E M s where
  fg : Apart F G
  fh : Apart F H
  gh : Apart G H

lemma Trio.rot (t : Trio E M s F G H) : Trio E M s G H F :=
  ⟨t.toBoard, t.gh, t.fg.symm, t.fh.symm⟩

lemma Trio.swap (t : Trio E M s F G H) : Trio E M s G F H :=
  ⟨t.toBoard, t.fg.symm, t.gh, t.fh⟩

abbrev lit (E : Fam n) (F G : Face M) (a i : Fin 3) := light (cell E F G a i)
abbrev hiC (E : Fam n) (F G : Face M) (a i : Fin 3) := high (F.g E) (G.g E) (cell E F G a i)
abbrev hits (E : Fam n) (F G : Face M) := gridSum (hiC E F G)

lemma lit_flip (E : Fam n) (F G : Face M) (a i : Fin 3) :
    lit E F G a i = lit E G F i a := by
  unfold lit
  rw [cell_flip]

lemma hiC_flip (E : Fam n) (F G : Face M) (a i : Fin 3) :
    hiC E F G a i = hiC E G F i a := by
  simp only [hiC, high, cell_flip E F G, bothEmpty_flip (F.g E) (G.g E)]

lemma gridSum_flip (w : Fin 3 → Fin 3 → ℤ) :
    gridSum (fun a i => w i a) = gridSum w := sum_comm

lemma hits_flip (E : Fam n) (F G : Face M) :
    hits E F G = hits E G F := by
  unfold hits
  rw [← gridSum_flip (hiC E G F)]
  exact congrArg gridSum (funext fun u => funext fun v => hiC_flip E F G u v)

lemma lit_one : lit E F G a i = 1 ↔ cell E F G a i ≤ 2 := by
  unfold lit light
  split <;> omega

lemma hiC_one : hiC E F G a i = 1 ↔ 4 + bothEmpty (F.g E) (G.g E) ≤ cell E F G a i := by
  unfold hiC high
  split <;> omega

lemma high_four (hh : hiC E F G a i = 1) : 4 ≤ cell E F G a i := by
  have h := hiC_one.mp hh
  unfold bothEmpty at h
  split at h <;> omega

lemma cell_range (E : Fam n) (F G : Face M) (a i : Fin 3) :
    0 ≤ lit E F G a i ∧ lit E F G a i ≤ 1 ∧
    0 ≤ hiC E F G a i ∧ hiC E F G a i ≤ 1 ∧
    hiC E F G a i + lit E F G a i ≤ 1 := by
  unfold lit light hiC high bothEmpty
  split_ifs <;> omega

lemma Board.third_zero (h : Board E M s) (d : Apart F G)
    (p : GridOrder a b c) (q : GridOrder i j k) (h₁ : 2 ≤ cell E F G b j)
    (h₂ : 3 ≤ cell E F G c k) : cell E F G a i = 0 := by
  have hn : 0 ≤ cell E F G a i := qn_nonneg _ _ _
  by_contra nz
  have w := (Sel.start E M).xy h (F := F) (G := G) (a := a) (i := i)
    (by omega) (by simp)
  have v := w.xy h (F := F) (G := G) (a := b) (i := j) (by omega)
    (by simp [p.1.symm, q.1.symm, d.ne, d.symm.ne])
  have u := v.xy h (F := F) (G := G) (a := c) (i := k) (by omega)
    (by simp [p.2.1.symm, p.2.2.symm, q.2.1.symm, q.2.2.symm, d.ne, d.symm.ne])
  exact u.endPair h F G (by simp)

lemma Board.third_dead (h : Board E M s) (d : Apart F G)
    (p : GridOrder a b c) (ne : j ≠ k) (h₁ : 3 ≤ cell E F G b j)
    (h₂ : 4 ≤ cell E F G c k) : F.live E a = 0 := by
  have hn : 0 ≤ F.live E a ∧ F.live E a ≤ 1 := act_range _ _ _
  by_contra nz
  have w := Sel.fresh h F a (by omega)
  have v := w.xy h (F := F) (G := G) (a := b) (i := j) (by omega)
    (by simp [p.1.symm, d.symm.ne])
  have u := v.xy h (F := F) (G := G) (a := c) (i := k) (by omega)
    (by simp [p.2.1.symm, p.2.2.symm, ne.symm, d.ne, d.symm.ne])
  exact u.endPair h F G (by simp)

lemma Board.site (h : Board E M s) (d : Apart F G) :
    GridPattern (hiC E F G) := by
  refine ⟨fun a i => ⟨(cell_range E F G a i).2.2.1, (cell_range E F G a i).2.2.2.1⟩, ?_⟩
  intro a b c i j k p q
  have r := cell_range E F G a i
  have t := cell_range E F G b j
  have u := cell_range E F G c k
  by_contra bad
  have h₁ := high_four (show hiC E F G b j = 1 by omega)
  have h₂ := high_four (show hiC E F G c k = 1 by omega)
  have := high_four (show hiC E F G a i = 1 by omega)
  have := h.third_zero d p q (by omega) (by omega)
  omega

lemma Board.away_from_high (h : Board E M s) (d : Apart F G)
    (full : F.g E = 3) {a b i j : Fin 3} (ab : a ≠ b) (ij : i ≠ j)
    (hh : 4 ≤ cell E F G a i) : cell E F G b j ≤ 2 := by
  obtain ⟨c, p⟩ := gridComplete ab
  by_contra! bad
  have := h.third_dead d p.rev ij.symm bad hh
  have := h.all_live full c
  omega

lemma Board.light_dominates (h : Board E M s) (d : Apart F G)
    (full : F.g E = 3) : hits E F G + 3 ≤ gridSum (lit E F G) := by
  have perm : ∀ {a b c i j k}, GridOrder a b c → GridOrder i j k →
      hiC E F G a i + hiC E F G b j + hiC E F G c k + 1 ≤
        lit E F G a i + lit E F G b j + lit E F G c k := by
    intro a b c i j k p q
    have r := cell_range E F G a i
    have t := cell_range E F G b j
    have u := cell_range E F G c k
    by_cases h₁ : hiC E F G a i = 1
    · have := lit_one.mpr (h.away_from_high d full p.1 q.1 (high_four h₁))
      have := lit_one.mpr (h.away_from_high d full p.2.1 q.2.1 (high_four h₁))
      omega
    by_cases h₂ : hiC E F G b j = 1
    · have := lit_one.mpr (h.away_from_high d full p.1.symm q.1.symm (high_four h₂))
      have := lit_one.mpr (h.away_from_high d full p.2.2 q.2.2 (high_four h₂))
      omega
    by_cases h₃ : hiC E F G c k = 1
    · have := lit_one.mpr (h.away_from_high d full p.2.1.symm q.2.1.symm (high_four h₃))
      have := lit_one.mpr (h.away_from_high d full p.2.2.symm q.2.2.symm (high_four h₃))
      omega
    by_cases l₂ : cell E F G b j ≤ 2
    · have := lit_one.mpr l₂
      omega
    by_cases l₃ : cell E F G c k ≤ 2
    · have := lit_one.mpr l₃
      omega
    have := h.third_zero d p q (by omega) (by omega)
    have := lit_one.mpr (show cell E F G a i ≤ 2 by omega)
    omega
  have p := gridOrder012
  unfold hits
  rw [gridSum_order _ p p, gridSum_order _ p p]
  have := perm p p
  have := perm p p.rot
  have := perm p p.rot.rot
  omega

abbrev gap3 (E : Fam n) (F G H : Face M) (a i x : Fin 3) :=
  miss E {F.v a, G.v i} (H.v x)

lemma gap3_nonneg (E : Fam n) (F G H : Face M) (a i x : Fin 3) :
    0 ≤ gap3 E F G H a i x := by
  unfold gap3 miss
  split <;> omega

lemma Trio.gap3_one (t : Trio E M s F G H) :
    gap3 E F G H a i x = 1 ↔ ¬ on3 E F G H a i x := by
  have eq : insert (H.v x) ({F.v a,G.v i} : Part n) =
      {F.v a, G.v i, H.v x} := by
    rw [insert_comm, pair_comm (H.v x)]
  simp [gap3, miss, on3, eq, t.fh.symm.ne, t.gh.symm.ne]

lemma Trio.gap3_zero (_t : Trio E M s F G H)
    (pres : on3 E F G H a i x) : gap3 E F G H a i x = 0 := by
  unfold gap3 miss
  have nep := pres.rot.rot
  unfold on3 at nep
  simp [nep]

lemma Trio.gap3_rot (t : Trio E M s F G H) (a i x : Fin 3) :
    gap3 E F G H a i x = gap3 E G H F i x a := by
  by_cases p : on3 E F G H a i x
  · rw [t.gap3_zero p, t.rot.gap3_zero p.rot]
  · rw [t.gap3_one.mpr p, t.rot.gap3_one.mpr (fun v => p v.rot.rot)]

lemma gap3_swap (E : Fam n) (F G H : Face M) (a i x : Fin 3) :
    gap3 E F G H a i x = gap3 E G F H i a x := by
  unfold gap3
  rw [pair_comm]

def mass (E : Fam n) (F G H : Face M) (a i : Fin 3) : ℤ :=
  lit E F G a i * ∑ x, gap3 E F G H a i x

def mass3 (E : Fam n) (F G H : Face M) : ℤ := gridSum (mass E F G H)

lemma mass_nonneg (E : Fam n) (F G H : Face M) (a i : Fin 3) :
    0 ≤ mass E F G H a i :=
  mul_nonneg (cell_range E F G a i).1 (sum_nonneg fun _ _ => gap3_nonneg _ _ _ _ _ _ _)

lemma mass3_nonneg (E : Fam n) (F G H : Face M) :
    0 ≤ mass3 E F G H := by
  unfold mass3 gridSum
  exact sum_nonneg fun a _ => sum_nonneg fun i _ => mass_nonneg E F G H a i

lemma hits_nonneg (E : Fam n) (F G : Face M) : 0 ≤ hits E F G :=
  sum_nonneg fun a _ => sum_nonneg fun i _ => (cell_range E F G a i).2.2.1

lemma mass_flip (E : Fam n) (F G H : Face M) (a i : Fin 3) :
    mass E F G H a i = mass E G F H i a := by
  simp only [mass, lit_flip E F G, gap3_swap E F G H]

lemma mass3_flip (E : Fam n) (F G H : Face M) :
    mass3 E F G H = mass3 E G F H := by
  unfold mass3
  rw [← gridSum_flip (mass E G F H)]
  exact congrArg gridSum (funext fun a => funext fun i => mass_flip E F G H a i)

lemma thirdBill_eq (E : Fam n) (F G H : Face M) :
    thirdBill E M F.pts G.pts H.pts =
      3 * (H.g E - 1) * hits E F G -
      bothEmpty (F.g E) (G.g E) * (9 - hits E F G) * (3 - H.g E) -
      (3 - bothEmpty (F.g E) (G.g E)) * mass3 E F G H := by
  have eq : ∀ a i, missing E {F.v a,G.v i} H.pts =
      ∑ x, gap3 E F G H a i x := fun _ _ => H.reindex _
  unfold thirdBill
  rw [F.reindex]
  simp only [G.reindex, thirdCell, eq, mul_assoc (3 - bothEmpty _ _), sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold hits mass3 gridSum mass lit hiC cell Face.g dead
  ring

def component (E : Fam n) (F G H : Face M) : ℤ :=
  3 * (H.g E - 1) * hits E F G -
      bothEmpty (F.g E) (G.g E) * (9 - hits E F G) * (3 - H.g E) -
      (3 - bothEmpty (F.g E) (G.g E)) * mass3 E F G H

lemma component_flip (E : Fam n) (F G H : Face M) :
    component E F G H = component E G F H := by
  unfold component
  rw [hits_flip, mass3_flip]
  rw [bothEmpty_flip (F.g E) (G.g E)]

lemma triple_eq :
    TripleIneq E M s F.pts G.pts H.pts ↔
      component E F G H + component E G H F + component E H F G +
        18 * (F.B E s + G.B E s + H.B E s) ≤ 0 := by
  unfold TripleIneq tripleBill
  rw [thirdBill_eq E F G H, thirdBill_eq E G H F, thirdBill_eq E H F G]
  unfold component Face.B
  omega

lemma triple_swap (d : TripleIneq E M s G.pts F.pts H.pts) :
    TripleIneq E M s F.pts G.pts H.pts := by
  rw [triple_eq] at d ⊢
  rw [component_flip E G F H, component_flip E F H G, component_flip E H G F] at d
  omega

lemma triple_rot (d : TripleIneq E M s G.pts H.pts F.pts) :
    TripleIneq E M s F.pts G.pts H.pts := by
  rw [triple_eq] at d ⊢
  omega

end TripleBound

-- Disjoint choices in the three rows and three columns

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

def need (g : ℤ) : ℤ := if g = 3 then 3 else 2

lemma Trio.gap_disjoint (t : Trio E M s F G H)
    (p : GridOrder a b c) (q : GridOrder i j k) (r : GridOrder x y z)
    (hh : hiC E F G a i = 1) (live : H.live E x = 1) :
    1 ≤ gap3 E F G H b j y + gap3 E F G H c k z := by
  have zero₁ := gap3_nonneg E F G H b j y
  have zero₂ := gap3_nonneg E F G H c k z
  by_cases one : on3 E F G H b j y
  · by_cases two : on3 E F G H c k z
    · exfalso
      have w := (Sel.start E M).third t.toBoard one (by simp)
      have v := w.third t.toBoard two (by
        simp [p.2.2.symm, q.2.2.symm, r.2.2.symm, t.fg.ne, t.fg.symm.ne,
          t.fh.ne, t.fh.symm.ne, t.gh.ne, t.gh.symm.ne])
      have u := v.live t.toBoard live
        (by simp [r.1, r.2.1, t.fh.symm.ne, t.gh.symm.ne])
      have hq := high_four hh
      have e := u.xy t.toBoard (F := F) (G := G) (a := a) (i := i) (by omega)
        (by simp [p.1, p.2.1, q.1, q.2.1, t.fg.ne, t.fg.symm.ne, t.fh.ne, t.gh.ne])
      exact e.endTriple t.toBoard F G H (by simp)
    · rw [t.gap3_one.mpr two]
      omega
  · rw [t.gap3_one.mpr one]
    omega

lemma Trio.blocked (t : Trio E M s F G H)
    (p : GridOrder a b c) (q : GridOrder i j k)
    (hh : hiC E F G a i = 1) (nl : 3 ≤ cell E F G b j)
    (xy : x ≠ y) (live : H.live E x = 1) :
    gap3 E F G H c k y = 1 := by
  apply t.gap3_one.mpr
  intro yes
  have w := (Sel.start E M).third t.toBoard yes (by simp)
  have v := w.live t.toBoard live (by simp [xy, t.fh.symm.ne, t.gh.symm.ne])
  have u := v.xy t.toBoard (F := F) (G := G) (a := b) (i := j) (by omega)
    (by simp [p.2.2, q.2.2, t.fg.ne, t.fg.symm.ne, t.fh.ne, t.gh.ne])
  have hq := high_four hh
  have e := u.xy t.toBoard (F := F) (G := G) (a := a) (i := i) (by omega)
    (by simp [p.1, p.2.1, q.1, q.2.1, t.fg.ne, t.fg.symm.ne, t.fh.ne, t.gh.ne])
  exact e.endTriple t.toBoard F G H (by simp)

lemma Trio.blocked_mass (t : Trio E M s F G H)
    (p : GridOrder a b c) (q : GridOrder i j k)
    (hh : hiC E F G a i = 1) (nl : 3 ≤ cell E F G b j)
    (pos : 1 ≤ H.g E) :
    (if 2 ≤ H.g E then 3 else 2) ≤ mass E F G H c k := by
  have hq := high_four hh
  have zero := t.third_zero t.fg p.rev q.rev (by omega) (by omega)
  have lt := lit_one.mpr (show cell E F G c k ≤ 2 by omega)
  rw [mass, lt, one_mul]
  split
  next two =>
    have all : ∀ y, gap3 E F G H c k y = 1 := by
      intro y
      obtain ⟨x, ne, hx⟩ := H.other_live two y
      exact t.blocked p q hh nl ne hx
    simp [all]
  next =>
    obtain ⟨x, hx⟩ := H.has_live pos
    obtain ⟨y,z,r⟩ := gridOrder_start x
    rw [r.sum3, t.blocked p q hh nl r.1 hx, t.blocked p q hh nl r.2.1 hx]
    have := gap3_nonneg E F G H c k x
    omega

lemma Trio.weights (t : Trio E M s F G H) (pos : 1 ≤ H.g E) :
    GridWeights (hiC E F G) (mass E F G H) (need (H.g E)) := by
  refine ⟨mass_nonneg E F G H, ?_⟩
  intro a b c i j k p q hh
  have weak : need (H.g E) ≤ if 2 ≤ H.g E then 3 else 2 := by
    unfold need
    split_ifs <;> omega
  by_cases nb : 3 ≤ cell E F G b j
  · have := t.blocked_mass p q hh nb pos
    have := mass_nonneg E F G H b j
    omega
  by_cases nc : 3 ≤ cell E F G c k
  · have := t.blocked_mass p.flip q.flip hh nc pos
    have := mass_nonneg E F G H c k
    omega
  have lb := lit_one.mpr (show cell E F G b j ≤ 2 by omega)
  have lc := lit_one.mpr (show cell E F G c k ≤ 2 by omega)
  obtain ⟨x, hx⟩ := H.has_live pos
  obtain ⟨y, z, r⟩ := gridOrder_start x
  unfold mass
  rw [lb, lc, one_mul, one_mul, r.sum3, r.sum3]
  have yz := t.gap_disjoint p q r hh hx
  unfold need
  split
  next full =>
    have := t.gap_disjoint p q r.rot hh (t.all_live full y)
    have := t.gap_disjoint p q r.rot.rot hh (t.all_live full z)
    omega
  next =>
    have := t.gap_disjoint p q r.flip hh hx
    have := gap3_nonneg E F G H b j x
    have := gap3_nonneg E F G H c k x
    omega

lemma Trio.opposite_mass (t : Trio E M s F G H)
    (pos : 1 ≤ H.g E) (a i : Fin 3) (op : gridOpp (hiC E F G) a i) :
    (if 2 ≤ H.g E then 3 else 2) ≤ mass E F G H a i := by
  obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
  have := high_four hj
  exact t.blocked_mass p.rev q.rev hk (by omega) pos

lemma Trio.opposite_gap (t : Trio E M s F G H)
    (pos : 2 ≤ H.g E) (op : gridOpp (hiC E F G) a i) (x : Fin 3) :
    gap3 E F G H a i x = 1 := by
  obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
  obtain ⟨y, ne, live⟩ := H.other_live pos x
  have := high_four hj
  exact t.blocked p.rev q.rev hk (by omega) ne live

lemma Board.opposite_dead (h : Board E M s) (d : Apart F G)
    (op : gridOpp (hiC E F G) a i) : F.live E a = 0 ∧ G.live E i = 0 := by
  obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
  have h₁ := high_four hj
  have h₂ := high_four hk
  refine ⟨h.third_dead d p q.2.2 (by omega) h₂, h.third_dead d.symm q p.2.2 ?_ ?_⟩
  · rw [cell_flip]
    omega
  · rw [cell_flip]
    exact h₂

lemma opp_flip (op : gridOpp (hiC E F G) a i) : gridOpp (hiC E G F) i a := by
  obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
  exact ⟨j,k,b,c,q,p,by rwa [hiC_flip],by rwa [hiC_flip]⟩

lemma parallel_flip (op : gridParallel (hiC E F G)) :
    gridParallel (hiC E G F) := by
  rcases op with ⟨a,h⟩ | ⟨i,h⟩
  · exact Or.inr ⟨a, fun j => by rw [hiC_flip]; exact h j⟩
  · exact Or.inl ⟨i, fun b => by rw [hiC_flip]; exact h b⟩

lemma Trio.opposite_lightF (t : Trio E M s F G H)
    (empty : F.g E = 0) (empty' : G.g E = 0)
    (pos : 2 ≤ H.g E) (op : gridOpp (hiC E F G) a i) (x : Fin 3) :
    lit E F H a x = 1 := by
  obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
  have h₁ := hiC_one.mp hj
  have h₂ := hiC_one.mp hk
  simp only [bothEmpty, empty, empty', and_self, if_true] at h₁ h₂
  apply lit_one.mpr
  by_contra! bad
  obtain ⟨y, ne, live⟩ := H.other_live pos x
  have w := Sel.fresh t.toBoard H y live
  have v := w.xy t.toBoard (F := F) (G := H) (a := a) (i := x) (by omega)
    (by simp [t.fh.ne, ne.symm])
  have u := v.xy t.toBoard (F := F) (G := G) (a := b) (i := j) (by omega)
    (by simp [p.1.symm, t.fg.symm.ne, t.fh.ne, t.gh.ne])
  have e := u.xy t.toBoard (F := F) (G := G) (a := c) (i := k) (by omega)
    (by simp [p.2.1.symm, p.2.2.symm, q.2.2.symm,
      t.fg.ne, t.fg.symm.ne, t.fh.ne, t.gh.ne])
  exact e.endTriple t.toBoard F G H (by simp)

lemma Trio.mass_lower (t : Trio E M s F G H) (pos : 1 ≤ H.g E)
    (some : 1 ≤ hits E F G) :
    2 * need (H.g E) ≤ mass3 E F G H := by
  obtain ⟨a,i,ha⟩ := (t.site t.fg).hit some
  exact (t.weights pos).single ha

end TripleBound

-- Combining the contributions of the three pairs of a missing transversal

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

def label (E : Fam n) (F G : Face M) (a i : Fin 3) : ℤ :=
  (3 - bothEmpty (F.g E) (G.g E)) * lit E F G a i

def value3 (E : Fam n) (F G H : Face M) (a i x : Fin 3) : ℤ :=
  (label E F G a i + label E G H i x + label E H F x a) * gap3 E F G H a i x

def cash (E : Fam n) (F G H : Face M) (a i : Fin 3) : ℤ :=
  ∑ x, value3 E F G H a i x

def request3 (E : Fam n) (F G H : Face M) : ℤ :=
  3 * (H.g E - 1) * hits E F G -
    bothEmpty (F.g E) (G.g E) * (9 - hits E F G) * (3 - H.g E)

lemma label_nn (E : Fam n) (F G : Face M) (a i : Fin 3) :
    0 ≤ label E F G a i := by
  apply mul_nonneg _ (cell_range E F G a i).1
  unfold bothEmpty
  split <;> omega

lemma value3_nn (E : Fam n) (F G H : Face M) (a i x : Fin 3) :
    0 ≤ value3 E F G H a i x :=
  mul_nonneg (add_nonneg (add_nonneg (label_nn _ _ _ _ _) (label_nn _ _ _ _ _))
    (label_nn _ _ _ _ _)) (gap3_nonneg _ _ _ _ _ _ _)

lemma cash_nn (E : Fam n) (F G H : Face M) (a i : Fin 3) :
    0 ≤ cash E F G H a i :=
  sum_nonneg fun _ _ => value3_nn _ _ _ _ _ _ _

lemma gridSum_nn {w : Fin 3 → Fin 3 → ℤ} (hn : ∀ a i, 0 ≤ w a i) :
    0 ≤ gridSum w := sum_nonneg fun a _ => sum_nonneg fun i _ => hn a i

lemma gridSum_row {w : Fin 3 → Fin 3 → ℤ} (hn : ∀ a i, 0 ≤ w a i) (a : Fin 3) :
    (∑ i, w a i) ≤ gridSum w :=
  single_le_sum (f := fun a => ∑ i, w a i)
    (fun r _ => sum_nonneg fun i _ => hn r i) (mem_univ a)

lemma gridSum_cell {w : Fin 3 → Fin 3 → ℤ} (hn : ∀ a i, 0 ≤ w a i) (a i : Fin 3) :
    w a i ≤ gridSum w :=
  le_trans (single_le_sum (f := w a) (fun j _ => hn a j) (mem_univ i)) (gridSum_row hn a)

lemma gridSum_row_others {w : Fin 3 → Fin 3 → ℤ} (hn : ∀ a i, 0 ≤ w a i)
    (p : GridOrder a b c) :
    (∑ i, w b i) + (∑ i, w c i) ≤ gridSum w := by
  unfold gridSum
  rw [p.sum3 (fun r => ∑ i, w r i)]
  have h : 0 ≤ ∑ i, w a i := sum_nonneg fun i _ => hn a i
  omega

lemma sum_cycle (w : Fin 3 → Fin 3 → Fin 3 → ℤ) :
    (∑ a, ∑ i, ∑ x, w a i x) = (∑ i, ∑ x, ∑ a, w a i x) := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma mass_paid (E : Fam n) (F G H : Face M) :
    (∑ a, ∑ i, ∑ x, label E F G a i * gap3 E F G H a i x) =
      (3 - bothEmpty (F.g E) (G.g E)) * mass3 E F G H := by
  simp only [label, mass3, gridSum, mass, mul_assoc, ← mul_sum]

lemma Trio.cash_total (t : Trio E M s F G H) :
    gridSum (cash E F G H) =
      (3 - bothEmpty (F.g E) (G.g E)) * mass3 E F G H +
      (3 - bothEmpty (G.g E) (H.g E)) * mass3 E G H F +
      (3 - bothEmpty (H.g E) (F.g E)) * mass3 E H F G := by
  have first : (∑ a, ∑ i, ∑ x, label E G H i x * gap3 E F G H a i x) =
      (3 - bothEmpty (G.g E) (H.g E)) * mass3 E G H F := by
    simp only [t.gap3_rot]
    rw [sum_cycle]
    exact mass_paid E G H F
  have second : (∑ a, ∑ i, ∑ x, label E H F x a * gap3 E F G H a i x) =
      (3 - bothEmpty (H.g E) (F.g E)) * mass3 E H F G := by
    simp only [t.gap3_rot, t.rot.gap3_rot]
    rw [sum_cycle, sum_cycle]
    exact mass_paid E H F G
  simp only [gridSum, cash, value3, add_mul, sum_add_distrib]
  rw [mass_paid E F G H, first, second]

lemma Trio.enough (t : Trio E M s F G H)
    (paid : request3 E F G H + request3 E G H F + request3 E H F G +
      18 * (F.B E s + G.B E s + H.B E s) ≤ gridSum (cash E F G H)) :
    TripleIneq E M s F.pts G.pts H.pts := by
  rw [t.cash_total] at paid
  rw [triple_eq]
  unfold component
  unfold request3 at paid
  omega

lemma Board.B_small (h : Board E M s) (F : Face M) :
    F.B E s = 0 ∨ (F.B E s = 1 ∧ F.g E = 1) := by
  rcases h.B_split F.mem with e | ⟨e,g,_⟩
  · exact Or.inl e
  · exact Or.inr ⟨e,g⟩

lemma Board.range (h : Board E M s) (F : Face M) :
    0 ≤ F.g E ∧ F.g E ≤ 3 := h.green_bounds F.mem

lemma Board.hits_range (h : Board E M s) (d : Apart F G) :
    0 ≤ hits E F G ∧ hits E F G ≤ 6 :=
  ⟨hits_nonneg E F G, (h.site d).six⟩

lemma Board.request_small (h : Board E M s) (d : Apart F G)
    (small : H.g E ≤ 1) : request3 E F G H ≤ 0 := by
  have bound := h.hits_range d
  apply sub_nonpos.mpr
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by omega) bound.1)
    (mul_nonneg (mul_nonneg (by unfold bothEmpty; split <;> omega) (by omega)) (by omega))

lemma Board.component_small (h : Board E M s) (d : Apart F G)
    (small : H.g E ≤ 1) : component E F G H ≤ 0 :=
  sub_nonpos.mpr (le_trans (h.request_small d small)
    (mul_nonneg (by unfold bothEmpty; split <;> omega) (mass3_nonneg E F G H)))

end TripleBound

-- Two blocks with no active point

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

lemma Trio.opposite_value (t : Trio E M s F G H)
    (ef : F.g E = 0) (eg : G.g E = 0) (pos : 2 ≤ H.g E)
    (op : gridOpp (hiC E F G) a i) (x : Fin 3) :
    value3 E F G H a i x = 8 := by
  have hne : H.g E ≠ 0 := by omega
  have lf := t.opposite_lightF ef eg pos op x
  have lg := t.swap.opposite_lightF eg ef pos (opp_flip op) x
  have lh : lit E H F x a = 1 := by rwa [lit_flip]
  have cross : lit E F G a i = 1 := by
    obtain ⟨b,c,j,k,p,q,hj,hk⟩ := op
    have := high_four hj
    have := high_four hk
    have := t.third_zero t.fg p q (by omega) (by omega)
    exact lit_one.mpr (by omega)
  rw [value3, t.opposite_gap pos op, mul_one]
  simp [label, bothEmpty, ef, eg, hne, lh, lg, cross]

lemma Trio.double_opp (t : Trio E M s F G H)
    (ef : F.g E = 0) (eg : G.g E = 0) (pos : 2 ≤ H.g E)
    (op : ∃ a i, gridOpp (hiC E F G) a i) :
    TripleIneq E M s F.pts G.pts H.pts := by
  have good : ∀ a i, gridOpp (hiC E F G) a i → 24 ≤ cash E F G H a i := by
    intro a i ho
    simp [cash, t.opposite_value ef eg pos ho]
  have cap : 6 * hits E F G ≤ gridSum (cash E F G H) := by
    have := t.hits_range t.fg
    by_cases many : 5 ≤ hits E F G
    · have := (t.site t.fg).five_mass many (cash_nn E F G H) (by decide : (0:ℤ) ≤ 24) good
      omega
    · obtain ⟨a,i,hop⟩ := op
      have := gridSum_cell (cash_nn E F G H) a i
      have := good a i hop
      omega
  have gf := t.B_small F
  have gg := t.B_small G
  have gh := t.B_small H
  have up := t.range H
  have range := t.hits_range t.fg
  have other := t.request_small t.gh (show F.g E ≤ 1 by omega)
  have last := t.request_small t.fh.symm (show G.g E ≤ 1 by omega)
  have bill : request3 E F G H ≤ 6 * hits E F G := by
    unfold request3
    have z : bothEmpty (F.g E) (G.g E) = 1 := by simp [bothEmpty, ef, eg]
    rw [z]
    rcases (show H.g E = 2 ∨ H.g E = 3 by omega) with h | h <;> rw [h] <;> omega
  exact t.enough (by omega)

lemma Trio.two_empty_main (t : Trio E M s F G H)
    (ef : F.g E = 0) (eg : G.g E = 0)
    (no : 2 ≤ H.g E → ∀ a i, ¬gridOpp (hiC E F G) a i) :
    component E F G H + 18 * H.B E s ≤ 0 := by
  have gh := t.range H
  have bh := t.B_small H
  have bd := t.hits_range t.fg
  have nn := mass3_nonneg E F G H
  have z : bothEmpty (F.g E) (G.g E) = 1 := by simp [bothEmpty, ef, eg]
  unfold component
  rw [z]
  by_cases pos : 1 ≤ H.g E
  case neg =>
    have eq : H.g E = 0 := by omega
    rw [eq]
    omega
  by_cases one : 1 ≤ hits E F G
  case neg =>
    have kz : hits E F G = 0 := by omega
    rw [kz, mul_zero]
    rcases (show H.g E = 1 ∨ H.g E = 2 ∨ H.g E = 3 by omega) with hg | hg | hg <;>
      rw [hg] <;> omega
  have masslo := t.mass_lower pos one
  by_cases single : H.g E = 1
  · rw [single]
    have small : need (H.g E) = 2 := by simp [need,single]
    rw [small] at masslo
    by_cases five : 5 ≤ hits E F G
    · have all : ∀ a i, gridOpp (hiC E F G) a i → 2 ≤ mass E F G H a i := by
        intro a i op
        have := t.opposite_mass pos a i op
        simpa [single] using this
      have extra : 3 * 2 ≤ mass3 E F G H := (t.site t.fg).five_mass five
        (mass_nonneg E F G H) (by decide) all
      omega
    · omega
  have none := no (by omega)
  have few : hits E F G ≤ 3 := by
    by_contra! hp
    obtain ⟨a,i,hp⟩ := (t.site t.fg).four_opp hp
    exact none a i hp
  rcases (show H.g E = 2 ∨ H.g E = 3 by omega) with two | three
  · rw [two]
    simp only [need, two, show (2 : ℤ) ≠ 3 by decide, if_false] at masslo
    omega
  · rw [three]
    simp only [need, three, if_true] at masslo
    by_cases line : 3 ≤ hits E F G
    · have more : 3 * need (H.g E) ≤ mass3 E F G H :=
        (t.weights pos).fullLine ((t.site t.fg).line_of_noOpp line none)
      simp only [need, three, if_true] at more
      omega
    · omega

lemma Trio.two_empty (t : Trio E M s F G H) (ef : F.g E = 0) (eg : G.g E = 0) :
    TripleIneq E M s F.pts G.pts H.pts := by
  by_cases no : 2 ≤ H.g E → ∀ a i, ¬gridOpp (hiC E F G) a i
  · have := t.two_empty_main ef eg no
    have := t.B_small F
    have := t.B_small G
    have := t.component_small t.gh (show F.g E ≤ 1 by omega)
    have := t.component_small t.fh.symm (show G.g E ≤ 1 by omega)
    rw [triple_eq]
    omega
  · push Not at no
    exact t.double_opp ef eg no.1 no.2

end TripleBound

-- The case with no extra link costs

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

lemma Trio.debt (t : Trio E M s F G H)
    (ok : ¬ (F.g E = 0 ∧ G.g E = 0))
    (debt : 0 < component E F G H) :
    H.g E = 3 ∧ gridParallel (hiC E F G) ∧ 5 ≤ hits E F G := by
  have gh := t.range H
  have pos : 2 ≤ H.g E := by
    by_contra! small
    have := t.component_small t.fg (H := H) (by omega)
    omega
  have one : 1 ≤ H.g E := by omega
  have ng : need (H.g E) = H.g E := by unfold need; split <;> omega
  have w : GridWeights (hiC E F G) (mass E F G H) (H.g E) := ng ▸ t.weights one
  have opp : ∀ a i, gridOpp (hiC E F G) a i → H.g E ≤ mass E F G H a i := by
    intro a i hh
    have up := t.opposite_mass one a i hh
    rw [if_pos pos] at up
    omega
  have cases : H.g E = 2 ∨ H.g E = 3 := by omega
  rcases (w.bound (t.site t.fg) cases opp).2 with bound | over
  · exfalso
    have zero : bothEmpty (F.g E) (G.g E) = 0 := if_neg ok
    unfold component at debt
    rw [zero, zero_mul, zero_mul, sub_zero, mul_assoc] at debt
    change (H.g E - 1) * hits E F G ≤ mass3 E F G H at bound
    omega
  · exact over

lemma Trio.dense_row (t : Trio E M s F G H)
    (ok : ¬ (F.g E = 0 ∧ G.g E = 0))
    (full : H.g E = 3) (many : 5 ≤ hits E F G)
    (row : ∀ i, hiC E F G a i = 0) :
    component E F G H + component E G H F + component E H F G ≤ 0 := by
  have op : ∀ i, gridOpp (hiC E F G) a i :=
    fun i => (t.site t.fg).empty_opp many (Or.inl row)
  have x : F.live E a = 0 := (t.opposite_dead t.fg (op 0)).1
  have y : ∀ i, G.live E i = 0 := fun i => (t.opposite_dead t.fg (op i)).2
  have gg : G.g E = 0 := by rw [← G.live_sum E]; simp [y]
  have gf : F.g E ≤ 2 := by
    have bound := t.active_ge F.mem (F.has a)
    unfold Face.live at x
    unfold Face.g
    omega
  have main : 9 ≤ mass3 E F G H := by
    have hs : ∀ i, 3 ≤ mass E F G H a i := by
      intro i
      have lower := t.opposite_mass (show 1 ≤ H.g E by omega) a i (op i)
      rwa [if_pos (show 2 ≤ H.g E by omega)] at lower
    apply le_trans _ (gridSum_row (mass_nonneg E F G H) a)
    rw [gridOrder012.sum3]
    have := hs 0
    have := hs 1
    have := hs 2
    omega
  have extra : hits E G H + 3 ≤ mass3 E G H F := by
    rw [hits_flip, mass3_flip]
    apply le_trans (t.light_dominates t.gh.symm full)
    apply gridSum_mono
    intro x i
    have gap := t.opposite_gap (by omega) (op i) x
    rw [t.gap3_rot, gap3_swap E G H F] at gap
    have step : 1 ≤ ∑ b, gap3 E H G F x i b :=
      le_trans gap.ge (single_le_sum (f := gap3 E H G F x i)
        (fun b _ => gap3_nonneg E H G F x i b) (mem_univ a))
    rw [mass]
    exact le_mul_of_one_le_right (cell_range E H G x i).1 step
  have hi := t.hits_range t.fg
  have nonneg := hits_nonneg E G H
  have final := t.component_small t.fh.symm (show G.g E ≤ 1 by omega)
  have left : component E F G H ≤ 9 := by
    unfold component
    rw [show bothEmpty (F.g E) (G.g E) = 0 from if_neg ok, full]
    omega
  have right : component E G H F ≤ -9 := by
    have cost := mul_le_mul_of_nonneg_right (show 3 * (F.g E - 1) ≤ 3 by omega) nonneg
    unfold component
    rw [show bothEmpty (G.g E) (H.g E) = 0 by simp [bothEmpty, full], zero_mul, zero_mul]
    omega
  omega

lemma Trio.settle (t : Trio E M s F G H)
    (ok : ¬ (F.g E = 0 ∧ G.g E = 0)) (owed : 0 < component E F G H) :
    component E F G H + component E G H F + component E H F G ≤ 0 := by
  obtain ⟨full, parallel, many⟩ := t.debt ok owed
  rcases parallel with ⟨a,row⟩ | ⟨i,col⟩
  · exact t.dense_row ok full many row
  · have ok' : ¬ (G.g E = 0 ∧ F.g E = 0) := fun h => ok h.symm
    rw [hits_flip] at many
    have row : ∀ a, hiC E G F i a = 0 := fun a => by rw [hiC_flip]; exact col a
    have paid := t.swap.dense_row ok' full many row
    rw [component_flip E G F H, component_flip E F H G, component_flip E H G F] at paid
    omega

lemma Trio.plain (t : Trio E M s F G H)
    (u : ¬ (F.g E = 0 ∧ G.g E = 0)) (v : ¬ (G.g E = 0 ∧ H.g E = 0))
    (w : ¬ (H.g E = 0 ∧ F.g E = 0))
    (ef : F.B E s = 0) (eg : G.B E s = 0) (eh : H.B E s = 0) :
    TripleIneq E M s F.pts G.pts H.pts := by
  rw [triple_eq, ef, eg, eh]
  by_cases a : 0 < component E F G H
  · have := t.settle u a
    omega
  by_cases b : 0 < component E G H F
  · have := t.rot.settle v b
    omega
  by_cases c : 0 < component E H F G
  · have := t.rot.rot.settle w c
    omega
  omega

end TripleBound

-- Two disjoint links avoiding a small exterior set

namespace TripleBound
open Finset

variable {n s u v k l : ℕ} {E M A B : Fam n}
  {I J D X Y p q : Part n} {x y : Fin n}

lemma graph_star (pairs : ∀ a ∈ A, a.card = 2)
    (many : 4 ≤ A.card) (cover : ∀ a ∈ A, ∀ b ∈ A, ¬Disjoint a b) :
    ∃ x, ∀ a ∈ A, x ∈ a := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨x, xa, xb⟩ := Finset.not_disjoint_iff.mp (cover a ha b hb)
  obtain ⟨y, _, ey⟩ := pair_split_at (pairs a ha) xa
  obtain ⟨z, _, ez⟩ := pair_split_at (pairs b hb) xb
  have yz : y ≠ z := by rintro rfl; exact ne (ey.trans ez.symm)
  refine ⟨x, ?_⟩
  intro c hc
  by_contra xc
  have sub : A ⊆ insert ({y,z} : Part n) (c.image fun w => ({x,w} : Part n)) := by
    intro r hr
    by_cases xr : x ∈ r
    · obtain ⟨w, wr, wc⟩ := Finset.not_disjoint_iff.mp (cover r hr c hc)
      have xw : x ≠ w := by rintro rfl; contradiction
      exact mem_insert_of_mem (mem_image.mpr ⟨w, wc, pair_of_two_mem (pairs r hr) xr wr xw⟩)
    · have ry := cover r hr a ha
      have rz := cover r hr b hb
      rw [ey, disjoint_insert_right, disjoint_singleton_right] at ry
      rw [ez, disjoint_insert_right, disjoint_singleton_right] at rz
      have yr : y ∈ r := by exact of_not_not fun hn => ry ⟨xr, hn⟩
      have zr : z ∈ r := by exact of_not_not fun hn => rz ⟨xr, hn⟩
      exact mem_insert.mpr (Or.inl (pair_of_two_mem (pairs r hr) yr zr yz).symm)
  have four := (card_le_card sub).trans (card_insert_le _ _)
  have two := card_image_le (s := c) (f := fun w => ({x,w} : Part n))
  have := pairs c hc
  omega

lemma graph_cross (ga : ∀ a ∈ A, a.card = 2) (gb : ∀ b ∈ B, b.card = 2)
    (ma : 4 ≤ A.card) (mb : 4 ≤ B.card) (no : ¬∃ x, ∀ a ∈ A, x ∈ a) :
    ∃ a ∈ A, ∃ b ∈ B, Disjoint a b := by
  have choice : ∃ p ∈ A, ∃ q ∈ A, Disjoint p q := by
    by_contra bad
    exact no (graph_star ga ma (fun p hp q hq d => bad ⟨p,hp,q,hq,d⟩))
  obtain ⟨p,hp,q,hq,d⟩ := choice
  by_contra bad
  have hit : ∀ a ∈ A, ∀ b ∈ B, ¬Disjoint b a :=
    fun a ha b hb e => bad ⟨a,ha,b,hb,e.symm⟩
  have eq : B = image₂ (fun u v => ({u,v} : Part n)) p q := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x, xb, xp⟩ := Finset.not_disjoint_iff.mp (hit p hp b hb)
      obtain ⟨y, yb, yq⟩ := Finset.not_disjoint_iff.mp (hit q hq b hb)
      exact mem_image₂.mpr ⟨x,xp,y,yq,pair_of_two_mem (gb b hb) xb yb
        (d.forall_ne_finset xp yq)⟩
    · exact (card_image₂_le _ _ _).trans (by rw [ga _ hp, ga _ hq]; exact mb)
  have sub : A ⊆ ({p,q} : Fam n) := by
    intro a ha
    by_cases inc : p ⊆ a
    · exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le inc (by rw [ga _ ha, ga _ hp])).symm)
    have inc' : q ⊆ a := by
      intro y yq
      by_contra ya
      apply inc
      intro x xp
      by_contra xa
      have hb : ({x,y} : Part n) ∈ B := by
        rw [eq]
        exact mem_image₂.mpr ⟨x,xp,y,yq,rfl⟩
      exact hit a ha _ hb (disjoint_insert_left.mpr ⟨xa,disjoint_singleton_left.mpr ya⟩)
    exact mem_insert_of_mem (mem_singleton.mpr
      (eq_of_subset_of_card_le inc' (by rw [ga _ ha,ga _ hq])).symm)
  have := (card_le_card sub).trans card_le_two
  omega

def avoiding (E M : Fam n) (x : Fin n) (X : Part n) : Fam n :=
  (links E M x).filter (fun a => Disjoint a X)

lemma Board.avoid_lower (h : Board E M s) (hx : X.card ≤ u)
    (big : ((u : ℤ) + 1) * ((s : ℤ) + 1) < ell E M x) :
    s + 1 < (avoiding E M x X).card := by
  have hit := (links E M x).card_filter_add_card_filter_not (fun a => Disjoint a X)
  have bd : ((links E M x).filter (fun a => ¬Disjoint a X)).card ≤ X.card * (s+1) := by
    apply card_le_of_degree_cover
    · intro y
      apply le_trans _ (h.best.link_deg h.ok x y)
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
    · exact fun a ha => (mem_filter.mp ha).2
  have mx := bd.trans (Nat.mul_le_mul_right (s+1) hx)
  have bigger : (u+1) * (s+1) < (links E M x).card := by
    unfold ell at big
    exact_mod_cast big
  rw [Nat.add_mul, one_mul] at bigger
  unfold avoiding
  omega

lemma Board.link_twice (h : Board E M s) (hx : X.card ≤ u)
    (big : ((u : ℤ) + 1) * ((s : ℤ) + 1) < ell E M x)
    (big' : ((u : ℤ) + 1) * ((s : ℤ) + 1) < ell E M y) :
    ∃ p ∈ links E M x, ∃ q ∈ links E M y,
      Disjoint p q ∧ Disjoint p X ∧ Disjoint q X := by
  have a := h.avoid_lower hx big
  have b := h.avoid_lower hx big'
  have hs := h.large
  have no : ¬∃ z, ∀ p ∈ avoiding E M x X, z ∈ p := by
    rintro ⟨z, all⟩
    have sub : avoiding E M x X ⊆ (links E M x).filter (fun p => z ∈ p) :=
      fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, all _ hp⟩
    exact a.not_ge ((card_le_card sub).trans (h.best.link_deg h.ok x z))
  obtain ⟨p,hp,q,hq,d⟩ := graph_cross (A := avoiding E M x X) (B := avoiding E M y X)
    (fun _ hp => (mem_links.mp (mem_filter.mp hp).1).1)
    (fun _ hq => (mem_links.mp (mem_filter.mp hq).1).1)
    (by omega) (by omega) no
  exact ⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,d,
    (mem_filter.mp hp).2,(mem_filter.mp hq).2⟩

def Slice (E M : Fam n) (I X : Part n) (k : ℕ) : Prop :=
  ∃ N, Pack E N ∧ N.card = k ∧ cov N ∩ cov M ⊆ I ∧ cov N \ cov M ⊆ X

lemma Slice.join (a : Slice E M I X k) (b : Slice E M J Y l)
    (h : Valid E s) (inside : Disjoint I J) (outside : Disjoint X Y) :
    Slice E M (I ∪ J) (X ∪ Y) (k+l) := by
  obtain ⟨P,p,pc,pi,po⟩ := a
  obtain ⟨Q,q,qc,qi,qo⟩ := b
  have dis : Disjoint (cov P) (cov Q) := by
    rw [Finset.disjoint_left]
    intro z zp zq
    by_cases zm : z ∈ cov M
    · exact Finset.disjoint_left.mp inside (pi (mem_inter.mpr ⟨zp,zm⟩)) (qi (mem_inter.mpr ⟨zq,zm⟩))
    · exact Finset.disjoint_left.mp outside (po (mem_sdiff.mpr ⟨zp,zm⟩)) (qo (mem_sdiff.mpr ⟨zq,zm⟩))
  have ne : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro e ep eq
    obtain ⟨z,hz⟩ := h.pos (p.1 ep)
    exact Finset.disjoint_left.mp dis (sub_cov ep hz) (sub_cov eq hz)
  refine ⟨P ∪ Q,p.join q dis,by rw [card_union_of_disjoint ne, pc, qc],?_,?_⟩
  · rw [show cov (P ∪ Q) = cov P ∪ cov Q by simp [cov,union_biUnion],union_inter_distrib_right]
    exact union_subset_union pi qi
  · rw [show cov (P ∪ Q) = cov P ∪ cov Q by simp [cov,union_biUnion],union_sdiff_distrib]
    exact union_subset_union po qo

lemma Slice.single (ha : D ∈ E) (i : D ∩ cov M ⊆ I) (o : D \ cov M ⊆ X) :
    Slice E M I X 1 := by
  have p : Pack E {D} := by
    exact ⟨singleton_subset_iff.mpr ha, by simp⟩
  exact ⟨{D},p,card_singleton D,by simpa [cov] using i,by simpa [cov] using o⟩

lemma Slice.of_link (ha : p ∈ links E M x) (xm : x ∈ cov M) :
    Slice E M {x} p 1 := by
  apply Slice.single (mem_links.mp ha).2.2 (cut_link ha (mem_singleton_self _))
  intro z hz
  obtain ⟨hi, zm⟩ := mem_sdiff.mp hz
  exact (mem_insert.mp hi).resolve_left (by rintro rfl; contradiction)

lemma Slice.of_rep (ha : x ∈ extNbr E M D) (dm : D ⊆ cov M) :
    Slice E M D {x} 1 := by
  apply Slice.single (mem_extNbr.mp ha).2.1 (cut_rep ha (Subset.refl _))
  intro z hz
  obtain ⟨hi, zm⟩ := mem_sdiff.mp hz
  exact mem_singleton.mpr ((mem_insert.mp hi).resolve_right (fun zd => zm (dm zd)))

lemma Slice.sel (w : Slice E M I X k) (b : X.card ≤ u) : Sel E M I k u := by
  obtain ⟨N,p,c,i,o⟩ := w
  exact ⟨N,p,c,i,(card_le_card o).trans b⟩

lemma Sel.twice (w : Sel E M I k u) (h : Board E M s)
    (xm : x ∈ cov M) (ym : y ∈ cov M) (ne : x ≠ y)
    (free : x ∉ I ∧ y ∉ I)
    (big : ((u : ℤ) + 1) * ((s : ℤ) + 1) < ell E M x)
    (big' : ((u : ℤ) + 1) * ((s : ℤ) + 1) < ell E M y) :
    Sel E M (I ∪ ({x} ∪ {y})) (k+2) n := by
  obtain ⟨N,p,c,i,o⟩ := w
  obtain ⟨a,ha,b,hb,d,da,db⟩ := h.link_twice o big big'
  have left : Slice E M I (cov N \ cov M) k := ⟨N,p,c,i,Subset.refl _⟩
  have right := (Slice.of_link ha xm).join (Slice.of_link hb ym) h.ok (by simp [ne]) d
  apply (left.join right h.ok (by simp [free.1, free.2]) (disjoint_union_right.mpr
    ⟨da.symm,db.symm⟩)).sel
  simpa using card_le_univ ((cov N \ cov M) ∪ (a ∪ b))

end TripleBound

-- Exclusions due to vertices with large exterior links

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

abbrev Heavy (E : Fam n) (s : ℕ) (F : Face M) (a : Fin 3) :=
  2 * ((s : ℤ) + 1) < ell E M (F.v a)

abbrev Rich (E : Fam n) (s : ℕ) (F : Face M) (a : Fin 3) :=
  5 * (s : ℤ) < ell E M (F.v a)

lemma Board.rich_limit (h : Board E M s) (ra : Rich E s F a) :
    3 * ((s : ℤ) + 1) < ell E M (F.v a) := by
  have := h.large
  unfold Rich at ra
  omega

lemma Board.rich_heavy (h : Board E M s) (ra : Rich E s F a) : Heavy E s F a := by
  have := h.rich_limit ra
  unfold Heavy
  omega

lemma Board.heavy_g (h : Board E M s) (ra : Heavy E s F a) : F.g E = 1 :=
  (h.exceptional F.mem (F.has a) ra).1

lemma Board.rich_g (h : Board E M s) (ra : Rich E s F a) : F.g E = 1 :=
  h.heavy_g (h.rich_heavy ra)

lemma Board.rich_split (h : Board E M s) (F : Face M) :
    F.B E s = 0 ∨ ∃ a, Rich E s F a := by
  rcases h.B_split F.mem with z | ⟨_,_,x,hx,big⟩
  · exact Or.inl z
  obtain ⟨a,rfl⟩ := F.hit x hx
  exact Or.inr ⟨a,big⟩

lemma Board.heavy_zero (h : Board E M s) (d : Apart F G)
    (ra : Heavy E s F a) (ri : Heavy E s G i) (ab : a ≠ b) (ij : i ≠ j) :
    cell E F G b j = 0 := by
  by_contra ne
  have pos : 0 ≤ cell E F G b j := qn_nonneg _ _ _
  have w := (Sel.start E M).xy h (F := F) (G := G) (a := b) (i := j)
    (by omega) (by simp)
  have u := w.twice h (F.covered a) (G.covered i) (d.ne a i)
    (by simp [ab,ij,d.ne,d.symm.ne]) (by simpa using ra) (by simpa using ri)
  exact u.endPair h F G (by simp)

lemma Board.heavy_away (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (p : GridOrder a b c) (ij : i ≠ j) (hit : 1 ≤ cell E F G b i) :
    cell E F G c j ≤ 1 := by
  by_contra! bad
  have w := (Sel.start E M).xy h (F := F) (G := G) (a := b) (i := i)
    (by omega) (by simp)
  have v := w.xy h (F := F) (G := G) (a := c) (i := j) (by omega)
    (by simp [p.2.2.symm, ij.symm, d.ne, d.symm.ne])
  have u := v.rich h (F := F) (a := a) (by simpa using ra)
    (by simp [p.1,p.2.1,d.ne])
  exact u.endPair h F G (by simp)

lemma Board.rich_light (h : Board E M s) (d : Apart F G) (ra : Rich E s F a)
    (ab : a ≠ b) (ji : j ≠ i) (live : G.live E j = 1) :
    lit E F G b i = 1 := by
  apply lit_one.mpr
  by_contra! bad
  have w := Sel.fresh h G j live
  have v := w.xy h (F := F) (G := G) (a := b) (i := i) (by omega)
    (by simp [d.ne, ji.symm])
  have u := v.rich h (F := F) (a := a) (by simpa using h.rich_limit ra)
    (by simp [ab,d.ne])
  exact u.endPair h F G (by simp)

lemma Board.rich_light_all (h : Board E M s) (d : Apart F G) (ra : Rich E s F a)
    (ab : a ≠ b) (two : 2 ≤ G.g E) (i : Fin 3) : lit E F G b i = 1 := by
  obtain ⟨j,ji,live⟩ := G.other_live two i
  exact h.rich_light d ra ab ji live

lemma hi_row (E : Fam n) (F G : Face M) (a : Fin 3) :
    0 ≤ (∑ i, hiC E F G a i) ∧ (∑ i, hiC E F G a i) ≤ 3 := by
  rw [gridOrder012.sum3]
  have := cell_range E F G a 0
  have := cell_range E F G a 1
  have := cell_range E F G a 2
  omega

lemma Board.rich_hits (h : Board E M s) (d : Apart F G)
    (ra : Rich E s F a) (two : 2 ≤ G.g E) : hits E F G ≤ 3 := by
  have no : ∀ b, a ≠ b → ∑ i, hiC E F G b i = 0 := by
    intro b ab
    apply sum_eq_zero
    intro i _
    have := h.rich_light_all d ra ab two i
    have := cell_range E F G b i
    omega
  obtain ⟨b,c,p⟩ := gridOrder_start a
  unfold hits gridSum
  rw [p.sum3, no _ p.1, no _ p.2.1, add_zero, add_zero]
  exact (hi_row E F G a).2

lemma Trio.rich_exclude (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (ij : i ≠ j) (r : GridOrder x y z)
    (live : H.live E x = 1) : 1 ≤ gap3 E F G H b i y + gap3 E F G H c j z := by
  by_cases m : on3 E F G H b i y
  · by_cases m' : on3 E F G H c j z
    · exfalso
      have w := (Sel.start E M).third t.toBoard m (by simp)
      have v := w.third t.toBoard m'
        (by simp [p.2.2.symm,ij.symm,r.2.2.symm,t.fg.ne,t.fg.symm.ne,t.fh.ne,
          t.fh.symm.ne,t.gh.ne,t.gh.symm.ne])
      have u := v.live t.toBoard live (by simp [r.1,r.2.1,t.fh.symm.ne,t.gh.symm.ne])
      have e := u.rich t.toBoard (F := F) (a := a) (by simpa using t.rich_heavy ra)
        (by simp [p.1,p.2.1,t.fg.ne,t.fh.ne])
      exact e.endTriple t.toBoard F G H (by simp)
    · rw [t.gap3_one.mpr m']
      have := gap3_nonneg E F G H b i y
      omega
  · rw [t.gap3_one.mpr m]
    have := gap3_nonneg E F G H c j z
    omega

lemma Trio.rich_block (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (ij : i ≠ j)
    (pos : 2 ≤ H.g E) (nl : 3 ≤ cell E F G b i) (x : Fin 3) :
    gap3 E F G H c j x = 1 := by
  apply t.gap3_one.mpr
  intro pres
  obtain ⟨y, ne, live⟩ := H.other_live pos x
  have w := (Sel.start E M).third t.toBoard pres (by simp)
  have v := w.live t.toBoard live (by simp [ne,t.fh.symm.ne,t.gh.symm.ne])
  have u := v.xy t.toBoard (F := F) (G := G) (a := b) (i := i) (by omega)
    (by simp [p.2.2,ij,t.fg.ne,t.fg.symm.ne,t.fh.ne,t.gh.ne])
  have e := u.rich t.toBoard (F := F) (a := a) (by simpa using t.rich_limit ra)
    (by simp [p.1,p.2.1,t.fg.ne,t.fh.ne])
  exact e.endTriple t.toBoard F G H (by simp)

lemma Trio.rich_block_mass (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (ij : i ≠ j)
    (pos : 2 ≤ H.g E) (nl : 3 ≤ cell E F G b i) :
    mass E F G H c j = 3 := by
  have := t.heavy_away t.fg (t.rich_heavy ra) p ij (by omega)
  have li := lit_one.mpr (show cell E F G c j ≤ 2 by omega)
  simp [mass,li,t.rich_block ra p ij pos nl]

lemma Trio.rich_pair_exclude (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (p : GridOrder a b c)
    (q : GridOrder i j k) (xy : x ≠ y) :
    1 ≤ gap3 E F G H b j x + gap3 E F G H c k y := by
  by_cases m : on3 E F G H b j x
  · by_cases m' : on3 E F G H c k y
    · exfalso
      have w := (Sel.start E M).third t.toBoard m (by simp)
      have v := w.third t.toBoard m' (by
        simp [p.2.2.symm,q.2.2.symm,xy.symm,t.fg.ne,t.fg.symm.ne,t.fh.ne,
          t.fh.symm.ne,t.gh.ne,t.gh.symm.ne])
      have e := v.twice t.toBoard (F.covered a) (G.covered i) (t.fg.ne a i)
        (by simp [p.1,p.2.1,q.1,q.2.1,t.fg.ne,t.fg.symm.ne,t.fh.ne,t.gh.ne])
        (by have := t.rich_limit ra; simp; omega)
        (by have := t.rich_limit ri; simp; omega)
      exact e.endTriple t.toBoard F G H (by simp)
    · rw [t.gap3_one.mpr m']
      have := gap3_nonneg E F G H b j x
      omega
  · rw [t.gap3_one.mpr m]
    have := gap3_nonneg E F G H c k y
    omega

lemma Trio.rich_pair_block (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j)
    (xy : x ≠ y) (live : H.live E x = 1) :
    gap3 E F G H b j y = 1 := by
  apply t.gap3_one.mpr
  intro pres
  have w := (Sel.start E M).third t.toBoard pres (by simp)
  have v := w.live t.toBoard live (by simp [xy,t.fh.symm.ne,t.gh.symm.ne])
  have e := v.twice t.toBoard (F.covered a) (G.covered i) (t.fg.ne a i)
    (by simp [ab,ij,t.fg.ne,t.fg.symm.ne,t.fh.ne,t.gh.ne])
    (by simpa using t.rich_limit ra) (by simpa using t.rich_limit ri)
  exact e.endTriple t.toBoard F G H (by simp)

lemma Trio.rich_pair_split (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j)
    (xy : x ≠ y) (nl : 3 ≤ cell E F H b x) :
    lit E G H j y = 1 := by
  apply lit_one.mpr
  by_contra! bad
  have w := (Sel.start E M).xy t.toBoard (F := F) (G := H) (a := b) (i := x)
    (by omega) (by simp)
  have v := w.xy t.toBoard (F := G) (G := H) (a := j) (i := y)
    (by omega) (by simp [xy.symm,t.fg.symm.ne,t.fh.symm.ne,t.gh.ne])
  have e := v.twice t.toBoard (F.covered a) (G.covered i) (t.fg.ne a i)
    (by simp [ab,ij,t.fg.ne,t.fg.symm.ne,t.fh.ne,t.gh.ne])
    (by simpa using t.rich_limit ra) (by simpa using t.rich_limit ri)
  exact e.endTriple t.toBoard F G H (by simp)

end TripleBound

-- One block with an extra link cost

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

def partH (E : Fam n) (F G H : Face M) (b i : Fin 3) : ℤ :=
  ∑ x, lit E F H b x * gap3 E F G H b i x

def rowH (E : Fam n) (F G H : Face M) (b : Fin 3) : ℤ :=
  ∑ i, partH E F G H b i

def rowM (E : Fam n) (F G H : Face M) (b : Fin 3) : ℤ :=
  ∑ i, mass E F G H b i

def rowK (E : Fam n) (F G : Face M) (b : Fin 3) : ℤ :=
  ∑ i, hiC E F G b i

lemma partH_nn (E : Fam n) (F G H : Face M) (b i x : Fin 3) :
    0 ≤ lit E F H b x * gap3 E F G H b i x :=
  mul_nonneg (cell_range E F H b x).1 (gap3_nonneg _ _ _ _ _ _ _)

lemma rowM_nn (E : Fam n) (F G H : Face M) (b : Fin 3) :
    0 ≤ rowM E F G H b := sum_nonneg fun i _ => mass_nonneg E F G H b i

lemma rowM_lit (b : Fin 3) (all : ∀ i, lit E F G b i = 1) (H : Face M) :
    rowH E F G H b ≤ rowM E F G H b := by
  unfold rowH rowM
  apply sum_le_sum
  intro i _
  rw [mass, all, one_mul]
  exact sum_le_sum fun x _ =>
    mul_le_of_le_one_left (gap3_nonneg _ _ _ _ _ _ _) (cell_range E F H b x).2.1

lemma cash_part (gf : F.g E = 1) (G H : Face M) (b i : Fin 3) :
    3 * (partH E F G H b i + mass E F G H b i) ≤ cash E F G H b i := by
  unfold partH mass cash
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  have hid : label E H F x b = 3 * lit E F H b x := by
    rw [label, lit_flip]
    simp [bothEmpty,gf]
  have fid : label E F G b i = 3 * lit E F G b i := by simp [label,bothEmpty,gf]
  rw [value3,hid,fid,← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gap3_nonneg _ _ _ _ _ _ _)
  have := label_nn E G H i x
  omega

lemma cash_rows (gf : F.g E = 1) (G H : Face M) (p : GridOrder a b c) :
    3 * (rowH E F G H b + rowH E F G H c + rowM E F G H b + rowM E F G H c) ≤
      gridSum (cash E F G H) := by
  have low : ∀ r, 3 * (rowH E F G H r + rowM E F G H r) ≤ ∑ i, cash E F G H r i := by
    intro r
    unfold rowH rowM
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => cash_part gf G H r i
  have := low b
  have := low c
  have := gridSum_row_others (cash_nn E F G H) p
  omega

lemma Trio.rich_gap_pair (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (ij : i ≠ j)
    (pos : 1 ≤ H.g E) :
    need (H.g E) ≤ partH E F G H b i + partH E F G H c j := by
  obtain ⟨x,hx⟩ := H.has_live pos
  obtain ⟨y,z,r⟩ := gridOrder_start x
  have first := t.rich_exclude ra p ij r hx
  have second := t.rich_exclude ra p ij r.flip hx
  unfold partH
  rw [r.sum3, r.sum3]
  rw [t.rich_light t.fh ra p.1 r.1 hx, t.rich_light t.fh ra p.1 r.2.1 hx,
    t.rich_light t.fh ra p.2.1 r.1 hx, t.rich_light t.fh ra p.2.1 r.2.1 hx]
  unfold need
  split
  next full =>
    have jy := t.all_live full y
    rw [t.rich_light t.fh ra p.1 r.1.symm jy, t.rich_light t.fh ra p.2.1 r.1.symm jy]
    have := t.rich_exclude ra p ij r.rot jy
    have := t.rich_exclude ra p ij r.rot.rot (t.all_live full z)
    omega
  next =>
    have := partH_nn E F G H b i x
    have := partH_nn E F G H c j x
    omega

lemma Trio.rich_gap_rows (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (pos : 1 ≤ H.g E) :
    3 * need (H.g E) ≤ rowH E F G H b + rowH E F G H c := by
  have q := gridOrder012
  unfold rowH
  rw [q.sum3,q.sum3]
  have := t.rich_gap_pair ra p q.1 pos
  have := t.rich_gap_pair ra p q.2.2 pos
  have := t.rich_gap_pair ra p q.2.1.symm pos
  omega

lemma Trio.rich_bonus (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (pos : 2 ≤ H.g E)
    (hit : 3 ≤ cell E F G b i) :
    3 + 2 * rowK E F G b ≤ rowM E F G H c := by
  obtain ⟨j,k,q⟩ := gridOrder_start i
  unfold rowK rowM
  rw [q.sum3,q.sum3]
  have hj := t.rich_block_mass ra p q.1 pos hit
  have hk := t.rich_block_mass ra p q.2.1 pos hit
  have hc := mass_nonneg E F G H c i
  have ri := cell_range E F G b i
  have rj := cell_range E F G b j
  have rk := cell_range E F G b k
  by_cases sj : hiC E F G b j = 1
  · have := high_four sj
    have := t.rich_block_mass ra p q.1.symm pos (by omega)
    omega
  by_cases sk : hiC E F G b k = 1
  · have := high_four sk
    have := t.rich_block_mass ra p q.2.1.symm pos (by omega)
    omega
  omega

lemma Trio.rich_bonus_or_lit (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (pos : 2 ≤ H.g E) :
    (3 + 2 * rowK E F G b ≤ rowM E F G H c) ∨
      (rowK E F G b = 0 ∧ rowH E F G H b ≤ rowM E F G H b) := by
  by_cases any : ∃ i, 3 ≤ cell E F G b i
  · obtain ⟨i, hi⟩ := any
    exact Or.inl (t.rich_bonus ra p pos hi)
  have litall : ∀ i, lit E F G b i = 1 := by
    intro i
    apply lit_one.mpr
    have : ¬3 ≤ cell E F G b i := fun h => any ⟨i,h⟩
    omega
  right
  refine ⟨?_, rowM_lit b litall H⟩
  apply sum_eq_zero
  intro i _
  have := litall i
  have := cell_range E F G b i
  omega

lemma Trio.rich_pay (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (pos : 2 ≤ H.g E) :
    3 * (3 * need (H.g E) + 3 + 2 * max 0 (hits E F G - 3)) ≤ gridSum (cash E F G H) := by
  have hp := cash_rows (t.rich_g ra) G H p
  have hv := t.rich_gap_rows ra p (by omega)
  have rk : hits E F G = rowK E F G a + rowK E F G b + rowK E F G c :=
    p.sum3 (fun r => ∑ i, hiC E F G r i)
  have kb : 0 ≤ rowK E F G b := (hi_row E F G b).1
  have kc : 0 ≤ rowK E F G c := (hi_row E F G c).1
  have ka : rowK E F G a ≤ 3 := (hi_row E F G a).2
  have := rowM_nn E F G H b
  have := rowM_nn E F G H c
  have hn : 2 ≤ need (H.g E) := by unfold need; split <;> omega
  rcases t.rich_bonus_or_lit ra p pos with hb | hb <;>
    rcases t.rich_bonus_or_lit ra p.flip pos with hc | hc <;> omega

lemma Trio.rich_pay_both (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (g : 2 ≤ G.g E) (pos : 2 ≤ H.g E) :
    18 * need (H.g E) ≤ gridSum (cash E F G H) := by
  have hp := cash_rows (t.rich_g ra) G H p
  have hv := t.rich_gap_rows ra p (by omega)
  have := rowM_lit b (t.rich_light_all t.fg ra p.1 g) H
  have := rowM_lit c (t.rich_light_all t.fg ra p.2.1 g) H
  omega

lemma Trio.rich_pay_weak (t : Trio E M s F G H)
    (ra : Rich E s F a) (p : GridOrder a b c) (pos : 1 ≤ H.g E) :
    18 ≤ gridSum (cash E F G H) := by
  have hp := cash_rows (t.rich_g ra) G H p
  have hv := t.rich_gap_rows ra p pos
  have := rowM_nn E F G H b
  have := rowM_nn E F G H c
  have hn : 2 ≤ need (H.g E) := by unfold need; split <;> omega
  omega

lemma Board.small_charge3 (h : Board E M s) (_d : Apart F G) (H : Face M)
    (hi : hits E F G ≤ 3) (bound : 2 ≤ H.g E) :
    request3 E F G H ≤ 9 * (H.g E - 1) := by
  have range := h.range H
  have low : 0 ≤ bothEmpty (F.g E) (G.g E) * (9 - hits E F G) * (3 - H.g E) :=
    mul_nonneg (mul_nonneg (by unfold bothEmpty; split <;> omega) (by omega)) (by omega)
  have := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3 * (H.g E - 1) by omega)
  unfold request3
  omega

lemma Trio.one_rich (t : Trio E M s F G H)
    (ra : Rich E s F a) (gb : G.B E s = 0) (hb : H.B E s = 0)
    (ord : G.g E ≤ H.g E) (pos : 1 ≤ H.g E) :
    TripleIneq E M s F.pts G.pts H.pts := by
  obtain ⟨b,c,p⟩ := gridOrder_start a
  have bg : F.B E s = 1 := t.B_one F.mem (F.has a) ra
  have gf := t.rich_g ra
  have gh := t.range H
  have zero := t.request_small t.gh (show F.g E ≤ 1 by omega)
  apply t.enough
  by_cases low : H.g E ≤ 1
  · have := t.request_small t.fg low
    have := t.request_small t.fh.symm (H := G) (by omega)
    have := t.rich_pay_weak ra p pos
    omega
  have ht : 2 ≤ H.g E := by omega
  have ident : need (H.g E) = H.g E := by unfold need; split <;> omega
  by_cases both : 2 ≤ G.g E
  · have small := t.rich_hits t.fg ra both
    have small' := t.rich_hits t.fh ra ht
    rw [hits_flip] at small'
    have := t.small_charge3 t.fg H small ht
    have := t.small_charge3 t.fh.symm G small' both
    have := t.rich_pay_both ra p both ht
    omega
  · have other := t.request_small t.fh.symm (H := G) (by omega)
    have mx := t.rich_pay ra p ht
    have charge : request3 E F G H = 3 * (H.g E - 1) * hits E F G := by
      simp [request3,bothEmpty,gf]
    rw [charge]
    rcases (show H.g E = 2 ∨ H.g E = 3 by omega) with hl | hl <;> rw [hl] <;> omega

lemma Trio.just_rich (t : Trio E M s F G H)
    (ra : Rich E s F a) (gb : G.B E s = 0) (hb : H.B E s = 0)
    (ok : ¬ (G.g E = 0 ∧ H.g E = 0)) :
    TripleIneq E M s F.pts G.pts H.pts := by
  have := t.range H
  have := t.range G
  by_cases ord : G.g E ≤ H.g E
  · exact t.one_rich ra gb hb ord (by omega)
  · apply triple_swap
    apply triple_rot
    exact t.rot.rot.swap.one_rich ra hb gb (by omega) (by omega)

end TripleBound

-- Two or more extra costs, and the inequality for three blocks

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G H : Face M}
  {a b c i j k x y z : Fin 3}

lemma label_swap (E : Fam n) (F G : Face M) (a i : Fin 3) :
    label E F G a i = label E G F i a := by
  unfold label
  rw [lit_flip]
  simp only [bothEmpty, and_comm (a := F.g E = 0)]

lemma cash_swap (E : Fam n) (F G H : Face M) :
    gridSum (cash E F G H) = gridSum (cash E G F H) := by
  rw [← gridSum_flip (cash E G F H)]
  apply congrArg gridSum
  funext a i
  unfold cash
  apply sum_congr rfl
  intro x _
  unfold value3
  rw [label_swap E F G, label_swap E G H, label_swap E H F, gap3_swap E F G H]
  ring

lemma box_four (E : Fam n) (F G H : Face M)
    (p : GridOrder a b c) (q : GridOrder i j k) :
    cash E F G H b j + cash E F G H c k + cash E F G H b k + cash E F G H c j ≤
      gridSum (cash E F G H) := by
  apply le_trans _ (gridSum_row_others (cash_nn E F G H) p)
  rw [q.sum3, q.sum3]
  have := cash_nn E F G H b i
  have := cash_nn E F G H c i
  omega

lemma Board.rich_labels (h : Board E M s) (d : Apart F G)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j) :
    label E F G b j = 3 := by
  have z := h.heavy_zero d (h.rich_heavy ra) (h.rich_heavy ri) ab ij
  have lit0 := lit_one.mpr (show cell E F G b j ≤ 2 by omega)
  simp [label, lit0, bothEmpty, h.rich_g ra]

lemma label_three (one : F.g E = 1) (li : lit E F H b x = 1) :
    label E F H b x = 3 := by simp [label,li,bothEmpty,one]

lemma Trio.pair_nine (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j)
    (lf : lit E F H b x = 1) (lg : lit E G H j x = 1) :
    value3 E F G H b j x = 9 * gap3 E F G H b j x := by
  rw [value3,t.rich_labels t.fg ra ri ab ij, label_three (t.rich_g ri) lg,
    label_swap E H F, label_three (t.rich_g ra) lf]
  norm_num

lemma Trio.pair_value (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j)
    (xy : x ≠ y) (live : H.live E x = 1) :
    value3 E F G H b j y = 9 := by
  rw [t.pair_nine ra ri ab ij (t.rich_light t.fh ra ab xy live)
    (t.rich_light t.gh ri ij xy live), t.rich_pair_block ra ri ab ij xy live, mul_one]

lemma Trio.pair_cell (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (ab : a ≠ b) (ij : i ≠ j)
    (pos : 1 ≤ H.g E) : (if 2 ≤ H.g E then 27 else 18) ≤ cash E F G H b j := by
  unfold cash
  split
  next many =>
    have eq : ∀ x, value3 E F G H b j x = 9 := by
      intro x
      obtain ⟨y,ne,l⟩ := H.other_live many x
      exact t.pair_value ra ri ab ij ne l
    simp [eq]
  next =>
    obtain ⟨x,live⟩ := H.has_live pos
    obtain ⟨y,z,r⟩ := gridOrder_start x
    rw [r.sum3, t.pair_value ra ri ab ij r.1 live, t.pair_value ra ri ab ij r.2.1 live]
    have := value3_nn E F G H b j x
    omega

lemma Trio.pair_side (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (p : GridOrder a b c) (q : GridOrder i j k)
    (litF : ∀ b, a ≠ b → ∀ x, lit E F H b x = 1) :
    18 ≤ cash E F G H b j + cash E F G H c k := by
  have low : ∀ {b j}, a ≠ b → i ≠ j → ∀ x, 6 * gap3 E F G H b j x ≤ value3 E F G H b j x := by
    intro b j ab ij x
    rw [value3,t.rich_labels t.fg ra ri ab ij,label_swap E H F,
      label_three (t.rich_g ra) (litF _ ab x)]
    apply mul_le_mul_of_nonneg_right _ (gap3_nonneg _ _ _ _ _ _ _)
    have := label_nn E G H j x
    omega
  have hxy : ∀ {x y}, x ≠ y → 6 ≤ value3 E F G H b j x + value3 E F G H c k y := by
    intro x y ne
    have := low p.1 q.1 x
    have := low p.2.1 q.2.1 y
    have := t.rich_pair_exclude ra ri p q ne
    omega
  have r := gridOrder012
  unfold cash
  rw [r.sum3,r.sum3]
  have := hxy r.1
  have := hxy r.2.2
  have := hxy r.2.1.symm
  omega

lemma Trio.pair_rest (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) (p : GridOrder a b c) (q : GridOrder i j k)
    (litF : ∀ b, a ≠ b → ∀ y, x ≠ y → lit E F H b y = 1)
    (litG : ∀ j, i ≠ j → ∀ y, x ≠ y → lit E G H j y = 1) :
    18 ≤ cash E F G H b j + cash E F G H c k := by
  obtain ⟨y,z,r⟩ := gridOrder_start x
  unfold cash
  rw [r.sum3,r.sum3]
  rw [t.pair_nine ra ri p.1 q.1 (litF b p.1 y r.1) (litG j q.1 y r.1),
    t.pair_nine ra ri p.1 q.1 (litF b p.1 z r.2.1) (litG j q.1 z r.2.1),
    t.pair_nine ra ri p.2.1 q.2.1 (litF c p.2.1 y r.1) (litG k q.2.1 y r.1),
    t.pair_nine ra ri p.2.1 q.2.1 (litF c p.2.1 z r.2.1) (litG k q.2.1 z r.2.1)]
  have := t.rich_pair_exclude ra ri p q r.2.2
  have := t.rich_pair_exclude ra ri p q r.2.2.symm
  have := value3_nn E F G H b j x
  have := value3_nn E F G H c k x
  omega

lemma Trio.pair_minimum (t : Trio E M s F G H)
    (ra : Rich E s F a) (ri : Rich E s G i) :
    36 ≤ gridSum (cash E F G H) := by
  obtain ⟨b,c,p⟩ := gridOrder_start a
  obtain ⟨j,k,q⟩ := gridOrder_start i
  by_cases left : ∀ b, a ≠ b → ∀ x, lit E F H b x = 1
  · have := t.pair_side ra ri p q left
    have := t.pair_side ra ri p q.flip left
    have := box_four E F G H p q
    omega
  by_cases right : ∀ j, i ≠ j → ∀ x, lit E G H j x = 1
  · rw [cash_swap]
    have := t.swap.pair_side ri ra q p right
    have := t.swap.pair_side ri ra q p.flip right
    have := box_four E G F H q p
    omega
  push Not at left right
  obtain ⟨d, ad, x, dx⟩ := left
  obtain ⟨l, il, u, lu⟩ := right
  have highF : 3 ≤ cell E F H d x := by rw [ne_eq,lit_one] at dx; omega
  have highG : 3 ≤ cell E G H l u := by rw [ne_eq,lit_one] at lu; omega
  have same : x = u := by
    by_contra ne
    exact lu (t.rich_pair_split ra ri ad il ne highF)
  subst u
  have litF : ∀ b, a ≠ b → ∀ y, x ≠ y → lit E F H b y = 1 :=
    fun b ab y ne => t.swap.rich_pair_split ri ra il ab ne highG
  have litG : ∀ j, i ≠ j → ∀ y, x ≠ y → lit E G H j y = 1 :=
    fun j ij y ne => t.rich_pair_split ra ri ad ij ne highF
  have := t.pair_rest ra ri p q litF litG
  have := t.pair_rest ra ri p q.flip litF litG
  have := box_four E F G H p q
  omega

lemma Trio.two_rich (t : Trio E M s F G H) (ra : Rich E s F a) (ri : Rich E s G i) :
    TripleIneq E M s F.pts G.pts H.pts := by
  have gf := t.rich_g ra
  have gg := t.rich_g ri
  have low₁ := t.request_small t.gh (show F.g E ≤ 1 by omega)
  have low₂ := t.request_small t.fh.symm (show G.g E ≤ 1 by omega)
  have bf := t.B_small F
  have bg := t.B_small G
  have bh := t.B_small H
  have gh := t.range H
  apply t.enough
  by_cases pos : 1 ≤ H.g E
  · obtain ⟨b,c,p⟩ := gridOrder_start a
    obtain ⟨j,k,q⟩ := gridOrder_start i
    have := box_four E F G H p q
    have := t.pair_cell ra ri p.1 q.1 pos
    have := t.pair_cell ra ri p.2.1 q.2.1 pos
    have := t.pair_cell ra ri p.1 q.2.1 pos
    have := t.pair_cell ra ri p.2.1 q.1 pos
    have mx := t.hits_range t.fg
    have iden : request3 E F G H = 3 * (H.g E - 1) * hits E F G := by
      simp [request3,bothEmpty,gf]
    rw [iden]
    rcases (show H.g E = 1 ∨ H.g E = 2 ∨ H.g E = 3 by omega) with h | h | h <;>
      rw [h] <;> omega
  · have := t.pair_minimum ra ri
    have := t.request_small t.fg (H := H) (by omega)
    omega

lemma Trio.all (t : Trio E M s F G H) : TripleIneq E M s F.pts G.pts H.pts := by
  by_cases fg : F.g E = 0 ∧ G.g E = 0
  · exact t.two_empty fg.1 fg.2
  by_cases gh : G.g E = 0 ∧ H.g E = 0
  · exact triple_rot (t.rot.two_empty gh.1 gh.2)
  by_cases hf : H.g E = 0 ∧ F.g E = 0
  · exact triple_rot (triple_rot (t.rot.rot.two_empty hf.1 hf.2))
  rcases t.rich_split F with zf | ⟨a,ra⟩
  · rcases t.rich_split G with zg | ⟨i,ri⟩
    · rcases t.rich_split H with zh | ⟨x,rx⟩
      · exact t.plain fg gh hf zf zg zh
      · exact triple_rot (triple_rot (t.rot.rot.just_rich rx zf zg fg))
    · rcases t.rich_split H with zh | ⟨x,rx⟩
      · exact triple_rot (t.rot.just_rich ri zh zf hf)
      · exact triple_rot (t.rot.two_rich ri rx)
  · rcases t.rich_split G with zg | ⟨i,ri⟩
    · rcases t.rich_split H with zh | ⟨x,rx⟩
      · exact t.just_rich ra zg zh gh
      · exact triple_rot (triple_rot (t.rot.rot.two_rich rx ra))
    · exact t.two_rich ra ri

lemma Board.triple_ok (h : Board E M s) {f g b : Part n}
    (hf : f ∈ M) (hg : g ∈ M) (hb : b ∈ M)
    (fg : f ≠ g) (fb : f ≠ b) (gb : g ≠ b) : TripleIneq E M s f g b := by
  obtain ⟨F,rfl⟩ := h.face hf
  obtain ⟨G,rfl⟩ := h.face hg
  obtain ⟨H,rfl⟩ := h.face hb
  exact Trio.all (F := F) (G := G) (H := H)
    ⟨h, h.apart fg, h.apart fb, h.apart gb⟩

end TripleBound

-- Mixed triples using just two blocks

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G : Face M}
  {a b c i j k : Fin 3}

lemma GridOrder.sum2 (p : GridOrder a b c) (w : Fin 3 → ℤ) :
    (∑ x ∈ univ.erase a, w x) = w b + w c := by
  have h := add_sum_erase univ w (mem_univ a)
  rw [p.sum3 w] at h
  omega

abbrev gap2 (E : Fam n) (F G : Face M) (a i : Fin 3) :=
  miss E (G.pts.erase (G.v i)) (F.v a)

def gain (E : Fam n) (F G : Face M) (a i : Fin 3) : ℤ :=
  (light (G.opp E i) + ∑ j ∈ univ.erase i, lit E F G a j) * gap2 E F G a i

def dues (E : Fam n) (s : ℕ) (F G : Face M) : ℤ :=
  ∑ a, (3 * F.A E s a + oppCharge (F.g E) (G.g E) (F.opp E a))

abbrev charge (E : Fam n) (F G : Face M) (a i : Fin 3) :=
  crossCharge (F.g E) (G.g E) (cell E F G a i)

lemma charge_flip (E : Fam n) (F G : Face M) (a i : Fin 3) :
    charge E F G a i = charge E G F i a := by
  unfold charge crossCharge
  rw [cell_flip, add_comm (F.g E) (G.g E)]

lemma light_range (v : ℤ) : 0 ≤ light v ∧ light v ≤ 1 := by
  unfold light
  split <;> omega

lemma gap2_nn (E : Fam n) (F G : Face M) (a i : Fin 3) : 0 ≤ gap2 E F G a i := by
  unfold gap2 miss
  split <;> omega

lemma gain_nn (E : Fam n) (F G : Face M) (a i : Fin 3) : 0 ≤ gain E F G a i :=
  mul_nonneg (add_nonneg (light_range _).1
    (sum_nonneg fun _ _ => (light_range _).1)) (gap2_nn _ _ _ _ _)

lemma Apart.gap2_one (d : Apart F G) : gap2 E F G a i = 1 ↔ ¬ on2 E F G a i := by
  have off : F.v a ∉ G.pts.erase (G.v i) :=
    fun h => Finset.disjoint_left.mp d (F.has a) (mem_erase.mp h).2
  simp [gap2, miss, off, on2]

lemma Apart.on2_eq (d : Apart F G) (q : GridOrder i j k) (a : Fin 3) (E : Fam n) :
    miss E {F.v a,G.v i} (G.v j) = gap2 E F G a k := by
  have eq : insert (G.v j) ({F.v a,G.v i} : Part n) =
      insert (F.v a) ({G.v i,G.v j} : Part n) := by
    rw [insert_comm, pair_comm (G.v j)]
  rw [gap2, G.erase q.rot.rot]
  simp [miss, eq, d.symm.ne, d.ne, q.1.symm]

lemma Apart.sum_mixed (d : Apart F G) (q : GridOrder i j k) (a : Fin 3) (E : Fam n) :
    missing E {F.v a,G.v i} G.pts = gap2 E F G a k + gap2 E F G a j := by
  unfold missing
  rw [G.reindex, q.sum3, d.on2_eq q, d.on2_eq q.flip]
  simp [miss]

lemma Apart.swap_mixed (d : Apart F G) (a : Fin 3) (E : Fam n) :
    (∑ i, lit E F G a i * missing E {F.v a,G.v i} G.pts) =
    ∑ i, (∑ j ∈ univ.erase i, lit E F G a j) * gap2 E F G a i := by
  have q := gridOrder012
  rw [q.sum3, q.sum3, d.sum_mixed q, d.sum_mixed q.rot, d.sum_mixed q.rot.rot,
    q.sum2, q.rot.sum2, q.rot.rot.sum2]
  ring

def spent (E : Fam n) (F G : Face M) : ℤ :=
  ∑ a, ∑ i, lit E F G a i * missing E {F.v a,G.v i} G.pts

lemma Apart.dues_gain (d : Apart F G) (s : ℕ) (E : Fam n) :
    oneBill E M s G.pts F.pts - spent E F G =
      dues E s G F - gridSum (gain E F G) := by
  have eq : spent E F G = ∑ a, ∑ i, (∑ j ∈ univ.erase i, lit E F G a j) *
      gap2 E F G a i := sum_congr rfl (fun a _ => d.swap_mixed a E)
  have ineq : (∑ a, ∑ i, light (G.opp E i) * gap2 E F G a i) =
      (∑ i, light (G.opp E i) * missing E (G.pts.erase (G.v i)) F.pts) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [missing, F.reindex, ← mul_sum]
  unfold oneBill
  rw [G.reindex, sum_sub_distrib, eq]
  unfold gridSum gain
  simp only [add_mul, sum_add_distrib]
  rw [ineq]
  unfold dues Face.opp Face.g Face.A
  simp only [sum_add_distrib]
  ring

lemma both_charge (E : Fam n) (F G : Face M) (ok : ¬(F.g E = 0 ∧ G.g E = 0)) :
    bothBill E M F.pts G.pts =
      gridSum (charge E F G) - spent E F G - spent E G F := by
  have eq : spent E G F =
      ∑ a, ∑ i, lit E F G a i * missing E {F.v a,G.v i} F.pts := by
    unfold spent
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    rw [lit_flip, pair_comm (G.v i)]
  unfold bothBill
  rw [F.reindex, eq]
  unfold Face.g at ok
  simp only [G.reindex, bothCell, if_neg ok, mul_add, sum_sub_distrib, sum_add_distrib]
  unfold gridSum charge spent Face.g lit cell
  ring

lemma Apart.pay_pair (d : Apart F G) (ok : ¬(F.g E = 0 ∧ G.g E = 0))
    (paid : 2 * dues E s F G + 2 * dues E s G F + 2 * gridSum (charge E F G) ≤
      2 * gridSum (gain E F G) + 2 * gridSum (gain E G F)) :
    PairIneq E M s F.pts G.pts := by
  have u := d.dues_gain s E
  have v := d.symm.dues_gain s E
  unfold PairIneq
  rw [both_charge E F G ok]
  omega

lemma pair_swap (p : PairIneq E M s G.pts F.pts) : PairIneq E M s F.pts G.pts := by
  unfold PairIneq at *
  rw [bothBill_swap E M F.pts G.pts]
  omega

lemma Board.empty_A (h : Board E M s) (ef : F.g E = 0) (a : Fin 3) : F.A E s a = 0 := by
  have small : F.live E a ≤ F.g E := h.active_le_green F.mem (F.has a)
  have no : ¬ 0 < ell E M (F.v a) := by
    intro p
    have ac : F.live E a = 1 := active_pos.mpr p
    omega
  exact h.A_zero F.mem (F.has a) (by omega)

lemma Board.both_empty (h : Board E M s) (ef : F.g E = 0) (eg : G.g E = 0) :
    PairIneq E M s F.pts G.pts := by
  have neg : ∀ P Q : Face M, P.g E = 0 → Q.g E = 0 →
      oneBill E M s P.pts Q.pts ≤ 0 := by
    intro P Q hp hq
    unfold oneBill
    rw [P.reindex]
    apply sum_nonpos
    intro a _
    have az := h.empty_A hp a
    have low := mul_nonneg (light_range (qn E M (P.pts.erase (P.v a)))).1
      (missing_nonneg E (P.pts.erase (P.v a)) Q.pts)
    unfold Face.g at hp hq
    unfold Face.A at az
    rw [az,hp,hq]
    unfold oppCharge
    split_ifs <;> omega
  have z : bothBill E M F.pts G.pts = 0 := by
    unfold Face.g at ef eg
    simp [bothBill,bothCell,ef,eg]
  unfold PairIneq
  rw [z,add_zero]
  exact add_nonpos (neg F G ef eg) (neg G F eg ef)

lemma Board.light_opp (h : Board E M s) (i : Fin 3) :
    G.live E i ≤ light (G.opp E i) := by
  have rg : 0 ≤ G.live E i ∧ G.live E i ≤ 1 := act_range E M _
  by_cases hi : G.live E i = 1
  · have li : G.opp E i ≤ 2 := h.opposite_light G.mem (G.has i) hi
    rw [light, if_pos li, hi]
  · have := light_range (G.opp E i)
    omega

lemma Board.gain_some (h : Board E M s) (d : Apart F G)
    (abs : ¬on2 E F G a i) : G.live E i ≤ gain E F G a i := by
  rw [gain,d.gap2_one.mpr abs,mul_one]
  have lo : 0 ≤ ∑ j ∈ univ.erase i, lit E F G a j :=
    sum_nonneg fun _ _ => (light_range _).1
  have := h.light_opp (G := G) i
  omega

lemma Board.gain_cross (h : Board E M s) (d : Apart F G)
    (abs : ¬on2 E F G a i) (low : ∀ j, i ≠ j → cell E F G a j ≤ 2) :
    2 + G.live E i ≤ gain E F G a i := by
  obtain ⟨j,k,q⟩ := gridOrder_start i
  rw [gain,d.gap2_one.mpr abs,mul_one,q.sum2,
    lit_one.mpr (low _ q.1), lit_one.mpr (low _ q.2.1)]
  have := h.light_opp (G := G) i
  omega

end TripleBound

-- Charging each mixed triple in the two directions

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G : Face M}
  {a b c i j k : Fin 3}

def supplement (f g x y q : ℤ) : ℤ :=
  if 4 ≤ q then 1 + y
  else if q = 3 ∧ y = 1 ∧ 5 ≤ f + g ∧ (f = 3 ∨ x = 0) then 1 else 0

abbrev rate (E : Fam n) (F G : Face M) (b i : Fin 3) :=
  supplement (F.g E) (G.g E) (F.live E b) (G.live E i) (cell E F G b i)

def demand (E : Fam n) (s : ℕ) (F G : Face M) (c b i : Fin 3) : ℤ :=
  if 2 ≤ cell E F G b i then F.A E s c + F.live E c * rate E F G b i else 0

def other3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

lemma GridOrder.other (p : GridOrder a b c) : other3 a b = c := by
  have h : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → other3 x y = z := by decide
  exact h a b c p.1 p.2.1 p.2.2

def received (E : Fam n) (s : ℕ) (F G : Face M) (a i : Fin 3) : ℤ :=
  ∑ b ∈ univ.erase a, demand E s F G (other3 a b) b i

def adjustment (E : Fam n) (s : ℕ) (F G : Face M) (b i : Fin 3) : ℤ :=
  (∑ c ∈ univ.erase b, F.A E s c) - ∑ c ∈ univ.erase b, demand E s F G c b i

def reserve (E : Fam n) (F G : Face M) (b i : Fin 3) : ℤ :=
  if cell E F G b i = 0 then 1 else 0

abbrev inside (E : Fam n) (F G : Face M) (a : Fin 3) :=
  oppCharge (F.g E) (G.g E) (F.opp E a)

lemma reserve_nn (E : Fam n) (F G : Face M) (a i : Fin 3) : 0 ≤ reserve E F G a i := by
  unfold reserve
  split <;> omega

lemma reserve_flip (E : Fam n) (F G : Face M) (a i : Fin 3) :
    reserve E F G a i = reserve E G F i a := by unfold reserve; rw [cell_flip]

lemma received_eq (E : Fam n) (s : ℕ) (F G : Face M) (p : GridOrder a b c) (i : Fin 3) :
    received E s F G a i = demand E s F G c b i + demand E s F G b c i := by
  rw [received,p.sum2,p.other,p.flip.other]

lemma adjustment_eq (E : Fam n) (s : ℕ) (F G : Face M)
    (b i : Fin 3) (large : 2 ≤ cell E F G b i) :
    adjustment E s F G b i = -((F.g E - F.live E b) * rate E F G b i) := by
  obtain ⟨c,a,p⟩ := gridOrder_start b
  rw [adjustment,p.sum2,p.sum2]
  simp only [demand, if_pos large]
  rw [show F.g E - F.live E b = F.live E c + F.live E a by rw [F.g_sum E p]; omega]
  ring

lemma adjustment_low (E : Fam n) (s : ℕ) (F G : Face M)
    (b i : Fin 3) (small : cell E F G b i ≤ 1) :
    adjustment E s F G b i = ∑ c ∈ univ.erase b, F.A E s c := by
  have h : ¬ 2 ≤ cell E F G b i := by omega
  simp [adjustment,demand,h]

lemma Board.adjustment_bound (h : Board E M s) (reg : Regular E M s F.pts)
    (b i : Fin 3) (small : cell E F G b i ≤ 1) : adjustment E s F G b i ≤ 3 := by
  obtain ⟨c,a,p⟩ := gridOrder_start b
  rw [adjustment_low E s F G _ _ small,p.sum2]
  have := h.A_sum F.mem reg (F.has c) (F.has a) (fun eq => p.2.2 (F.eqv.mp eq))
  unfold Face.A
  omega

lemma received_sum (E : Fam n) (s : ℕ) (F G : Face M) (i : Fin 3) :
    (∑ a, received E s F G a i) =
      ∑ b, ∑ c ∈ univ.erase b, demand E s F G c b i := by
  have p := gridOrder012
  rw [p.sum3,p.sum3,received_eq E s F G p,received_eq E s F G p.rot,
    received_eq E s F G p.rot.rot,p.sum2,p.rot.sum2,p.rot.rot.sum2]
  omega

lemma gridSum_add (w u : Fin 3 → Fin 3 → ℤ) :
    gridSum (fun a i => w a i + u a i) = gridSum w + gridSum u := by
  simp only [gridSum,sum_add_distrib]

lemma gridSum_sub (w u : Fin 3 → Fin 3 → ℤ) :
    gridSum (fun a i => w a i - u a i) = gridSum w - gridSum u := by
  simp only [gridSum,sum_sub_distrib]

lemma gridSum_mul (c : ℤ) (w : Fin 3 → Fin 3 → ℤ) :
    gridSum (fun a i => c * w a i) = c * gridSum w := by
  simp only [gridSum, ← mul_sum]

lemma dues_eq (E : Fam n) (s : ℕ) (F G : Face M) :
    2 * dues E s F G = 2 * (∑ a, inside E F G a) +
      gridSum (received E s F G) + gridSum (adjustment E s F G) := by
  have eq : ∀ i : Fin 3, (∑ a, received E s F G a i) +
      (∑ b, adjustment E s F G b i) = 2 * ∑ a, F.A E s a := by
    intro i
    rw [received_sum]
    unfold adjustment
    rw [sum_sub_distrib]
    have p := gridOrder012
    rw [p.sum3 (fun b => ∑ c ∈ univ.erase b, F.A E s c),
      p.sum2,p.rot.sum2,p.rot.rot.sum2,p.sum3 (F.A E s)]
    omega
  have sum : gridSum (received E s F G) + gridSum (adjustment E s F G) =
      6 * ∑ a, F.A E s a := by
    rw [← gridSum_flip (received E s F G), ← gridSum_flip (adjustment E s F G)]
    unfold gridSum
    rw [← sum_add_distrib]
    simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  unfold dues inside
  rw [sum_add_distrib,← mul_sum,add_assoc,sum]
  ring

lemma Face.live_range (E : Fam n) (F : Face M) (a : Fin 3) :
    0 ≤ F.live E a ∧ F.live E a ≤ 1 := act_range E M (F.v a)

lemma Face.cell_nn (E : Fam n) (F G : Face M) (a i : Fin 3) :
    0 ≤ cell E F G a i := qn_nonneg E M _

lemma Face.opp_nn (E : Fam n) (F : Face M) (a : Fin 3) : 0 ≤ F.opp E a :=
  qn_nonneg E M _

lemma Face.A_nn (E : Fam n) (s : ℕ) (F : Face M) (a : Fin 3) :
    0 ≤ F.A E s a := loadA_nonneg _ _ _ _ _

lemma Board.live_fields (h : Board E M s) (F : Face M) (b : Fin 3) :
    0 ≤ F.live E b ∧ F.live E b ≤ 1 ∧
    F.live E b ≤ F.g E ∧ F.g E - F.live E b ≤ 2 := by
  have := h.active_ge F.mem (F.has b)
  exact ⟨(F.live_range E b).1,(F.live_range E b).2,h.active_le_green F.mem (F.has b),
    by unfold Face.g Face.live; omega⟩

lemma supplement_nn (f g x y q : ℤ) (hy : 0 ≤ y) : 0 ≤ supplement f g x y q := by
  unfold supplement
  split_ifs <;> omega

lemma high_part (x y f : ℤ) (bound : f-x ≤ 2) (r : 0 ≤ y ∧ y ≤ 1) :
    2 * (f-x) - 2 * (1-y) ≤ (f-x) * (1+y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> norm_num <;> omega

lemma middle_part (f g x y : ℤ) (full : f = 3) (large : 5 ≤ f + g)
    (rx : 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f ∧ f-x ≤ 2) (ry : 0 ≤ y ∧ y ≤ 1 ∧ y ≤ g ∧ g-y ≤ 2) :
    2 * max 0 (f+g-4) ≤ (f-x) * supplement f g x y 3 + (g-y) * supplement g f y x 3 := by
  have hx : x = 1 := by omega
  subst f x
  rcases (show g = 2 ∧ y = 0 ∨ g = 2 ∧ y = 1 ∨ g = 3 ∧ y = 1 by omega)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

lemma supplement_bound (f g x y q : ℤ) (pos : 2 ≤ q)
    (rx : 0 ≤ x ∧ x ≤ 1 ∧ x ≤ f ∧ f-x ≤ 2) (ry : 0 ≤ y ∧ y ≤ 1 ∧ y ≤ g ∧ g-y ≤ 2) :
    2 * crossCharge f g q ≤ (f-x) * supplement f g x y q + (g-y) * supplement g f y x q := by
  by_cases hi : 4 ≤ q
  · simp only [crossCharge,supplement,if_pos hi]
    have := high_part x y f rx.2.2.2 ⟨ry.1,ry.2.1⟩
    have := high_part y x g ry.2.2.2 ⟨rx.1,rx.2.1⟩
    omega
  have left := mul_nonneg (sub_nonneg.mpr rx.2.2.1) (supplement_nn f g x y q ry.1)
  have right := mul_nonneg (sub_nonneg.mpr ry.2.2.1) (supplement_nn g f y x q rx.1)
  unfold crossCharge
  rw [if_neg hi]
  split
  next eq =>
    subst q
    by_cases large : 5 ≤ f + g
    · by_cases full : f = 3
      · exact middle_part _ _ _ _ full large rx ry
      rw [add_comm f g,add_comm ((f-x) * _)]
      exact middle_part _ _ _ _ (by omega) (by omega) ry rx
    · omega
  next => omega

lemma Board.cell_cover (h : Board E M s)
    (rf : Regular E M s F.pts) (rg : Regular E M s G.pts) (a i : Fin 3) :
    2 * charge E F G a i + adjustment E s F G a i + adjustment E s G F i a +
      4 * reserve E F G a i ≤ 0 := by
  have nn := F.cell_nn E G a i
  by_cases big : 2 ≤ cell E F G a i
  · have big' : 2 ≤ cell E G F i a := by rwa [cell_flip]
    rw [adjustment_eq _ _ _ _ _ _ big,adjustment_eq _ _ _ _ _ _ big',
      reserve, if_neg (show cell E F G a i ≠ 0 by omega)]
    unfold rate charge
    rw [cell_flip E G F]
    have := supplement_bound _ _ _ _ _ big (h.live_fields F a) (h.live_fields G i)
    omega
  · have lo : cell E F G a i ≤ 1 := by omega
    have lo' : cell E G F i a ≤ 1 := by rwa [cell_flip]
    have := h.adjustment_bound rf a i lo
    have := h.adjustment_bound rg i a lo'
    unfold charge crossCharge reserve
    split_ifs <;> omega

lemma Board.all_cells (h : Board E M s)
    (rf : Regular E M s F.pts) (rg : Regular E M s G.pts) :
    2 * gridSum (charge E F G) + gridSum (adjustment E s F G) + gridSum (adjustment E s G F) +
      4 * gridSum (reserve E F G) ≤ 0 := by
  have hs := gridSum_mono (h.cell_cover rf rg)
  rw [gridSum_const] at hs
  rw [← gridSum_flip (adjustment E s G F)]
  simp only [gridSum,sum_add_distrib,← mul_sum] at hs ⊢
  omega

end TripleBound

-- Which mixed triples and pairs a positive request forces to be absent or light

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G : Face M} {X Y D p q : Part n}
  {a b c i j k : Fin 3}

lemma Apart.out (d : Apart F G) (a : Fin 3) : F.v a ∉ G.pts :=
  Finset.disjoint_left.mp d (F.has a)

lemma Board.A_two (h : Board E M s) (ac : 0 < F.A E s c) :
    2 ≤ (links E M (F.v c)).card := by
  by_contra! bad
  have ev := h.A_zero F.mem (F.has c) (by unfold ell; omega)
  unfold Face.A at ac
  omega

lemma Board.A_link_out (h : Board E M s) (ac : 0 < F.A E s c) (size : 2 ≤ D.card) :
    ∃ p ∈ links E M (F.v c), ∃ x ∈ D, x ∉ p := by
  by_contra no
  have eq : ∀ p ∈ links E M (F.v c), D = p := by
    intro p hp
    refine eq_of_subset_of_card_le ?_ ((mem_links.mp hp).1.le.trans size)
    intro x hx
    exact of_not_not (fun hn => no ⟨p,hp,x,hx,hn⟩)
  have two := h.A_two ac
  have one : (links E M (F.v c)).card ≤ 1 :=
    card_le_one.mpr fun p hp q hq => (eq p hp).symm.trans (eq q hq)
  omega

lemma Board.A_four (h : Board E M s) (ac : 0 < F.A E s c)
    (size : Y.card = 3) (sub : ∀ p ∈ links E M (F.v c), p ⊆ Y) : False := by
  have many := (loadA_pos ac).2
  have two := h.A_two ac
  unfold qn ell at many
  by_cases zero : (extNbr E M (F.pts.erase (F.v c))).card = 0
  · have inc : links E M (F.v c) ⊆ Y.powersetCard 2 :=
      fun p hp => mem_powersetCard.mpr ⟨sub p hp, (mem_links.mp hp).1⟩
    have small := card_le_card inc
    rw [card_powersetCard, size, show Nat.choose 3 2 = 3 by decide] at small
    omega
  have one : (extNbr E M (F.pts.erase (F.v c))).card ≤ 1 := by
    by_contra! more
    have := h.best.opp_two h.ok F.mem (F.has c) more
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (links E M (F.v c)).card)
  have xy := sub _ ha (h.best.opposite h.ok F.mem (F.has c) ha hx)
  have inc : links E M (F.v c) ⊆ (Y.erase x).image (fun u => ({x,u} : Part n)) := by
    intro p hp
    have xp := h.best.opposite h.ok F.mem (F.has c) hp hx
    obtain ⟨u,ne,eq⟩ := pair_split_at (mem_links.mp hp).1 xp
    have up : u ∈ p := by rw [eq]; simp
    exact mem_image.mpr ⟨u,mem_erase.mpr ⟨ne.symm,sub p hp up⟩,eq.symm⟩
  have small := (card_le_card inc).trans card_image_le
  rw [card_erase_of_mem xy, size] at small
  omega

lemma Board.A_two_reps (h : Board E M s) (ac : 0 < F.A E s c)
    (d : 2 ≤ D.card) (y : 3 ≤ Y.card) :
    ∃ p ∈ links E M (F.v c), ∃ x ∈ D, x ∉ p ∧ ∃ z ∈ Y, z ∉ p ∧ z ≠ x := by
  by_contra no
  have eq : ∀ p ∈ links E M (F.v c), ∀ x ∈ D, x ∉ p → Y = insert x p := by
    intro p hp x hx xp
    apply eq_of_subset_of_card_le
    · intro z hz
      by_contra off
      have zz : z ∉ p := fun e => off (mem_insert_of_mem e)
      have zx : z ≠ x := by rintro rfl; exact off (mem_insert_self _ _)
      exact no ⟨p,hp,x,hx,xp,z,hz,zz,zx⟩
    · rw [card_insert_of_notMem xp, (mem_links.mp hp).1]
      exact y
  obtain ⟨p,hp,x,hx,xp⟩ := h.A_link_out ac d
  have size : Y.card = 3 := by
    rw [eq p hp x hx xp,card_insert_of_notMem xp,(mem_links.mp hp).1]
  have inc : D ⊆ Y := by
    intro z hz
    by_cases zp : z ∈ p
    · rw [eq p hp x hx xp]
      exact mem_insert_of_mem zp
    · rw [eq p hp z hz zp]
      exact mem_insert_self _ _
  apply h.A_four ac size
  intro q hq
  by_cases sub : D ⊆ q
  · rwa [← eq_of_subset_of_card_le sub ((mem_links.mp hq).1.le.trans d)]
  have free : ∃ z ∈ D, z ∉ q := by
    by_contra hn
    exact sub (fun z hz => of_not_not (fun nz => hn ⟨z,hz,nz⟩))
  obtain ⟨z,hz,off⟩ := free
  rw [eq q hq z hz off]
  exact subset_insert _ _

lemma Board.choose_A (h : Board E M s) (d : Apart F G) (bc : b ≠ c)
    (ac : 0 < F.A E s c) (hit : 2 ≤ cell E F G b i) :
    Sel E M ({F.v c} ∪ {F.v b,G.v i}) 2 3 := by
  have size : 2 ≤ (extNbr E M {F.v b,G.v i}).card := by
    unfold cell qn at hit
    omega
  obtain ⟨p,hp,x,hx,xp⟩ := h.A_link_out ac size
  have link := Slice.of_link hp (F.covered c)
  have rep := Slice.of_rep hx (by simp)
  have both := link.join rep h.ok (by simp [bc.symm,d.ne]) (disjoint_singleton_right.mpr xp)
  apply both.sel
  have cap := card_union_le p ({x} : Part n)
  rw [(mem_links.mp hp).1,card_singleton] at cap
  exact cap

lemma Board.choose_rep (h : Board E M s) (d : Apart F G) (bc : b ≠ c)
    (live : F.live E c = 1) (hit : 3 ≤ cell E F G b i) :
    Sel E M ({F.v c} ∪ {F.v b,G.v i}) 2 3 := by
  have both := (Sel.fresh h F c live).xy h (F := F) (G := G) (a := b) (i := i)
    (by omega) (by simp [bc,d.symm.ne])
  rw [union_comm]
  exact both

lemma Board.block_mixed (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (w : Sel E M ({F.v c} ∪ {F.v b,G.v i}) 2 3) : ¬on2 E F G a i := by
  intro pres
  have v := w.mixed h pres
    (by simp [p.1,p.2.1,d.ne,disjoint_insert_right,d.out])
  apply v.endPair h F G
  obtain ⟨j,k,q⟩ := gridOrder_start i
  rw [G.erase q]
  simp

lemma Board.A_forces (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (ac : 0 < F.A E s c) (hit : 2 ≤ cell E F G b i) (ij : i ≠ j) :
    cell E F G a j ≤ 2 := by
  by_contra! high
  have dc : 2 ≤ (extNbr E M {F.v b,G.v i}).card := by
    unfold cell qn at hit
    omega
  have yc : 3 ≤ (extNbr E M {F.v a,G.v j}).card := by
    unfold cell qn at high
    omega
  obtain ⟨r,hr,x,hx,xr,z,hz,zr,zx⟩ := h.A_two_reps ac dc yc
  have l := Slice.of_link hr (F.covered c)
  have u := Slice.of_rep hx (by simp)
  have v := Slice.of_rep hz (by simp)
  have w := l.join u h.ok (by simp [p.2.2.symm,d.ne]) (disjoint_singleton_right.mpr xr)
  have fin := w.join v h.ok
    (by simp [p.1,p.2.1,d.ne,d.symm.ne,ij.symm])
    (disjoint_singleton_right.mpr (by simp [zx,zr]))
  exact (fin.sel (le_refl _)).endPair h F G (by simp)

lemma Board.high_forces (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (live : F.live E c = 1) (hit : 4 ≤ cell E F G b i) (ij : i ≠ j) :
    cell E F G a j ≤ 2 := by
  by_contra! bad
  have w := Sel.fresh h F c live
  have v := w.xy h (F := F) (G := G) (a := a) (i := j) (by omega)
    (by simp [p.2.1,d.symm.ne])
  have u := v.xy h (F := F) (G := G) (a := b) (i := i) (by omega)
    (by simp [p.1.symm,p.2.2,d.ne,d.symm.ne,ij])
  exact u.endPair h F G (by simp)

lemma Board.three_zero (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (reg : Regular E M s F.pts) (ac : F.A E s c = 3) (hit : 4 ≤ cell E F G b i)
    (ij : i ≠ j) : cell E F G a j = 0 := by
  have nn := F.cell_nn E G a j
  by_contra bad
  have w := (Sel.start E M).xy h (F := F) (G := G) (a := a) (i := j)
    (by omega) (by simp)
  have big := ((reg.A_bound (F.has c)).2.2 ac).1
  have v := w.rich h (F := F) (a := c) (by simp; omega)
    (by simp [p.2.1.symm,d.ne])
  have u := v.xy h (F := F) (G := G) (a := b) (i := i) (by omega)
    (by simp [p.1.symm,p.2.2,ij,d.ne,d.symm.ne])
  exact u.endPair h F G (by simp)

end TripleBound

-- Regular blocks and internal pair costs

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G : Face M}
  {a b c i j k : Fin 3}

def forceReq (E : Fam n) (s : ℕ) (F G : Face M) (c b i : Fin 3) : Prop :=
  0 < demand E s F G c b i ∧ (0 < F.A E s c ∨ 4 ≤ cell E F G b i)

lemma demand_pos (yes : 0 < demand E s F G c b i) :
    2 ≤ cell E F G b i ∧ F.live E c = 1 ∧
      (0 < F.A E s c ∨ 3 ≤ cell E F G b i) := by
  have v := F.live_range E c
  by_cases ac : 0 < F.A E s c
  · have on : F.live E c = 1 := (loadA_pos ac).1
    unfold demand at yes
    split at yes
    next hit => exact ⟨hit,on,Or.inl ac⟩
    next => omega
  have az : F.A E s c = 0 := by have := F.A_nn E s c; omega
  rw [demand,az,zero_add] at yes
  have live : F.live E c = 1 := by
    by_contra ne
    rw [show F.live E c = 0 by omega, zero_mul] at yes
    split at yes <;> omega
  rw [live,one_mul] at yes
  unfold rate supplement at yes
  split_ifs at yes <;> omega

lemma Board.ask_miss (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (yes : 0 < demand E s F G c b i) : ¬on2 E F G a i := by
  obtain ⟨hit,live,ha|hi⟩ := demand_pos yes
  · exact h.block_mixed d p (h.choose_A d p.2.2 ha hit)
  · exact h.block_mixed d p (h.choose_rep d p.2.2 live hi)

lemma Board.ask_gain (h : Board E M s) (d : Apart F G) (p : GridOrder a b c)
    (yes : forceReq E s F G c b i) : 2 + G.live E i ≤ gain E F G a i := by
  apply h.gain_cross d (h.ask_miss d p yes.1)
  intro j ij
  obtain ⟨hit,live,_⟩ := demand_pos yes.1
  rcases yes.2 with ha | hi
  · exact h.A_forces d p ha hit ij
  · exact h.high_forces d p live hi ij

lemma demand_bound (E : Fam n) (s : ℕ) (F G : Face M) (c b i : Fin 3) :
    demand E s F G c b i ≤ F.A E s c + 1 + G.live E i ∧
    (cell E F G b i < 4 → demand E s F G c b i ≤ F.A E s c + G.live E i) := by
  have va := F.A_nn E s c
  have vi := G.live_range E i
  have vc := F.live_range E c
  have alt : F.live E c = 0 ∨ F.live E c = 1 := by omega
  unfold demand rate supplement
  rcases alt with eq | eq <;> rw [eq] <;> simp only [zero_mul,one_mul] <;>
    split_ifs <;> omega

lemma demand_weak (w : ¬forceReq E s F G c b i) :
    demand E s F G c b i ≤ G.live E i := by
  have := G.live_range E i
  have bd := (demand_bound E s F G c b i).2
  unfold forceReq at w
  by_contra! bad
  have small : ¬ (0 < F.A E s c ∨ 4 ≤ cell E F G b i) := fun h => w ⟨by omega,h⟩
  omega

lemma Board.req_reserve (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (p : GridOrder a b c) (i : Fin 3) :
    received E s F G a i ≤ 2 * gain E F G a i + 1 ∧
    (2 * gain E F G a i < received E s F G a i →
      F.g E = 3 ∧ 4 ≤ cell E F G b i ∧ 4 ≤ cell E F G c i ∧
      ∀ j, i ≠ j → cell E F G a j = 0) := by
  have ub := demand_bound E s F G c b i
  have uc := demand_bound E s F G b c i
  have vi := G.live_range E i
  have ab : F.A E s b + F.A E s c ≤ 2 ∨
      (F.A E s b + F.A E s c = 3 ∧ (F.A E s b = 3 ∨ F.A E s c = 3)) :=
    h.A_sum F.mem reg (F.has b) (F.has c) (fun e => p.2.2 (F.eqv.mp e))
  have split : received E s F G a i ≤ 2 * gain E F G a i ∨
      2 + G.live E i ≤ gain E F G a i := by
    by_cases q : forceReq E s F G c b i
    · exact Or.inr (h.ask_gain d p q)
    by_cases r : forceReq E s F G b c i
    · exact Or.inr (h.ask_gain d p.flip r)
    left
    have := demand_weak q
    have := demand_weak r
    rw [received_eq E s F G p]
    by_cases pos : 0 < demand E s F G c b i
    · have := h.gain_some d (h.ask_miss d p pos)
      omega
    by_cases pos' : 0 < demand E s F G b c i
    · have := h.gain_some d (h.ask_miss d p.flip pos')
      omega
    have := gain_nn E F G a i
    omega
  have eq := received_eq E s F G p i
  constructor
  · omega
  intro over
  have hb : 4 ≤ cell E F G b i := by omega
  have hc : 4 ≤ cell E F G c i := by omega
  have either : F.A E s b = 3 ∨ F.A E s c = 3 := by omega
  rcases either with three | three
  · exact ⟨((reg.A_bound (F.has b)).2.2 three).2,hb,hc,
      fun _ ij => h.three_zero d p.flip reg three hc ij⟩
  · exact ⟨((reg.A_bound (F.has c)).2.2 three).2,hb,hc,
      fun _ ij => h.three_zero d p reg three hb ij⟩

lemma Board.pay_row (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (a : Fin 3) :
    (∑ i, received E s F G a i) ≤ 2 * (∑ i, gain E F G a i) +
      (if F.g E = 3 then 1 else 0) ∧
    (∑ i, received E s F G a i) ≤ 2 * (∑ i, gain E F G a i) +
      2 * (∑ i, reserve E F G a i) := by
  obtain ⟨b,c,p⟩ := gridOrder_start a
  by_cases over : ∃ i, 2 * gain E F G a i < received E s F G a i
  · obtain ⟨i,ov⟩ := over
    obtain ⟨j,k,q⟩ := gridOrder_start i
    obtain ⟨full,hb,hc,zero⟩ := (h.req_reserve d reg p i).2 ov
    have hi := (h.req_reserve d reg p i).1
    have other : ∀ j, i ≠ j → received E s F G a j ≤ 2 * gain E F G a j := by
      intro j ij
      by_contra! bad
      have low := h.away_from_high d full p.2.2 ij hb
      have high := ((h.req_reserve d reg p j).2 bad).2.2.1
      omega
    have := other j q.1
    have := other k q.2.1
    have z₁ : reserve E F G a j = 1 := if_pos (zero _ q.1)
    have z₂ : reserve E F G a k = 1 := if_pos (zero _ q.2.1)
    have := reserve_nn E F G a i
    simp only [q.sum3,if_pos full]
    omega
  · have sub : (∑ i, received E s F G a i) ≤ 2 * (∑ i, gain E F G a i) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => le_of_not_gt (fun hit => over ⟨i,hit⟩)
    have nn : 0 ≤ (∑ i, reserve E F G a i) := sum_nonneg fun i _ => reserve_nn _ _ _ _ _
    split <;> omega

lemma Board.pay_regular (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts) :
    gridSum (received E s F G) ≤ 2 * gridSum (gain E F G) +
      (if F.g E = 3 then 3 else 0) := by
  have lo := sum_le_sum (s := univ) fun a _ => (h.pay_row d reg a).1
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo
  unfold gridSum
  split <;> rename_i hif <;> simp only [hif, if_true, if_false] at lo <;> omega

lemma Board.opp_status (h : Board E M s) (pos : 0 < inside E F G a) :
    3 ≤ F.opp E a ∧ F.live E a = 0 ∧ F.g E ≤ 2 ∧
      2 ≤ G.g E ∧ inside E F G a ≤ G.g E - 1 := by
  have fr := h.live_fields F a
  have gr := h.range G
  have op : 3 ≤ F.opp E a := by
    unfold inside oppCharge at pos
    split_ifs at pos <;> omega
  have off : F.live E a = 0 := by
    by_contra ne
    have le : F.opp E a ≤ 2 := h.opposite_light F.mem (F.has a) (show F.live E a = 1 by omega)
    omega
  refine ⟨op,off,by omega,?_⟩
  unfold inside oppCharge at *
  split_ifs at pos ⊢ <;> omega

lemma Board.inner_missing (h : Board E M s) (d : Apart F G)
    (pos : 0 < inside E F G a) (live : G.live E i = 1) : ¬ on2 E F G a i := by
  intro yes
  have status := h.opp_status pos
  have w := Sel.fresh h G i live
  have v := w.op h (F := F) (a := a) (by omega) (by simp [d.symm.out])
  have dd : Disjoint (G.pts.erase (G.v i)) (F.pts.erase (F.v a)) :=
    Disjoint.mono (erase_subset _ _) (erase_subset _ _) d.symm
  have u := v.mixed h yes
    (by simp [d.ne,dd])
  apply u.endPair h F G
  obtain ⟨b,c,p⟩ := gridOrder_start a
  obtain ⟨j,k,q⟩ := gridOrder_start i
  rw [F.erase p,G.erase q]
  simp

lemma Board.inner_quiet (h : Board E M s) (p : GridOrder a b c)
    (pos : 0 < inside E F G a) (i : Fin 3)
    (low : cell E F G b i < 4) :
    demand E s F G c b i ≤ F.A E s c := by
  obtain ⟨_,off,small,_,_⟩ := h.opp_status pos
  have gs := F.g_sum E p
  have va := F.A_nn E s c
  have vc := F.live_range E c
  have gg := h.range G
  have rate0 : rate E F G b i = 0 := by
    unfold rate supplement
    rw [if_neg (by omega : ¬4 ≤ cell E F G b i), if_neg (by omega)]
  rw [demand,rate0,mul_zero,add_zero]
  split <;> omega

lemma Board.inner_protect (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (p : GridOrder a b c) (pos : 0 < inside E F G a) (live : G.live E i = 1)
    (safe : ¬ (4 ≤ cell E F G b i ∧ 4 ≤ cell E F G c i)) :
    2 + received E s F G a i ≤ 2 * gain E F G a i := by
  have gf := (h.opp_status pos).2.2.1
  have lo := h.gain_some d (h.inner_missing d pos live)
  have lowA : F.A E s b + F.A E s c ≤ 2 := by
    have sum := h.A_sum F.mem reg (F.has b) (F.has c) (fun e => p.2.2 (F.eqv.mp e))
    have bb := (reg.A_bound (F.has b)).2.2
    have cb := (reg.A_bound (F.has c)).2.2
    unfold Face.g at gf
    unfold Face.A
    omega
  have ask₁ := (demand_bound E s F G c b i).1
  have ask₂ := (demand_bound E s F G b c i).1
  have bd₁ := h.inner_quiet p pos i
  have bd₂ := h.inner_quiet p.flip pos i
  rw [received_eq E s F G p]
  by_cases main : forceReq E s F G c b i
  · have := h.ask_gain d p main
    omega
  by_cases main' : forceReq E s F G b c i
  · have := h.ask_gain d p.flip main'
    omega
  unfold forceReq at main main'
  omega

def rest (E : Fam n) (s : ℕ) (F G : Face M) (a i : Fin 3) : ℤ :=
  2 * gain E F G a i - received E s F G a i

lemma Board.rest_nn (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (p : GridOrder a b c) (pos : 0 < inside E F G a) (i : Fin 3) :
    0 ≤ rest E s F G a i := by
  have small := (h.opp_status pos).2.2.1
  apply sub_nonneg.mpr
  by_contra! over
  have := ((h.req_reserve d reg p i).2 over).1
  omega

lemma Board.rest_pair (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (p : GridOrder a b c) (pos : 0 < inside E F G a) (full : G.g E = 3) (ij : i ≠ j) :
    2 ≤ rest E s F G a i ∨ 2 ≤ rest E s F G a j := by
  have nn := h.rest_nn d reg p pos i
  have nn' := h.rest_nn d reg p pos j
  have one := h.inner_protect d reg p pos (h.all_live full i)
  have two := h.inner_protect d reg p pos (h.all_live full j)
  by_cases bad : 4 ≤ cell E F G b i
  · have hi : 4 ≤ cell E G F i b := by rwa [cell_flip]
    have le := h.away_from_high d.symm full ij p.2.2 hi
    rw [cell_flip] at le
    unfold rest at nn ⊢
    have := two (by omega)
    omega
  · unfold rest at nn' ⊢
    have := one (by omega)
    omega

lemma Board.rest_two (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (p : GridOrder a b c) (q : GridOrder i j k) (pos : 0 < inside E F G a)
    (lj : G.live E j = 1) (lk : G.live E k = 1) :
    2 ≤ rest E s F G a j + rest E s F G a k + 2 * reserve E F G a i := by
  have nn := h.rest_nn d reg p pos j
  have nn' := h.rest_nn d reg p pos k
  have := reserve_nn E F G a i
  by_cases bad : 4 ≤ cell E F G b j ∧ 4 ≤ cell E F G c k
  · have zero := h.third_zero d p q (by omega) (by omega)
    rw [reserve, if_pos zero]
    omega
  by_cases low : 4 ≤ cell E F G b j
  · have := h.inner_protect d reg p pos lk (by omega)
    unfold rest at nn ⊢
    omega
  · have := h.inner_protect d reg p pos lj (by omega)
    unfold rest at nn' ⊢
    omega

lemma Face.two_live (G : Face M) (two : G.g E = 2) :
    ∃ i j k, GridOrder i j k ∧ G.live E j = 1 ∧ G.live E k = 1 := by
  have p := gridOrder012
  have r := G.g_sum E p
  have := G.live_range E 0
  have := G.live_range E 1
  have := G.live_range E 2
  by_cases l : G.live E 0 = 0
  · exact ⟨_,_,_,p,by omega,by omega⟩
  by_cases m : G.live E 1 = 0
  · exact ⟨_,_,_,p.rot,by omega,by omega⟩
  exact ⟨_,_,_,p.rot.rot,by omega,by omega⟩

lemma Board.pay_inside (h : Board E M s) (d : Apart F G) (reg : Regular E M s F.pts)
    (a : Fin 3) :
    2 * inside E F G a + (∑ i, received E s F G a i) ≤
    2 * (∑ i, gain E F G a i) + 2 * (∑ i, reserve E F G a i) := by
  by_cases pos : 0 < inside E F G a
  case neg =>
    have := (h.pay_row d reg a).2
    omega
  obtain ⟨b,c,p⟩ := gridOrder_start a
  have lo := (h.opp_status pos).2.2.2.1
  have hi := (h.opp_status pos).2.2.2.2
  have up := h.range G
  have ev : 2 * inside E F G a ≤
      (∑ i, rest E s F G a i) + 2 * (∑ i, reserve E F G a i) := by
    rcases (show G.g E = 2 ∨ G.g E = 3 by omega) with two | full
    · obtain ⟨i,j,k,q,lj,lk⟩ := G.two_live two
      have := h.rest_two d reg p q pos lj lk
      have := h.rest_nn d reg p pos i
      have := reserve_nn E F G a j
      have := reserve_nn E F G a k
      rw [q.sum3,q.sum3]
      omega
    · have q := gridOrder012
      have := h.rest_pair d reg p pos full q.1
      have := h.rest_pair d reg p pos full q.2.1
      have := h.rest_pair d reg p pos full q.2.2
      have := h.rest_nn d reg p pos 0
      have := h.rest_nn d reg p pos 1
      have := h.rest_nn d reg p pos 2
      have zero : 0 ≤ ∑ i, reserve E F G a i := sum_nonneg fun _ _ => reserve_nn _ _ _ _ _
      rw [q.sum3 (rest E s F G a)]
      omega
  simp only [rest,sum_sub_distrib,← mul_sum] at ev
  omega

lemma Board.regular_direction (h : Board E M s) (d : Apart F G)
    (reg : Regular E M s F.pts) :
    2 * dues E s F G ≤ 2 * gridSum (gain E F G) + 2 * gridSum (reserve E F G) +
      gridSum (adjustment E s F G) := by
  have hs := sum_le_sum (s := univ) fun a _ => h.pay_inside d reg a
  simp only [sum_add_distrib,← mul_sum] at hs
  rw [dues_eq]
  unfold gridSum
  omega

lemma Board.pair_regular (h : Board E M s) (d : Apart F G)
    (rf : Regular E M s F.pts) (rg : Regular E M s G.pts)
    (ok : ¬(F.g E = 0 ∧ G.g E = 0)) :
    PairIneq E M s F.pts G.pts := by
  have hs := h.regular_direction d rf
  have st := h.regular_direction d.symm rg
  have eq : gridSum (reserve E G F) = gridSum (reserve E F G) := by
    rw [← gridSum_flip (reserve E F G)]
    exact congrArg gridSum (funext fun i => funext fun a => reserve_flip E G F i a)
  rw [eq] at st
  have := h.all_cells rf rg
  exact d.pay_pair ok (by omega)

end TripleBound

-- Exceptional blocks and the inequality for two blocks

namespace TripleBound
open Finset

variable {n s : ℕ} {E M : Fam n} {F G : Face M}
  {a b c i j k : Fin 3} {D : ℤ}

lemma Board.heavy_live (_h : Board E M s) (ra : Heavy E s F a) :
    F.live E a = 1 := by
  unfold Heavy at ra
  exact active_pos.mpr (by omega)

lemma Board.heavy_off (h : Board E M s) (ra : Heavy E s F a)
    (ab : a ≠ b) : F.live E b = 0 :=
  (h.exceptional F.mem (F.has a) ra).2 _ (F.has b) (fun e => ab (F.eqv.mp e).symm)

lemma Board.heavy_A (h : Board E M s) (ra : Heavy E s F a) :
    F.A E s a = 5 := by
  have hn := F.opp_nn E a
  have hs := h.large
  unfold Face.opp at hn
  unfold Heavy at ra
  unfold Face.A loadA localLink
  rw [if_neg (by omega), if_pos ra]

lemma Board.heavy_noA (h : Board E M s) (ra : Heavy E s F a) (ab : a ≠ b) :
    F.A E s b = 0 := by
  have zero := h.heavy_off ra ab
  have nn := F.A_nn E s b
  by_contra ne
  have := (loadA_pos (show 0 < F.A E s b by omega)).1
  unfold Face.live at zero
  omega

lemma Board.heavy_inside (h : Board E M s) (ra : Heavy E s F a) (G : Face M) (b : Fin 3) :
    inside E F G b ≤ max 0 (G.g E - 1) ∧ (F.opp E b < 4 → inside E F G b = 0) := by
  have gf := h.heavy_g ra
  have rg := h.range G
  unfold inside oppCharge
  split_ifs <;> omega

lemma Board.heavy_dues (h : Board E M s) (ra : Heavy E s F a) (p : GridOrder a b c)
    (G : Face M) :
    2 * dues E s F G = 30 + 2 * (inside E F G b + inside E F G c) := by
  have q : F.opp E a ≤ 2 := h.opposite_light F.mem (F.has a) (h.heavy_live ra)
  have za := (h.heavy_inside ra G a).2 (by omega)
  unfold dues
  rw [p.sum3,h.heavy_A ra,h.heavy_noA ra p.1,h.heavy_noA ra p.2.1]
  unfold inside at *
  omega

lemma Board.heavy_owed (h : Board E M s) (ra : Heavy E s F a) (G : Face M) :
    2 * dues E s F G ≤ 30 + 4 * max 0 (G.g E - 1) := by
  obtain ⟨b,c,p⟩ := gridOrder_start a
  rw [h.heavy_dues ra p]
  have := (h.heavy_inside ra G b).1
  have := (h.heavy_inside ra G c).1
  omega

lemma Board.heavy_gain (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (p : GridOrder a b c) (pos : 1 ≤ cell E F G b i) :
    2 + G.live E i ≤ gain E F G c i := by
  apply h.gain_cross d _ (fun j ne => le_trans (h.heavy_away d ra p ne pos) (by decide))
  have w := (Sel.start E M).xy h (F := F) (G := G) (a := b) (i := i)
    (by omega) (by simp)
  have big : ((0+1:ℕ) : ℤ) * ((s:ℤ)+1) < ell E M (F.v a) := by
    unfold Heavy at ra
    simp
    omega
  have u := w.rich h (F := F) (a := a) big (by simp [p.1,d.ne])
  apply h.block_mixed d p.rev
  simpa using u

lemma Board.opposed (h : Board E M s) (d : Apart F G)
    (full : G.g E = 3) (big : 4 ≤ cell E F G b i) : F.opp E b < 4 := by
  by_contra! hi
  obtain ⟨j,k,q⟩ := gridOrder_start i
  have w := Sel.fresh h G j (h.all_live full j)
  have v := w.xy h (F := F) (G := G) (a := b) (i := i) (by omega)
    (by simp [q.1,d.ne])
  have u := v.op h (F := F) (a := b) (by omega)
    (by simp [disjoint_insert_right,d.symm.out])
  apply u.endPair h F G
  obtain ⟨a,c,p⟩ := gridOrder_start b
  rw [F.erase p]
  simp

lemma Board.pair_heavy (h : Board E M s) (d : Apart F G)
    (ra : Heavy E s F a) (ri : Heavy E s G i) :
    PairIneq E M s F.pts G.pts := by
  have gf := h.heavy_g ra
  have gg := h.heavy_g ri
  have live := h.heavy_live ri
  have owe₁ := h.heavy_owed ra G
  have owe₂ := h.heavy_owed ri F
  have lo : ∀ b j, charge E F G b j ≤ 0 := by
    intro b j
    unfold charge crossCharge
    split_ifs <;> omega
  have off : ∀ b j, a ≠ b → i ≠ j → charge E F G b j = -6 := by
    intro b j ab ij
    simp [charge,crossCharge,h.heavy_zero d ra ri ab ij]
  obtain ⟨b,c,p⟩ := gridOrder_start a
  obtain ⟨j,k,q⟩ := gridOrder_start i
  have border : ∀ {b c}, GridOrder a b c →
      3 + charge E F G b i ≤ gain E F G c i := by
    intro b c ord
    have := lo b i
    by_cases hit : 1 ≤ cell E F G b i
    · have := h.heavy_gain d ra ord hit
      omega
    · have := gain_nn E F G c i
      unfold charge crossCharge
      split_ifs <;> omega
  have amt : 30 + gridSum (charge E F G) ≤ gridSum (gain E F G) := by
    rw [gridSum_order _ p q]
    have l := gridSum_row_others (gain_nn E F G) p
    rw [q.sum3,q.sum3] at l
    have := border p
    have := border p.flip
    have := lo a i
    have := lo a j
    have := lo a k
    have := off b j p.1 q.1
    have := off c j p.2.1 q.1
    have := off b k p.1 q.2.1
    have := off c k p.2.1 q.2.1
    have := gain_nn E F G b j
    have := gain_nn E F G b k
    have := gain_nn E F G c j
    have := gain_nn E F G c k
    omega
  have := gridSum_nn (gain_nn E G F)
  exact d.pay_pair (by omega) (by omega)

def penalty (E : Fam n) (F G : Face M) (b i : Fin 3) : ℤ :=
  if 2 ≤ cell E F G b i then 1 else 0

def balance (E : Fam n) (s : ℕ) (F G : Face M) (b i : Fin 3) : ℤ :=
  2 * charge E F G b i + adjustment E s G F i b

lemma balance_sum (E : Fam n) (s : ℕ) (F G : Face M) :
    gridSum (balance E s F G) = 2 * gridSum (charge E F G) +
      gridSum (adjustment E s G F) := by
  rw [← gridSum_flip (adjustment E s G F)]
  simp only [balance,gridSum,sum_add_distrib,← mul_sum]

lemma Board.penalty_pair (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (p : GridOrder a b c) (ij : i ≠ j) :
    penalty E F G b i + penalty E F G c j ≤ 1 := by
  unfold penalty
  by_cases hit : 1 ≤ cell E F G b i
  · have := h.heavy_away d ra p ij hit
    split_ifs <;> omega
  · split_ifs <;> omega

lemma Board.penalty_sum (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (p : GridOrder a b c) :
    (∑ i, penalty E F G b i) + (∑ i, penalty E F G c i) ≤ 3 := by
  have q := gridOrder012
  rw [q.sum3,q.sum3]
  have := h.penalty_pair d ra p q.1
  have := h.penalty_pair d ra p q.2.2
  have := h.penalty_pair d ra p q.2.1.symm
  omega

lemma Board.heavy_adjust (h : Board E M s) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts) (b i : Fin 3) :
    (cell E F G b i ≤ 1 → balance E s F G b i ≤ 6 * (cell E F G b i - 2) + 3) ∧
    (2 ≤ cell E F G b i → cell E F G b i < 4 → balance E s F G b i ≤ 0) ∧
    (4 ≤ cell E F G b i → balance E s F G b i ≤
      2 * (G.g E - 1) - (G.g E - G.live E i) * (1 + F.live E b)) := by
  have gf := h.heavy_g ra
  have rg' := h.range G
  have vi := h.live_fields G i
  have vb := F.live_range E b
  unfold balance charge crossCharge
  constructor
  · intro small
    have low : cell E G F i b ≤ 1 := by rwa [cell_flip]
    have := h.adjustment_bound rg i b low
    split_ifs <;> omega
  by_cases hit : 2 ≤ cell E F G b i
  · have hit' : 2 ≤ cell E G F i b := by rwa [cell_flip]
    rw [adjustment_eq E s G F i b hit']
    unfold rate supplement
    rw [cell_flip E G F]
    split_ifs <;> omega
  · exact ⟨fun p => (hit p).elim,fun p => (hit (by omega)).elim⟩

lemma Board.heavy_column (h : Board E M s) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts) (i : Fin 3) : balance E s F G a i ≤ 0 := by
  obtain ⟨low,med,hi⟩ := h.heavy_adjust ra rg a i
  have vi := G.live_range E i
  rw [h.heavy_live ra] at hi
  omega

lemma Board.heavy_cell (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts) (p : GridOrder a b c)
    (pos : 0 ≤ D) (allow : 4 ≤ cell E F G b i → G.g E - 1 ≤ D) :
    balance E s F G b i + 7 + 2 * G.live E i ≤
      2 * gain E F G c i + (3+D) * penalty E F G b i := by
  obtain ⟨low,med,hi⟩ := h.heavy_adjust ra rg b i
  have vi := G.live_range E i
  rw [h.heavy_off ra p.1] at hi
  by_cases hit : 1 ≤ cell E F G b i
  · have := h.heavy_gain d ra p hit
    unfold penalty
    split <;> omega
  · have := gain_nn E F G c i
    unfold penalty
    split <;> omega

lemma Board.heavy_row (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts) (p : GridOrder a b c)
    (pos : 0 ≤ D) (allow : ∀ i, 4 ≤ cell E F G b i → G.g E - 1 ≤ D) :
    (∑ i, balance E s F G b i) + 21 + 2 * G.g E ≤
      2 * (∑ i, gain E F G c i) + (3+D) * (∑ i, penalty E F G b i) := by
  have all := sum_le_sum (s := univ) fun i _ => h.heavy_cell d ra rg p pos (allow i)
  simp only [sum_add_distrib,← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, G.live_sum] at all
  omega

lemma Board.balance_bound (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts)
    (pos : 0 ≤ D) (allow : ∀ b, a ≠ b → ∀ i, 4 ≤ cell E F G b i → G.g E - 1 ≤ D) :
    gridSum (balance E s F G) + 42 + 4 * G.g E ≤
      2 * gridSum (gain E F G) + (3+D) * 3 := by
  obtain ⟨b,c,p⟩ := gridOrder_start a
  have main := h.heavy_row d ra rg p pos (allow b p.1)
  have other := h.heavy_row d ra rg p.flip pos (allow c p.2.1)
  have col : (∑ i, balance E s F G a i) ≤ 0 :=
    sum_nonpos (fun i _ => h.heavy_column ra rg i)
  have slack := gridSum_row_others (gain_nn E F G) p
  have penalty_le := mul_le_mul_of_nonneg_left (h.penalty_sum d ra p)
    (show 0 ≤ 3+D by omega)
  rw [mul_add] at penalty_le
  rw [show gridSum (balance E s F G) = (∑ i, balance E s F G a i) +
      (∑ i, balance E s F G b i) + (∑ i, balance E s F G c i) from
    p.sum3 (fun r => ∑ i, balance E s F G r i)]
  omega

lemma Board.heavy_finish (h : Board E M s) (d : Apart F G) (ra : Heavy E s F a)
    (rg : Regular E M s G.pts) :
    gridSum (balance E s F G) + 2 * dues E s F G + (if G.g E = 3 then 3 else 0) ≤
      2 * gridSum (gain E F G) := by
  have gg := h.range G
  have main := h.balance_bound d ra rg (le_max_left 0 (G.g E - 1))
    (fun _ _ _ _ => le_max_right _ _)
  have owed := h.heavy_owed ra G
  by_cases full : G.g E = 3
  case neg =>
    rw [if_neg full]
    omega
  rw [if_pos full]
  by_cases ex : ∃ b, a ≠ b ∧ ∃ i, 4 ≤ cell E F G b i
  · obtain ⟨b,ab,i,big⟩ := ex
    obtain ⟨c,p⟩ := gridComplete ab
    have zero := (h.heavy_inside ra G b).2 (h.opposed d full big)
    have small := (h.heavy_inside ra G c).1
    have := h.heavy_dues ra p G
    omega
  · have := h.balance_bound d ra rg (show (0:ℤ) ≤ 0 by omega)
      (fun b ab i big => (ex ⟨b,ab,i,big⟩).elim)
    omega

lemma Board.pair_one_heavy (h : Board E M s) (d : Apart F G)
    (ra : Heavy E s F a) (rg : Regular E M s G.pts) :
    PairIneq E M s F.pts G.pts := by
  have gf := h.heavy_g ra
  have gg := h.range G
  have no : (∑ i, inside E G F i) = 0 := by
    apply sum_eq_zero
    intro i _
    unfold inside oppCharge
    split_ifs <;> omega
  have left := h.heavy_finish d ra rg
  rw [balance_sum] at left
  have right := h.pay_regular d.symm rg
  apply d.pay_pair (by omega)
  rw [dues_eq E s G F,no]
  omega

lemma face_split (E : Fam n) (s : ℕ) (F : Face M) :
    Regular E M s F.pts ∨ ∃ a, Heavy E s F a := by
  by_cases reg : Regular E M s F.pts
  · exact Or.inl reg
  unfold Regular at reg
  push Not at reg
  obtain ⟨x,hx,big⟩ := reg
  obtain ⟨a,rfl⟩ := F.hit x hx
  exact Or.inr ⟨a,big⟩

lemma Board.pair_faces (h : Board E M s) (d : Apart F G) :
    PairIneq E M s F.pts G.pts := by
  by_cases no : F.g E = 0 ∧ G.g E = 0
  · exact h.both_empty no.1 no.2
  rcases face_split E s F with rf | ⟨a,ra⟩
  · rcases face_split E s G with rg | ⟨i,ri⟩
    · exact h.pair_regular d rf rg no
    · exact pair_swap (h.pair_one_heavy d.symm ri rf)
  · rcases face_split E s G with rg | ⟨i,ri⟩
    · exact h.pair_one_heavy d ra rg
    · exact h.pair_heavy d ra ri

lemma Board.pair_ok (h : Board E M s) {f g : Part n}
    (hf : f ∈ M) (hg : g ∈ M) (fg : f ≠ g) : PairIneq E M s f g := by
  obtain ⟨F,rfl⟩ := h.face hf
  obtain ⟨G,rfl⟩ := h.face hg
  exact h.pair_faces (h.apart fg)

end TripleBound

namespace TripleBound

lemma Valid.full {n s : ℕ} {E : Fam n} (h : Valid E s) :
    E.card ≤ (3 * s + 2).choose 3 := by
  by_cases zero : s = 0
  · subst s
    exact h.zero
  by_cases one : s = 1
  · subst s
    exact h.single
  obtain ⟨M,b⟩ := h.board (by omega)
  exact b.conclude (fun _ hf => b.link_ok hf)
    (fun _ hf _ hg ne => b.pair_ok hf hg ne)
    (fun _ hf _ hg _ hx fg fx gx => b.triple_ok hf hg hx fg fx gx)

end TripleBound

open TripleBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08406.main := by
  intro n s E tri maxMatch resilient
  apply Valid.full
  refine ⟨tri, ?_, ?_⟩
  · intro M pack
    exact maxMatch.2 (show M.card ∈ {m : ℕ | ∃ A,
      OMA.S_arxiv_2503_08406.IsMatching E A ∧ A.card = m} from ⟨M,pack,rfl⟩)
  · intro D size
    obtain ⟨M,pack,num,free⟩ := resilient D size
    refine ⟨M, ⟨pack,num⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hd
    obtain ⟨f,hf,xf⟩ := mem_cov.mp hx
    exact Finset.disjoint_left.mp (free f hf) xf hd
