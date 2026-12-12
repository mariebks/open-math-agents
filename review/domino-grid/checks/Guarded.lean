import OMAStatements.S_mo_509392

import Lean
/-!
OMA statement guard (trusted; tools/check.sh inserts this file right after a submission's imports).

  #oma_guard <kind> <solution> <target> [args]

checks, from the environment alone, that the submitted theorem proves the catalogued statement. No term is
elaborated, so nothing the submission declares (instances, coercions, section variables, shadowing names, unification
hints) can take part: the expected type is built from constants, and the kernel type-checks the closed declaration
`theorem _ : <expected> := @<solution>.{us}` under a fixed budget of heartbeats. Every name is absolute and exact
(no namespace or `open` applies); names are identifiers, escaped with «» where Lean needs it.

  kind      proof | disproof | value <placeholder> | reduction [<H1> <H2> ...]
  target    `@X`: the statement is the TYPE of constant X (catalogue theorems, `type_of% @X`)
            `X` : the statement is the proposition X itself (a step target)

Expected type: proof `S`, disproof `¬ S`, value `<placeholder> = OMA.answer → S`, reduction `H1 → ... → S`,
where S is the statement. The target (and a placeholder) must come from an imported module, never from the file.
The kind is an identifier, not a keyword: the command adds no token but `#oma_guard` to the submission's grammar.
-/
-- scoped: nothing here may change how the submission that follows resolves its names
section
open Lean Elab Command

syntax (name := omaGuardCmd) "#oma_guard " ident ident "@"? ident (ppSpace ident)* : command

/-- The kernel's budget for the comparison: a fixed one, whatever `set_option … in` wraps the command. -/
private def omaGuardOpts : Options :=
  maxRecDepth.set (maxHeartbeats.set {} 200000) 512

private def omaFind (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  match env.find? n with
  | some c => pure c
  | none => throwError "OMA guard: unknown constant {n}"

private def omaImported (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  if (env.getModuleIdxFor? c.name).isNone then
    throwError "OMA guard: {c.name} is declared in this file, not the catalogue's"

/-- Universe parameters in order of first occurrence (how Lean names and orders a theorem's own). -/
private def omaLevelOrder (e : Expr) : List Name :=
  (collectLevelParams {} e).params.toList

private def omaPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (omaPerms xs).flatMap fun l => (List.range (l.length + 1)).map fun i => l.take i ++ x :: l.drop i

/-- Kernel-check a declaration under the fixed budget, without adding it: `none` if it type-checks. -/
private def omaKernelCheck (env : Environment) (decl : Declaration) : Option Kernel.Exception :=
  match Kernel.Environment.addDecl env.toKernelEnv omaGuardOpts decl with
  | .ok _ => none
  | .error e => some e

private def omaBudget : Option Kernel.Exception → Bool
  | some .deterministicTimeout | some .excessiveMemory | some .deepRecursion | some .interrupted => true
  | _ => false

@[command_elab omaGuardCmd] def elabOmaGuard : CommandElab := fun stx => do
  let env ← getEnv
  let kind := stx[1].getId.toString
  let sol := stx[2].getId
  let isType := !stx[3].isNone
  let tgt := stx[4].getId
  let rest := stx[5].getArgs.toList.map (·.getId)
  let s ← omaFind env sol
  unless s matches .thmInfo _ do throwError "OMA guard: {s.name} is not a theorem"
  let us := s.levelParams.map Level.param
  let t ← omaFind env tgt
  omaImported env t
  -- the statement: the target's type (`@X`) or the target itself (a Prop constant), over the target's universes
  let S := if isType then t.type else mkConst t.name (t.levelParams.map Level.param)
  unless t.levelParams.length == s.levelParams.length do
    throwError "OMA guard: {s.name} has universe parameters {s.levelParams}, the statement {t.levelParams}"
  -- what goes around the statement, built (and the value's answer checked) once
  let wrap : Expr → Expr ← match kind, rest with
    | "proof", [] => pure id
    | "disproof", [] => pure mkNot
    | "value", [ph] => do
        let p ← omaFind env ph
        omaImported env p
        let a ← omaFind env `OMA.answer
        unless p.levelParams.isEmpty && a.levelParams.isEmpty do
          throwError "OMA guard: universe polymorphic value"
        -- `def _ : <placeholder's type> := OMA.answer`, checked by the kernel like the rest
        let dv : DefinitionVal :=
          { name := Name.mkNum `_oma_guard 1, levelParams := [], type := p.type, value := mkConst a.name,
            hints := .opaque, safety := .safe }
        let r := omaKernelCheck env (.defnDecl dv)
        if omaBudget r then throwError "OMA guard: the kernel ran out of budget checking OMA.answer's type"
        if r.isSome then throwError "OMA guard: OMA.answer must have the placeholder's type {p.type}"
        let lvl ← liftTermElabM <| Meta.getLevel p.type
        pure fun S => mkForall `h .default (mkApp3 (mkConst ``Eq [lvl]) p.type (mkConst p.name) (mkConst a.name)) S
    | "reduction", hs => do
        let mut cs : Array Name := #[]
        for h in hs do
          let c ← omaFind env h
          unless c.levelParams.isEmpty do throwError "OMA guard: universe polymorphic hypothesis {c.name}"
          cs := cs.push c.name
        pure fun S => cs.foldr (fun c e => mkForall `h .default (mkConst c) e) S
    | _, _ => throwError "OMA guard: bad command"
  -- The statement's universe parameters must map one-to-one onto the solution's. The renaming that matches their
  -- orders of first occurrence in the two types is the likely one (Lean orders undeclared parameters its own way), so
  -- it is tried first; then, for at most 5 parameters, every other one, stopping at the first that type-checks.
  let tOrder := omaLevelOrder t.type ++ t.levelParams.filter (!(omaLevelOrder t.type).contains ·)
  let sOrder := omaLevelOrder s.type ++ s.levelParams.filter (!(omaLevelOrder s.type).contains ·)
  let firstFor := t.levelParams.map fun n => Level.param (sOrder.getD (tOrder.idxOf n) n)
  let others := if us.length ≤ 5 then (omaPerms us).filter (· != firstFor) else []
  let mut last : Option Kernel.Exception := none
  for ls in firstFor :: others do
    let expected := wrap (S.instantiateLevelParams t.levelParams ls)
    -- `theorem _ : <expected> := @<solution>.{us}`, checked and dropped
    let tv : TheoremVal :=
      { name := Name.mkNum `_oma_guard 0, levelParams := s.levelParams, type := expected, value := mkConst s.name us }
    let r := omaKernelCheck env (.thmDecl tv)
    if r.isNone then
      logInfo m!"OMA guard: ok"
      return
    if omaBudget r then
      throwError "OMA guard: the kernel ran out of budget comparing {s.name} with the catalogued statement"
    last := r
  match last with
  | some (.declTypeMismatch ..) | none =>
      throwError "OMA guard: {s.name} does not have the catalogued statement's type"
  | some _ => throwError "OMA guard: the kernel could not check {s.name} against the catalogued statement"

end

/-!
# Long domino paths via disjoint layers and bounded errors

The first hypothesis asks for rotating a cycle in each of many disjoint
layers with many choices of exit. The second concerns packings that
cannot be made almost complete while retaining the prescribed dominoes
outside a small exceptional set. It allows boundedly many violations
along a simple path. The proof combines a spiral through the layers with
an independent path trimming lemma. The two hypotheses remain as steps.
-/

namespace OMA.R_mo_509392_R2

variable {V : Type*}

/-- Cut a simple traversal just after its last mark. The retained prefix
contains every mark, so its length is at least the number of marks. -/
theorem last_mark (M : Finset V) (l : List V) (hn : l.Nodup)
    (hM : M.Nonempty) (hsub : ∀ v ∈ M, v ∈ l) :
    ∃ (a : List V) (m : V) (b : List V), l = a ++ m :: b ∧ m ∈ M ∧
      (∀ v ∈ b, v ∉ M) ∧ (a ++ [m]).Nodup ∧ M.card ≤ (a ++ [m]).length := by
  have cut : ∀ t : List V, (∃ v ∈ t, v ∈ M) →
      ∃ (a : List V) (m : V) (b : List V), t = a ++ m :: b ∧ m ∈ M ∧
        ∀ v ∈ b, v ∉ M := by
    intro t
    induction t with
    | nil => simp
    | cons x t ih =>
      intro hit
      by_cases ht : ∃ v ∈ t, v ∈ M
      · obtain ⟨a, m, b, he, hm, hb⟩ := ih ht
        exact ⟨x :: a, m, b, congrArg (List.cons x) he, hm, hb⟩
      · obtain ⟨v, hv, hm⟩ := hit
        rcases List.mem_cons.mp hv with he | hv
        · subst v
          exact ⟨[], x, t, rfl, hm, fun w hw hw' => ht ⟨w, hw, hw'⟩⟩
        · exact (ht ⟨v, hv, hm⟩).elim
  obtain ⟨x, hx⟩ := hM
  obtain ⟨a, m, b, he, hm, hb⟩ := cut l ⟨x, hsub x hx, hx⟩
  have he' : l = (a ++ [m]) ++ b := by
    rw [List.append_assoc]
    exact he
  rw [he'] at hn hsub
  have ha := hn.of_append_left
  refine ⟨a, m, b, he, hm, hb, ha, ?_⟩
  have hfin : M ⊆ (⟨(a ++ [m] : List V), ha⟩ : Finset V) := by
    intro v hv
    change v ∈ a ++ [m]
    exact (List.mem_append.mp (hsub v hv)).resolve_right (fun h => hb v h hv)
  exact Finset.card_le_card hfin

/-- Traverse a cycle from the specified arrival point and leave at the
last mark. The connector's internal vertices lie off the cycle. The list
`p` records exactly the departures, including the departure from the mark. -/
theorem spiral_step (R : V → V → Prop) (C D L : Set V) (hC : C ⊆ L)
    (x : V) (tour : ∃ t : List V, (x :: t).IsChain R ∧ (x :: t).Nodup ∧
      ∀ v, v ∈ x :: t ↔ v ∈ C)
    (M : Finset V) (hM : M.Nonempty) (hsub : ∀ m ∈ M, m ∈ C)
    (link : ∀ m ∈ M, ∃ (b : List V) (y : V), y ∈ D ∧
      (m :: (b ++ [y])).IsChain R ∧ b.Nodup ∧ ∀ v ∈ b, v ∈ L ∧ v ∉ C) :
    ∃ (p : List V) (y : V), y ∈ D ∧ p.head? = some x ∧
      (p ++ [y]).IsChain R ∧ p.Nodup ∧ M.card ≤ p.length ∧ ∀ v ∈ p, v ∈ L := by
  obtain ⟨t, ht, hn, hmem⟩ := tour
  obtain ⟨a, m, q, he, hm, _, ha, hlen⟩ :=
    last_mark M (x :: t) hn hM (fun v hv => (hmem v).mpr (hsub v hv))
  obtain ⟨b, y, hy, hlink, hb, hgap⟩ := link m hm
  have hcycle : ∀ v ∈ a ++ [m], v ∈ C := by
    intro v hv
    apply (hmem v).mp
    have he' : x :: t = (a ++ [m]) ++ q := by
      rw [List.append_assoc]
      exact he
    rw [he']
    exact List.mem_append.mpr (.inl hv)
  refine ⟨(a ++ [m]) ++ b, y, hy, ?_, ?_, ha.append hb ?_, ?_, ?_⟩
  · calc
      _ = (a ++ m :: q).head? := by cases a <;> rfl
      _ = some x := (congrArg List.head? he).symm
  · rw [he] at ht
    rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append]
    exact List.isChain_split.mpr ⟨(List.isChain_split.mp ht).1, hlink⟩
  · intro v hv hv'
    exact (hgap v hv').2 (hcycle v hv)
  · rw [List.length_append]
    exact hlen.trans (Nat.le_add_right _ _)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hC (hcycle v hv)
    · exact (hgap v hv).1

/-- Spiral through disjoint layers from cycle zero to cycle `h`. A layer
contains its cycle and the interiors of its outgoing connectors. Each
rotation lists the cycle once, omitting the return to the starting vertex.
The final cycle is untouched before arrival, so the path can be extended
there. The edge count includes at least one connector edge per transition. -/
theorem spiral (R : V → V → Prop) (C layer : ℕ → Set V) (h k : ℕ) (hk : 0 < k)
    (hC : ∀ i ≤ h, C i ⊆ layer i)
    (sep : ∀ i j, i < j → j ≤ h → Disjoint (layer i) (layer j))
    (rotate : ∀ i < h, ∀ x ∈ C i, ∃ t : List V, (x :: t).IsChain R ∧
      (x :: t).Nodup ∧ ∀ v, v ∈ x :: t ↔ v ∈ C i)
    (marks : ∀ i < h, ∃ M : Finset V, k ≤ M.card ∧ (∀ m ∈ M, m ∈ C i) ∧
      ∀ m ∈ M, ∃ (b : List V) (y : V), y ∈ C (i+1) ∧
        (m :: (b ++ [y])).IsChain R ∧ b.Nodup ∧ ∀ v ∈ b, v ∈ layer i ∧ v ∉ C i)
    (start : V) (hs : start ∈ C 0) :
    ∃ (p : List V) (y : V), y ∈ C h ∧ (p ++ [y]).head? = some start ∧
      (p ++ [y]).IsChain R ∧ (p ++ [y]).Nodup ∧ h * k ≤ p.length ∧
      ∀ v ∈ p, ∃ j < h, v ∈ layer j := by
  have build : ∀ i ≤ h, ∃ (p : List V) (x : V), x ∈ C i ∧
      (p ++ [x]).head? = some start ∧ (p ++ [x]).IsChain R ∧ p.Nodup ∧
      i * k ≤ p.length ∧ ∀ v ∈ p, ∃ j < i, v ∈ layer j := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨[], start, hs, rfl, List.isChain_singleton _, List.nodup_nil,
        by simp, by simp⟩
    | succ i ih =>
      intro hi
      have hil : i < h := hi
      obtain ⟨p, x, hx, hp, hpc, hpn, hpl, hpm⟩ := ih hil.le
      obtain ⟨M, hsize, hsub, link⟩ := marks i hil
      obtain ⟨t, y, hy, ht, htc, htn, htl, htm⟩ :=
        spiral_step R (C i) (C (i+1)) (layer i) (hC i hil.le) x (rotate i hil x hx)
          M (Finset.card_pos.mp (hk.trans_le hsize)) hsub link
      have hd : List.Disjoint p t := by
        intro v hv hv'
        obtain ⟨j, hj, hvj⟩ := hpm v hv
        exact Set.disjoint_left.mp (sep j i hj hil.le) hvj (htm v hv')
      refine ⟨p ++ t, y, hy, ?_, ?_, hpn.append htn hd, ?_, ?_⟩
      · rw [List.append_assoc]
        cases p with
        | nil =>
          cases t with
          | nil => cases ht
          | cons => exact ht.trans hp
        | cons => exact hp
      · rw [List.append_assoc]
        cases t with
        | nil => cases ht
        | cons v t =>
          have hv : v = x := Option.some.inj ht
          subst v
          exact List.isChain_split.mpr ⟨hpc, htc⟩
      · rw [Nat.succ_mul, List.length_append]
        exact Nat.add_le_add hpl (hsize.trans htl)
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨j, hj, hvj⟩ := hpm v hv
          exact ⟨j, Nat.lt_succ_of_lt hj, hvj⟩
        · exact ⟨i, Nat.lt_succ_self i, htm v hv⟩
  obtain ⟨p, y, hy, hp, hpc, hpn, hpl, hpm⟩ := build h le_rfl
  refine ⟨p, y, hy, hp, hpc, hpn.append (List.nodup_singleton y) ?_, hpl, hpm⟩
  intro v hv hv'
  obtain ⟨j, hj, hvj⟩ := hpm v hv
  have hvy : v = y := List.mem_singleton.mp hv'
  subst v
  exact Set.disjoint_left.mp (sep j h hj le_rfl) hvj (hC h le_rfl hy)

end OMA.R_mo_509392_R2

namespace OMA.R_mo_509392_R2
open OMA.S_mo_509392

/-- Any directed chain from black to white in the checkerboard orientation
includes every incident matched edge. -/
theorem directed_respects {n : ℕ} {mate : Cell → Cell} {R : Cell → Cell → Prop}
    {black : Cell → Prop}
    (hr : ∀ x y, R x y → adjacent x y ∧
      (black x → mate x = y) ∧ (¬black y → mate y = x))
    {s z : Cell} (hs : black s) (hz : ¬black z)
    (l : List Cell) (hboard : ∀ v ∈ l, onBoard n v)
    (hfirst : l.head? = some s) (hlast : l.getLast? = some z)
    (hc : l.IsChain R) (hn : l.Nodup) : respectingPath n mate l := by
  refine ⟨hboard,hn,hc.imp (fun {x y} h => (hr x y h).1),?_⟩
  intro v hv _
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
  by_cases h : black v
  · cases b with
    | nil =>
      have e : v = z := by simpa using hlast
      exact (hz (e ▸ h)).elim
    | cons w t =>
      have hrw : R v w := (List.isChain_cons_cons.mp hc.right_of_append).1
      left
      rw [(hr v w hrw).2.1 h]
      exact ⟨a,t,by simp⟩
  · by_cases ha : a = []
    · subst a
      have e : v = s := Option.some.inj hfirst
      exact (h (e.symm ▸ hs)).elim
    let w := a.getLast ha
    have hw : R w v := hc.rel_getLast_head_of_append ha (by simp)
    right
    rw [(hr w v hw).2.2 h]
    refine ⟨a.dropLast,b,?_⟩
    have eq : a.dropLast ++ [w] = a := List.dropLast_append_getLast ha
    calc
      _ = (a.dropLast ++ [w]) ++ v :: b := by simp
      _ = _ := by rw [eq]

end OMA.R_mo_509392_R2

namespace OMA.R_mo_509392_R2

open OMA.S_mo_509392

/-- Sparse defects. A family of directed cycles, with many possible connecting arcs
between consecutive layers, may be chosen to avoid a prescribed small forbidden set. -/
def H1 : Prop := ∀ (n : ℕ), 1000 ≤ n → ∀ m : Cell → Cell, packing n m →
  100 * ((Finset.range n ×ˢ Finset.range n).filter fun x => m x = x).card ≤ n →
  ∀ E : Finset Cell, 500 * E.card ≤ n →
  ∃ (h k : ℕ) (R : Cell → Cell → Prop) (black : Cell → Prop) (C L : ℕ → Set Cell) (s : Cell),
    n ≤ 200 * h ∧ n ≤ 400 * k ∧ s ∈ C 0 ∧ black s ∧
    (∀ x y, R x y → adjacent x y ∧ (black x → m x = y) ∧ (¬black y → m y = x)) ∧
    (∀ i ≤ h, C i ⊆ L i) ∧
    (∀ i ≤ h, ∀ v ∈ L i, onBoard n v ∧ v ∉ E) ∧
    (∀ i j, i < j → j ≤ h → Disjoint (L i) (L j)) ∧
    (∀ i < h, ∀ x ∈ C i, ∃ t : List Cell, (x :: t).IsChain R ∧
      (x :: t).Nodup ∧ ∀ v, v ∈ x :: t ↔ v ∈ C i) ∧
    (∀ i < h, ∃ M : Finset Cell, k ≤ M.card ∧ (∀ x ∈ M, x ∈ C i) ∧
      ∀ x ∈ M, ∃ (b : List Cell) (y : Cell), y ∈ C (i+1) ∧
        (x :: (b ++ [y])).IsChain R ∧ b.Nodup ∧ ∀ v ∈ b, v ∈ L i ∧ v ∉ C i) ∧
    (∀ y ∈ C h, black y → ∃ w ∈ C h, R y w ∧ ¬black w)

/-- The remaining case is far from every packing with few holes. The path may
violate the domino condition on a bounded number of cells. -/
def H2 : Prop := ∃ A B N : ℕ, 0 < A ∧ ∀ n ≥ N, ∀ m : Cell → Cell, packing n m →
  (∀ f : Cell → Cell, packing n f →
    100 * ((Finset.range n ×ˢ Finset.range n).filter fun x => f x = x).card ≤ n →
    ∀ E : Finset Cell, 500 * E.card ≤ n →
      ∃ v, onBoard n v ∧ v ∉ E ∧ m v ≠ v ∧ f v ≠ m v) →
  ∃ (l : List Cell) (E : Finset Cell), n^2 ≤ A * l.length ∧ E.card ≤ B ∧
    (∀ v ∈ l, onBoard n v) ∧ l.Nodup ∧ l.IsChain adjacent ∧
    ∀ v ∈ l, v ∉ E → m v ≠ v → usesEdge v (m v) l

theorem nearby (layers : H1) {n : ℕ} (hn : 1000 ≤ n)
    (f : Cell → Cell) (hf : packing n f)
    (hholes : 100 * ((Finset.range n ×ˢ Finset.range n).filter fun x => f x = x).card ≤ n)
    (E : Finset Cell) (hsize : 500 * E.card ≤ n) (m : Cell → Cell)
    (hag : ∀ v, onBoard n v → v ∉ E → m v ≠ v → f v = m v) :
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 80000 * l.length := by
  obtain ⟨h,k,R,black,C,L,s,hh,hk,hs,hb,hr,hi,hl,hd,ht,hM,hend⟩ :=
    layers n hn f hf hholes E hsize
  obtain ⟨p,y,hy,hfirst,hc,hnd,hp,hprev⟩ :=
    spiral R C L h k (by omega) hi hd ht hM s hs
  have earlier (v : Cell) (hv : v ∈ p) : onBoard n v ∧ v ∉ E := by
    obtain ⟨i,hlt,hm⟩ := hprev v hv
    exact hl i hlt.le v hm
  have final (v : Cell) (hv : v ∈ C h) : onBoard n v ∧ v ∉ E :=
    hl h le_rfl v (hi h le_rfl hv)
  have board : ∀ v ∈ p ++ [y], onBoard n v := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact (earlier v hv).1
    · have e := List.mem_singleton.mp hv
      subst v
      exact (final y hy).1
  have score : n^2 ≤ 80000 * p.length := by
    rw [pow_two]
    refine (Nat.mul_le_mul hh hk).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_left 80000 hp
  have safe (l : List Cell) (hl' : respectingPath n f l) (hel : ∀ v ∈ l, v ∉ E)
      (hlen : p.length ≤ l.length) : respectingPath n m l ∧ n^2 ≤ 80000 * l.length := by
    refine ⟨⟨hl'.1,hl'.2.1,hl'.2.2.1,?_⟩,score.trans (Nat.mul_le_mul_left _ hlen)⟩
    intro v hv hne
    have he := hag v (hl'.1 v hv) (hel v hv) hne
    rw [← he]
    exact hl'.2.2.2 v hv (by rwa [he])
  have clean : ∀ v ∈ p ++ [y], v ∉ E := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact (earlier v hv).2
    · have e := List.mem_singleton.mp hv
      subst v
      exact (final y hy).2
  by_cases hby : black y
  · obtain ⟨w,hw,hyw,hwhite⟩ := hend y hy hby
    have fresh : w ∉ p ++ [y] := by
      intro hmem
      rcases List.mem_append.mp hmem with hmem|hmem
      · obtain ⟨i,hlt,hm⟩ := hprev w hmem
        exact Set.disjoint_left.mp (hd i h hlt le_rfl) hm (hi h le_rfl hw)
      · exact hwhite ((List.mem_singleton.mp hmem).symm ▸ hby)
    refine ⟨(p ++ [y]) ++ [w],safe _ ?_ ?_ (by simp)⟩
    · apply directed_respects hr hb hwhite
      · intro v hv
        rcases List.mem_append.mp hv with hv|hv
        · exact board v hv
        · exact List.mem_singleton.mp hv ▸ (final w hw).1
      · cases p <;> exact hfirst
      · simp
      · rw [List.append_assoc]
        exact List.isChain_split.mpr ⟨hc,List.isChain_pair.mpr hyw⟩
      · apply hnd.append (List.nodup_singleton w)
        intro v hv hvw
        exact fresh ((List.mem_singleton.mp hvw) ▸ hv)
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact clean v hv
      · exact List.mem_singleton.mp hv ▸ (final w hw).2
  · exact ⟨p ++ [y],safe _ (directed_respects hr hb hby _ board hfirst (by simp) hc hnd)
      clean (by simp)⟩

end OMA.R_mo_509392_R2

namespace OMA.R_mo_509392_R2
open OMA.S_mo_509392

/-- An infix avoiding the cut cell lies on just one side of the cut. -/
theorem trim_infix {a b w : List Cell} {z : Cell}
    (hz : z ∉ w) (h : w <:+: (a ++ z :: b)) : w <:+: a ∨ w <:+: b := by
  rcases List.infix_append_iff_ne_nil.mp h with h | h | ⟨u,t,_,ht,rfl,_,hp⟩
  · exact Or.inl h
  · rcases List.infix_cons_iff.mp h with hp | h
    · rcases List.prefix_cons_iff.mp hp with rfl | ⟨s,rfl,_⟩
      · exact Or.inr List.nil_infix
      · exact (hz List.mem_cons_self).elim
    · exact Or.inr h
  · obtain ⟨s,rfl,_⟩ := (List.prefix_cons_iff.mp hp).resolve_left ht
    exact (hz (List.mem_append.mpr (Or.inr List.mem_cons_self))).elim

/-- A used domino cannot touch a cell whose required domino edge is missing. -/
theorem trim_edge {n : ℕ} {mate : Cell → Cell} (hm : packing n mate)
    {a b : List Cell} {z v : Cell} (hv : onBoard n v)
    (hz : ¬ usesEdge z (mate z) (a ++ z :: b))
    (he : usesEdge v (mate v) (a ++ z :: b)) :
    usesEdge v (mate v) a ∨ usesEdge v (mate v) b := by
  have h₁ : z ≠ v := by
    intro e
    subst z
    exact hz he
  have h₂ : z ≠ mate v := by
    intro e
    subst z
    apply hz
    rw [(hm v hv).2.1]
    exact Or.symm he
  rcases he with h | h
  · rcases trim_infix (by simp [h₁,h₂]) h with ha | hb
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hb)
  · rcases trim_infix (by simp [h₁,h₂]) h with ha | hb
    · exact Or.inl (Or.inr ha)
    · exact Or.inr (Or.inr hb)

theorem trim_mem {v w : Cell} {l : List Cell} (h : usesEdge v w l) : v ∈ l := by
  rcases h with h | h <;> exact h.subset (by simp)

/-- Split at a missing domino edge and keep the longer of the two repaired paths.
Each cut uses one exception, and the two sides share no cells. -/
theorem trim {n : ℕ} {mate : Cell → Cell} (hm : packing n mate) (l : List Cell)
    (hb : ∀ v ∈ l, onBoard n v) (hn : l.Nodup) (hc : l.IsChain adjacent)
    (E : Finset Cell)
    (he : ∀ v ∈ l, v ∉ E → mate v ≠ v → usesEdge v (mate v) l) :
    ∃ p : List Cell, respectingPath n mate p ∧
      l.length + 1 ≤ (E.card + 1) * (p.length + 1) := by
  classical
  have wf : WellFounded (fun a b : List Cell => a.length < b.length) :=
    (measure (fun a : List Cell => a.length)).wf
  revert hb hn hc E he
  induction l using wf.induction with
  | h l ih =>
    intro hb hn hc E he
    by_cases good : ∀ v ∈ l, mate v ≠ v → usesEdge v (mate v) l
    · refine ⟨l,⟨hb,hn,hc,good⟩,?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_left _ _
    obtain ⟨z,hz⟩ := Classical.not_forall.mp good
    obtain ⟨hz,hbad⟩ := Classical.not_imp.mp hz
    obtain ⟨hmz,hbad⟩ := Classical.not_imp.mp hbad
    have hzE : z ∈ E := by
      by_contra h
      exact hbad (he z hz h hmz)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hz
    obtain ⟨hna,hnzb,hd⟩ := List.nodup_append.mp hn
    obtain ⟨hzb,hnb⟩ := List.nodup_cons.mp hnzb
    have disj (v : Cell) (ha : v ∈ a) (hb' : v ∈ b) : False :=
      hd v ha v (List.mem_cons_of_mem _ hb') rfl
    have ma (v : Cell) (h : v ∈ a) : v ∈ a ++ z :: b := List.mem_append.mpr (.inl h)
    have mb (v : Cell) (h : v ∈ b) : v ∈ a ++ z :: b :=
      List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
    let A := (E.erase z).filter fun v => v ∈ a
    let B := (E.erase z).filter fun v => v ∉ a
    have ea : ∀ v ∈ a, v ∉ A → mate v ≠ v → usesEdge v (mate v) a := by
      intro v hv ho hne
      have hvz : v ≠ z := hd v hv z List.mem_cons_self
      have ho' : v ∉ E := fun h => ho (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hvz,h⟩,hv⟩)
      exact (trim_edge hm (hb v (ma v hv)) hbad (he v (ma v hv) ho' hne)).resolve_right
        (fun h => disj v hv (trim_mem h))
    have eb : ∀ v ∈ b, v ∉ B → mate v ≠ v → usesEdge v (mate v) b := by
      intro v hv ho hne
      have hvz : v ≠ z := fun e => hzb (e ▸ hv)
      have ho' : v ∉ E := fun h => ho (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hvz,h⟩,fun h' => disj v h' hv⟩)
      exact (trim_edge hm (hb v (mb v hv)) hbad (he v (mb v hv) ho' hne)).resolve_left
        (fun h => disj v (trim_mem h) hv)
    have la : a.length < (a ++ z :: b).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have lb : b.length < (a ++ z :: b).length := by
      simp only [List.length_append, List.length_cons]
      omega
    obtain ⟨p,hp,lp⟩ := ih a la (fun v h => hb v (ma v h)) hna hc.left_of_append A ea
    obtain ⟨q,hq,lq⟩ := ih b lb (fun v h => hb v (mb v h)) hnb hc.right_of_append.tail B eb
    have split : A.card + B.card = (E.erase z).card :=
      Finset.card_filter_add_card_filter_not (s := E.erase z) (fun v => v ∈ a)
    have total : E.card + 1 = (A.card + 1) + (B.card + 1) := by
      have := Finset.card_erase_add_one hzE
      omega
    have bound (r : List Cell) (pr : p.length ≤ r.length) (qr : q.length ≤ r.length) :
        (a ++ z :: b).length + 1 ≤ (E.card + 1) * (r.length + 1) := by
      rw [total, Nat.add_mul, List.length_append, List.length_cons]
      have hp' := lp.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ pr))
      have hq' := lq.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ qr))
      simp only [Nat.succ_eq_add_one] at hp' hq'
      omega
    rcases Nat.le_total p.length q.length with h | h
    · exact ⟨q,hq,bound q h le_rfl⟩
    · exact ⟨p,hp,bound p le_rfl h⟩

end OMA.R_mo_509392_R2

namespace OMA.R_mo_509392_R2

open OMA.S_mo_509392

/-- The factor of two absorbs the additive loss at a bounded number of cuts. -/
theorem absorb {n A B m l e : ℕ}
    (hn : A * (B+1) < n) (he : e ≤ B)
    (hs : n^2 ≤ A * l) (h : l+1 ≤ (e+1) * (m+1)) :
    n^2 ≤ 2 * (A * (B+1)) * m := by
  have h₁ : n^2 ≤ A * (B+1) * (m+1) := by
    rw [Nat.mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
      (h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ he)))))
  have hm : 0 < m := by
    by_contra! h0
    have hl : n ≤ n^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    rw [show m = 0 by omega, Nat.zero_add, Nat.mul_one] at h₁
    omega
  refine h₁.trans ?_
  rw [Nat.mul_comm 2, Nat.mul_assoc (A*(B+1)) 2 m]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A directed layer construction in the sparse case and a bounded-error path
in the remaining case imply the exact quadratic bound for arbitrary packings. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_509392.main := by
  intro layers far
  obtain ⟨A,B,N,_,hfar⟩ := far
  refine ⟨80000 + 2 * (A * (B+1)),by omega,max 1000 (max N (A*(B+1)+1)),?_⟩
  intro n hn m hm
  by_cases close : ∃ f : Cell → Cell, packing n f ∧
      100 * ((Finset.range n ×ˢ Finset.range n).filter fun x => f x = x).card ≤ n ∧
      ∃ E : Finset Cell, 500 * E.card ≤ n ∧
        ∀ v, onBoard n v → v ∉ E → m v ≠ v → f v = m v
  · obtain ⟨f,hf,hh,E,he,hag⟩ := close
    obtain ⟨l,hl,hscore⟩ := nearby layers (by omega) f hf hh E he m hag
    exact ⟨l,hl,hscore.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have hbad : ∀ f : Cell → Cell, packing n f →
        100 * ((Finset.range n ×ˢ Finset.range n).filter fun x => f x = x).card ≤ n →
        ∀ E : Finset Cell, 500 * E.card ≤ n →
          ∃ v, onBoard n v ∧ v ∉ E ∧ m v ≠ v ∧ f v ≠ m v := by
      intro f hf hh E he
      by_contra! h
      exact close ⟨f,hf,hh,E,he,h⟩
    obtain ⟨l,E,hs,he,hb,hnd,hc,good⟩ := hfar n (by omega) m hm hbad
    obtain ⟨p,hp,hcut⟩ := trim hm l hb hnd hc E good
    have hscore := absorb (n := n) (by omega) he hs hcut
    exact ⟨p,hp,hscore.trans (Nat.mul_le_mul_right _ (by omega))⟩

end OMA.R_mo_509392_R2

#oma_guard reduction OMA.R_mo_509392_R2.main @OMA.S_mo_509392.main OMA.R_mo_509392_R2.H1 OMA.R_mo_509392_R2.H2

#print axioms OMA.R_mo_509392_R2.last_mark
#print axioms OMA.R_mo_509392_R2.spiral_step
#print axioms OMA.R_mo_509392_R2.spiral
#print axioms OMA.R_mo_509392_R2.directed_respects
#print axioms OMA.R_mo_509392_R2.nearby
#print axioms OMA.R_mo_509392_R2.trim_infix
#print axioms OMA.R_mo_509392_R2.trim_edge
#print axioms OMA.R_mo_509392_R2.trim_mem
#print axioms OMA.R_mo_509392_R2.trim
#print axioms OMA.R_mo_509392_R2.absorb
#print axioms OMA.R_mo_509392_R2.main
