import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold

namespace OMA.S_mo_512085

open Turing Turing.TM2

section

variable {K Λ σ : Type} {Γ : K → Type}

/-- A single TM2 step executes a whole statement, up to its next jump or halt. -/
private def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

private theorem stack_growth [DecidableEq K] (k : K) (q : Stmt Γ Λ σ)
    (v : σ) (S : ∀ j, List (Γ j)) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    rw [stepAux, pushes, Nat.add_comm (pushes q), ← Nat.add_assoc]
    refine (ih v (Function.update S j (f v :: S j))).trans (Nat.add_le_add_right ?_ _)
    by_cases e : k = j
    · subst j
      simp
    · rw [Function.update_of_ne e]
      exact Nat.le_add_right _ _
  | pop j f q ih =>
    rw [stepAux, pushes]
    refine (ih (f v (S j).head?) (Function.update S j (S j).tail)).trans
      (Nat.add_le_add_right ?_ _)
    by_cases e : k = j
    · subst j
      rw [Function.update_self, List.length_tail]
      exact Nat.sub_le _ _
    · rw [Function.update_of_ne e]
  | peek j f q ih => exact ih (f v (S j).head?) S
  | load f q ih => exact ih (f v) S
  | branch f q r ihq ihr =>
    rw [stepAux, pushes]
    cases f v
    · exact (ihr v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => exact le_rfl

end

private noncomputable def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l => pushes (tm.m l)

private def outputLength (tm : FinTM2) : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) → ℕ
  | none => 0
  | some c => (c.stk tm.k₁).length

private theorem step_growth (tm : FinTM2) (z : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
    outputLength tm (flip bind tm.step z) ≤ outputLength tm z + maxPushes tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  rcases z with _ | ⟨_ | l, v, S⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · have hl : pushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun i => pushes (tm.m i)) (Finset.mem_univ l)
    exact (stack_growth tm.k₁ (tm.m l) v S).trans (Nat.add_le_add_left hl _)

private theorem output_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀))
    (t : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm s (some t) m) :
    t.length ≤ s.length + maxPushes tm * m := by
  change StateTransition.EvalsToInTime tm.step (initList tm s) (some (haltList tm t)) m at h
  have grow (n : ℕ) :
      outputLength tm ((flip bind tm.step)^[n] (some (initList tm s))) ≤
        s.length + maxPushes tm * n := by
    induction n with
    | zero =>
      have init_le (k : tm.K) : (TM2.Cfg.stk (initList tm s) k).length ≤ s.length := by
        by_cases e : k = tm.k₀
        · subst k
          simp [initList]
        · simp [initList, e]
      simpa only [Function.iterate_zero_apply, outputLength, Nat.mul_zero, Nat.add_zero] using
        init_le tm.k₁
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc]
      exact (step_growth tm _).trans (Nat.add_le_add_right ih _)
  have hg := grow h.steps
  rw [h.evals_in_steps] at hg
  have final_len : outputLength tm (some (haltList tm t)) = t.length := by
    simp [outputLength, haltList]
  exact (final_len.ge.trans hg).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- Any polynomial-time TM2 computation has polynomially bounded encoded output.
The linear term allows the input and output stacks to coincide. -/
theorem encoded_output_bound {α β A B : Type} {ea : α → List A} {eb : β → List B}
    {f : α → β} (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    ∃ p : Polynomial ℕ, ∀ a : α, (eb (f a)).length ≤ p.eval (ea a).length := by
  obtain ⟨c⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (maxPushes c.tm) * c.time, fun a => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C_mul]
  simpa only [List.length_map] using output_length_le c.tm _ _ _ (c.outputsFun a)

end OMA.S_mo_512085

#print axioms OMA.S_mo_512085.encoded_output_bound
