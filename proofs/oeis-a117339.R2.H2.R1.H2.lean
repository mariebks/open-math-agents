import OMAReductions.R_oeis_a117339_R2_H2_R1

-- Credit: @mariebks
open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

private def advance : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n+1, (a,b) => advance n (b, reduceSum (a+b))

private lemma advance_spec (n a b : ℕ) :
    advance n (a,b) = (term a b n, term a b (n+1)) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    change advance n (b,reduceSum (a+b)) = _
    rw [ih]
    have h0 := shift a b 1 n
    have h1 := shift a b 1 (n+1)
    change term b (reduceSum (a+b)) n = _ at h0
    change term b (reduceSum (a+b)) (n+1) = _ at h1
    rw [h0,h1]
    simp only [Nat.add_comm 1 n, Nat.add_comm 1 (n+1)]

private def closes (a b : ℕ) : Bool :=
  let s := advance 40 (a,b)
  advance 6 s == s

private lemma periodic_of_return (a b s d : ℕ)
    (hc : advance d (advance s (a,b)) = advance s (a,b)) :
    ∀ n ≥ s, term a b (n+d) = term a b n := by
  rw [advance_spec s,advance_spec d] at hc
  simp only [shift] at hc
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = s+j := ⟨n-s,by omega⟩
  have hj := congrArg (fun p : ℕ × ℕ => term p.1 p.2 j) hc
  change term (term a b (s+d)) (term a b (s+(d+1))) j =
    term (term a b s) (term a b (s+1)) j at hj
  rw [← Nat.add_assoc,shift,shift] at hj
  convert hj using 2
  omega

-- The rows index a-1. In row i, the column j indexes b-1, so i+j<62.
-- The period six also handles fixed pairs. The check covers all positive
-- starting pairs of sum below 64, independently of their prime factors.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem check_row (i : Fin 62) :
    (List.range (62-i.val)).all (fun j => closes (i.val+1) (j+1)) = true := by
  fin_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1.H2 := by
  intro a b ha hb _ hab
  let i : Fin 62 := ⟨a-1, by omega⟩
  have hi : i.val = a-1 := rfl
  have hj : b-1 ∈ List.range (62-i.val) := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp (check_row i) (b-1) hj
  have hi' : i.val+1 = a := by omega
  have hj' : b-1+1 = b := by omega
  rw [hi',hj'] at hc
  refine ⟨40,6,by decide,periodic_of_return a b 40 6 ?_⟩
  exact (beq_iff_eq.mp hc)
