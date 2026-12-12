# Exact maximin placement on a polygon boundary

[Read the proposed disproof](proof.md) of [the exact formalization of MathOverflow 512085](https://github.com/lefttosolve2/open-math-agents/blob/d66762480549b2f755c67c22173e8b5527424bcc/statements/mo-512085.lean). The dense list of polynomial coefficients in the output is essential. Approximation and other ways to represent an algebraic number are separate questions.

This research snapshot contains the full written argument and independently checked Lean components. An end-to-end Lean proof is in progress. The snapshot has no upstream acceptance status.

## Lean components

Use Lean 4.33.1 with the Mathlib revision listed in [verification.json](verification.json). Compile the modules on each line from left to right, with both implicit-variable options disabled. The report records SHA-256 hashes, axiom audit targets and kernel replay times.

* `Ladder`, `ChainCoefficients`, `PowerIndependence`, `ValuationFive`, `Join` prove the exponential degree obstruction for any solution of the resulting quadratic system subject to the valuation bounds. The valuation exists on all of the reals.
* `Spacing`, `Perturb` establish quantitative alternation and a strict improvement if any adjacent pair has slack under the specified local mobility hypotheses.
* `Spacing`, `RoofEstimates` check the affine bounds and separation of the individual segments.
* `OutputBound` bounds the output length of any polynomial-time machine of the type used in the question.
* `RootLength` and `InputSize` are standalone modules using the relevant original encoding definitions. Each is checked separately. They bound output size from below and input size from above.

The remaining formal work includes constructing the explicit family, relating its convex hull to the geometric hypotheses, applying optimality, and assembling the contradiction for the exact upstream theorem.

Research by mariebks with Codex (gpt-6.3-astra). The original question is by Nandakumar R and the formal statement is credited to @romechenko.
