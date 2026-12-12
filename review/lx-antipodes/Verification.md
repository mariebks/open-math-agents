# Lean verification of the equality classification

[The written proof](Proof.md) classifies the last distance layer for [A186144](https://oeis.org/A186144). This folder records the formal status separately.

In [LXClassification.lean](LXClassification.lean), the theorem `LX.classification` proves the exact count for every $n\ge 6$, conditional on three explicit mathematical inputs from the [Uskov et al. diameter paper, version 1](https://hexagonmath.org/pdf/2611.00039v1). No input specifies the extremal rows or their number.

* `LX.DiameterBound` gives the numerical lower bound for the directed diameter.
* `LX.FirstScan` bounds a sorting route from a backward position, gives the bound with an extra rotation, and gives the first deadline test.
* `LX.SecondScan` expresses the consequence of missing the improved deadline at a present noninitial gap. Its exceptional prefix consists of forward arrows skipping only fixed positions.

The assumptions are displayed in the final section of the Lean file. They are hypotheses of the theorem. This file does not formalize those three published inputs or the five-card enumeration. It is a research artifact, separate from the project's official proof submission process.

The source includes the original definitions of the two generators, the directed distance, diameter and count from the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/statements/oeis-a186144.lean). For the standalone check it uses targeted imports and omits the placeholder theorem. `LX.odd_classify` and `LX.even_classify` prove the possible row shapes. Reversing words gives distinct witnesses in odd degree, without a second lower-bound argument.

## Two simplifications used in the formal proof

For an exceptional minimum $g$ in even degree, write $r=q_{g+1}$. For every $2\le j\le g$ the preimage of $j-1$ under $q_g$ lies earlier than $j$ and supplies a crossing with $r(j)$. For each nonfixed $1\le j\le g$ the preimage of $j$ under $q_g$ lies earlier and supplies another crossing. The earlier indices differ when both contributions occur. Thus
$$
S_{g+1}+f_g\ge 2g-1.
$$
Since $S_{g+1}\le S_g+1$ and $S_g\le g-2$, this forces $f_g=g$. The proof avoids contracting and renumbering the chain.

For an odd critical table, count double descents $q(q(i))<q(i)<i$. Their number is $2H+f-n$ because a forward arrow must end in a backward arrow. In the possible triple case a nonempty suffix would have neither fixed points nor forward unit arrows. Its last forward arrow must enclose two consecutive backward unit arrows, contradicting the distinctness of the representative gaps. The seven-card case is handled separately. With no double descents the noncrossing table is an involution.

## Reproducibility

[The cloud verification report](classification-cloud.json) records the single input's SHA-256, 157 audited declarations including definitions, Lean 4.33.1, the exact Mathlib commit, strict implicit settings, and kernel replay timing. Axiom reports were checked against the allowlist of `propext`, `Classical.choice` and `Quot.sound`. This is a local research record of a remote check. There is no upstream verdict on this artifact.
