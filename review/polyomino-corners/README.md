# A corner test for rectangular tilings by one polyomino

This is partial work on [MathOverflow 510284](https://mathoverflow.net/questions/510284). Nandakumar R asks for one connected tile with arbitrarily many distinct minimal rectangles, allowing a different tile for each requested number. The results here restrict possible tiles and board sizes. A construction for all counts is still missing.

Consider a connected tile of area \(A\) measured in cells. Write \(d\) for the larger dimension of its smallest axis-aligned box and \(e\) for the largest number of cells it has on any one of the four extreme rows or columns. Count all cells on the line even if they are separated. Allow translations, quarter turns and reflections. Use \(W\le H\) for the target dimensions.

## Two necessary inequalities

* Every tiling satisfies
  \[
  (de-A)(W+H) \ \ge\ e(d^2-A).
  \]
  In particular, **unless the tile is a filled square, it must satisfy \(A<de\)**. For example, a \(5\times 5\) staircase of nine cells running from \((0,0)\) to \((4,4)\) by alternating right and up, plus the cell \((1,2)\), has \(A=10,\ d=5,\ e=2\). It cannot tile any rectangle.
* In a tiling with \(k\) copies, suppose no copy meets two opposite board edges. This is automatic for \(W>d\). Then
  \[
  2(W+H)\le(k+4)e .
  \]
  Since \(k=WH/A\), this gives a second test using just the candidate dimensions and the tile. A spanning copy is allowed in the first inequality.

## Why the corner matters

**A tile meeting two adjoining edges must own their corner.** Put the corner at the origin. In a copy \(Q\) joining the two axes, choose a grid path from the vertical to the horizontal axis. Suppose \(Q\) misses the origin. For any cell \((x,y)\) outside \(Q\), count signed vertical steps across the line between rows \(y\) and \(y+1\) strictly to the right of column \(x\). Upward steps contribute \(+1\).

At the origin the sum is \(-1\), by telescoping. Moving horizontally to a neighboring cell outside \(Q\) leaves the count unchanged because a changed crossing would use a forbidden cell. Moving up one row changes it by a telescoping sum of indicators for the endpoints of the path on the new row to the right. Both indicators vanish. The count therefore stays \(-1\) throughout the connected tile containing the origin. But the count vanishes at and beyond either the last column or the last row of \(Q\). The origin tile would fit in a strictly smaller box in both coordinates, impossible for congruent copies. Reflect the board to handle each corner.

For the first bound, let \(s\) count the distinct copies meeting the bottom or left edge. Only their common corner tile can be counted twice, so \(W+H\le(s+1)e\). The copies lie in the bottom \(d\) rows or leftmost \(d\) columns. Count the bottom rows first, then at most \(d\) cells in each remaining row. This gives \(sA\le Wd+d(H-d)\), even for \(W<d\). Eliminate \(s\).

For the second bound, a copy contributes at most \(e\) to the perimeter unless it meets adjacent edges, in which case it contributes at most \(2e\). At most four copies receive the extra allowance, one per corner.

## Verification

The definitions in [PolyBase.lean](PolyBase.lean) are from [the project statement](https://github.com/lefttosolve2/open-math-agents/blob/d66762480549b2f755c67c22173e8b5527424bcc/statements/mo-510284.lean) by @liquidk. The research files use individual Mathlib imports. [Crossing.lean](Crossing.lean) and [Confine.lean](Confine.lean) prove the separation claim directly on grid cells. [Perimeter.lean](Perimeter.lean) proves the corner theorem and the second inequality. [Density.lean](Density.lean) proves the first one in additive form and the strict inequality under \(A<d^2\). Its hypotheses include the explicit bounds on spans and exposed cells in [Belt.lean](Belt.lean) and \(d\le H\).

The [verification record](verification.json) gives source hashes, toolchain, axiom checks and kernel replay timings in dependency order. Lean 4.33.1 checked the nine files with strict implicits, using only the standard axiom allowlist. No complete proof of the original statement is claimed. [Binary.md](Binary.md) gives a separate written argument for a family with fixed axes. That argument has no Lean verification.
