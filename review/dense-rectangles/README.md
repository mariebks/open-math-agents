# Unequal rectangles in a crowded square

What does it cost to tile an $n$ by $n$ square with $m$ rectangles if a shape may appear only once, even up to rotation? Assume positive integer side lengths and axis-parallel edges. Positions may be real. Write $W$ for the minimum total length of the internal walls, counting each shared segment once.

This package addresses the deep regimes in [Lago Gómez, §9(2)](https://arxiv.org/html/2607.15894v1#S9). It gives asymptotic results and explicit finite inequalities. Exact finite wall minima in all deep regimes remain open here.

## Start with an example

[Download the interactive example](explore.html) and open it locally in a browser. It works offline. The initial square has side 200. Its 100 shapes come from 16 six-tile blocks, two fillers and two strips. Each block has width 24 and height 13. The two fillers measure $120\times13$ and $32\times39$. The strips have heights 1 and 160. Their combined construction has wall length

$$16\cdot98+133+71+201+360-400=1933.$$

This is an upper bound on the optimum. Change the tile count or select any block to see which six shapes it uses.

## What has been proved?

| Scope | Result | Evidence |
|---|---|---|
| Finite squares with sufficient room | The geometric minimum exists and $4ms-6n\le3W\le(4s+9)m+24n$ for $s=\lfloor\sqrt m\rfloor$ | [Finite.lean](Finite.lean) |
| Same room conditions eventually, $n=o(ms)$ | $W/(ms)\to4/3$ | [DenseLaw.lean](DenseLaw.lean) |
| Squares below the area threshold | A strictly larger lower bound, quantitative at finite size | [Penalty.lean](Penalty.lean) |
| $n/m\to c$ with $0<c<\infty$ | Exact limiting coefficient, equal to $4/3$ precisely when $c\ge1/\sqrt3$ | [Written proof](proof.md) |
| $T=(m/n)^2\to\infty$ with $T\le(1-\eta)\log m$, fixed $\eta>0$ | $W\sim\sqrt2\,e^{-1/4}m^{3/2} e^{T/2}/T^{3/2}$ | [Written proof](crowded.md) |
| Largest feasible number $M(n)$ of rectangles | $M(n)^2/n^2=\log n-\tfrac12\log\log n+\log2+2\gamma-\tfrac32+o(1)$ | [Written proof](capacity.md) |

For the first two rows the conditions are $m\ge64$, $n\ge10d+30$ and $3(n-8d)^2\ge d^2(d+1)^2$ for $d=s+2$. They hold eventually at every fixed ratio $c>1/\sqrt3$. For the third row take any integer $k\ge2$ with $2k\le s$ and $3kn^2+8s^4\le ks^4$. Every tiling then satisfies $3k^2(W+2n)\ge(4k^2+2)ms$. Here one may read $W$ as the actual cost of the tiling.

## Verification

Two strict Lean 4.33.1 checks cover 15 distinct source modules and 37 distinct axiom reports. Both included kernel replay. The three shared modules were checked in each run. The [verification report](verification.txt) gives module order, SHA-256 hashes, declaration names and timings. The raw reports are [the finite and limiting results](limit-cloud.json) and [the lower bound](penalty-cloud.json). The formulas presented only in prose have no formal verification claim.

The pinned Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. In a provisioned Lean project, check `SHA256SUMS`, use the listed dependency order and run Lean with one thread and both implicit-variable options disabled. Run `leanchecker --verbose` on each built module. The shared research workspace uses its cloud driver for this procedure.

Prepared by GitHub user mariebks with Codex assistance. Independent mathematical review and priority checks remain pending. The separate [rectangle doubling proposal](https://github.com/lefttosolve2/open-math-agents/pull/252090) concerns §9(1). This directory is research material for review.
