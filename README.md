[![CI](https://github.com/acikgozibrahim032-hub/erdos688-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/acikgozibrahim032-hub/erdos688-lean4-proof/actions/workflows/ci.yml)

# Erdos Problem #688 — Lean 4 Formalization

Standalone, kernel-checked Lean 4 / Mathlib formalizations for **Erdos Problem #688**, matching `FormalConjectures/ErdosProblems/688.lean` verbatim (0 `sorry`, 0 `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

- `proofs/lower_bound.lean` (1947 lines): Unconditional proof of `Erdos688.erdos_688.variants.lglglg_over_lglg_is_big_o` ($\epsilon_n \gg \frac{\log\log\log n}{\log\log n}$, Erdos [Er80] p. 106) via 4-interval prime partitioning, two-stage greedy pigeonhole covering, elementary Mertens bounds, and Rankin's trick finite Euler product.
- `proofs/upper_bound.lean` (848 lines, 16 theorems): Self-contained elementary Mertens' First and Second Theorems and the unconditional upper bound `Filter.limsup epsilonFunction atTop <= Real.exp (-1)`.
- `proofs/incidence_barriers.lean` (197 lines): Unconditional Lean 4 formalization of the `K_{2,3}`-freeness theorem (`ε ≥ 1/3`) and the CRT pairwise-overlap lower bound (`⌊n / (p * q)⌋`) from `notes/erdos688_analysis.md` Section 4.4.
- `proofs/small_n.lean` (364 lines): Kernel-checked exact values of `epsilonFunction n` for `2 ≤ n ≤ 10` (`epsilonFunction n = 0` for uncoverable `n ∈ {2, 4, 6, 10}`, and `epsilonFunction n = Real.log 2 / Real.log n` for `n ∈ {3, 5, 7, 8, 9}`).
- `notes/erdos688_analysis.md` (170 lines): Analytical barrier and computational report for `erdos_688.parts.ii`.

## Reproducible Build
```bash
lake exe cache get && lake build
```
