module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Erdős Problem #688 (Lower Bound) — Palomar Challenge

States Erdős's lower bound ([Er80], p. 106) matching Google DeepMind's
`FormalConjectures/ErdosProblems/688.lean`:
`(log (log (log n))) / (log (log n)) = O(epsilonFunction n)` as `n → ∞`.
-/

@[expose] public section

open Real Filter

namespace Erdos688

/--
Define $\epsilon_n$ to be maximal such that there exists some choice of congruence class $a_p$
for all primes $n^{\epsilon_n} < p \leq n$ such that every integer in $[1,n]$ satisfies at least
one of the congruences $\equiv a_p \pmod p$.
-/
def Erdos688Prop (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (a : ℕ → ℕ), ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∃ (p : ℕ), p.Prime ∧ (n : ℝ)^ε < p ∧ p ≤ n ∧
      a p ≡ m [MOD p]

noncomputable def epsilonFunction (n : ℕ) : ℝ := sSup {ε : ℝ | Erdos688Prop n ε}

/-- **Erdős [Er80], p. 106 (Erdős Problem #688 lower bound):**
`(log (log (log n))) / (log (log n)) = O(epsilonFunction n)` as `n → ∞`. -/
theorem erdos_688.variants.lglglg_over_lglg_is_big_o :
    (fun (n : ℕ) ↦ (log (log (log (n : ℝ)))) / (log (log (n : ℝ))))
      =O[atTop] epsilonFunction := by
  sorry

end Erdos688
