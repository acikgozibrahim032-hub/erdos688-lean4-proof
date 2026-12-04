import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Exact Small-`n` Values of `epsilonFunction` for Erdős Problem #688 (`2 ≤ n ≤ 10`)

Formalizes the exact small-`n` values from `notes/erdos688_analysis.md` (Section 6.1) with
0 `sorry`, 0 `native_decide`, and strictly standard axioms:

- **Uncoverable cases (`epsilonFunction n = 0`):**
  `n = 2`, `n = 4`, `n = 6`, and `n = 10` cannot be covered even using all primes `p ≤ n`,
  so `{ε : ℝ | Erdos688Prop n ε} = ∅` and `epsilonFunction n = 0`.
- **Exact coverable cases (`epsilonFunction n = Real.log 2 / Real.log n`):**
  For `n ∈ {3, 5, 7, 8, 9}`, `{1, ..., n}` is coverable using all primes `2 ≤ p ≤ n` but not
  using only odd primes `3 ≤ p ≤ n`, giving `epsilonFunction n = Real.log 2 / Real.log n`.
-/

namespace Erdos688.SmallN

open Real

/-- Exact copy of `Erdos688.Erdos688Prop` from `FormalConjectures/ErdosProblems/688.lean`. -/
def Erdos688Prop (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (a : ℕ → ℕ), ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∃ (p : ℕ), p.Prime ∧ (n : ℝ) ^ ε < p ∧ p ≤ n ∧
      a p ≡ m [MOD p]

/-- Exact copy of `Erdos688.epsilonFunction` from `FormalConjectures/ErdosProblems/688.lean`. -/
noncomputable def epsilonFunction (n : ℕ) : ℝ := sSup {ε : ℝ | Erdos688Prop n ε}

private lemma erdos688Prop_anti {n : ℕ} (hn : 1 ≤ n) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : Erdos688Prop n ε₂) : Erdos688Prop n ε₁ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m hm1 hmn => ?_⟩
  obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hmn
  have hpow : (n : ℝ) ^ ε₁ ≤ (n : ℝ) ^ ε₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hε
  exact ⟨p, hp, lt_of_le_of_lt hpow hlt, hpn, hmod⟩

private lemma erdos688Prop_lt_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (h : Erdos688Prop n ε) : ε < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨a, ha⟩ := h
  obtain ⟨p, _, hlt, hpn, _⟩ := ha 1 le_rfl (by omega)
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hge
  have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  linarith

private lemma bddAbove_erdos688Prop {n : ℕ} (hn : 2 ≤ n) : BddAbove {ε : ℝ | Erdos688Prop n ε} :=
  ⟨1, fun _ hε => le_of_lt (erdos688Prop_lt_one hn hε)⟩

private lemma rpow_log_two_div_log {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (Real.log 2 / Real.log (n : ℝ)) = 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.rpow_def_of_pos hn_pos]
  have hmul : Real.log (n : ℝ) * (Real.log 2 / Real.log (n : ℝ)) = Real.log 2 :=
    mul_div_cancel₀ _ (ne_of_gt hlog_pos)
  rw [hmul, Real.exp_log (by norm_num)]

private lemma rpow_lt_two_of_lt_log_ratio {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε < Real.log 2 / Real.log (n : ℝ)) : (n : ℝ) ^ ε < 2 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  calc (n : ℝ) ^ ε < (n : ℝ) ^ (Real.log 2 / Real.log (n : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hn1 hε
    _ = 2 := rpow_log_two_div_log hn

private lemma epsilonFunction_eq_zero_of_not_exists {n : ℕ}
    (h : ∀ ε : ℝ, ¬ Erdos688Prop n ε) : epsilonFunction n = 0 := by
  have hempty : {ε : ℝ | Erdos688Prop n ε} = ∅ := by
    ext ε
    simp [h ε]
  rw [epsilonFunction, hempty, Real.sSup_empty]

private lemma epsilonFunction_eq_log_two_div_log {n : ℕ} (hn : 2 ≤ n)
    (hlo : ∀ ε : ℝ, ε < Real.log 2 / Real.log (n : ℝ) → Erdos688Prop n ε)
    (hhi : ¬ Erdos688Prop n (Real.log 2 / Real.log (n : ℝ))) :
    epsilonFunction n = Real.log 2 / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_nonneg : 0 ≤ Real.log 2 / Real.log (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlog_pos)
  apply le_antisymm
  · refine Real.sSup_le (fun ε hε => ?_) hc_nonneg
    by_contra hgt
    push Not at hgt
    exact hhi (erdos688Prop_anti (by omega) (le_of_lt hgt) hε)
  · by_contra hlt
    push Not at hlt
    set ε₀ := (epsilonFunction n + Real.log 2 / Real.log (n : ℝ)) / 2
    have hε₀_lt : ε₀ < Real.log 2 / Real.log (n : ℝ) := by dsimp only [ε₀]; linarith
    have hε₀_gt : epsilonFunction n < ε₀ := by dsimp only [ε₀]; linarith
    have hle : ε₀ ≤ epsilonFunction n :=
      le_csSup (bddAbove_erdos688Prop hn) (hlo ε₀ hε₀_lt)
    linarith

/-! ## 1. Uncoverable Small Cases: `n ∈ {2, 4, 6, 10}` -/

/-- `n = 2`: No residue choice for `p = 2` covers both `1` and `2`. -/
theorem not_erdos688Prop_two (ε : ℝ) : ¬ Erdos688Prop 2 ε := by
  rintro ⟨a, ha⟩
  obtain ⟨p₁, hp₁, _, hp₁2, hm₁⟩ := ha 1 (by omega) (by omega)
  obtain ⟨p₂, hp₂, _, hp₂2, hm₂⟩ := ha 2 (by omega) (by omega)
  have h1 : p₁ = 2 := by have := hp₁.two_le; omega
  have h2 : p₂ = 2 := by have := hp₂.two_le; omega
  subst h1; subst h2
  have hmod : 1 ≡ 2 [MOD 2] := hm₁.symm.trans hm₂
  rw [Nat.ModEq] at hmod
  omega

theorem epsilonFunction_two : epsilonFunction 2 = 0 :=
  epsilonFunction_eq_zero_of_not_exists not_erdos688Prop_two

/-- Finite exhaustive checker: returns `true` iff no residue assignment for `ps` covers `{1, ..., n}`. -/
private def coveredBy (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p, r) :: rest => (m % p == r) || coveredBy m rest

private def allCovered (n : ℕ) (assign : List (ℕ × ℕ)) : Bool :=
  (List.range n).all (fun i => coveredBy (i + 1) assign)

private def noCover (n : ℕ) (ps : List ℕ) (assign : List (ℕ × ℕ)) : Bool :=
  match ps with
  | [] => !allCovered n assign
  | p :: rest => (List.range p).all (fun r => noCover n rest ((p, r) :: assign))

private lemma coveredBy_sound {m : ℕ} {assign : List (ℕ × ℕ)} (h : coveredBy m assign = false) :
    ∀ pr ∈ assign, m % pr.1 ≠ pr.2 := by
  induction assign with
  | nil => intro _ hmem; cases hmem
  | cons hd tl ih =>
    simp only [coveredBy, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    intro pr hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact h.1
    · exact ih h.2 pr htl

private lemma allCovered_false_of_covered {n : ℕ} {assign : List (ℕ × ℕ)}
    (hcov : ∀ m, 1 ≤ m → m ≤ n → ∃ pr ∈ assign, m % pr.1 = pr.2) :
    allCovered n assign = true := by
  unfold allCovered
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨pr, hmem, hmod⟩ := hcov (i + 1) (by omega) (by omega)
  by_contra hfalse
  have hf : coveredBy (i + 1) assign = false := Bool.eq_false_iff.mpr hfalse
  exact coveredBy_sound hf pr hmem hmod

private lemma noCover_sound {n : ℕ} :
    ∀ (ps : List ℕ) (assign : List (ℕ × ℕ)),
      noCover n ps assign = true →
      ∀ (a : ℕ → ℕ),
        (∀ pr ∈ assign, pr.2 = a pr.1 % pr.1) →
        (∀ p ∈ ps, 0 < p) →
        ¬ (∀ m, 1 ≤ m → m ≤ n →
            (∃ pr ∈ assign, m % pr.1 = pr.2) ∨ (∃ p ∈ ps, a p ≡ m [MOD p])) := by
  intro ps
  induction ps with
  | nil =>
    intro assign hnc a _ _ hcov
    simp only [noCover, Bool.not_eq_true'] at hnc
    have ht : allCovered n assign = true := allCovered_false_of_covered fun m hm1 hmn => by
      rcases hcov m hm1 hmn with h1 | ⟨p, hp, _⟩
      · exact h1
      · cases hp
    rw [ht] at hnc
    cases hnc
  | cons p rest ih =>
    intro assign hnc a hassign hpos hcov
    simp only [noCover, List.all_eq_true, List.mem_range] at hnc
    have hp_pos : 0 < p := hpos p (List.mem_cons_self ..)
    have hr_lt : a p % p < p := Nat.mod_lt (a p) hp_pos
    have hnc' := hnc (a p % p) hr_lt
    refine ih ((p, a p % p) :: assign) hnc' a ?_ (fun q hq => hpos q (List.mem_cons_of_mem p hq)) ?_
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | htl
      · rfl
      · exact hassign pr htl
    · intro m hm1 hmn
      rcases hcov m hm1 hmn with ⟨pr, hpr, hmod⟩ | ⟨q, hq, hmod⟩
      · exact Or.inl ⟨pr, List.mem_cons_of_mem _ hpr, hmod⟩
      · rcases List.mem_cons.mp hq with rfl | htl
        · exact Or.inl ⟨(q, a q % q), List.mem_cons_self .., hmod.symm⟩
        · exact Or.inr ⟨q, htl, hmod⟩

private theorem noCover_4_ok : noCover 4 [2, 3] [] = true := by decide +kernel
private theorem noCover_6_ok : noCover 6 [2, 3, 5] [] = true := by decide +kernel
private theorem noCover_10_ok : noCover 10 [2, 3, 5, 7] [] = true := by decide +kernel

private lemma prime_le_4 {p : ℕ} (hp : p.Prime) (hle : p ≤ 4) : p ∈ ([2, 3] : List ℕ) := by
  have h2 := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma prime_le_6 {p : ℕ} (hp : p.Prime) (hle : p ≤ 6) : p ∈ ([2, 3, 5] : List ℕ) := by
  have h2 := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma prime_le_10 {p : ℕ} (hp : p.Prime) (hle : p ≤ 10) : p ∈ ([2, 3, 5, 7] : List ℕ) := by
  have h2 := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

theorem not_erdos688Prop_four (ε : ℝ) : ¬ Erdos688Prop 4 ε := by
  rintro ⟨a, ha⟩
  refine noCover_sound (n := 4) [2, 3] [] noCover_4_ok a (by simp) (by decide) ?_
  intro m hm1 hm4
  obtain ⟨p, hp, _, hp4, hmod⟩ := ha m hm1 hm4
  exact Or.inr ⟨p, prime_le_4 hp hp4, hmod⟩

theorem epsilonFunction_four : epsilonFunction 4 = 0 :=
  epsilonFunction_eq_zero_of_not_exists not_erdos688Prop_four

theorem not_erdos688Prop_six (ε : ℝ) : ¬ Erdos688Prop 6 ε := by
  rintro ⟨a, ha⟩
  refine noCover_sound (n := 6) [2, 3, 5] [] noCover_6_ok a (by simp) (by decide) ?_
  intro m hm1 hm6
  obtain ⟨p, hp, _, hp6, hmod⟩ := ha m hm1 hm6
  exact Or.inr ⟨p, prime_le_6 hp hp6, hmod⟩

theorem epsilonFunction_six : epsilonFunction 6 = 0 :=
  epsilonFunction_eq_zero_of_not_exists not_erdos688Prop_six

theorem not_erdos688Prop_ten (ε : ℝ) : ¬ Erdos688Prop 10 ε := by
  rintro ⟨a, ha⟩
  refine noCover_sound (n := 10) [2, 3, 5, 7] [] noCover_10_ok a (by simp) (by decide) ?_
  intro m hm1 hm10
  obtain ⟨p, hp, _, hp10, hmod⟩ := ha m hm1 hm10
  exact Or.inr ⟨p, prime_le_10 hp hp10, hmod⟩

theorem epsilonFunction_ten : epsilonFunction 10 = 0 :=
  epsilonFunction_eq_zero_of_not_exists not_erdos688Prop_ten

/-! ## 2. Exact Coverable Small Cases: `n ∈ {3, 5, 7, 8, 9}` -/

private theorem noCover_3_odd : noCover 3 [3] [] = true := by decide +kernel
private theorem noCover_5_odd : noCover 5 [3, 5] [] = true := by decide +kernel
private theorem noCover_7_odd : noCover 7 [3, 5, 7] [] = true := by decide +kernel
private theorem noCover_8_odd : noCover 8 [3, 5, 7] [] = true := by decide +kernel
private theorem noCover_9_odd : noCover 9 [3, 5, 7] [] = true := by decide +kernel

private lemma odd_prime_le_3 {p : ℕ} (hp : p.Prime) (hgt : 2 < p) (hle : p ≤ 3) :
    p ∈ ([3] : List ℕ) := by interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma odd_prime_le_5 {p : ℕ} (hp : p.Prime) (hgt : 2 < p) (hle : p ≤ 5) :
    p ∈ ([3, 5] : List ℕ) := by interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma odd_prime_le_9 {p : ℕ} (hp : p.Prime) (hgt : 2 < p) (hle : p ≤ 9) :
    p ∈ ([3, 5, 7] : List ℕ) := by interval_cases p <;> first | decide | (exfalso; revert hp; decide)

theorem epsilonFunction_three : epsilonFunction 3 = Real.log 2 / Real.log 3 := by
  refine epsilonFunction_eq_log_two_div_log (n := 3) (by omega) ?_ ?_
  · intro ε hε
    have hpow : (3 : ℝ) ^ ε < 2 := rpow_lt_two_of_lt_log_ratio (n := 3) (by omega) hε
    refine ⟨fun p => if p = 2 then 1 else 2, fun m hm1 hm3 => ?_⟩
    interval_cases m
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
  · rintro ⟨a, ha⟩
    refine noCover_sound (n := 3) [3] [] noCover_3_odd a (by simp) (by decide) ?_
    intro m hm1 hm3
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hm3
    rw [rpow_log_two_div_log (n := 3) (by omega)] at hlt
    have hp2 : 2 < p := by exact_mod_cast hlt
    exact Or.inr ⟨p, odd_prime_le_3 hp hp2 hpn, hmod⟩

theorem epsilonFunction_five : epsilonFunction 5 = Real.log 2 / Real.log 5 := by
  refine epsilonFunction_eq_log_two_div_log (n := 5) (by omega) ?_ ?_
  · intro ε hε
    have hpow : (5 : ℝ) ^ ε < 2 := rpow_lt_two_of_lt_log_ratio (n := 5) (by omega) hε
    refine ⟨fun p => if p = 2 then 1 else if p = 3 then 2 else 4, fun m hm1 hm5 => ?_⟩
    interval_cases m
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨5, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
  · rintro ⟨a, ha⟩
    refine noCover_sound (n := 5) [3, 5] [] noCover_5_odd a (by simp) (by decide) ?_
    intro m hm1 hm5
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hm5
    rw [rpow_log_two_div_log (n := 5) (by omega)] at hlt
    have hp2 : 2 < p := by exact_mod_cast hlt
    exact Or.inr ⟨p, odd_prime_le_5 hp hp2 hpn, hmod⟩

theorem epsilonFunction_seven : epsilonFunction 7 = Real.log 2 / Real.log 7 := by
  refine epsilonFunction_eq_log_two_div_log (n := 7) (by omega) ?_ ?_
  · intro ε hε
    have hpow : (7 : ℝ) ^ ε < 2 := rpow_lt_two_of_lt_log_ratio (n := 7) (by omega) hε
    refine ⟨fun p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else 6,
      fun m hm1 hm7 => ?_⟩
    interval_cases m
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨5, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨7, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
  · rintro ⟨a, ha⟩
    refine noCover_sound (n := 7) [3, 5, 7] [] noCover_7_odd a (by simp) (by decide) ?_
    intro m hm1 hm7
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hm7
    rw [rpow_log_two_div_log (n := 7) (by omega)] at hlt
    have hp2 : 2 < p := by exact_mod_cast hlt
    exact Or.inr ⟨p, odd_prime_le_9 hp hp2 (by omega), hmod⟩

theorem epsilonFunction_eight : epsilonFunction 8 = Real.log 2 / Real.log 8 := by
  refine epsilonFunction_eq_log_two_div_log (n := 8) (by omega) ?_ ?_
  · intro ε hε
    have hpow : (8 : ℝ) ^ ε < 2 := rpow_lt_two_of_lt_log_ratio (n := 8) (by omega) hε
    refine ⟨fun p => if p = 2 then 0 else if p = 3 then 1 else if p = 5 then 3 else 5,
      fun m hm1 hm8 => ?_⟩
    interval_cases m
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨5, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨7, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
  · rintro ⟨a, ha⟩
    refine noCover_sound (n := 8) [3, 5, 7] [] noCover_8_odd a (by simp) (by decide) ?_
    intro m hm1 hm8
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hm8
    rw [rpow_log_two_div_log (n := 8) (by omega)] at hlt
    have hp2 : 2 < p := by exact_mod_cast hlt
    exact Or.inr ⟨p, odd_prime_le_9 hp hp2 (by omega), hmod⟩

theorem epsilonFunction_nine : epsilonFunction 9 = Real.log 2 / Real.log 9 := by
  refine epsilonFunction_eq_log_two_div_log (n := 9) (by omega) ?_ ?_
  · intro ε hε
    have hpow : (9 : ℝ) ^ ε < 2 := rpow_lt_two_of_lt_log_ratio (n := 9) (by omega) hε
    refine ⟨fun p => if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else 6,
      fun m hm1 hm9 => ?_⟩
    interval_cases m
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨5, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨7, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
    · exact ⟨3, by decide, by push_cast; linarith, by omega, by decide⟩
    · exact ⟨2, by decide, by simpa using hpow, by omega, by decide⟩
  · rintro ⟨a, ha⟩
    refine noCover_sound (n := 9) [3, 5, 7] [] noCover_9_odd a (by simp) (by decide) ?_
    intro m hm1 hm9
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hm9
    rw [rpow_log_two_div_log (n := 9) (by omega)] at hlt
    have hp2 : 2 < p := by exact_mod_cast hlt
    exact Or.inr ⟨p, odd_prime_le_9 hp hp2 (by omega), hmod⟩

end Erdos688.SmallN
