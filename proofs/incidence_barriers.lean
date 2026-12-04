import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Incidence & CRT Pairwise Overlap Theorems for Erdős Problem #688

Formalizes the two unconditional structural theorems from `notes/erdos688_analysis.md` (Section 4.4)
underlying the combinatorial incidence barrier at `ε = 1/3 < e⁻¹`:

1. **`k23_free_primes`**: For any `n ≥ 1`, `ε ≥ 1/3`, residue choice `a : ℕ → ℕ`, and any two
   distinct integers `m₁, m₂ ∈ {1, ..., n}`, at most **two** primes `p ∈ (n^ε, n]` can cover both
   `m₁` and `m₂` simultaneously (the bipartite prime–integer incidence graph is `K_{2,3}`-free).
2. **`crt_pairwise_overlap_ge`**: For any distinct primes `p ≠ q`, any `n : ℕ`, and any residue
   classes `a_p, a_q : ℕ`, the simultaneous overlap in `{1, ..., n}` has size at least
   `⌊n / (p * q)⌋`.
3. **`sum_pairwise_overlap_ge`**: Summing over any finite set `Q` of primes yields the
   unconditional CRT pairwise-overlap lower bound.
-/

namespace Erdos688.IncidenceBarriers

open Finset Real

/-- Product of a finite set of primes dividing `d` also divides `d`. -/
private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {d : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ d) :
    (∏ p ∈ S, p) ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hpd : p ∣ d := hdvd p (Finset.mem_insert_self p s)
    have hsd : (∏ q ∈ s, q) ∣ d :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
         (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact (Nat.coprime_primes hp hq_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

/-- **`K_{2,3}`-Freeness Theorem** (Section 4.4 of `notes/erdos688_analysis.md`):
For `n ≥ 1`, `ε ≥ 1/3`, any residue choice `a : ℕ → ℕ`, and any two distinct integers
`m₁, m₂ ∈ {1, ..., n}`, at most two primes `p` with `n^ε < p ≤ n` cover both `m₁` and `m₂`. -/
theorem k23_free_primes {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : (1 : ℝ) / 3 ≤ ε)
    (a : ℕ → ℕ) {m₁ m₂ : ℕ}
    (hm₁1 : 1 ≤ m₁) (hm₁n : m₁ ≤ n) (hm₂1 : 1 ≤ m₂) (hm₂n : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    ((Finset.Icc (1 : ℕ) n).filter (fun p : ℕ =>
      p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ) ∧ a p ≡ m₁ [MOD p] ∧ a p ≡ m₂ [MOD p])).card ≤ 2 := by
  classical
  set S := (Finset.Icc (1 : ℕ) n).filter (fun p : ℕ =>
    p.Prime ∧ (n : ℝ) ^ ε < (p : ℝ) ∧ a p ≡ m₁ [MOD p] ∧ a p ≡ m₂ [MOD p])
  by_contra hgt
  push Not at hgt
  have hcard3 : 3 ≤ S.card := hgt
  -- Set `d = |m₁ - m₂|` as a positive natural number `< n`.
  have hdiff : ∃ d : ℕ, 1 ≤ d ∧ d < n ∧ ∀ p ∈ S, p ∣ d := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨m₂ - m₁, by omega, by omega, fun p hp => ?_⟩
      have hmem := (Finset.mem_filter.mp hp).2
      have hmod : m₁ ≡ m₂ [MOD p] := hmem.2.2.1.symm.trans hmem.2.2.2
      exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
    · refine ⟨m₁ - m₂, by omega, by omega, fun p hp => ?_⟩
      have hmem := (Finset.mem_filter.mp hp).2
      have hmod : m₂ ≡ m₁ [MOD p] := hmem.2.2.2.symm.trans hmem.2.2.1
      exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
  obtain ⟨d, hd1, hdn, hdvd⟩ := hdiff
  have hprod_dvd : (∏ p ∈ S, p) ∣ d :=
    prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2.1) hdvd
  have hprod_le_d : ∏ p ∈ S, p ≤ d := Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_lt_n : (∏ p ∈ S, (p : ℝ)) < (n : ℝ) := by
    have hnat : ∏ p ∈ S, p < n := lt_of_le_of_lt hprod_le_d hdn
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  -- Every `p ∈ S` satisfies `n^(1/3) ≤ n^ε < p`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hn_ge1 (by norm_num)
  have hr_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr_lt_p : ∀ p ∈ S, (n : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ) := by
    intro p hp
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hε
    exact lt_of_le_of_lt h1 (Finset.mem_filter.mp hp).2.2.1
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpow_lt_prod : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ S.card < ∏ p ∈ S, (p : ℝ) := by
    have hgen : ∀ T : Finset ℕ, T.Nonempty → (∀ p ∈ T, (n : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ)) →
        ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ T.card < ∏ p ∈ T, (p : ℝ) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _ hlt
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        have ha_lt : (n : ℝ) ^ ((1 : ℝ) / 3) < (a : ℝ) := hlt a (Finset.mem_insert_self a s)
        by_cases hs : s.Nonempty
        · have hs_lt := ih hs (fun q hq => hlt q (Finset.mem_insert_of_mem hq))
          have hpow_pos : 0 < ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ s.card := pow_pos hr_pos _
          have ha_pos : 0 < (a : ℝ) := lt_trans hr_pos ha_lt
          exact mul_lt_mul'' ha_lt hs_lt (le_of_lt hr_pos) (le_of_lt hpow_pos)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          simpa using ha_lt
    exact hgen S hS_nonempty hr_lt_p
  have hpow3_le : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ S.card :=
    pow_le_pow_right₀ hr_ge1 hcard3
  have hpow3_eq : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  linarith

/-- **CRT Pairwise Overlap Lower Bound**:
For any two distinct primes `p ≠ q`, any `n : ℕ`, and any residue classes `a_p, a_q : ℕ`,
at least `⌊n / (p * q)⌋` integers in `{1, ..., n}` satisfy both `m ≡ a_p [MOD p]` and
`m ≡ a_q [MOD q]`. -/
theorem crt_pairwise_overlap_ge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n a_p a_q : ℕ) :
    n / (p * q) ≤
      ((Finset.Icc 1 n).filter (fun m => a_p ≡ m [MOD p] ∧ a_q ≡ m [MOD q])).card := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  let crt := Nat.chineseRemainder hcop a_p a_q
  set r := crt.val % (p * q)
  have hr_lt : r < p * q := Nat.mod_lt _ hpq_pos
  have hr_mod_pq : r ≡ crt.val [MOD p * q] := Nat.mod_modEq crt.val (p * q)
  have hr_p : a_p ≡ r [MOD p] :=
    (crt.property.1.symm).trans (hr_mod_pq.symm.of_dvd (dvd_mul_right p q))
  have hr_q : a_q ≡ r [MOD q] :=
    (crt.property.2.symm).trans (hr_mod_pq.symm.of_dvd (dvd_mul_left q p))
  -- Define an injective map `f : range (n / (p * q)) → filtered Icc 1 n`.
  let f : ℕ → ℕ := fun j => if r = 0 then (j + 1) * (p * q) else j * (p * q) + r
  have hf_inj : Set.InjOn f (Finset.range (n / (p * q)) : Set ℕ) := by
    intro j₁ _ j₂ _ h
    dsimp only [f] at h
    split_ifs at h with hr0
    · have := Nat.eq_of_mul_eq_mul_right hpq_pos h
      omega
    · have : j₁ * (p * q) = j₂ * (p * q) := by omega
      exact Nat.eq_of_mul_eq_mul_right hpq_pos this
  have hf_sub : (Finset.range (n / (p * q))).image f ⊆
      (Finset.Icc 1 n).filter (fun m => a_p ≡ m [MOD p] ∧ a_q ≡ m [MOD q]) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hmul_le : (j + 1) * (p * q) ≤ n := by
      calc (j + 1) * (p * q) ≤ (n / (p * q)) * (p * q) := Nat.mul_le_mul_right _ hj
        _ ≤ n := Nat.div_mul_le_self n (p * q)
    dsimp only [f]
    split_ifs with hr0
    · refine ⟨⟨?_, hmul_le⟩, ?_, ?_⟩
      · exact Nat.mul_pos (Nat.succ_pos j) hpq_pos
      · have h0 : r ≡ (j + 1) * (p * q) [MOD p] := by
          rw [hr0, Nat.ModEq, Nat.zero_mod]
          have : p ∣ (j + 1) * (p * q) := dvd_mul_of_dvd_right (dvd_mul_right p q) (j + 1)
          exact (Nat.mod_eq_zero_of_dvd this).symm
        exact hr_p.trans h0
      · have h0 : r ≡ (j + 1) * (p * q) [MOD q] := by
          rw [hr0, Nat.ModEq, Nat.zero_mod]
          have : q ∣ (j + 1) * (p * q) := dvd_mul_of_dvd_right (dvd_mul_left q p) (j + 1)
          exact (Nat.mod_eq_zero_of_dvd this).symm
        exact hr_q.trans h0
    · refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · have h1 : j * (p * q) + r < (j + 1) * (p * q) := by
          have : (j + 1) * (p * q) = j * (p * q) + p * q := by ring
          omega
        omega
      · have hmod : r ≡ j * (p * q) + r [MOD p] := by
          have h1 : 0 + r ≡ j * (p * q) + r [MOD p] :=
            Nat.ModEq.add_right r (by
              rw [Nat.ModEq, Nat.zero_mod]
              exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right p q) j)).symm)
          simpa using h1
        exact hr_p.trans hmod
      · have hmod : r ≡ j * (p * q) + r [MOD q] := by
          have h1 : 0 + r ≡ j * (p * q) + r [MOD q] :=
            Nat.ModEq.add_right r (by
              rw [Nat.ModEq, Nat.zero_mod]
              exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_left q p) j)).symm)
          simpa using h1
        exact hr_q.trans hmod
  calc n / (p * q)
      = (Finset.range (n / (p * q))).card := (Finset.card_range _).symm
    _ = ((Finset.range (n / (p * q))).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ ((Finset.Icc 1 n).filter (fun m => a_p ≡ m [MOD p] ∧ a_q ≡ m [MOD q])).card :=
        Finset.card_le_card hf_sub

/-- **Aggregated CRT Pairwise Overlap Lower Bound** over any finite set `Q` of primes. -/
theorem sum_pairwise_overlap_ge {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℕ) (a : ℕ → ℕ) :
    ∑ p ∈ Q, ∑ q ∈ Q.filter (p < ·), n / (p * q) ≤
      ∑ p ∈ Q, ∑ q ∈ Q.filter (p < ·),
        ((Finset.Icc 1 n).filter (fun m => a p ≡ m [MOD p] ∧ a q ≡ m [MOD q])).card := by
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
  have hq' := Finset.mem_filter.mp hq
  exact crt_pairwise_overlap_ge (hQ p hp) (hQ q hq'.1) (ne_of_lt hq'.2) n (a p) (a q)

end Erdos688.IncidenceBarriers
