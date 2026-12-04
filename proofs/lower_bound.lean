module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #688 (Lower Bound): `ε_n ≫ (log log log n) / (log log n)`

This standalone, self-contained file formalizes Erdős's lower bound ([Er80], p. 106) matching
Google DeepMind's `FormalConjectures/ErdosProblems/688.lean`:

* `Erdos688.erdos_688.variants.lglglg_over_lglg_is_big_o`:
  `(fun (n : ℕ) ↦ (log (log (log (n : ℝ)))) / (log (log (n : ℝ)))) =O[atTop] epsilonFunction`.

## Proof Overview

For sufficiently large `n` and `ε = (1 / 100000) * (log (log (log n)) / log (log n))`, we
partition the primes in `(n ^ ε, n]` into four disjoint ranges using cutoffs
`Y₀ = ⌊n^ε⌋₊ < Y₁ = ⌊n^(100ε)⌋₊ < Z = ⌊n^(10000ε)⌋₊ < M = n / 3 < n`:

1. `P₁ = (Z, M]`: assign `a p = 0`. Every `m ∈ {1, ..., n}` with a prime factor in `(Z, M]`
   is covered immediately.
2. `P₃ = (M, n]`: by Chebyshev's bounds (`Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`),
   `|P₃| ≥ n / (5 * log n)` eventually. Any `m ∈ {1, ..., n}` divisible by `q ∈ P₃` satisfies
   `m = q` or `m = 2 * q`.
3. `P₂a = (Y₀, Y₁]` and `P₂b = (Y₁, Z]`: by Mertens' second theorem (lower bound), both ranges
   have prime reciprocal sum `≥ 2` eventually. Applying a greedy pigeonhole covering twice yields
   a subset `F₂ ⊆ P₃` of size `|F₂| ≥ (1 / 2) * |P₃| ≥ n / (10 * log n)` such that for every
   `q ∈ F₂`, both `q` and (when `2 * q ≤ n`) `2 * q` are already covered by `P₂a ∪ P₂b`.
4. All remaining uncovered integers in `{1, ..., n}` are either in `P₃ \ F₂` (covered by setting
   `a q = 0`) or `Z`-smooth numbers `S(n, Z)`. By Rankin's trick with a finite Euler product and
   Mertens' first and second theorems, `|S(n, Z)| < n / (10 * log n) ≤ |F₂|` eventually, so an
   injection `S(n, Z) ↪ F₂` assigns `a q = m` to cover every `m ∈ S(n, Z)`.
-/

open Real Filter
open Finset
open ArithmeticFunction hiding log id

@[expose] public section

namespace Erdos688

/-- `Erdos688Prop n ε` states that `{1, ..., n}` can be covered by choosing one residue class
modulo each prime `p` with `n^ε < p ≤ n`. -/
def Erdos688Prop (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (a : ℕ → ℕ), ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∃ (p : ℕ), p.Prime ∧ (n : ℝ)^ε < p ∧ p ≤ n ∧
      a p ≡ m [MOD p]

/-- Maximal exponent `ε` for which `Erdos688Prop n ε` holds. -/
noncomputable def epsilonFunction (n : ℕ) : ℝ := sSup {ε : ℝ | Erdos688Prop n ε}

/-! ## 1. Basic Boundedness -/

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

/-! ## 2. Self-Contained Elementary Mertens' First & Second Theorems (Upper & Lower) -/

private noncomputable def mertensFirst (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p

private lemma card_multiples_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
  have heq : (Finset.Icc 1 N).filter (fun k => d ∣ k) =
      (Finset.Icc 1 (N / d)).image (fun j => d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        have : j = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hkN)
    · rintro ⟨j, ⟨hj1, hjdiv⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨j, rfl⟩⟩
      · exact Nat.mul_pos hd hj1
      · exact mul_comm j d ▸ (Nat.le_div_iff_mul_le hd).mp hjdiv
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp [Nat.card_Icc]

private lemma sum_Icc_log_eq_sum_floor_mul_vonMangoldt (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.log k =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, Real.log k =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Λ d :=
    Finset.sum_congr rfl fun _ _ => (vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdk, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk'.1, (Nat.le_of_dvd hk'.1 hdk).trans hk'.2⟩, hdk⟩
    · rintro ⟨⟨_, _⟩, hdk⟩
      exact ⟨hdk, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_Icc.mp hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_multiples_Icc N d hd'.1]

private lemma mul_log_sub_le_sum_log {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac_eq : ∑ k ∈ Finset.Icc 1 N, Real.log k = Real.log (Nat.factorial N) := by
    have hprod : (Nat.factorial N : ℝ) = ∏ k ∈ Finset.Icc 1 N, (k : ℝ) := by
      have hnat : Nat.factorial N = ∏ k ∈ Finset.Icc 1 N, k := by
        have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
        rw [hIco, Finset.prod_Ico_id_eq_factorial]
      rw [hnat, Nat.cast_prod]
    rw [hprod, Real.log_prod]
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact_mod_cast (by omega : k ≠ 0)
  rw [hfac_eq]
  have hexp : (N : ℝ) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp N :=
    Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma sum_log_le_mul_log {N : ℕ} :
    ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N := by
  calc
    ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      exact Real.log_le_log (by exact_mod_cast hk'.1) (by exact_mod_cast hk'.2)
    _ = (N : ℝ) * Real.log N := by simp [Nat.card_Icc]

private lemma abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, Λ d / d) - Real.log N| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpsi : ∑ d ∈ Finset.Icc 1 N, Λ d ≤ (Real.log 4 + 4) * N := by
    have hpsi_eq : ∑ d ∈ Finset.Icc 1 N, Λ d = Chebyshev.psi N := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      congr 1
    rw [hpsi_eq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hdiff_nonneg : 0 ≤ (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / d) -
      ∑ k ∈ Finset.Icc 1 N, Real.log k := by
    rw [sum_Icc_log_eq_sum_floor_mul_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun d _ => ?_
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have hrew : (N : ℝ) * (Λ d / d) - ((N / d : ℕ) : ℝ) * Λ d =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Λ d := by ring
    rw [hrew]
    exact mul_nonneg (sub_nonneg.mpr hle) vonMangoldt_nonneg
  have hdiff_le : (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / d) -
      ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (Real.log 4 + 4) * N := by
    rw [sum_Icc_log_eq_sum_floor_mul_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ hpsi
    refine Finset.sum_le_sum fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd'.1
    have hlt : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdpos]
      have hcast : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N hd'.1
      linarith
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    have hrew : (N : ℝ) * (Λ d / d) - ((N / d : ℕ) : ℝ) * Λ d =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Λ d := by ring
    rw [hrew]
    nlinarith
  have hlog_lo := mul_log_sub_le_sum_log hN
  have hlog_hi : ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N := sum_log_le_mul_log
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith

private lemma sqrt_div_mul_succ_le_telescope {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) ≤
      4 * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hs1_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1_pos
  have hs_le : Real.sqrt d ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt ((d : ℝ) + 1) ^ 2 - Real.sqrt d ^ 2 = 1 := by
    rw [Real.sq_sqrt (le_of_lt hd1_pos), Real.sq_sqrt (le_of_lt hd_pos)]; ring
  have hdiff : Real.sqrt ((d : ℝ) + 1) - Real.sqrt d =
      1 / (Real.sqrt ((d : ℝ) + 1) + Real.sqrt d) := by
    have hsum_pos : 0 < Real.sqrt ((d : ℝ) + 1) + Real.sqrt d := by linarith
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [hsq]
  have h1 : 1 / (2 * Real.sqrt ((d : ℝ) + 1)) ≤ Real.sqrt ((d : ℝ) + 1) - Real.sqrt d := by
    rw [hdiff]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have htele : 1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1) =
      (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) / (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) := by
    field_simp
  rw [htele]
  have h2 : 1 / (2 * Real.sqrt d * ((d : ℝ) + 1)) ≤
      (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d) / (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hs_pos hs1_pos))
    have hsq1 : Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) = (d : ℝ) + 1 :=
      Real.mul_self_sqrt (le_of_lt hd1_pos)
    have hrew1 : 1 / (2 * Real.sqrt ((d : ℝ) + 1)) * (Real.sqrt d * Real.sqrt ((d : ℝ) + 1)) =
        Real.sqrt d / 2 := by field_simp
    rw [hrew1] at hmul
    nlinarith [hmul, hsq1, hs_pos, hs1_pos]
  have h3 : Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) = 1 / (Real.sqrt d * ((d : ℝ) + 1)) := by
    have hsqd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd_pos)
    field_simp [hs_pos.ne', hd_pos.ne', hd1_pos.ne']
    nlinarith [hsqd]
  rw [h3]
  have hpos : 0 < 1 / (Real.sqrt d * ((d : ℝ) + 1)) := by positivity
  have heq : 4 * (1 / (2 * Real.sqrt d * ((d : ℝ) + 1))) =
      2 * (1 / (Real.sqrt d * ((d : ℝ) + 1))) := by field_simp; ring
  linarith

private lemma sum_not_prime_vonMangoldt_div_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ N : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d ≤ C₀ := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC_nn : 0 ≤ C := by
    have h0 := hC 1
    have hdiff : Chebyshev.psi 1 - Chebyshev.theta 1 = 0 := by simp
    rw [hdiff, Real.sqrt_one, mul_one] at h0
    exact h0
  refine ⟨5 * C, by linarith, fun N => ?_⟩
  let g : ℕ → ℝ := fun d => if ¬ d.Prime then Λ d else 0
  let G : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, g d
  have hG_eq (k : ℕ) : G k = Chebyshev.psi k - Chebyshev.theta k := by
    dsimp [G, g]
    rw [← Finset.sum_filter, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    congr 1
  have hG_bound (k : ℕ) : G k ≤ C * Real.sqrt k := by
    rw [hG_eq]; exact hC k
  have hstep (d : ℕ) (hd : 1 ≤ d) : g d = G d - G (d - 1) := by
    dsimp [G]
    have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsbp_gen : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Finset.Icc 1 n, g d / d =
        G n / n + ∑ d ∈ Finset.Icc 1 (n - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => simp [G]
    | succ m hm ih =>
      have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel,
        hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hg : g (m + 1) = G (m + 1) - G m := by simpa using hstep (m + 1) (by omega)
      rw [hg]; push_cast; ring
  have hrew : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d =
      ∑ d ∈ Finset.Icc 1 N, g d / d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [g]; split_ifs <;> simp
  rw [hrew]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp; linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  rw [hsbp_gen N hN1]
  have hterm1 : G N / N ≤ C := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsq : Real.sqrt N ≤ N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith [Real.sq_sqrt (le_of_lt hNpos), Real.sqrt_nonneg N]
    rw [div_le_iff₀ hNpos]
    calc G N ≤ C * Real.sqrt N := hG_bound N
      _ ≤ C * N := mul_le_mul_of_nonneg_left hsq hC_nn
  have hterm2 : ∑ d ∈ Finset.Icc 1 (N - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤ 4 * C := by
    have hle1 : ∑ d ∈ Finset.Icc 1 (N - 1), G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) ≤
        ∑ d ∈ Finset.Icc 1 (N - 1), (4 * C) * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd'.1
      have hsub_eq : 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp; ring
      have hsub_nn : 0 ≤ 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) := by rw [hsub_eq]; positivity
      calc G d * (1 / (d : ℝ) - 1 / ((d : ℝ) + 1))
          ≤ (C * Real.sqrt d) * (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by
            rw [← hsub_eq]
            exact mul_le_mul_of_nonneg_right (hG_bound d) hsub_nn
        _ = C * (Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1))) := by ring
        _ ≤ C * (4 * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (sqrt_div_mul_succ_le_telescope hd'.1) hC_nn
        _ = (4 * C) * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by ring
    refine hle1.trans ?_
    rw [← Finset.mul_sum]
    have htele_sum : ∑ d ∈ Finset.Icc 1 (N - 1),
        (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) = 1 - 1 / Real.sqrt N := by
      have hgen (k : ℕ) : ∑ d ∈ Finset.Icc 1 k,
          (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) = 1 - 1 / Real.sqrt ((k : ℝ) + 1) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
          push_cast; ring
      rw [hgen (N - 1)]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN1
      rw [hcast]
    rw [htele_sum]
    have hinv_nn : 0 ≤ 1 / Real.sqrt N := by positivity
    nlinarith
  linarith

private lemma mertens_first :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → |mertensFirst N - Real.log N| ≤ K := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := sum_not_prime_vonMangoldt_div_le
  refine ⟨Real.log 4 + 5 + C₀, by positivity, fun N hN => ?_⟩
  have hsplit : ∑ d ∈ Finset.Icc 1 N, Λ d / d =
      mertensFirst N + ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
    congr 1
    dsimp [mertensFirst]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / d :=
    Finset.sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hdiff_le := hC₀ N
  have hvm := abs_sum_vonMangoldt_div_sub_log_le hN
  rw [abs_le] at hvm ⊢
  constructor <;> linarith

/-- Shared discrete summation-by-parts identity for `∑_{a < p ≤ b} 1 / p`. -/
private lemma sum_inv_prime_Ioc_eq_sbp {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p =
      mertensFirst b / Real.log b - mertensFirst a / Real.log ((a : ℝ) + 1) +
        ∑ k ∈ Finset.Ioc a (b - 1),
          mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
  let w : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0
  have hw_step (k : ℕ) (hk : 1 ≤ k) : w k = mertensFirst k - mertensFirst (k - 1) := by
    dsimp [mertensFirst, w]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_filter, Finset.sum_filter, hIcc,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p =
      ∑ k ∈ Finset.Ioc a b, w k / Real.log k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [w]
    split_ifs with hp
    · have hlk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp [hlk]
    · simp
  rw [hsum_eq]
  have hsbp_gen : ∀ m : ℕ, a < m →
      ∑ k ∈ Finset.Ioc a m, w k / Real.log k =
        mertensFirst m / Real.log m - mertensFirst a / Real.log ((a : ℝ) + 1) +
          ∑ k ∈ Finset.Ioc a (m - 1),
            mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ioc a (a + 1 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have hw := hw_step (a + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hw
      rw [hw]; push_cast; ring
    | succ m hm ih =>
      have hIoc1 : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIoc2 : Finset.Ioc a (m + 1 - 1) = insert m (Finset.Ioc a (m - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc1, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih,
        hIoc2, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hw := hw_step (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hw
      rw [hw]; push_cast; ring
  exact hsbp_gen b hab

private lemma sum_Ioc_telescope (f : ℕ → ℝ) {a m : ℕ} (hm : a < m) :
    ∑ k ∈ Finset.Ioc a (m - 1), (f (k + 1) - f k) = f m - f (a + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hmt : Finset.Ioc a (a + 1 - 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hmt, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hIoc : Finset.Ioc a (m + 1 - 1) = insert m (Finset.Ioc a (m - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
    ring

private lemma mertens_second_interval_upper {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ N : ℕ, 1 ≤ N → |mertensFirst N - Real.log N| ≤ K)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log b) - Real.log (Real.log a) + (3 * K + 1) / Real.log a := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hloga_pos : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.filter_empty, Finset.sum_empty, sub_self,
      zero_add]
    positivity
  rw [sum_inv_prime_Ioc_eq_sbp ha hab_lt]
  have hMa := (abs_le.mp (hM a (by omega))).1
  have hMb := (abs_le.mp (hM b (by omega))).2
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga1_pos : 0 < Real.log ((a : ℝ) + 1) := Real.log_pos (by linarith)
  have hloga_le_a1 : Real.log a ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log ha_pos (by linarith)
  have hloga1_le_b : Real.log ((a : ℝ) + 1) ≤ Real.log b :=
    Real.log_le_log (by linarith) (by exact_mod_cast hab_lt)
  have hbdry : mertensFirst b / Real.log b - mertensFirst a / Real.log ((a : ℝ) + 1) ≤
      (2 * K + 1) / Real.log a := by
    have hb1 : mertensFirst b / Real.log b ≤ (Real.log b + K) / Real.log b :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogb_pos)
    have hb2 : (Real.log a - K) / Real.log ((a : ℝ) + 1) ≤ mertensFirst a / Real.log ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hloga1_pos)
    have hlog_step : Real.log ((a : ℝ) + 1) - Real.log a ≤ 1 := by
      rw [← Real.log_div (by linarith) ha_pos.ne']
      have hle_sub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 1) / a by positivity)
      have h1a : ((a : ℝ) + 1) / a - 1 = 1 / a := by field_simp; ring
      have hinv : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast (by omega : 1 ≤ a)
      linarith
    have hdiff_frac : 1 - Real.log a / Real.log ((a : ℝ) + 1) ≤ 1 / Real.log a := by
      have heq : 1 - Real.log a / Real.log ((a : ℝ) + 1) =
          (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log ((a : ℝ) + 1) := by field_simp
      rw [heq]
      calc (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log ((a : ℝ) + 1)
          ≤ 1 / Real.log ((a : ℝ) + 1) := div_le_div_of_nonneg_right hlog_step (le_of_lt hloga1_pos)
        _ ≤ 1 / Real.log a := one_div_le_one_div_of_le hloga_pos hloga_le_a1
    have hKb : K / Real.log b ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos (hloga_le_a1.trans hloga1_le_b)
    have hKa1 : K / Real.log ((a : ℝ) + 1) ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos hloga_le_a1
    have hrew1 : (Real.log b + K) / Real.log b = 1 + K / Real.log b := by
      rw [add_div, div_self hlogb_pos.ne']
    have hrew2 : (Real.log a - K) / Real.log ((a : ℝ) + 1) =
        Real.log a / Real.log ((a : ℝ) + 1) - K / Real.log ((a : ℝ) + 1) := sub_div _ _ _
    have hrew3 : (2 * K + 1) / Real.log a = K / Real.log a + K / Real.log a + 1 / Real.log a := by
      ring
    linarith
  have hmain_sum : ∑ k ∈ Finset.Ioc a (b - 1),
      mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
      (Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1))) + K / Real.log a := by
    have hle1 : ∑ k ∈ Finset.Ioc a (b - 1),
        mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ioc a (b - 1),
          ((Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) +
            K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      have hlk_le : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
      have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
      have hMk := (abs_le.mp (hM k (by omega))).2
      have hstep1 : mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) +
            K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_right (show mertensFirst k ≤ Real.log k + K by linarith) hdiff_nn
        linarith
      have hlog_bound : Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) := by
        have hrew : Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
            1 - (Real.log ((k : ℝ) + 1) / Real.log k)⁻¹ := by
          field_simp [hlk_pos.ne', hlk1_pos.ne']
        rw [hrew, ← Real.log_div hlk1_pos.ne' hlk_pos.ne']
        exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1_pos hlk_pos)
      linarith
    refine hle1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htele1 : ∑ k ∈ Finset.Ioc a (b - 1),
        (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) =
        Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        sum_Ioc_telescope (fun k => Real.log (Real.log k)) hab_lt
    have htele2 : ∑ k ∈ Finset.Ioc a (b - 1),
        (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
        1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b := by
      have heq : ∑ k ∈ Finset.Ioc a (b - 1), (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.Ioc a (b - 1), (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
      rw [heq, sum_Ioc_telescope (fun k => -(1 / Real.log k)) hab_lt]
      push_cast; ring
    rw [htele1, htele2]
    have hK_le : K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b) ≤ K / Real.log a := by
      have h1 : 1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b ≤ 1 / Real.log a := by
        have ha1 := one_div_le_one_div_of_le hloga_pos hloga_le_a1
        have hbpos : 0 ≤ 1 / Real.log b := by positivity
        linarith
      calc K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b)
          ≤ K * (1 / Real.log a) := mul_le_mul_of_nonneg_left h1 hK
        _ = K / Real.log a := by ring
    linarith
  have hloglog_mono : Real.log (Real.log a) ≤ Real.log (Real.log ((a : ℝ) + 1)) :=
    Real.log_le_log hloga_pos hloga_le_a1
  have hadd : (2 * K + 1) / Real.log a + K / Real.log a = (3 * K + 1) / Real.log a := by ring
  linarith

/-- Elementary lower bound version of Mertens' second theorem on `(a, b]`:
using `k + 1 ≤ k^2` for `k ≥ 2`, `(1 / 2) * (log (log b) - log (log a)) - (3K + 1) / log a ≤ ∑_{a < p ≤ b} 1/p`. -/
private lemma mertens_second_interval_lower {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ N : ℕ, 1 ≤ N → |mertensFirst N - Real.log N| ≤ K)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) - (3 * K + 1) / Real.log a ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hloga_pos : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.filter_empty, Finset.sum_empty, sub_self,
      mul_zero, zero_sub]
    have : 0 ≤ (3 * K + 1) / Real.log a := by positivity
    linarith
  rw [sum_inv_prime_Ioc_eq_sbp ha hab_lt]
  have hMa := (abs_le.mp (hM a (by omega))).2
  have hMb := (abs_le.mp (hM b (by omega))).1
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga1_pos : 0 < Real.log ((a : ℝ) + 1) := Real.log_pos (by linarith)
  have hloga_le_a1 : Real.log a ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log ha_pos (by linarith)
  have hloga1_le_b : Real.log ((a : ℝ) + 1) ≤ Real.log b :=
    Real.log_le_log (by linarith) (by exact_mod_cast hab_lt)
  have hbdry : -(2 * K / Real.log a) ≤
      mertensFirst b / Real.log b - mertensFirst a / Real.log ((a : ℝ) + 1) := by
    have hb1 : (Real.log b - K) / Real.log b ≤ mertensFirst b / Real.log b :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogb_pos)
    have hb2 : mertensFirst a / Real.log ((a : ℝ) + 1) ≤ (Real.log a + K) / Real.log ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hloga1_pos)
    have hKb : K / Real.log b ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos (hloga_le_a1.trans hloga1_le_b)
    have hKa1 : K / Real.log ((a : ℝ) + 1) ≤ K / Real.log a :=
      div_le_div_of_nonneg_left hK hloga_pos hloga_le_a1
    have hfrac : Real.log a / Real.log ((a : ℝ) + 1) ≤ 1 :=
      (div_le_one hloga1_pos).mpr hloga_le_a1
    have hrew1 : (Real.log b - K) / Real.log b = 1 - K / Real.log b := by
      rw [sub_div, div_self hlogb_pos.ne']
    have hrew2 : (Real.log a + K) / Real.log ((a : ℝ) + 1) =
        Real.log a / Real.log ((a : ℝ) + 1) + K / Real.log ((a : ℝ) + 1) := add_div _ _ _
    have hrew3 : 2 * K / Real.log a = K / Real.log a + K / Real.log a := by ring
    linarith
  have hmain_sum :
      (1 / 2 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1))) - K / Real.log a ≤
        ∑ k ∈ Finset.Ioc a (b - 1),
          mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
    have hge1 : ∑ k ∈ Finset.Ioc a (b - 1),
        ((1 / 2 : ℝ) * (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) -
          K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1))) ≤
        ∑ k ∈ Finset.Ioc a (b - 1),
          mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      have hlk_le : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
      have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log ((k : ℝ) + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
      have hMk := (abs_le.mp (hM k (by omega))).1
      have hstep1 : Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) -
          K * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) ≤
          mertensFirst k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_right (show Real.log k - K ≤ mertensFirst k by linarith) hdiff_nn
        linarith
      -- `k + 1 ≤ k^2` for `k ≥ 2`, so `log(k + 1) ≤ 2 * log k`
      have hsq_le : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith
      have hlk1_le_2 : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log k := by
        calc Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq_le
          _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
      have hratio_ge : (1 / 2 : ℝ) ≤ Real.log k / Real.log ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) hlk1_pos]
        linarith
      have hlog_upper : Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) ≤
          Real.log ((k : ℝ) + 1) / Real.log k - 1 := by
        rw [← Real.log_div hlk1_pos.ne' hlk_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hlk1_pos hlk_pos)
      have hloglog_nn : 0 ≤ Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) :=
        sub_nonneg.mpr (Real.log_le_log hlk_pos hlk_le)
      have hlow : (1 / 2 : ℝ) * (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) ≤
          Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
        have hmul1 : (1 / 2 : ℝ) * (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) ≤
            (Real.log k / Real.log ((k : ℝ) + 1)) *
              (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) :=
          mul_le_mul_of_nonneg_right hratio_ge hloglog_nn
        have hmul2 : (Real.log k / Real.log ((k : ℝ) + 1)) *
              (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) ≤
            (Real.log k / Real.log ((k : ℝ) + 1)) *
              (Real.log ((k : ℝ) + 1) / Real.log k - 1) :=
          mul_le_mul_of_nonneg_left hlog_upper (div_nonneg (le_of_lt hlk_pos) (le_of_lt hlk1_pos))
        have hrew : (Real.log k / Real.log ((k : ℝ) + 1)) *
              (Real.log ((k : ℝ) + 1) / Real.log k - 1) =
            Real.log k * (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) := by
          field_simp [hlk_pos.ne', hlk1_pos.ne']
        linarith
      linarith
    refine le_trans ?_ hge1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have htele1 : ∑ k ∈ Finset.Ioc a (b - 1),
        (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k)) =
        Real.log (Real.log b) - Real.log (Real.log ((a : ℝ) + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        sum_Ioc_telescope (fun k => Real.log (Real.log k)) hab_lt
    have htele2 : ∑ k ∈ Finset.Ioc a (b - 1),
        (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
        1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b := by
      have heq : ∑ k ∈ Finset.Ioc a (b - 1), (1 / Real.log k - 1 / Real.log ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.Ioc a (b - 1), (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
      rw [heq, sum_Ioc_telescope (fun k => -(1 / Real.log k)) hab_lt]
      push_cast; ring
    rw [htele1, htele2]
    have hK_le : K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b) ≤ K / Real.log a := by
      have h1 : 1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b ≤ 1 / Real.log a := by
        have ha1 := one_div_le_one_div_of_le hloga_pos hloga_le_a1
        have hbpos : 0 ≤ 1 / Real.log b := by positivity
        linarith
      calc K * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log b)
          ≤ K * (1 / Real.log a) := mul_le_mul_of_nonneg_left h1 hK
        _ = K / Real.log a := by ring
    linarith
  -- Bound `(1/2) * (log(log(a+1)) - log(log a)) ≤ 1 / log a`
  have hstep_ll : Real.log (Real.log ((a : ℝ) + 1)) - Real.log (Real.log a) ≤ 1 / Real.log a := by
    rw [← Real.log_div hloga1_pos.ne' hloga_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hloga1_pos hloga_pos)
    have hlog_step : Real.log ((a : ℝ) + 1) - Real.log a ≤ 1 := by
      rw [← Real.log_div (by linarith) ha_pos.ne']
      have hle_sub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 1) / a by positivity)
      have h1a : ((a : ℝ) + 1) / a - 1 = 1 / a := by field_simp; ring
      have hinv : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast (by omega : 1 ≤ a)
      linarith
    have h2 : Real.log ((a : ℝ) + 1) / Real.log a - 1 =
        (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log a := by field_simp
    have h3 : (Real.log ((a : ℝ) + 1) - Real.log a) / Real.log a ≤ 1 / Real.log a :=
      div_le_div_of_nonneg_right hlog_step (le_of_lt hloga_pos)
    linarith
  have hcomb : (3 * K + 1) / Real.log a = 2 * K / Real.log a + K / Real.log a + 1 / Real.log a := by
    ring
  have hinv_nn : 0 ≤ 1 / Real.log a := by positivity
  linarith

/-! ## 3. Chebyshev Prime Count Lower Bound on `(n / 3, n]` -/

private lemma card_primes_Ioc_third_eventually_ge :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (5 * Real.log (n : ℝ)) ≤ (((Finset.Ioc (n / 3) n).filter Nat.Prime).card : ℝ) := by
  have hlog_over_sqrt : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Function.comp_apply, Real.sqrt_eq_rpow]
  have hlog_succ_over_n :
      Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h3 := h1.comp h2
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := tendsto_const_nhds (x := (1 : ℝ)) |>.add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    have hmul := h3.mul h4
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply, Real.rpow_one]
    field_simp [hn1]
  have herr_small : ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 1) / (n : ℝ) + 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) < 1 / 50 := by
    have hsum : Tendsto (fun n : ℕ =>
        Real.log ((n : ℝ) + 1) / (n : ℝ) + 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))
        atTop (nhds 0) := by
      simpa using hlog_succ_over_n.add (hlog_over_sqrt.const_mul 2)
    exact hsum.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 6, herr_small] with n hn herr
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have htheta_hi := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (n / 3))
  have htheta_lo := Chebyshev.theta_ge n
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
  have hdiv3 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
    have hnat : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hcast : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have htheta_diff : Chebyshev.theta n - Chebyshev.theta ((n / 3 : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ioc (n / 3) n).filter Nat.Prime, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hpart : (Finset.Icc 0 n).filter Nat.Prime =
        (Finset.Icc 0 (n / 3)).filter Nat.Prime ∪ (Finset.Ioc (n / 3) n).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hp0, hpn⟩, hp⟩
        by_cases hle : p ≤ n / 3
        · exact Or.inl ⟨⟨hp0, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpn⟩, hp⟩
      · rintro (⟨⟨hp0, hle⟩, hp⟩ | ⟨⟨_, hpn⟩, hp⟩)
        · exact ⟨⟨hp0, hle.trans (Nat.div_le_self n 3)⟩, hp⟩
        · exact ⟨⟨Nat.zero_le p, hpn⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 0 (n / 3)).filter Nat.Prime)
        ((Finset.Ioc (n / 3) n).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hpart, Finset.sum_union hdisj]
    ring
  have hsum_le : ∑ p ∈ (Finset.Ioc (n / 3) n).filter Nat.Prime, Real.log p ≤
      (((Finset.Ioc (n / 3) n).filter Nat.Prime).card : ℝ) * Real.log (n : ℝ) := by
    calc ∑ p ∈ (Finset.Ioc (n / 3) n).filter Nat.Prime, Real.log p
        ≤ ∑ _p ∈ (Finset.Ioc (n / 3) n).filter Nat.Prime, Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast (Finset.mem_Ioc.mp hp'.1).2)
      _ = (((Finset.Ioc (n / 3) n).filter Nat.Prime).card : ℝ) * Real.log (n : ℝ) := by
          simp
  have hsqrt_mul : Real.sqrt (n : ℝ) * Real.log (n : ℝ) =
      (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (le_of_lt hn_pos)
    field_simp [hs_pos.ne']
    nlinarith [hsq]
  have hlog_succ_mul : Real.log ((n : ℝ) + 1) = (n : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  have htheta_diff_ge : (n : ℝ) / 5 ≤ Chebyshev.theta n - Chebyshev.theta ((n / 3 : ℕ) : ℝ) := by
    have h1 : Chebyshev.theta ((n / 3 : ℕ) : ℝ) ≤ (2 * Real.log 2 / 3) * (n : ℝ) := by
      rw [hlog4] at htheta_hi
      have hlog2_nn : 0 ≤ Real.log 2 := by linarith
      nlinarith
    have herr_mul : Real.log ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
        (1 / 50 : ℝ) * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left herr hn_pos
      nlinarith [hsqrt_mul, hlog_succ_mul]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [htheta_diff, hsum_le, htheta_diff_ge]

/-! ## 4. Greedy Residue-Class Covering & Injection Assignment -/

/-- Greedy pigeonhole residue assignment on a finite set of moduli `P` covering a finite target `T`:
leaves at most `|T| * exp(-∑_{p ∈ P} 1/p)` elements of `T` uncovered. -/
private lemma exists_greedy_cover (P T : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∃ a : ℕ → ℕ,
      ((T.filter (fun x => ∀ p ∈ P, ¬ (a p ≡ x [MOD p]))).card : ℝ) ≤
        (T.card : ℝ) * Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
  have hprod : ∃ a : ℕ → ℕ,
      ((T.filter (fun x => ∀ p ∈ P, ¬ (a p ≡ x [MOD p]))).card : ℝ) ≤
        (T.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
    induction P using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, by simp⟩
    | @insert p P' hp ih =>
      have hp1 : 1 ≤ p := hP p (Finset.mem_insert_self p P')
      have hP' : ∀ q ∈ P', 1 ≤ q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
      obtain ⟨a', ha'⟩ := ih hP'
      set R' := T.filter (fun x => ∀ q ∈ P', ¬ (a' q ≡ x [MOD q]))
      -- Pigeonhole over the `p` residue classes mod `p`
      have hsum_mod : ∑ r ∈ Finset.range p, (R'.filter (fun x => x % p = r)).card = R'.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hx, _⟩; exact hx
          · intro hx; exact ⟨x % p, Nat.mod_lt x hp1, hx, rfl⟩
        · intro r₁ _ r₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact hne (hx1.2.symm.trans hx2.2)
      have hex_r : ∃ r₀ ∈ Finset.range p, R'.card ≤ p * (R'.filter (fun x => x % p = r₀)).card := by
        by_contra hno
        push Not at hno
        have hlt : ∑ r ∈ Finset.range p, p * (R'.filter (fun x => x % p = r)).card <
            ∑ _r ∈ Finset.range p, R'.card :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hno
        rw [← Finset.mul_sum, hsum_mod, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
        omega
      obtain ⟨r₀, hr₀_mem, hr₀⟩ := hex_r
      have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_mem
      refine ⟨fun q => if q = p then r₀ else a' q, ?_⟩
      set R := T.filter (fun x => ∀ q ∈ insert p P', ¬ ((if q = p then r₀ else a' q) ≡ x [MOD q]))
      have hR_eq : R = R'.filter (fun x => x % p ≠ r₀) := by
        ext x
        simp only [R, R', Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxT, hall⟩
          refine ⟨⟨hxT, fun q hq => ?_⟩, ?_⟩
          · have hqp : q ≠ p := fun h => hp (h ▸ hq)
            simpa [hqp] using hall q (Or.inr hq)
          · have hxp := hall p (Or.inl rfl)
            simp only [↓reduceIte, Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] at hxp
            exact Ne.symm hxp
        · rintro ⟨⟨hxT, hall'⟩, hmod⟩
          refine ⟨hxT, fun q hq => ?_⟩
          rcases hq with rfl | hq'
          · simp only [↓reduceIte, Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt]
            exact Ne.symm hmod
          · have hqp : q ≠ p := fun h => hp (h ▸ hq')
            simpa [hqp] using hall' q hq'
      have hcard_split : R.card + (R'.filter (fun x => x % p = r₀)).card = R'.card := by
        rw [hR_eq, add_comm]
        exact Finset.card_filter_add_card_filter_not (s := R') (fun x => x % p = r₀)
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
      have hR_le : (R.card : ℝ) ≤ (R'.card : ℝ) * (1 - (1 : ℝ) / p) := by
        have hsplit_r : (R.card : ℝ) + ((R'.filter (fun x => x % p = r₀)).card : ℝ) = (R'.card : ℝ) := by
          exact_mod_cast hcard_split
        have hr0_r : (R'.card : ℝ) ≤ (p : ℝ) * ((R'.filter (fun x => x % p = r₀)).card : ℝ) := by
          exact_mod_cast hr₀
        have hdiv_r : (R'.card : ℝ) / p ≤ ((R'.filter (fun x => x % p = r₀)).card : ℝ) := by
          rw [div_le_iff₀ hp_pos]; linarith
        have hrew : (R'.card : ℝ) * (1 - (1 : ℝ) / p) = (R'.card : ℝ) - (R'.card : ℝ) / p := by ring
        linarith
      have h1sub_nn : 0 ≤ 1 - (1 : ℝ) / p := by
        have h1le : (1 : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp1)
        linarith
      rw [Finset.prod_insert hp]
      calc (R.card : ℝ) ≤ (R'.card : ℝ) * (1 - (1 : ℝ) / p) := hR_le
        _ ≤ ((T.card : ℝ) * ∏ q ∈ P', (1 - (1 : ℝ) / q)) * (1 - (1 : ℝ) / p) :=
            mul_le_mul_of_nonneg_right ha' h1sub_nn
        _ = (T.card : ℝ) * ((1 - (1 : ℝ) / p) * ∏ q ∈ P', (1 - (1 : ℝ) / q)) := by ring
  obtain ⟨a, ha⟩ := hprod
  refine ⟨a, ha.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hP p hp
    have h1le : (1 : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hP p hp)
    linarith
  · have := Real.add_one_le_exp (-((1 : ℝ) / p))
    linarith

/-- If `S.card ≤ F.card`, there is an assignment `a : ℕ → ℕ` mapping elements of `F` onto `S`. -/
private lemma exists_assign_of_card_le {S F : Finset ℕ} (h : S.card ≤ F.card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ S, ∃ q ∈ F, a q = m := by
  induction S using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert m S' hm ih =>
    have hne : F.Nonempty := Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hm] at h; omega)
    obtain ⟨q₀, hq₀⟩ := hne
    have hcard' : S'.card ≤ (F.erase q₀).card := by
      rw [Finset.card_erase_of_mem hq₀]
      rw [Finset.card_insert_of_notMem hm] at h
      omega
    obtain ⟨a', ha'⟩ := ih hcard'
    refine ⟨fun q => if q = q₀ then m else a' q, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨q₀, hq₀, by simp⟩
    · obtain ⟨q, hq, hax⟩ := ha' x hx'
      have hq' := Finset.mem_erase.mp hq
      exact ⟨q, hq'.2, by simp [hq'.1, hax]⟩

/-! ## 5. Rankin's Trick Smooth-Number Upper Bound -/

/-- `P`-smooth numbers in `{1, ..., N}`: all prime divisors belong to `P`. -/
private def smoothOver (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ P)

/-- `Z`-smooth numbers in `{1, ..., N}`: all prime divisors are `≤ Z`. -/
private def smoothFinset (N Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ≤ Z)

private lemma smoothFinset_eq_smoothOver (N Z : ℕ) :
    smoothFinset N Z = smoothOver N ((Finset.Icc 1 Z).filter Nat.Prime) := by
  ext m
  simp only [smoothFinset, smoothOver, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun q hq => ?_⟩
    have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
    exact ⟨⟨hqp.one_le, h q hq⟩, hqp⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun q hq => (h q hq).1.2⟩

/-- Finite Euler product upper bound for `∑_{m ∈ smoothOver N P} m^(-σ)` by induction on `P`. -/
private lemma sum_rpow_neg_smoothOver_le_prod (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ m ∈ smoothOver N P, (m : ℝ) ^ (-σ) ≤
      ∏ p ∈ P, (1 / (1 - (p : ℝ) ^ (-σ))) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : smoothOver N ∅ ⊆ {1} := by
      intro m hm
      simp only [smoothOver, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
        Finset.mem_singleton] at hm ⊢
      by_contra hm1
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      exact hm.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)
    calc ∑ m ∈ smoothOver N ∅, (m : ℝ) ^ (-σ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p P' hp ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hr_lt1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (le_of_lt hp_pos)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hσ)
    have hr_nn : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
    -- Map `m ∈ smoothOver N (insert p P')` injectively into `(range (N + 1)) ×ˢ smoothOver N P'`
    let f : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ (m.factorization p))
    have hf_mem : ∀ m ∈ smoothOver N (insert p P'),
        f m ∈ Finset.range (N + 1) ×ˢ smoothOver N P' := by
      intro m hm
      simp only [smoothOver, Finset.mem_filter, Finset.mem_Icc] at hm
      set k := m.factorization p
      have hdvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hk_le : k < N + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
        have h3 : p ^ k ≤ m := Nat.le_of_dvd hm.1.1 hdvd
        omega
      have hm'_pos : 1 ≤ m / p ^ k := by
        have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
        exact Nat.div_pos (Nat.le_of_dvd hm.1.1 hdvd) hpk_pos
      have hm'_le : m / p ^ k ≤ N := (Nat.div_le_self m (p ^ k)).trans hm.1.2
      have hnot_dvd : ¬ p ∣ m / p ^ k := Nat.not_dvd_ordCompl hp_prime (by omega)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_le, ?_⟩
      simp only [smoothOver, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm'_pos, hm'_le⟩, fun q hq => ?_⟩
      obtain ⟨hqp, hqm', _⟩ := Nat.mem_primeFactors.mp hq
      have hqm : q ∣ m := hqm'.trans (Nat.div_dvd_of_dvd hdvd)
      rcases Finset.mem_insert.mp (hm.2 q (Nat.mem_primeFactors.mpr ⟨hqp, hqm, by omega⟩)) with rfl | hqP'
      · exact (hnot_dvd hqm').elim
      · exact hqP'
    have hf_inj : Set.InjOn f (smoothOver N (insert p P') : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ / p ^ (m₁.factorization p) * p ^ (m₁.factorization p) = m₁ :=
        Nat.div_mul_cancel (Nat.ordProj_dvd m₁ p)
      have h2 : m₂ / p ^ (m₂.factorization p) * p ^ (m₂.factorization p) = m₂ :=
        Nat.div_mul_cancel (Nat.ordProj_dvd m₂ p)
      have hk : m₁.factorization p = m₂.factorization p := congrArg Prod.fst heq
      have hq : m₁ / p ^ (m₁.factorization p) = m₂ / p ^ (m₂.factorization p) := congrArg Prod.snd heq
      calc m₁ = m₁ / p ^ (m₁.factorization p) * p ^ (m₁.factorization p) := h1.symm
        _ = m₂ / p ^ (m₂.factorization p) * p ^ (m₂.factorization p) := by rw [hq, hk]
        _ = m₂ := h2
    have hsum_img :
        ∑ m ∈ smoothOver N (insert p P'), (m : ℝ) ^ (-σ) =
          ∑ x ∈ (smoothOver N (insert p P')).image f, ((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      set k := m.factorization p
      have hmul : (m : ℝ) = ((p : ℝ) ^ k) * ((m / p ^ k : ℕ) : ℝ) := by
        have hnat : m = p ^ k * (m / p ^ k) := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
        exact_mod_cast hnat
      rw [hmul, Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast (p : ℝ) k,
        ← Real.rpow_mul (le_of_lt hp_pos), mul_comm (k : ℝ) (-σ), Real.rpow_mul (le_of_lt hp_pos),
        Real.rpow_natCast]
    have hsub_img : (smoothOver N (insert p P')).image f ⊆
        Finset.range (N + 1) ×ˢ smoothOver N P' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hf_mem m hm
    have hgeom : ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-σ)) ^ k ≤
        1 / (1 - (p : ℝ) ^ (-σ)) := by
      rw [geom_sum_eq hr_lt1.ne]
      have hden_pos : 0 < 1 - (p : ℝ) ^ (-σ) := sub_pos.mpr hr_lt1
      have hrew : (((p : ℝ) ^ (-σ)) ^ (N + 1) - 1) / ((p : ℝ) ^ (-σ) - 1) =
          (1 - ((p : ℝ) ^ (-σ)) ^ (N + 1)) / (1 - (p : ℝ) ^ (-σ)) := by
        have h1 : (p : ℝ) ^ (-σ) - 1 = -(1 - (p : ℝ) ^ (-σ)) := by ring
        have h2 : ((p : ℝ) ^ (-σ)) ^ (N + 1) - 1 = -(1 - ((p : ℝ) ^ (-σ)) ^ (N + 1)) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
      have : 0 ≤ ((p : ℝ) ^ (-σ)) ^ (N + 1) := pow_nonneg hr_nn _
      linarith
    have hprod_nn : 0 ≤ ∏ q ∈ P', (1 / (1 - (q : ℝ) ^ (-σ))) := by
      refine Finset.prod_nonneg fun q hq => ?_
      have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (hP' q hq).one_lt
      have hq_lt1 : (q : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 hσ)
      exact div_nonneg zero_le_one (by linarith)
    rw [hsum_img, Finset.prod_insert hp]
    calc ∑ x ∈ (smoothOver N (insert p P')).image f, ((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ)
        ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ smoothOver N P', ((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ = (∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-σ)) ^ k) *
            (∑ m' ∈ smoothOver N P', (m' : ℝ) ^ (-σ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ (1 / (1 - (p : ℝ) ^ (-σ))) * (∏ q ∈ P', (1 / (1 - (q : ℝ) ^ (-σ)))) :=
          mul_le_mul hgeom (ih hP') (Finset.sum_nonneg fun _ _ => by positivity)
            (div_nonneg zero_le_one (by linarith))

/-- Elementary bound `∑_{k=1}^Z k^(-3/2) ≤ 5` reusing `sqrt_div_mul_succ_le_telescope`. -/
private lemma sum_rpow_neg_three_halves_le (Z : ℕ) :
    ∑ k ∈ Finset.Icc 1 Z, (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 5 := by
  rcases eq_or_ne Z 0 with rfl | hZ0
  · simp
  have hZ1 : 1 ≤ Z := Nat.one_le_iff_ne_zero.mpr hZ0
  have hsplit : Finset.Icc 1 Z = insert 1 ((Finset.Icc 1 (Z - 1)).image (fun d => d + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
    · intro hk
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨d, ⟨hd1, hd2⟩, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : ((1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by simp
  rw [h1, Finset.sum_image (fun a _ b _ h => by omega)]
  have hterm : ∀ d ∈ Finset.Icc 1 (Z - 1),
      ((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 * (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd'.1
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hs1_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd1_pos
    have hrpow_eq : ((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        1 / (((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1)) := by
      push_cast
      rw [Real.rpow_neg (le_of_lt hd1_pos), one_div]
      congr 1
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hd1_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow_eq]
    have hle1 : 1 / (((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1)) ≤
        Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) := by
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd_pos)
      have hrew : Real.sqrt d / ((d : ℝ) * ((d : ℝ) + 1)) =
          1 / (((d : ℝ) + 1) * Real.sqrt d) := by
        field_simp [hs_pos.ne', hd_pos.ne', hd1_pos.ne']
        nlinarith [hsq]
      rw [hrew]
      refine one_div_le_one_div_of_le (mul_pos hd1_pos hs_pos) ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (le_of_lt hd1_pos)
    exact hle1.trans (sqrt_div_mul_succ_le_telescope hd'.1)
  have hsum_le : ∑ d ∈ Finset.Icc 1 (Z - 1), ((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgen (k : ℕ) : ∑ d ∈ Finset.Icc 1 k,
        (1 / Real.sqrt d - 1 / Real.sqrt ((d : ℝ) + 1)) = 1 - 1 / Real.sqrt ((k : ℝ) + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
        push_cast; ring
    rw [hgen (Z - 1)]
    have hnn : 0 ≤ 1 / Real.sqrt (((Z - 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  linarith

/-- Rankin's trick logarithmic upper bound on `|smoothFinset N Z|`. -/
private lemma log_smoothFinset_card_le {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ M : ℕ, 1 ≤ M → |mertensFirst M - Real.log M| ≤ K)
    {N Z T : ℕ} (hN : 2 ≤ N) (hZ : 2 ≤ Z)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4)
    (hT2 : 2 ≤ T) (hTZ : T ≤ Z) (hT_le : (T : ℝ) ≤ Real.exp (1 / α)) :
    Real.log ((smoothFinset N Z).card : ℝ) ≤
      (1 - α) * Real.log N +
        (Real.log (Real.log Z) - Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2) +
        Real.exp 1 * (1 + K * α) +
        (Z : ℝ) ^ α * (Real.log (Real.log Z) - Real.log (Real.log T) + (3 * K + 1) / Real.log T) +
        15 := by
  set σ : ℝ := 1 - α
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have h1_mem : 1 ∈ smoothFinset N Z := by
    simp only [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, by simp⟩
  have hcard_pos : (0 : ℝ) < ((smoothFinset N Z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
  set P := (Finset.Icc 1 Z).filter Nat.Prime
  -- Step 1: Rankin's inequality `|S| ≤ N^σ * ∑_{m ∈ S} m^(-σ) ≤ N^σ * ∏_{p ∈ P} (1 - p^(-σ))⁻¹`
  have hrankin : ((smoothFinset N Z).card : ℝ) ≤
      (N : ℝ) ^ σ * ∏ p ∈ P, (1 / (1 - (p : ℝ) ^ (-σ))) := by
    have h1 : ((smoothFinset N Z).card : ℝ) ≤
        (N : ℝ) ^ σ * ∑ m ∈ smoothFinset N Z, (m : ℝ) ^ (-σ) := by
      rw [Finset.mul_sum]
      calc ((smoothFinset N Z).card : ℝ) = ∑ _m ∈ smoothFinset N Z, (1 : ℝ) := by simp
        _ ≤ ∑ m ∈ smoothFinset N Z, (N : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm'.1
            have hm_le : (m : ℝ) ≤ N := by exact_mod_cast hm'.2
            have hpow : (m : ℝ) ^ σ ≤ (N : ℝ) ^ σ :=
              Real.rpow_le_rpow (le_of_lt hm_pos) hm_le (le_of_lt hσ_pos)
            rw [Real.rpow_neg (le_of_lt hm_pos), ← div_eq_mul_inv, one_le_div (by positivity)]
            exact hpow
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [smoothFinset_eq_smoothOver]
    exact sum_rpow_neg_smoothOver_le_prod N P (fun p hp => (Finset.mem_filter.mp hp).2) hσ_pos
  -- Step 2: Take logs and bound `log (1 / (1 - p^(-σ))) ≤ p^(-σ) + 3 * p^(-3/2)`
  have htwo_pow : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have hlt4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(3 / 4 : ℝ) * (4 : ℕ) = -3 := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hgt
    push Not at hgt
    have : (2 / 3 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 / (1 - (p : ℝ) ^ (-σ))) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_lt1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by exact_mod_cast hp_prime.pos.le)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp_prime.one_lt) hσ_pos)
    exact div_pos zero_lt_one (by linarith)
  have hlog_rankin : Real.log ((smoothFinset N Z).card : ℝ) ≤
      σ * Real.log N + ∑ p ∈ P, Real.log (1 / (1 - (p : ℝ) ^ (-σ))) := by
    have hlog := Real.log_le_log hcard_pos hrankin
    rw [Real.log_mul (by positivity) hprod_pos.ne', Real.log_rpow hN_pos, Real.log_prod] at hlog
    · exact hlog
    · intro p hp
      have hp_prime := (Finset.mem_filter.mp hp).2
      have hp_lt1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by exact_mod_cast hp_prime.pos.le)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp_prime.one_lt) hσ_pos)
      exact (div_pos zero_lt_one (by linarith)).ne'
  have hterm_log : ∀ p ∈ P, Real.log (1 / (1 - (p : ℝ) ^ (-σ))) ≤
      (1 : ℝ) / p + ((p : ℝ) ^ α - 1) / p + 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hx_le : (p : ℝ) ^ (-σ) ≤ 2 / 3 := by
      calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
        _ ≤ 2 / 3 := htwo_pow
    have h1mx : (1 / 3 : ℝ) ≤ 1 - (p : ℝ) ^ (-σ) := by linarith
    have hlog1 : Real.log (1 / (1 - (p : ℝ) ^ (-σ))) ≤
        (p : ℝ) ^ (-σ) + ((p : ℝ) ^ (-σ)) ^ 2 / (1 - (p : ℝ) ^ (-σ)) := by
      have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - (p : ℝ) ^ (-σ)) by positivity)
      have halg : 1 / (1 - (p : ℝ) ^ (-σ)) - 1 =
          (p : ℝ) ^ (-σ) + ((p : ℝ) ^ (-σ)) ^ 2 / (1 - (p : ℝ) ^ (-σ)) := by
        have hne : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have hsplit_p : (p : ℝ) ^ (-σ) = (1 : ℝ) / p + ((p : ℝ) ^ α - 1) / p := by
      have hexp : -σ = α - 1 := by dsimp [σ]; ring
      rw [hexp, Real.rpow_sub hp_pos, Real.rpow_one]
      field_simp [hp_pos.ne']; ring
    have hsq_p : ((p : ℝ) ^ (-σ)) ^ 2 / (1 - (p : ℝ) ^ (-σ)) ≤ 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hsq_eq : ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (le_of_lt hp_pos)]
        congr 1; push_cast; ring
      have h2σ : (p : ℝ) ^ (-(2 * σ)) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [hsq_eq]
      calc (p : ℝ) ^ (-(2 * σ)) / (1 - (p : ℝ) ^ (-σ))
          ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) / (1 / 3) :=
            div_le_div₀ (by positivity) h2σ (by norm_num) h1mx
        _ = 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    linarith
  have hsum_log : ∑ p ∈ P, Real.log (1 / (1 - (p : ℝ) ^ (-σ))) ≤
      (∑ p ∈ P, (1 : ℝ) / p) + (∑ p ∈ P, ((p : ℝ) ^ α - 1) / p) +
        3 * ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (Finset.sum_le_sum hterm_log).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound piece A: `∑_{p ≤ Z} 1/p`
  have hpieceA : ∑ p ∈ P, (1 : ℝ) / p ≤
      Real.log (Real.log Z) - Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2 := by
    have hP_split : P = insert 2 ((Finset.Ioc 2 Z).filter Nat.Prime) := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hpZ⟩, hp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · have := hp.two_le; exact Or.inr ⟨⟨by omega, hpZ⟩, hp⟩
      · rintro (rfl | ⟨⟨hp2, hpZ⟩, hp⟩)
        · exact ⟨⟨by omega, hZ⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpZ⟩, hp⟩
    rw [hP_split, Finset.sum_insert (by simp)]
    have hm := mertens_second_interval_upper hK hM (a := 2) (b := Z) le_rfl hZ
    norm_num at hm ⊢
    linarith
  -- Bound piece B: `∑_{p ≤ Z} (p^α - 1)/p` split at `T`
  have hpieceB : ∑ p ∈ P, ((p : ℝ) ^ α - 1) / p ≤
      Real.exp 1 * (1 + K * α) +
        (Z : ℝ) ^ α * (Real.log (Real.log Z) - Real.log (Real.log T) + (3 * K + 1) / Real.log T) := by
    have hP_part : P = (Finset.Icc 1 T).filter Nat.Prime ∪ (Finset.Ioc T Z).filter Nat.Prime := by
      ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hp1, hpZ⟩, hp⟩
        by_cases hle : p ≤ T
        · exact Or.inl ⟨⟨hp1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpZ⟩, hp⟩
      · rintro (⟨⟨hp1, hle⟩, hp⟩ | ⟨⟨hgt, hpZ⟩, hp⟩)
        · exact ⟨⟨hp1, hle.trans hTZ⟩, hp⟩
        · exact ⟨⟨by omega, hpZ⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 T).filter Nat.Prime) ((Finset.Ioc T Z).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
    rw [hP_part, Finset.sum_union hdisj]
    have hB1 : ∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime, ((p : ℝ) ^ α - 1) / p ≤
        Real.exp 1 * (1 + K * α) := by
      have hterm1 : ∀ p ∈ (Finset.Icc 1 T).filter Nat.Prime,
          ((p : ℝ) ^ α - 1) / p ≤ (Real.exp 1 * α) * (Real.log p / p) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
        have hp_leT : (p : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).2
        have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.2.one_le)
        have hlogp_le : α * Real.log p ≤ 1 := by
          have h1 : Real.log p ≤ 1 / α := by
            calc Real.log p ≤ Real.log (Real.exp (1 / α)) :=
                  Real.log_le_log hp_pos (hp_leT.trans hT_le)
              _ = 1 / α := Real.log_exp _
          have := mul_le_mul_of_nonneg_left h1 (le_of_lt hα_pos)
          rw [mul_one_div_cancel hα_pos.ne'] at this
          exact this
        have hexp_le : (p : ℝ) ^ α - 1 ≤ Real.exp 1 * (α * Real.log p) := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log p) α]
          set x := α * Real.log p
          have hx_nn : 0 ≤ x := mul_nonneg (le_of_lt hα_pos) hlogp_nn
          have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          have hexp_pos : 0 < Real.exp x := Real.exp_pos x
          have h2 : Real.exp x * (1 - x) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          have h3 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hlogp_le
          have h4 : x * Real.exp x ≤ x * Real.exp 1 := mul_le_mul_of_nonneg_left h3 hx_nn
          linarith
        have hdiv := div_le_div_of_nonneg_right hexp_le (le_of_lt hp_pos)
        linarith [show Real.exp 1 * (α * Real.log p) / p = (Real.exp 1 * α) * (Real.log p / p) by ring]
      refine (Finset.sum_le_sum hterm1).trans ?_
      rw [← Finset.mul_sum]
      change (Real.exp 1 * α) * mertensFirst T ≤ Real.exp 1 * (1 + K * α)
      have hMT := (abs_le.mp (hM T (by omega))).2
      have hlogT : Real.log T ≤ 1 / α := by
        have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
        calc Real.log T ≤ Real.log (Real.exp (1 / α)) := Real.log_le_log hTpos hT_le
          _ = 1 / α := Real.log_exp _
      have hmul_MT : α * mertensFirst T ≤ 1 + K * α := by
        have h1 : mertensFirst T ≤ 1 / α + K := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hα_pos)
        rw [mul_add, mul_one_div_cancel hα_pos.ne'] at h2
        linarith
      calc (Real.exp 1 * α) * mertensFirst T = Real.exp 1 * (α * mertensFirst T) := by ring
        _ ≤ Real.exp 1 * (1 + K * α) :=
            mul_le_mul_of_nonneg_left hmul_MT (le_of_lt (Real.exp_pos 1))
    have hB2 : ∑ p ∈ (Finset.Ioc T Z).filter Nat.Prime, ((p : ℝ) ^ α - 1) / p ≤
        (Z : ℝ) ^ α * (Real.log (Real.log Z) - Real.log (Real.log T) + (3 * K + 1) / Real.log T) := by
      have hterm2 : ∀ p ∈ (Finset.Ioc T Z).filter Nat.Prime,
          ((p : ℝ) ^ α - 1) / p ≤ (Z : ℝ) ^ α * ((1 : ℝ) / p) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
        have hp_leZ : (p : ℝ) ≤ Z := by exact_mod_cast (Finset.mem_Ioc.mp hp'.1).2
        have hpow : (p : ℝ) ^ α ≤ (Z : ℝ) ^ α :=
          Real.rpow_le_rpow (le_of_lt hp_pos) hp_leZ (le_of_lt hα_pos)
        have hdiv : ((p : ℝ) ^ α - 1) / p ≤ (Z : ℝ) ^ α / p :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hp_pos)
        linarith [show (Z : ℝ) ^ α / p = (Z : ℝ) ^ α * ((1 : ℝ) / p) by ring]
      refine (Finset.sum_le_sum hterm2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mertens_second_interval_upper hK hM hT2 hTZ) (by positivity)
    linarith
  -- Bound piece C: `3 * ∑_{p ≤ Z} p^(-3/2) ≤ 15`
  have hpieceC : 3 * ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 15 := by
    have hsub : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 Z, (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have h5 := sum_rpow_neg_three_halves_le Z
    linarith
  linarith

/-! ## 6. Asymptotic Analysis & Main Theorem -/

private noncomputable def Lfn (n : ℕ) : ℝ :=
  Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_llog_nat : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_lllog_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_llog_nat

private lemma tendsto_Lfn_zero : Tendsto Lfn atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  unfold Lfn
  simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_llog_nat

private lemma tendsto_Lfn_mul_log : Tendsto (fun n : ℕ => Lfn n * Real.log (n : ℝ)) atTop atTop := by
  have hdiv : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_log_nat
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0),
        tendsto_llog_nat.eventually (eventually_gt_atTop 0)] with n h1 h2
      exact div_pos h2 h1
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)
    refine hinv.congr' ?_
    filter_upwards with n
    simp [inv_div]
  refine Filter.tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [tendsto_lllog_nat.eventually (eventually_ge_atTop 1),
    tendsto_log_nat.eventually (eventually_gt_atTop 0),
    tendsto_llog_nat.eventually (eventually_gt_atTop 0)] with n hlll hl hll
  have hrew : Lfn n * Real.log (n : ℝ) =
      Real.log (Real.log (Real.log (n : ℝ))) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    dsimp [Lfn]; ring
  rw [hrew]
  have hq_nn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    div_nonneg (le_of_lt hl) (le_of_lt hll)
  nlinarith

/-- Pointwise Rankin step with opaque parameters `n, Z, u, α` (avoids nested `set`-unfolding). -/
private lemma smoothFinset_rankin_step {K : ℝ} (hK_nn : 0 ≤ K)
    (hM : ∀ M : ℕ, 1 ≤ M → |mertensFirst M - Real.log M| ≤ K)
    {n Z : ℕ} (hn100 : 100 ≤ n) (hZ2 : 2 ≤ Z) (hZ_le_n : Z ≤ n)
    (hln : 100 ≤ Real.log (n : ℝ))
    (hlln_ge100 : 100 ≤ Real.log (Real.log (n : ℝ)))
    (hlln_geC : 4 * |-Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2 +
        Real.exp 1 * (1 + K) + 15| + 100 ≤ Real.log (Real.log (n : ℝ)))
    (hllln : 10 ≤ Real.log (Real.log (Real.log (n : ℝ))))
    {u α : ℝ}
    (hu_def : u = Real.log (n : ℝ) / Real.log (Z : ℝ))
    (hα_def : α = (Real.log u / 2) / Real.log (Z : ℝ))
    (hu_ge : 10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) ≤ u)
    (hu_le : u ≤ 20 * Real.log (Real.log (n : ℝ)))
    (hu_ge10 : 10 ≤ u)
    (hlogu_ge : (4 / 5 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log u)
    (hα_small : α ≤ 1 / (2 * (3 * K + 10)))
    (hsqrt_r : Real.sqrt (20 * Real.log (Real.log (n : ℝ))) *
      (Real.log (20 * Real.log (Real.log (n : ℝ))) + 1) / Real.log (Real.log (n : ℝ)) ≤ 1 / 2) :
    ((smoothFinset n Z).card : ℝ) < (n : ℝ) / (10 * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hllln_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by linarith
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hu_pos : 0 < u := by linarith
  have hlogu_ge8 : 8 ≤ Real.log u := by linarith
  have hlogu_pos : 0 < Real.log u := by linarith
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hα_le_quarter : α ≤ 1 / 4 := by
    have h1 : 1 / (2 * (3 * K + 10)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1_div_α_ge : 2 * (3 * K + 10) ≤ 1 / α := by
    rw [le_div_iff₀ hα_pos]
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * (3 * K + 10) by linarith)).mp hα_small
    linarith
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp (1 / α) := by
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  set T : ℕ := ⌊Real.exp (1 / α)⌋₊
  have hT2 : 2 ≤ T := Nat.le_floor (by push_cast; linarith)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_le_exp : (T : ℝ) ≤ Real.exp (1 / α) := Nat.floor_le (by positivity)
  have hTZ : T ≤ Z := by
    refine Nat.floor_le_of_le ?_
    have h1 : 1 / α ≤ Real.log (Z : ℝ) := by
      rw [hα_def, one_div_div, div_le_iff₀ (by linarith : 0 < Real.log u / 2)]
      nlinarith
    calc Real.exp (1 / α) ≤ Real.exp (Real.log (Z : ℝ)) := Real.exp_le_exp.mpr h1
      _ = (Z : ℝ) := Real.exp_log hZ_pos
  have hlogT_ge : 1 / (2 * α) ≤ Real.log (T : ℝ) := by
    have hT_half : Real.exp (1 / α) / 2 ≤ (T : ℝ) := by
      have hsub := Nat.sub_one_lt_floor (Real.exp (1 / α))
      linarith
    have h1 : Real.log (Real.exp (1 / α) / 2) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by positivity) hT_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at h1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hhalf_eq : 1 / α - 1 / (2 * α) = 1 / (2 * α) := by field_simp [hα_pos.ne']; ring
    have hhalf_ge : 1 ≤ 1 / (2 * α) := by
      have h2 : 1 / (2 * α) = (1 / α) / 2 := by ring
      linarith
    linarith
  have hlogT_pos : 0 < Real.log (T : ℝ) := by
    have h0 : 0 < 1 / (2 * α) := by positivity
    linarith
  have hrank := log_smoothFinset_card_le hK_nn hM (by omega : 2 ≤ n) hZ2 hα_pos hα_le_quarter
    hT2 hTZ hT_le_exp
  have hAu_eq : α * Real.log (n : ℝ) = (1 / 2 : ℝ) * u * Real.log u := by
    rw [hα_def, hu_def]; field_simp [hlogZ_pos.ne']
  have hAu_ge : 4 * Real.log (Real.log (n : ℝ)) ≤ α * Real.log (n : ℝ) := by
    rw [hAu_eq]
    have h1 : (1 / 2 : ℝ) * (10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) *
        ((4 / 5 : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) =
        4 * Real.log (Real.log (n : ℝ)) := by
      field_simp [hllln_pos.ne']; ring
    have h2 : (10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) *
        ((4 / 5 : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) ≤ u * Real.log u :=
      mul_le_mul hu_ge hlogu_ge (by positivity) (le_of_lt hu_pos)
    linarith
  have hZ_pow_α : (Z : ℝ) ^ α = Real.sqrt u := by
    rw [Real.rpow_def_of_pos hZ_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu_pos]
    congr 1
    rw [hα_def]
    field_simp [hlogZ_pos.ne']
  have hllZ_le_lln : Real.log (Real.log (Z : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlogZ_pos (Real.log_le_log hZ_pos (by exact_mod_cast hZ_le_n))
  have htail_bracket :
      Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (T : ℝ)) + (3 * K + 1) / Real.log (T : ℝ) ≤
        Real.log u + 1 := by
    have h1 : Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (T : ℝ)) ≤ Real.log u := by
      rw [← Real.log_div hlogZ_pos.ne' hlogT_pos.ne']
      refine Real.log_le_log (div_pos hlogZ_pos hlogT_pos) ?_
      calc Real.log (Z : ℝ) / Real.log (T : ℝ)
          ≤ Real.log (Z : ℝ) / (1 / (2 * α)) :=
            div_le_div_of_nonneg_left (le_of_lt hlogZ_pos) (by positivity) hlogT_ge
        _ = Real.log u := by rw [hα_def]; field_simp [hlogZ_pos.ne']
        _ ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h2 : (3 * K + 1) / Real.log (T : ℝ) ≤ 1 := by
      rw [div_le_one hlogT_pos]
      have hdiv2 : 1 / (2 * α) = (1 / α) / 2 := by ring
      linarith
    linarith
  have htail_bound :
      (Z : ℝ) ^ α *
          (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (T : ℝ)) + (3 * K + 1) / Real.log (T : ℝ)) ≤
        (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    rw [hZ_pow_α]
    have h1 : Real.sqrt u *
        (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (T : ℝ)) + (3 * K + 1) / Real.log (T : ℝ)) ≤
        Real.sqrt u * (Real.log u + 1) :=
      mul_le_mul_of_nonneg_left htail_bracket (Real.sqrt_nonneg u)
    have h2 : Real.sqrt u * (Real.log u + 1) ≤
        Real.sqrt (20 * Real.log (Real.log (n : ℝ))) *
          (Real.log (20 * Real.log (Real.log (n : ℝ))) + 1) :=
      mul_le_mul (Real.sqrt_le_sqrt hu_le)
        (by linarith [Real.log_le_log hu_pos hu_le]) (by linarith) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (20 * Real.log (Real.log (n : ℝ))) *
          (Real.log (20 * Real.log (Real.log (n : ℝ))) + 1) ≤
        (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) := by
      rwa [div_le_iff₀ hlln_pos] at hsqrt_r
    linarith
  have hKα : Real.exp 1 * (1 + K * α) ≤ Real.exp 1 * (1 + K) := by
    have hka : K * α ≤ K := by nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos 1))
  have hCconst_le : -Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2 +
      Real.exp 1 * (1 + K) + 15 ≤ (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hle := le_abs_self (-Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2 +
      Real.exp 1 * (1 + K) + 15)
    linarith
  have hlog_card_lt : Real.log ((smoothFinset n Z).card : ℝ) <
      Real.log ((n : ℝ) / (10 * Real.log (n : ℝ))) := by
    rw [Real.log_div hn_pos.ne' (by positivity), Real.log_mul (by norm_num) hln_pos.ne']
    have hlog10_lt : Real.log 10 < 10 := (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
    linarith
  exact (Real.log_lt_log_iff (by
    have h1_mem : 1 ∈ smoothFinset n Z := by
      simp only [smoothFinset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, by simp⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩) (by positivity)).mp hlog_card_lt

/-- Eventual upper bound `|smoothFinset n ⌊n^(Lfn n / 10)⌋₊| < n / (10 * log n)`. -/
private lemma smoothFinset_eventually_lt :
    ∀ᶠ n : ℕ in atTop,
      ((smoothFinset n ⌊(n : ℝ) ^ (Lfn n / 10)⌋₊).card : ℝ) < (n : ℝ) / (10 * Real.log (n : ℝ)) := by
  obtain ⟨K, hK_nn, hM⟩ := mertens_first
  -- Auxiliary eventual bounds for `Lfn n`, `log Z`, `u`, `α`, `T`
  have hllog_sq_div_log :
      Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (1 / 2 : ℝ))
        atTop (nhds 0) := h1.comp tendsto_log_nat
    have hsq := h2.mul h2
    rw [zero_mul] at hsq
    refine hsq.congr' ?_
    filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hl
    rw [div_mul_div_comm, ← sq, ← Real.rpow_add hl]
    norm_num
  have hllll_ratio :
      Tendsto (fun n : ℕ =>
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (Real.log (n : ℝ))))
        atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_lllog_nat
  have hsqrt_llog_ratio :
      Tendsto (fun n : ℕ =>
          Real.sqrt (20 * Real.log (Real.log (n : ℝ))) *
            (Real.log (20 * Real.log (Real.log (n : ℝ))) + 1) / Real.log (Real.log (n : ℝ)))
        atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => 20 * Real.log (Real.log (n : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_llog_nat
    have h3 : Tendsto (fun n : ℕ =>
        Real.log (20 * Real.log (Real.log (n : ℝ))) / (20 * Real.log (Real.log (n : ℝ))) ^ (1 / 2 : ℝ))
        atTop (nhds 0) := h1.comp h2
    have h4 : Tendsto (fun n : ℕ => (1 : ℝ) / (20 * Real.log (Real.log (n : ℝ))) ^ (1 / 2 : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp h2)
    have h5 := (h3.add h4).const_mul 20
    rw [add_zero, mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [tendsto_llog_nat.eventually (eventually_gt_atTop 0)] with n hll
    have hpos : 0 < 20 * Real.log (Real.log (n : ℝ)) := by positivity
    rw [Real.sqrt_eq_rpow]
    have hsq : ((20 * Real.log (Real.log (n : ℝ))) ^ (1 / 2 : ℝ)) ^ 2 = 20 * Real.log (Real.log (n : ℝ)) := by
      rw [sq, ← Real.rpow_add hpos]; norm_num
    have hsne : (20 * Real.log (Real.log (n : ℝ))) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have hllne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll.ne'
    field_simp [hsne, hllne]
    rw [hsq]
  set Cconst : ℝ :=
    -Real.log (Real.log 2) + (3 * K + 1) / Real.log 2 + 1 / 2 + Real.exp 1 * (1 + K) + 15
  have hev_all : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧
      Real.log (n : ℝ) ≥ 100 ∧
      Real.log (Real.log (n : ℝ)) ≥ max 100 (4 * |Cconst| + 100) ∧
      Real.log (Real.log (Real.log (n : ℝ))) ≥ 10 ∧
      Lfn n ≤ 1 / 2 ∧
      Lfn n * Real.log (n : ℝ) ≥ 40 * (Real.log 2 + 10) ∧
      (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) ≤ 1 / (1600 * (3 * K + 10)) ∧
      Real.log (Real.log (Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (Real.log (n : ℝ))) ≤ 1 / 5 ∧
      Real.sqrt (20 * Real.log (Real.log (n : ℝ))) *
        (Real.log (20 * Real.log (Real.log (n : ℝ))) + 1) / Real.log (Real.log (n : ℝ)) ≤ 1 / 2 := by
    filter_upwards [
      eventually_ge_atTop 100,
      tendsto_log_nat.eventually (eventually_ge_atTop 100),
      tendsto_llog_nat.eventually (eventually_ge_atTop (max 100 (4 * |Cconst| + 100))),
      tendsto_lllog_nat.eventually (eventually_ge_atTop 10),
      tendsto_Lfn_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_Lfn_mul_log.eventually (eventually_ge_atTop (40 * (Real.log 2 + 10))),
      hllog_sq_div_log.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (1600 * (3 * K + 10)))),
      hllll_ratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
      hsqrt_llog_ratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        n h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  filter_upwards [hev_all] with n ⟨hn100, hln, hlln, hllln, hLle, hLmul, hsqdiv, hllll, hsqrt_r⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlln_ge100 : 100 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hlln
  have hlln_geC : 4 * |Cconst| + 100 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hlln
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hllln_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by linarith
  have hL_pos : 0 < Lfn n := div_pos hllln_pos hlln_pos
  set Z : ℕ := ⌊(n : ℝ) ^ (Lfn n / 10)⌋₊
  have hz_pow_eq : (n : ℝ) ^ (Lfn n / 10) = Real.exp (Lfn n * Real.log (n : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hz_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (Lfn n / 10) := by
    rw [hz_pow_eq]
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hZ2 : 2 ≤ Z := Nat.le_floor (by push_cast; linarith)
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hZ_le_n : Z ≤ n := by
    refine Nat.floor_le_of_le ?_
    calc (n : ℝ) ^ (Lfn n / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      _ = n := Real.rpow_one _
  have hZ_le_pow : (Z : ℝ) ≤ (n : ℝ) ^ (Lfn n / 10) := Nat.floor_le (by positivity)
  have hZ_ge_half : (n : ℝ) ^ (Lfn n / 10) / 2 ≤ (Z : ℝ) := by
    have := Nat.sub_one_lt_floor ((n : ℝ) ^ (Lfn n / 10)); linarith
  have hlogZ_le : Real.log (Z : ℝ) ≤ (Lfn n / 10) * Real.log (n : ℝ) := by
    calc Real.log (Z : ℝ) ≤ Real.log ((n : ℝ) ^ (Lfn n / 10)) := Real.log_le_log hZ_pos hZ_le_pow
      _ = (Lfn n / 10) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hlogZ_ge : (Lfn n / 20) * Real.log (n : ℝ) ≤ Real.log (Z : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ (Lfn n / 10) / 2) ≤ Real.log (Z : ℝ) :=
      Real.log_le_log (by positivity) hZ_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn_pos] at h1
    linarith
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := by
    have : 0 < (Lfn n / 20) * Real.log (n : ℝ) := by positivity
    linarith
  set u : ℝ := Real.log (n : ℝ) / Real.log (Z : ℝ)
  have hu_ge : 10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) ≤ u := by
    dsimp [u]
    rw [div_le_div_iff₀ hllln_pos hlogZ_pos]
    have h1 : (Lfn n / 10) * Real.log (n : ℝ) * (10 * Real.log (Real.log (n : ℝ))) =
        Real.log (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      dsimp [Lfn]; field_simp [hlln_pos.ne']
    nlinarith [hlogZ_le, hlln_pos]
  have hu_le : u ≤ 20 * Real.log (Real.log (n : ℝ)) := by
    dsimp [u]
    rw [div_le_iff₀ hlogZ_pos]
    have h1 : 20 * Real.log (Real.log (n : ℝ)) * ((Lfn n / 20) * Real.log (n : ℝ)) =
        Real.log (Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      dsimp [Lfn]; field_simp [hlln_pos.ne']
    have h2 : Real.log (n : ℝ) ≤ Real.log (Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hlogZ_ge (by positivity : (0 : ℝ) ≤ 20 * Real.log (Real.log (n : ℝ)))
    linarith
  have hu_ge10 : 10 ≤ u := by
    have hratio : 1 ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) := by
      rw [one_le_div hllln_pos]
      exact (Real.log_le_sub_one_of_pos hlln_pos).trans (by linarith)
    have hmul : 10 * 1 ≤ 10 * (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hratio (by norm_num)
    have hrew : 10 * (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) =
        10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) := by ring
    linarith
  have hu_pos : 0 < u := by linarith
  have hlogu_ge : (4 / 5 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log u := by
    have h1 : Real.log (10 * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) ≤
        Real.log u :=
      Real.log_le_log (by positivity) hu_ge
    rw [Real.log_div (by positivity) hllln_pos.ne', Real.log_mul (by norm_num) hlln_pos.ne'] at h1
    have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have hllll_le : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤
        (1 / 5 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      rwa [div_le_iff₀ hllln_pos] at hllll
    linarith
  have hα_small : (Real.log u / 2) / Real.log (Z : ℝ) ≤ 1 / (2 * (3 * K + 10)) := by
    have hlogZ_lo2 : Real.log (n : ℝ) / (20 * Real.log (Real.log (n : ℝ))) ≤ Real.log (Z : ℝ) := by
      have h1 : Lfn n / 20 * Real.log (n : ℝ) =
          Real.log (Real.log (Real.log (n : ℝ))) * (Real.log (n : ℝ) / (20 * Real.log (Real.log (n : ℝ)))) := by
        dsimp [Lfn]; ring
      have hq_nn : 0 ≤ Real.log (n : ℝ) / (20 * Real.log (Real.log (n : ℝ))) := by positivity
      nlinarith [hlogZ_ge]
    have hA_le : Real.log u / 2 ≤ 20 * Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      linarith
    have hα_le1 : (Real.log u / 2) / Real.log (Z : ℝ) ≤
        400 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) := by
      calc (Real.log u / 2) / Real.log (Z : ℝ)
          ≤ (20 * Real.log (Real.log (n : ℝ))) / (Real.log (n : ℝ) / (20 * Real.log (Real.log (n : ℝ)))) :=
            div_le_div₀ (by positivity) hA_le (by positivity) hlogZ_lo2
        _ = 400 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) := by
            field_simp [hln_pos.ne', hlln_pos.ne']; ring
    have hbound : 400 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) ≤
        400 * (1 / (1600 * (3 * K + 10))) := mul_le_mul_of_nonneg_left hsqdiv (by norm_num)
    have hsimp : 400 * (1 / (1600 * (3 * K + 10))) = 1 / (4 * (3 * K + 10)) := by
      have hne : (3 * K + 10 : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    have h2le4 : 1 / (4 * (3 * K + 10)) ≤ 1 / (2 * (3 * K + 10)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  exact smoothFinset_rankin_step hK_nn hM hn100 hZ2 hZ_le_n hln hlln_ge100 hlln_geC hllln
    rfl rfl hu_ge hu_le hu_ge10 hlogu_ge hα_small hsqrt_r

/-- Main constructive step: `Erdos688Prop n (Lfn n / 100000)` holds for all sufficiently large `n`. -/
private lemma eventually_erdos688Prop_c0 :
    ∀ᶠ n : ℕ in atTop, Erdos688Prop n (Lfn n / 100000) := by
  obtain ⟨K, hK_nn, hM⟩ := mertens_first
  -- Eventual bounds on the four cutoffs `Y₀ < Y₁ < Z < n / 3 < n` and Mertens lower bounds
  have hev_setup : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧
      0 < Lfn n ∧
      Lfn n ≤ 1 / 2 ∧
      Lfn n * Real.log (n : ℝ) ≥ 1000000 * (3 * K + 20) ∧
      (n : ℝ) ^ (Lfn n / 10) ≤ (n : ℝ) / 4 := by
    have hpow_le : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (Lfn n / 10) ≤ (n : ℝ) / 4 := by
      filter_upwards [eventually_ge_atTop 16,
        tendsto_Lfn_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hL
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h1 : (n : ℝ) ^ (Lfn n / 10) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 4 := by
        rw [← Real.sqrt_eq_rpow]
        have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (le_of_lt hn_pos)
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      exact h1.trans h2
    filter_upwards [
      eventually_ge_atTop 100,
      tendsto_llog_nat.eventually (eventually_gt_atTop 0),
      tendsto_lllog_nat.eventually (eventually_gt_atTop 0),
      tendsto_Lfn_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_Lfn_mul_log.eventually (eventually_ge_atTop (1000000 * (3 * K + 20))),
      hpow_le] with n hn hll hlll hLle hLmul hple
    exact ⟨hn, div_pos hlll hll, hLle, hLmul, hple⟩
  filter_upwards [hev_setup, card_primes_Ioc_third_eventually_ge, smoothFinset_eventually_lt] with
    n ⟨hn100, hL_pos, hL_le, hLmul, hpow_le⟩ hP3_card hS_card
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set ε : ℝ := Lfn n / 100000
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  set Y₀ : ℕ := ⌊(n : ℝ) ^ ε⌋₊
  set Y₁ : ℕ := ⌊(n : ℝ) ^ (100 * ε)⌋₊
  set Z : ℕ := ⌊(n : ℝ) ^ (10000 * ε)⌋₊
  set M : ℕ := n / 3
  have hZ_eq : Z = ⌊(n : ℝ) ^ (Lfn n / 10)⌋₊ := by
    dsimp [Z, ε]; congr 2; ring
  rw [← hZ_eq] at hS_card
  -- Verify `2 ≤ Y₀ ≤ Y₁ ≤ Z ≤ M ≤ n` and Mertens' second lower bound `≥ 2` on `(Y₀, Y₁]` and `(Y₁, Z]`
  have hε_log : 10 * (3 * K + 20) ≤ ε * Real.log (n : ℝ) := by dsimp [ε]; linarith
  have hlog_floor_bounds : ∀ c : ℝ, 1 ≤ c →
      2 ≤ ⌊(n : ℝ) ^ (c * ε)⌋₊ ∧
      (c * ε * Real.log (n : ℝ)) / 2 ≤ Real.log ((⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) : ℝ) ∧
      Real.log ((⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) : ℝ) ≤ c * ε * Real.log (n : ℝ) := by
    intro c hc
    have hcε_log : 10 * (3 * K + 20) ≤ c * ε * Real.log (n : ℝ) := by nlinarith
    have hpow_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (c * ε) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hf2 : 2 ≤ ⌊(n : ℝ) ^ (c * ε)⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hf_pos : (0 : ℝ) < (⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) := by exact_mod_cast (by omega : 0 < ⌊(n : ℝ) ^ (c * ε)⌋₊)
    have hf_half : (n : ℝ) ^ (c * ε) / 2 ≤ (⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) := by
      have := Nat.sub_one_lt_floor ((n : ℝ) ^ (c * ε)); linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlo : (c * ε * Real.log (n : ℝ)) / 2 ≤ Real.log ((⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hf_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn_pos] at h1
      linarith [h1, hlog2_le1, hcε_log, hK_nn]
    have hhi : Real.log ((⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) : ℝ) ≤ c * ε * Real.log (n : ℝ) := by
      calc Real.log ((⌊(n : ℝ) ^ (c * ε)⌋₊ : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ (c * ε)) := Real.log_le_log hf_pos (Nat.floor_le (by positivity))
        _ = c * ε * Real.log (n : ℝ) := Real.log_rpow hn_pos _
    exact ⟨hf2, hlo, hhi⟩
  have hB0 := hlog_floor_bounds 1 le_rfl
  simp only [one_mul] at hB0
  have hB1 := hlog_floor_bounds 100 (by norm_num)
  have hB2 := hlog_floor_bounds 10000 (by norm_num)
  have hY0_le_Y1 : Y₀ ≤ Y₁ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
  have hY1_le_Z : Y₁ ≤ Z :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
  have hZ_le_M : Z ≤ M := by
    rw [hZ_eq]
    refine Nat.floor_le_of_le ?_
    have hnat : (n : ℝ) / 4 ≤ (M : ℝ) := by
      have h1 : n < 3 * (n / 3 + 1) := Nat.lt_mul_div_succ n (by norm_num)
      have h2 : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast h1
      have hn100r : (100 : ℝ) ≤ n := by exact_mod_cast hn100
      linarith
    exact hpow_le.trans hnat
  have hM_le_n : M ≤ n := Nat.div_le_self n 3
  -- Prove prime reciprocal sum `≥ 3/2` on both `(Y₀, Y₁]` and `(Y₁, Z]`, giving `exp(-sum) < 1/4`
  have hexp_neg15 : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
    -- `exp(3/2) > 4 ⇔ 3/2 > log 4 = 2 * log 2`! Since `log 2 < 0.7`, `2 * log 2 < 1.4 < 1.5`!
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog4_lt : Real.log 4 < 3 / 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]; norm_num; linarith
    have h4_lt : (4 : ℝ) < Real.exp (3 / 2) := by
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (3 / 2) := Real.exp_lt_exp.mpr hlog4_lt
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; exact h4_lt
  have hsum_ge_15 : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      5 * (3 * K + 20) ≤ Real.log (a : ℝ) →
      32 * Real.log (a : ℝ) ≤ Real.log (b : ℝ) →
      (3 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p := by
    intro a b ha hab hla hratio
    have hla_pos : 0 < Real.log (a : ℝ) := by linarith
    have hlb_pos : 0 < Real.log (b : ℝ) := by linarith
    have hlow := mertens_second_interval_lower hK_nn hM ha hab
    have hlog32 : 5 * (0.693 : ℝ) < Real.log 32 := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have hll_diff : Real.log 32 ≤ Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
      rw [← Real.log_div hlb_pos.ne' hla_pos.ne']
      exact Real.log_le_log (by norm_num) ((le_div_iff₀ hla_pos).mpr hratio)
    have herr_le : (3 * K + 1) / Real.log (a : ℝ) ≤ 1 / 5 := by
      rw [div_le_iff₀ hla_pos]; linarith
    linarith
  have hsum_P2a : (3 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Ioc Y₀ Y₁).filter Nat.Prime, (1 : ℝ) / p :=
    hsum_ge_15 Y₀ Y₁ hB0.1 hY0_le_Y1 (by linarith [hB0.2.1]) (by linarith [hB0.2.2, hB1.2.1])
  have hsum_P2b : (3 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Ioc Y₁ Z).filter Nat.Prime, (1 : ℝ) / p :=
    hsum_ge_15 Y₁ Z hB1.1 hY1_le_Z (by linarith [hB1.2.1]) (by linarith [hB1.2.2, hB2.2.1])
  -- Define the four disjoint prime sets
  set P₂a := (Finset.Ioc Y₀ Y₁).filter Nat.Prime
  set P₂b := (Finset.Ioc Y₁ Z).filter Nat.Prime
  set P₃ := (Finset.Ioc M n).filter Nat.Prime
  -- Stage 2a: Greedy cover of `P₃` using `P₂a`
  obtain ⟨a₂a, ha₂a⟩ := exists_greedy_cover P₂a P₃ (fun p hp => (Finset.mem_filter.mp hp).2.one_le)
  set U₁ := P₃.filter (fun q => ∀ p ∈ P₂a, ¬ (a₂a p ≡ q [MOD p]))
  set F₁ := P₃.filter (fun q => ∃ p ∈ P₂a, a₂a p ≡ q [MOD p])
  have hF1_card : (3 / 4 : ℝ) * (P₃.card : ℝ) ≤ (F₁.card : ℝ) := by
    have hsplit : F₁.card + U₁.card = P₃.card := by
      have hU1 : U₁ = P₃.filter (fun q => ¬ ∃ p ∈ P₂a, a₂a p ≡ q [MOD p]) := by
        ext q; simp [U₁]
      rw [hU1]
      exact Finset.card_filter_add_card_filter_not (s := P₃) _
    have hsplit_r : (F₁.card : ℝ) + (U₁.card : ℝ) = (P₃.card : ℝ) := by exact_mod_cast hsplit
    have hU1_le : (U₁.card : ℝ) ≤ (P₃.card : ℝ) * (1 / 4) := by
      calc (U₁.card : ℝ) ≤ (P₃.card : ℝ) * Real.exp (-(∑ p ∈ P₂a, (1 : ℝ) / p)) := ha₂a
        _ ≤ (P₃.card : ℝ) * Real.exp (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
        _ ≤ (P₃.card : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left (le_of_lt hexp_neg15) (Nat.cast_nonneg _)
    linarith
  -- Stage 2b: Greedy cover of `T₂ = F₁.image (fun q => 2 * q)` using `P₂b`
  set T₂ := F₁.image (fun q => 2 * q)
  have hT2_card : T₂.card = F₁.card :=
    Finset.card_image_of_injective F₁ (fun a b h => by omega)
  obtain ⟨a₂b, ha₂b⟩ := exists_greedy_cover P₂b T₂ (fun p hp => (Finset.mem_filter.mp hp).2.one_le)
  set F₂ := F₁.filter (fun q => ∃ p ∈ P₂b, a₂b p ≡ 2 * q [MOD p])
  have hF2_card : (1 / 2 : ℝ) * (P₃.card : ℝ) ≤ (F₂.card : ℝ) := by
    set U₂ := T₂.filter (fun x => ∀ p ∈ P₂b, ¬ (a₂b p ≡ x [MOD p]))
    set C₂ := T₂.filter (fun x => ∃ p ∈ P₂b, a₂b p ≡ x [MOD p])
    have hC2_eq : C₂ = F₂.image (fun q => 2 * q) := by
      ext x; simp only [C₂, T₂, F₂, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hex⟩; exact ⟨q, ⟨hq, hex⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hex⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hex⟩
    have hC2_card : C₂.card = F₂.card := by
      rw [hC2_eq, Finset.card_image_of_injective _ (fun a b h => by omega)]
    have hsplit : C₂.card + U₂.card = T₂.card := by
      have hU2 : U₂ = T₂.filter (fun x => ¬ ∃ p ∈ P₂b, a₂b p ≡ x [MOD p]) := by
        ext x; simp [U₂]
      rw [hU2]
      exact Finset.card_filter_add_card_filter_not (s := T₂) _
    have hsplit_r : (F₂.card : ℝ) + (U₂.card : ℝ) = (F₁.card : ℝ) := by
      rw [← hC2_card, ← hT2_card]; exact_mod_cast hsplit
    have hU2_le : (U₂.card : ℝ) ≤ (F₁.card : ℝ) * (1 / 4) := by
      calc (U₂.card : ℝ) ≤ (T₂.card : ℝ) * Real.exp (-(∑ p ∈ P₂b, (1 : ℝ) / p)) := ha₂b
        _ = (F₁.card : ℝ) * Real.exp (-(∑ p ∈ P₂b, (1 : ℝ) / p)) := by rw [hT2_card]
        _ ≤ (F₁.card : ℝ) * Real.exp (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
        _ ≤ (F₁.card : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left (le_of_lt hexp_neg15) (Nat.cast_nonneg _)
    linarith
  -- Stage 3: Compare `|smoothFinset n Z| ≤ |F₂|` and construct injection assignment `a₃`
  have hcard_le : (smoothFinset n Z).card ≤ F₂.card := by
    have hreal : ((smoothFinset n Z).card : ℝ) ≤ (F₂.card : ℝ) := by
      have h1 : (n : ℝ) / (10 * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (P₃.card : ℝ) := by
        have hrew : (n : ℝ) / (10 * Real.log (n : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) / (5 * Real.log (n : ℝ))) := by ring
        linarith [hP3_card]
      linarith [hS_card, h1, hF2_card]
    exact_mod_cast hreal
  obtain ⟨a₃, ha₃⟩ := exists_assign_of_card_le hcard_le
  -- Combine all assignments on the four disjoint prime intervals
  refine ⟨fun p => if p ≤ Y₁ then a₂a p else if p ≤ Z then a₂b p else if p ≤ M then 0
      else if p ∈ F₂ then a₃ p else 0, fun m hm1 hmn => ?_⟩
  have hY0_lt_coe : ∀ p : ℕ, Y₀ < p → (n : ℝ) ^ ε < (p : ℝ) := by
    intro p hp
    have h1 : (n : ℝ) ^ ε < (Y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (Y₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  -- Case split on whether `m` is `Z`-smooth
  by_cases hsm : m ∈ smoothFinset n Z
  · -- Case 1: `m` is `Z`-smooth → covered by `q ∈ F₂ ⊆ P₃`
    obtain ⟨q, hqF2, hqeq⟩ := ha₃ m hsm
    have hqF1 : q ∈ F₁ := (Finset.mem_filter.mp hqF2).1
    have hqP3 : q ∈ P₃ := (Finset.mem_filter.mp hqF1).1
    have hq' := Finset.mem_filter.mp hqP3
    have hq_Ioc := Finset.mem_Ioc.mp hq'.1
    have hq_gt_Y1 : ¬ q ≤ Y₁ := by omega
    have hq_gt_Z : ¬ q ≤ Z := by omega
    have hq_gt_M : ¬ q ≤ M := by omega
    refine ⟨q, hq'.2, hY0_lt_coe q (by omega), hq_Ioc.2, ?_⟩
    simp only [hq_gt_Y1, hq_gt_Z, hq_gt_M, hqF2, ↓reduceIte, hqeq]
    exact Nat.ModEq.refl m
  · -- Case 2: `m` has a prime factor `q > Z`
    have hex_q : ∃ q, q.Prime ∧ q ∣ m ∧ Z < q := by
      simp only [smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hsm
      push Not at hsm
      obtain ⟨q, hq, hqZ⟩ := hsm ⟨hm1, hmn⟩
      obtain ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
      exact ⟨q, hqp, hqm, hqZ⟩
    obtain ⟨q, hq_prime, hqm, hqZ⟩ := hex_q
    have hq_le_n : q ≤ n := (Nat.le_of_dvd hm1 hqm).trans hmn
    by_cases hqM : q ≤ M
    · -- Subcase 2a: `q ∈ (Z, M]` → covered by `a q = 0`
      have hq_gt_Y1 : ¬ q ≤ Y₁ := by omega
      have hq_gt_Z : ¬ q ≤ Z := by omega
      refine ⟨q, hq_prime, hY0_lt_coe q (by omega), hq_le_n, ?_⟩
      simp only [hq_gt_Y1, hq_gt_Z, hqM, ↓reduceIte]
      exact (Nat.modEq_zero_iff_dvd.mpr hqm).symm
    · -- Subcase 2b: `q ∈ P₃ = (M, n]` → either `q ∉ F₂` (`a q = 0`), or `q ∈ F₂` (`m = q` or `m = 2q`)
      by_cases hqF2 : q ∈ F₂
      · -- Since `M = n / 3 < q` and `m ≤ n`, `m = q` or `m = 2 * q`
        rcases hqm with ⟨k, rfl⟩
        have h3q : n < 3 * q := by
          have h1 : n < 3 * (M + 1) := Nat.lt_mul_div_succ n (by norm_num)
          omega
        have hk_ge1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        have hk_lt3 : k < 3 := by nlinarith
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl
        · -- `m = q`: covered by `p ∈ P₂a` since `q ∈ F₁`
          have hqF1 : q ∈ F₁ := (Finset.mem_filter.mp hqF2).1
          obtain ⟨p, hpP2a, hmod⟩ := (Finset.mem_filter.mp hqF1).2
          have hp' := Finset.mem_filter.mp hpP2a
          have hp_Ioc := Finset.mem_Ioc.mp hp'.1
          refine ⟨p, hp'.2, hY0_lt_coe p hp_Ioc.1, hp_Ioc.2.trans (hY1_le_Z.trans (hZ_le_M.trans hM_le_n)), ?_⟩
          simpa only [hp_Ioc.2, ↓reduceIte, mul_one] using hmod
        · -- `m = 2 * q`: covered by `p ∈ P₂b` since `q ∈ F₂`
          obtain ⟨p, hpP2b, hmod⟩ := (Finset.mem_filter.mp hqF2).2
          have hp' := Finset.mem_filter.mp hpP2b
          have hp_Ioc := Finset.mem_Ioc.mp hp'.1
          have hp_gt_Y1 : ¬ p ≤ Y₁ := by omega
          refine ⟨p, hp'.2, hY0_lt_coe p (by omega), hp_Ioc.2.trans (hZ_le_M.trans hM_le_n), ?_⟩
          simpa only [hp_gt_Y1, hp_Ioc.2, ↓reduceIte, mul_comm] using hmod
      · -- `q ∉ F₂` → covered by `a q = 0`
        have hq_gt_Y1 : ¬ q ≤ Y₁ := by omega
        have hq_gt_Z : ¬ q ≤ Z := by omega
        refine ⟨q, hq_prime, hY0_lt_coe q (by omega), hq_le_n, ?_⟩
        simp only [hq_gt_Y1, hq_gt_Z, hqM, hqF2, ↓reduceIte]
        exact (Nat.modEq_zero_iff_dvd.mpr hqm).symm

/-- **Erdős [Er80], p. 106 (Erdős Problem #688 lower bound):**
`(log (log (log n))) / (log (log n)) = O(epsilonFunction n)` as `n → ∞`. -/
theorem erdos_688.variants.lglglg_over_lglg_is_big_o :
    (fun (n : ℕ) ↦ (log (log (log (n : ℝ)))) / (log (log (n : ℝ))))
      =O[atTop] epsilonFunction := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100000, ?_⟩
  filter_upwards [
    eventually_ge_atTop 2,
    tendsto_llog_nat.eventually (eventually_gt_atTop 0),
    tendsto_lllog_nat.eventually (eventually_gt_atTop 0),
    eventually_erdos688Prop_c0] with n hn hll hlll hprop
  have hL_nn : 0 ≤ Lfn n := div_nonneg (le_of_lt hlll) (le_of_lt hll)
  have hle : Lfn n / 100000 ≤ epsilonFunction n :=
    le_csSup (bddAbove_erdos688Prop hn) hprop
  have heps_nn : 0 ≤ epsilonFunction n := le_trans (by linarith) hle
  change ‖Lfn n‖ ≤ 100000 * ‖epsilonFunction n‖
  rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg heps_nn]
  linarith

end Erdos688
