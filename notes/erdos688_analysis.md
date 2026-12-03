# Erdős Problem #688 (Part II): Analytical & Computational Investigation of $\varepsilon_n = o(1)$

## 1. Problem Formulation

Following Google DeepMind's `FormalConjectures/ErdosProblems/688.lean`, for $n \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$, define:

```lean
def Erdos688Prop (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (a : ℕ → ℕ), ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∃ (p : ℕ), p.Prime ∧ (n : ℝ)^ε < p ∧ p ≤ n ∧
      a p ≡ m [MOD p]

noncomputable def epsilonFunction (n : ℕ) : ℝ := sSup {ε : ℝ | Erdos688Prop n ε}
```

Equivalently, let $P(n, \varepsilon) = \{p \text{ prime} : n^{\varepsilon} < p \le n\}$ and, for a choice of residue classes $a_p \in \mathbb{Z}/p\mathbb{Z}$, let
$$S_p = \{m \in \{1, \dots, n\} : m \equiv a_p \pmod{p}\}.$$
Then `Erdos688Prop n ε` holds if and only if there exists a choice $\{a_p\}_{p \in P(n,\varepsilon)}$ such that
$$\{1, \dots, n\} = \bigcup_{p \in P(n, \varepsilon)} S_p.$$
Part II of Erdős Problem #688 asks whether
$$\varepsilon_n = o(1) \qquad \text{as } n \to \infty,$$
i.e. whether `epsilonFunction =o[atTop] (fun _ ↦ (1 : ℝ))`.

---

## 2. Unconditional Lean 4 Results (`proofs/upper_bound.lean`)

In `proofs/upper_bound.lean`, we formalized and kernel-verified (0 `sorry`, 0 `axiom`, 0 `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Structural properties:**
   - Downward monotonicity (`erdos688Prop_anti`): if $n \ge 1$ and $\varepsilon_1 \le \varepsilon_2$, then `Erdos688Prop n ε₂ → Erdos688Prop n ε₁`.
   - Non-negativity and upper boundedness for $n \ge 2$ (`erdos688Prop_lt_one`, `bddAbove_erdos688Prop`, `erdos688Prop_zero_of_exists`, `epsilonFunction_nonneg`, `epsilonFunction_le_one`):
     $$0 \le \varepsilon_n \le 1 \quad (n \ge 2), \qquad \text{and } \varepsilon < 1 \text{ whenever } \mathrm{Erdos688Prop}(n, \varepsilon).$$
   - Exact ceiling and floor+1 covering inequalities (`card_modEq_Icc_le_ceil`, `erdos688Prop_card_le_sum_ceil`, `erdos688Prop_card_le_sum_div_add_one`, `erdos688Prop_one_le_sum_inv_add_pi`):
     $$n \le \sum_{\substack{p \text{ prime} \\ n^\varepsilon < p \le n}} \left(\left\lfloor \frac{n-1}{p} \right\rfloor + 1\right) \le \sum_{\substack{p \text{ prime} \\ n^\varepsilon < p \le n}} \left(\left\lfloor \frac{n}{p} \right\rfloor + 1\right),$$
     and in real density form for $n \ge 1$:
     $$1 \le \sum_{\substack{p \text{ prime} \\ \lfloor n^\varepsilon \rfloor < p \le n}} \frac{1}{p} + \frac{\pi(n)}{n}.$$

2. **Self-contained elementary Mertens theorems (no integrals):**
   - **Mertens' First Theorem (`mertens_first`):** Combining the Legendre–Chebyshev identity $\sum_{k=1}^N \log k = \sum_{d=1}^N \lfloor N/d \rfloor \Lambda(d)$, the elementary bound $N \log N - N \le \log(N!) \le N \log N$ (from $N^N / N! \le e^N$), Chebyshev's bound $\psi(N) \le (\log 4 + 4) N$, and discrete summation by parts on $\psi(k) - \theta(k) \le C \sqrt{k}$ yields a constant $K \ge 0$ such that
     $$\left|\sum_{\substack{p \le N \\ p \text{ prime}}} \frac{\log p}{p} - \log N\right| \le K \qquad \forall N \ge 1.$$
   - **Mertens' Second Theorem on intervals (`mertens_second_interval_upper`):** Purely discrete summation by parts on $(a, b]$ ($2 \le a \le b$) and the inequality $1 - \frac{\log k}{\log(k+1)} \le \log\log(k+1) - \log\log k$ yield
     $$\sum_{\substack{a < p \le b \\ p \text{ prime}}} \frac{1}{p} \le \log\log b - \log\log a + \frac{3K + 1}{\log a}.$$

3. **Main unconditional asymptotic upper bound (`not_erdos688Prop_eventually`, `eventually_epsilonFunction_le`, `limsup_epsilonFunction_le_exp_neg_one`):**
   Since $\log\log n - \log\log \lfloor n^c \rfloor \to \log(1/c)$ and $\pi(n)/n = O(1/\log n) \to 0$, for every $c > e^{-1} \approx 0.367879$, $\log(1/c) < 1$ refutes the density covering inequality for all sufficiently large $n$. Hence:
   $$\forall c > e^{-1},\quad \forall^\infty n,\ \varepsilon_n \le c, \qquad\text{and}\qquad \limsup_{n \to \infty} \varepsilon_n \le e^{-1}.$$

---

## 3. Known Lower Bounds & Heuristics

- **Erdős's lower bound (Erdős 1979/1980):** Choosing $a_p = 0$ for all primes $p \in (n^\varepsilon, n]$ leaves exactly the $n^\varepsilon$-smooth numbers in $[1, n]$, whose count is $\Psi(n, n^\varepsilon) \sim \rho(1/\varepsilon)\, n$ (where $\rho$ is the Dickman function). For fixed $\varepsilon > 0$, $\rho(1/\varepsilon) > 0$ (for example, $\rho(e) \approx 0.0884$, $\rho(3) \approx 0.0486$), so $a_p = 0$ alone never covers $[1, n]$. However, by taking $\varepsilon \to 0$ slowly so that $\Psi(n, n^\varepsilon)$ is smaller than the number of available large primes (and shifting residual elements using Rankin-style constructions), Erdős proved
  $$\varepsilon_n \gg \frac{\log\log\log n}{\log\log n}.$$
  *(Part I of Erdős #688 asks whether this lower bound can be improved, or whether $\varepsilon_n \asymp \frac{\log\log\log n}{\log\log n}$.)*
- **Random-shift heuristic:** If the residue classes $a_p$ are chosen independently and uniformly at random, the expected fraction of uncovered integers in $[1, n]$ is
  $$\prod_{\substack{p \text{ prime} \\ n^\varepsilon < p \le n}} \left(1 - \frac{1}{p}\right) \sim \frac{\log(n^\varepsilon)}{\log n} = \varepsilon > 0.$$
  Thus, for every fixed $\varepsilon > 0$, a random choice leaves $\sim \varepsilon n$ elements uncovered — strongly supporting the conjecture that $\varepsilon_n = o(1)$.

---

## 4. Why Beating $e^{-1} \approx 0.36788$ Hits a Sharp Barrier at $1/3 < e^{-1}$

A natural first step toward $\varepsilon_n = o(1)$ is to ask whether we can unconditionally tighten $\limsup_{n \to \infty} \varepsilon_n \le e^{-1}$ to any strictly smaller constant $c < e^{-1}$. Remarkably, **every standard sieve and low-order combinatorial overlap argument fails identically above the threshold $\varepsilon = 1/3 < e^{-1}$**:

### 4.1 Bonferroni / Inclusion-Exclusion of Order 2 and 3
For any covering $\{S_p\}_{p \in P(n,\varepsilon)}$, the union bound gives
$$n = \left|\bigcup_{p} S_p\right| \le \sum_p |S_p| \sim \log\!\left(\frac{1}{\varepsilon}\right) n.$$
To improve this by Bonferroni inclusion-exclusion, one needs an **upper** bound on $|\bigcup_p S_p|$ that subtracts pairwise overlaps $\sum_{p < q} |S_p \cap S_q|$ and adds back triple intersections $\sum_{p < q < r} |S_p \cap S_q \cap S_r|$:
$$n \le \sum_p |S_p| - \sum_{p < q} |S_p \cap S_q| + \sum_{p < q < r} |S_p \cap S_q \cap S_r|.$$
For $p, q \in (n^\varepsilon, n^{1/2}]$, CRT guarantees $|S_p \cap S_q| \ge \lfloor n/(pq) \rfloor$, so the pairwise overlap sum is genuinely linear in $n$:
$$\sum_{\substack{p < q \\ n^\varepsilon < p, q \le n^{1/2}}} |S_p \cap S_q| \ge \left(\frac{1}{2}\left(\log\frac{1}{2\varepsilon}\right)^2 - o(1)\right) n.$$
At $\varepsilon = e^{-1}$, $\frac{1}{2}(\log(e/2))^2 \approx 0.0471 > 0$. **However**, for triple intersections with $p, q, r > n^\varepsilon$ when $\varepsilon \ge 1/3$:
$$p q r > n^{3\varepsilon} \ge n,$$
so CRT only tells us $|S_p \cap S_q \cap S_r| \in \{0, 1\}$ — it does **not** control how many triples hit the same element $m \in [1, n]$! Even a single element $m$ covered by $D$ primes contributes $\binom{D}{3}$ to the triple sum while only contributing $\binom{D}{2}$ to the pairwise sum. Because $\sum_{p < q < r} 1 \asymp \pi(n^{1/2})^3 \gg n$, any naive upper bound on the triple sum explodes, and truncating at order 2 yields a **lower** bound on $|\bigcup S_p|$, which goes the wrong way.

### 4.2 Buchstab Identity + Selberg Upper-Bound Sieve
Consider ordering the primes in $P(n, \varepsilon)$ and writing the disjoint union
$$n = \left|\bigcup_{p \in P(n,\varepsilon)} S_p\right| = \sum_{p \in P(n,\varepsilon)} \left|S_p \setminus \bigcup_{n^\varepsilon < q < p} S_q\right|.$$
Each summand is a sifted set $S(\mathcal{A}_p, (n^\varepsilon, p))$ where $\mathcal{A}_p = S_p$ has length $X_p = |S_p| \approx n / p$. To bound $S(\mathcal{A}_p, (n^\varepsilon, p))$ strictly below $X_p$ using Selberg's upper-bound sieve (with weights supported on squarefree $d \le D$), the remainder term $\sum_{d_1, d_2 \le D} |\lambda_{d_1} \lambda_{d_2}| \le D^2$ requires $D \le X_p^{1/2 - \delta} = (n/p)^{1/2 - \delta}$.
For the sieve to include **even a single prime** $q \in (n^\varepsilon, p)$, we need $q \le D < (n/p)^{1/2} < (n / n^\varepsilon)^{1/2} = n^{(1-\varepsilon)/2}$, which requires
$$n^\varepsilon < n^{(1-\varepsilon)/2} \iff \varepsilon < \frac{1}{3}.$$
Since $1/3 \approx 0.3333 < e^{-1} \approx 0.3679$, the Selberg upper-bound sieve on $S_p \setminus \bigcup_{q < p} S_q$ degenerates to the trivial weight $\lambda_1 = 1$ for **every** $p \in P(n, \varepsilon)$ whenever $\varepsilon \ge 1/3$, recovering only the union bound $\sum |S_p|$.

### 4.3 Rosser–Iwaniec Linear Sieve Lower Bound
Similarly, attempting to prove directly that the uncovered set
$$S\bigl([1, n], P(n, \varepsilon)\bigr) = \left|[1, n] \setminus \bigcup_{p \in P(n,\varepsilon)} S_p\right| > 0$$
via the Rosser–Iwaniec lower-bound linear sieve weights $\lambda^-(d)$ (with level of distribution $D = n^{1 - \delta}$) requires including odd-length products $p_1$ and even-length products $p_1 p_2$ satisfying the Rosser cutoff condition
$$p_1 p_2^2 < D < n \qquad (p_1 > p_2 > n^\varepsilon).$$
Whenever $\varepsilon \ge 1/3$, every pair $p_1 > p_2 > n^\varepsilon$ satisfies $p_1 p_2^2 > n^{3\varepsilon} \ge n > D$. Consequently, **zero** pairs pass the Rosser–Iwaniec cutoff, and the linear-sieve lower bound collapses identically to
$$S\bigl([1, n], P(n, \varepsilon)\bigr) \ge \sum_{m=1}^n \left(1 - \sum_{p \in P(n,\varepsilon)} \mathbf{1}_{S_p}(m)\right) = n - \sum_{p \in P(n,\varepsilon)} |S_p|,$$
which is negative for $\varepsilon < e^{-1}$ and yields **exactly** the bound $\limsup \varepsilon_n \le e^{-1}$ and nothing sharper!

### 4.4 The Combinatorial Incidence ($K_{2,3}$-Free) Barrier
One might still hope to beat $e^{-1}$ purely combinatorially using two unconditional facts about $Q = \{p \text{ prime} : n^\varepsilon < p \le n^{1/2}\}$ (for $\varepsilon \in (1/3, e^{-1})$):
1. **Guaranteed pairwise overlaps:** Every distinct pair $p, q \in Q$ satisfies $|S_p \cap S_q| \ge \lfloor n/(pq) \rfloor$, so
   $$\sum_{m=1}^n \binom{X_Q(m)}{2} = \sum_{\substack{p < q \\ p, q \in Q}} |S_p \cap S_q| \ge c_2(\varepsilon)\, n, \qquad c_2(\varepsilon) = \frac{1}{2}\left(\log\frac{1}{2\varepsilon}\right)^2 - o(1) > 0,$$
   where $X_Q(m) = |\{p \in Q : m \in S_p\}|$.
2. **Bounded co-degree ($K_{2,3}$-freeness):** For any two distinct integers $m_1, m_2 \in \{1, \dots, n\}$, since $0 < |m_1 - m_2| < n$ and every prime $p \in Q$ dividing $m_1 - m_2$ exceeds $n^\varepsilon > n^{1/3}$, at most **two** primes in $Q$ can cover both $m_1$ and $m_2$:
   $$|\{p \in Q : m_1, m_2 \in S_p\}| \le 2.$$

To beat $e^{-1}$, we would need a linear lower bound on the **wasted covering**
$$W := \sum_{m=1}^n \max(X_Q(m) - 1, 0) = \sum_{p \in Q} |S_p| - \left|\bigcup_{p \in Q} S_p\right|.$$
Does the combination of (1) $\sum_m \binom{X_Q(m)}{2} = \Theta(n)$ and (2) $K_{2,3}$-freeness force $W = \Omega(n)$?

**No.** By the Kővári–Sós–Turán / Cauchy–Schwarz bound on a $K_{2,3}$-free bipartite incidence graph between a set $M$ of $K$ high-multiplicity points (each of degree $D$) and the prime set $Q$ of size $|Q| \sim \frac{2 n^{1/2}}{\log n}$:
$$\sum_{p \in Q} \binom{r_p}{2} \le 2 \binom{K}{2} \implies |Q| \cdot \frac{(K D / |Q|)^2}{2} \lesssim K^2 \implies D \lesssim \sqrt{2 |Q|} \asymp \frac{n^{1/4}}{\sqrt{\log n}},$$
where $r_p = |S_p \cap M|$. Notice that if we place
$$K \asymp n^{1/2} \log n \quad \text{points, each of multiplicity} \quad D \asymp \frac{n^{1/4}}{\sqrt{\log n}},$$
then:
- Total pairwise overlaps absorbed by $M$: $K \binom{D}{2} \asymp \frac{1}{2} K D^2 \asymp \frac{1}{2} (n^{1/2} \log n)\left(\frac{n^{1/2}}{\log n}\right) = \Theta(n)$, which accounts for **all** $c_2(\varepsilon) n$ forced pairwise overlaps!
- Average load per prime: $r_p \approx \frac{K D}{|Q|} \asymp n^{1/4} (\log n)^{3/2} \ll n^{1/2} \le |S_p|$, so no prime's capacity $|S_p| \approx n/p$ is exceeded!
- Total wasted covering:
  $$W = K (D - 1) \asymp n^{3/4} \sqrt{\log n} = o(n)!$$

Thus, any purely combinatorial argument using only the sizes $|S_p|$, pairwise intersections $|S_p \cap S_q|$, and the $K_{2,3}$-free condition $|S_p \cap S_q \cap \{m_1, m_2\}| \le 1$ **cannot** prove $W \ge \delta n$ for any $\delta > 0$, and therefore **cannot** lower the constant $e^{-1}$ by any positive amount. To beat $e^{-1}$, one must exploit deeper arithmetic structure of the residue classes $a_p \pmod p$ beyond second-moment and $K_{2,3}$-free incidence constraints — showing that large concentrations of primes in $(n^{1/3}, n^{1/2}]$ cannot align simultaneously on $O(n^{1/2} \log n)$ integers (which is essentially a non-trivial bilinear/dispersion bound on arbitrary residue-class shifts).

---

## 5. The Genuine Barrier to $\varepsilon_n = o(1)$ (`erdos_688.parts.ii`)

Proving the full conjecture $\varepsilon_n = o(1)$ — i.e. showing that for every fixed $\varepsilon > 0$ and all sufficiently large $n$, **no** choice of residue classes $\{a_p\}_{n^\varepsilon < p \le n}$ can cover $\{1, \dots, n\}$ — is a famously difficult **open problem** in combinatorial number theory (Erdős 1979/1980, listed as open on the Erdős Problems database as Problem #688):

1. **Sieve parity barrier:** Proving that $[1, n] \setminus \bigcup_{n^\varepsilon < p \le n} S_p \neq \emptyset$ for arbitrary residue classes $a_p$ requires producing a **non-trivial lower bound** on a sifted set where the sifting primes run all the way up to $z = n$ (far past the linear sieve's $z = n^{1/2}$ parity barrier). Even for the special shift $a_p = 0$, the remaining set consists of $n^\varepsilon$-smooth numbers (positive density $\rho(1/\varepsilon) > 0$), which relies on multiplicative structure completely destroyed by arbitrary shifts $a_p$.
2. **Connection to Jacobsthal's function and prime-gap coverings (Erdős–Rankin / Ford–Green–Konyagin–Maynard–Tao):** Covering an interval $[1, n]$ by one residue class per prime $p \in (y, x]$ is the exact engine behind lower bounds for the maximal gap between consecutive primes (the Erdős–Rankin construction and the breakthrough Ford–Green–Konyagin–Maynard–Tao theorem). In the Erdős–Rankin setting, primes up to $x$ cover an interval of length $y \asymp x \frac{\log x \log\log\log x}{\log\log x}$ (which is *longer* than $x$, using small primes as well). In Erdős #688, the interval length is $n = x$, and the **small** primes $p \le n^\varepsilon$ are forbidden. The dual question — how large a lower cutoff $y = n^\varepsilon$ can still cover $[1, n]$ — is intimately linked to the extremal covering efficiency of arbitrary residue classes modulo primes and the distribution of Jacobsthal-type covering sets.
3. **Why no `sorry`-containing file was created:** Because no unconditional proof of $\varepsilon_n = o(1)$ (nor even $\limsup \varepsilon_n < e^{-1}$) is currently known without a major new arithmetic breakthrough past the sieve parity / incidence barriers above, we strictly adhere to the zero-`sorry` standard and do **not** create any partial Lean file for `erdos_688.parts.ii`.

---

## 6. Exact Small-$n$ & Greedy Computational Findings

To see how tight the union bound is at finite $n$ and how `epsilonFunction n` behaves empirically, let $p_{\min}(n)$ denote the largest prime $p \le n$ such that $\{1, \dots, n\}$ can be covered using one residue class per prime $q \in [p, n]$ (so $\varepsilon_n = \frac{\log p_{\min}(n)}{\log n}$, or $0$ if $[1, n]$ cannot be covered even using all primes $\le n$), and let $p_{\mathrm{ub}}(n)$ be the largest prime $p \le n$ passing the exact ceiling union bound $\sum_{p \le q \le n} \lceil n/q \rceil \ge n$.

### 6.1 Exact Backtracking Solver ($2 \le n \le 30$)

| $n$ | Exact $p_{\min}(n)$ | Exact $\varepsilon_n$ | Union bound $p_{\mathrm{ub}}(n)$ | Union bound $\varepsilon_{\mathrm{ub}}(n)$ | Notes |
|---:|---:|---:|---:|---:|:---|
| 2 | — | `0.0000` | — | `0.0000` | Uncoverable ($\{2\}$ covers 1 of 2) |
| 3 | 2 | `0.6309` | 2 | `0.6309` | $\{2, 3\}$ covers $\{1,2,3\}$ |
| 4 | — | `0.0000` | 2 | `0.5000` | Uncoverable (overlap forced between $2,3$) |
| 5 | 2 | `0.4307` | 2 | `0.4307` | Tight |
| 6 | — | `0.0000` | 2 | `0.3869` | Uncoverable |
| 7 | 2 | `0.3562` | 2 | `0.3562` | Tight |
| 8 | 2 | `0.3333` | 2 | `0.3333` | Tight |
| 9 | 2 | `0.3155` | 2 | `0.3155` | Tight |
| 10 | — | `0.0000` | 2 | `0.3010` | Last uncoverable $n$ up to 30 |
| 11 | 2 | `0.2891` | 2 | `0.2891` | Tight |
| 12 | 2 | `0.2789` | 2 | `0.2789` | Tight |
| 13 | 2 | `0.2702` | 3 | `0.4283` | Gap opens ($p_{\mathrm{ub}}$ jumps to 3) |
| 15 | 2 | `0.2560` | 3 | `0.4057` | Exact $p_{\min}$ stays 2 |
| 20 | 2 | `0.2314` | 3 | `0.3667` | Exact $p_{\min}$ stays 2 |
| 25 | 2 | `0.2153` | 3 | `0.3413` | Exact $p_{\min}$ stays 2 |
| 30 | 2 | `0.2038` | 3 | `0.3230` | Exact $p_{\min}$ stays 2 |

Notable small-$n$ observations:
- For $n \in \{2, 4, 6, 10\}$, `Erdos688Prop n ε` is **false for all $\varepsilon \in \mathbb{R}$** (even using every prime $p \le n$), so $\{ \varepsilon \mid \mathrm{Erdos688Prop}\ n\ \varepsilon \} = \emptyset$ and `epsilonFunction n = sSup ∅ = 0`.
- For all $11 \le n \le 30$, $\{1, \dots, n\}$ is coverable starting at $p = 2$, while starting at $p = 3$ remains impossible even though the union bound already permits $p_{\mathrm{ub}} = 3$ from $n = 13$ onward.

### 6.2 Greedy Achievable Lower Bounds vs. Union Bound ($50 \le n \le 2000$)

| $n$ | Best greedy $p_{\min}$ | Achievable $\varepsilon_n \ge$ | Union bound $p_{\mathrm{ub}}$ | Union bound $\varepsilon_n \le$ | $\sum_{q \ge p_{\mathrm{ub}}} \lceil n/q \rceil$ | $\sum_{q \ge p_{\mathrm{ub}}} 1/q$ |
|---:|---:|---:|---:|---:|---:|---:|
| 50 | 2 | `0.1772` | 3 | `0.2808` | 65 | `1.1616` |
| 100 | 2 | `0.1505` | 5 | `0.3495` | 110 | `0.9695` |
| 200 | 3 | `0.2074` | 7 | `0.3673` | 206 | `0.9157` |
| 500 | 3 | `0.1768` | 11 | `0.3858` | 512 | `0.9205` |
| 1000 | 3 | `0.1590` | 13 | `0.3713` | 1024 | `0.9310` |
| 2000 | 5 | `0.2117` | 17 | `0.3727` | 2066 | `0.9484` |

Notice how cleanly the union bound tracks the asymptotic limit $e^{-1} \approx 0.3679$ (slightly above $e^{-1}$ at finite $n$ because of the $+\pi(n)/n$ ceiling term, which gives $\sum_{q \ge p_{\mathrm{ub}}} 1/q \approx 0.92\text{--}0.95 < 1$), while even a simple greedy algorithm already achieves $\varepsilon_n \approx 0.21$ at $n = 2000$ — highlighting why the true decay of $\varepsilon_n$ (if indeed $\varepsilon_n \to 0$) must be extraordinarily slow, consistent with Erdős's lower bound $\frac{\log\log\log n}{\log\log n}$.
