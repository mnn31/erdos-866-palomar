module

public import Mathlib

/-!
# Erdős Problem 866: lower exponents for k = 7, 8 and k = 10, 11

`g k N` is the least `t` such that every `A ⊆ {1, …, 2N}` with `|A| ≥ N + t` admits `k` distinct integers
(any sign) with all pairwise sums in `A`; `h k N` is the same with positive integers. These statements give
lower bounds of order `N^{2/3}` for `k = 7, 8` and `N^{3/4}` for `k = 10, 11`. The definitions and statements are
those proposed for `FormalConjectures/ErdosProblems/866.lean` in google-deepmind/formal-conjectures (PR #9000).
-/

@[expose] public section

namespace Erdos866

/--
Let $k \geq 3$ and let $g_k(N)$ be minimal such that if $A \subseteq \{1, \ldots, 2N\}$ has
$\lvert A\rvert \geq N + g_k(N)$ then there exist integers $b_1, \ldots, b_k$ such that all
$\binom{k}{2}$ pairwise sums are in $A$ (but the $b_i$ themselves need not be in $A$).
Erdős problem 866 asks to estimate $g_k(N)$.

As in [CES75] and [vD26] the $b_i$ are distinct; they may have any sign. Here `g k N` is the
least `t` such that every `A ⊆ {1, ..., 2N}` with `N + t ≤ |A|` admits an injective
`b : Fin k → ℤ` with `b i + b j ∈ A` for all `i ≠ j`.
-/
noncomputable def g (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

/--
The variant $h_k(N)$ of [vD26]: defined as `g k N`, except that the $b_i$ must be positive.
-/
noncomputable def h (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

end Erdos866


namespace Erdos866

theorem erdos_866.variants.lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : q ^ 3 - 2 ≤ N) :
    q * (q - 1) / 2 + 1 ≤ g 7 N ∧ q * (q - 1) / 2 + 1 ≤ h 7 N ∧
      q * (q - 1) / 2 + 1 ≤ g 8 N ∧ q * (q - 1) / 2 + 1 ≤ h 8 N := by
  sorry

theorem erdos_866.variants.lower_bound_explicit (N : ℕ) (hN : 62 ≤ N) :
    (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 8 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 8 N := by
  sorry

theorem erdos_866.variants.ten_witness_free_set (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 (2 * N), A.card = N + q ^ 3 + q ^ 2 ∧
      ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  sorry

theorem erdos_866.variants.g10_lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q)
    (hodd : Odd q) (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    q ^ 3 + q ^ 2 + 1 ≤ g 10 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 10 N ∧
      q ^ 3 + q ^ 2 + 1 ≤ g 11 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 11 N := by
  sorry

theorem erdos_866.variants.g10_lower_bound_explicit (N : ℕ) (hN : 4802 ≤ N) :
    (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 11 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 11 N := by
  sorry

end Erdos866
