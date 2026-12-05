module

public import Erdos866

@[expose] public section


namespace Erdos866

theorem erdos_866.variants.lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : q ^ 3 - 2 ≤ N) :
    q * (q - 1) / 2 + 1 ≤ g 7 N ∧ q * (q - 1) / 2 + 1 ≤ h 7 N ∧
      q * (q - 1) / 2 + 1 ≤ g 8 N ∧ q * (q - 1) / 2 + 1 ≤ h 8 N :=
  ErdosLean.Erdos866.erdos_866.variants.lower_bound_prime_power q N hq hodd hN

theorem erdos_866.variants.lower_bound_explicit (N : ℕ) (hN : 62 ≤ N) :
    (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 8 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 8 N :=
  ErdosLean.Erdos866.erdos_866.variants.lower_bound_explicit N hN

theorem erdos_866.variants.ten_witness_free_set (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 (2 * N), A.card = N + q ^ 3 + q ^ 2 ∧
      ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j :=
  ErdosLean.Erdos866G10.erdos_866.variants.ten_witness_free_set q N hq hodd hN

theorem erdos_866.variants.g10_lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q)
    (hodd : Odd q) (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    q ^ 3 + q ^ 2 + 1 ≤ g 10 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 10 N ∧
      q ^ 3 + q ^ 2 + 1 ≤ g 11 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 11 N :=
  ErdosLean.Erdos866G10.erdos_866.variants.g10_lower_bound_prime_power q N hq hodd hN

theorem erdos_866.variants.g10_lower_bound_explicit (N : ℕ) (hN : 4802 ≤ N) :
    (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 11 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 11 N :=
  ErdosLean.Erdos866G10.erdos_866.variants.g10_lower_bound_explicit N hN

end Erdos866
