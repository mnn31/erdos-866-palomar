module

public import Mathlib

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
