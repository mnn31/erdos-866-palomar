# Erdős Problem 866: lower exponents 2/3 and 3/4

For [Erdős Problem 866](https://www.erdosproblems.com/866): sets `A ⊆ [1, 2N]` avoiding `k` distinct
integers with all pairwise sums in `A`. This project proves in Lean 4 with Mathlib lower bounds of
order `N^{2/3}` for `k = 7, 8` and `N^{3/4}` for `k = 10, 11` (previously `N^{1/2}`).

`Challenge.lean` has the statements, `Solution.lean` the proofs. Definitions and statements follow
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

```bash
lake exe cache get
lake build
```

Apache 2.0, see `LICENSE`.
