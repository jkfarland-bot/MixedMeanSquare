# MixedMeanSquare

Lean 4 / Mathlib formalization accompanying J. S. Farland, *A mixed mean square of L(1, χ): L(1, χ) against
L(1, χ̄^k χ₋₄) over the odd characters modulo p* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24805000](https://doi.org/10.5281/zenodo.24805000)).

Software DOI (all versions): [10.5281/zenodo.24802463](https://doi.org/10.5281/zenodo.24802463); v1.0.0:
[10.5281/zenodo.24802464](https://doi.org/10.5281/zenodo.24802464); v1.0.1:
[10.5281/zenodo.24883769](https://doi.org/10.5281/zenodo.24883769).

The note proves that for every `k ≥ 1`, over the odd characters `χ` modulo a prime `p`,

```
(2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, χ̄^k χ₋₄)|² = C_k + O(p^{-1/(2k+2)+ε}),
C_k = (π⁴/48) R_k,   R_k = L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2)),
```

with `0 < R_k < 1` and `R_k → 1`. This repository formalizes the limit `M_k(p) → C_k` (not the rate), with Mathlib's
L-functions, together with the local factors and constants.

## What is formalized

- `tendsto_mixedMean`: for every `k ≥ 1`, `mixedMean k p → C_k` as `p → ∞` over the primes, where
  `mixedMean k p = (2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, ψ_χ)|²`, `L(1, χ) = DirichletCharacter.LFunction χ 1` and
  `L(1, ψ_χ) = ZMod.LFunction (psi k χ) 1` for the function `ψ_χ = χ̄^k χ₋₄` on `ZMod (4p)`.

- `local_hasSum`: for `|x| < 1` and `ε = ±1`, the sum of `ε^{c+d} x^{a+b+c+d}` over the solutions of `a + k d = b + k c` is
  `(1 - x²)⁻² (1 + ε x^{k+1})/(1 - ε x^{k+1})` (the local factor of the random model at an odd prime).
- `hasProd_Lchi4`, `hasProd_localFactor`: the Euler product of `L(s, χ₋₄)` over the odd primes for integers `s ≥ 2`, and
  `∏_{ℓ odd} localFactor k (1/ℓ) χ₋₄(ℓ) = ζ_odd(2)² R_k` for `k ≥ 1`.
- `zetaOdd_two`, `Ck_eq`: `ζ_odd(2) = π²/8`, so for `k ≥ 1` the constant `C_k`, defined as `(4/3) ζ_odd(2)² R_k`,
  equals `(π⁴/48) R_k`. `L(s, χ₋₄)` is formalized as an unconditional sum, which is the Dirichlet value only for
  `s ≥ 2`; at `s = 1` it is `0`, not `π/4`, so `R_k` and `C_k` are meant, and used, only for `k ≥ 1`.
- `mixedFactor_pos`, `mixedFactor_lt_one`, `tendsto_mixedFactor`: `0 < R_k < 1` for `k ≥ 1`, and `R_k → 1`.
- `Lchi4_three`, `mixedFactor_two`, `Ck_two`: `L(3, χ₋₄) = π³/32`, `R_2 = 15/16`, `C_2 = 5π⁴/256`.
- `sum_odd_char`, `sum_odd_char_small`: orthogonality over the odd Dirichlet characters modulo `p`, and its consequence
  that for `1 ≤ a` and `2a, 2b < p` the average of `χ(a)⁻¹ χ(b)` over the odd characters is `[a = b]` (this makes the
  finite random model exact in the proof).

`MixedMeanSquare/Challenge.lean` restates the definitions and the statements; `MixedMeanSquare/Solution.lean` imports the proofs in `MixedMeanSquare/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only. The development builds on
[FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean) (`v1.2.2`) for `ζ^{(N)}(s)` and its Euler
product.

The proof of the limit (files `Tail`, `Model`, `Moments`, `Finite`, `Main`) follows Section 3 of the note:

- `norm_LFunction_one_sub_le`: for `Φ` on `ZMod N` with `‖Φ‖ ≤ 1` and `∑ Φ = 0`,
  `‖L(1, Φ) - ∑_{n ≤ M} Φ(n)/n‖ ≤ N/(M+1)` (summation by parts, then `σ → 1⁺`).
- `sum_norm_sq_le`: for a prime `p`, a finite set `F`, coefficients `c` and `g : ℕ → ZMod p`,
  `∑_χ |∑_{n∈F} c(n) χ(g(n))|² ≤ (p-1) ∑_{n,n'∈F, g(n)=g(n')} |c(n)| |c(n')|`, the sum over all characters modulo `p`.
- `powCount_le`: for a prime `p` and `k ≥ 1`, the counting bound
  `∑_{Y < n, n' ≤ X, n^k ≡ n'^k (mod p)} 1/(n n') ≤ k H_X (1/(Y+1) + H_X/p)`, with `H_X = ∑_{n≤X} 1/n`.
- `finite_model`: with `P_Y(f) = ∑_{n≤Y} f(n)/n` and `D_k(Y)` the sum of `χ₋₄(n₃n₄)/(n₁n₂n₃n₄)` over
  `1 ≤ n_i ≤ Y` with `n₁ n₄^k = n₂ n₃^k`: for a prime `p` with `2Y^{k+1} < p`, the average of `|P_Y(χ)|² |P_Y(ψ_χ)|²`
  over the odd characters is exactly `D_k(Y)`.
- `hasSum_coprime`, `hasSum_dTerm`, `tendsto_Dk`: for integers `s ≥ 2`, the sum over coprime pairs of positive
  integers `∑_{(u,v)=1} χ₋₄(u) χ₋₄(v) (uv)^{-s} = L(s, χ₋₄)² / ζ_odd(2s)`; and for `k ≥ 1`, the series of `D_k`
  converges absolutely to `C_k`, so `D_k(Y) → C_k`.
- `mean_bound`: for a prime `p ≥ 5`, `k ≥ 1` and `2Y^{k+1} < p`, with `X = p²`, `Λ = H_X + 1`, `U = 1/(Y+1) + H_X/p`,
  `|M_k(p) - D_k(Y)| ≤ 4Λ³ (2 √(kΛU) + 5p/(X+1))`.

Not formalized: the rate `O(p^{-1/(2k+2)+ε})` of the main theorem, the integral over the circle (the local factor is
stated as the sum over the surviving terms), and the rational values of `R_k` for even `k ≠ 2`.

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
