# MixedMeanSquare

Lean 4 / Mathlib formalization accompanying J. S. Farland, *A mixed mean square of L(1, χ): L(1, χ) against
L(1, χ̄^k χ₋₄) over the odd characters modulo p* (preprint, Zenodo, 2026).

The note proves that for every `k ≥ 1`, over the odd characters `χ` modulo a prime `p`,

```
(2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, χ̄^k χ₋₄)|² = C_k + O(p^{-1/(2k+2)+ε}),
C_k = (π⁴/48) R_k,   R_k = L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2)),
```

with `0 < R_k < 1` and `R_k → 1`. This repository formalizes the finite and algebraic parts. The analytic steps
(Pólya–Vinogradov truncation, fourth-moment bounds, Hölder) are in the note.

## What is formalized

- `local_hasSum`: for `|x| < 1` and `ε = ±1`, the sum of `ε^{c+d} x^{a+b+c+d}` over the solutions of `a + k d = b + k c` is
  `(1 - x²)⁻² (1 + ε x^{k+1})/(1 - ε x^{k+1})` (the local factor of the random model at an odd prime).
- `hasProd_Lchi4`, `hasProd_localFactor`: the Euler product of `L(s, χ₋₄)` over the odd primes, and
  `∏_{ℓ odd} localFactor k (1/ℓ) χ₋₄(ℓ) = ζ_odd(2)² R_k` for `k ≥ 1`.
- `zetaOdd_two`, `Ck_eq`: `ζ_odd(2) = π²/8`, so `C_k = (4/3) ζ_odd(2)² R_k = (π⁴/48) R_k`.
- `mixedFactor_pos`, `mixedFactor_lt_one`, `tendsto_mixedFactor`: `0 < R_k < 1` for `k ≥ 1`, and `R_k → 1`.
- `Lchi4_three`, `mixedFactor_two`, `Ck_two`: `L(3, χ₋₄) = π³/32`, `R_2 = 15/16`, `C_2 = 5π⁴/256`.
- `sum_odd_char`, `sum_odd_char_small`: orthogonality over the odd Dirichlet characters modulo `p`, and its consequence
  that for `1 ≤ a` and `2a, 2b < p` the average of `χ(a)⁻¹ χ(b)` over the odd characters is `[a = b]` (this makes the
  finite random model exact in the proof).

`Challenge.lean` restates the definitions and the statements; `Solution.lean` imports the proofs in `MixedMeanSquare/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only. The development builds on
[FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean) (`v1.2.2`) for `ζ^{(N)}(s)` and its Euler
product.

Not formalized: the analytic part of the main theorem, the coprime-pair form of `R_k`, the integral over the circle (the
local factor is stated as the sum over the surviving terms), and the rational values of `R_k` for even `k ≠ 2`.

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
