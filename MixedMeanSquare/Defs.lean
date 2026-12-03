module

public import FixedOrderFactor.Defs

@[expose] public section

/-!
# Definitions

* `chi4 n = χ₋₄(n)`: `0` for even `n`, `1` for `n ≡ 1 (mod 4)`, `-1` for `n ≡ 3 (mod 4)`.
* `Lchi4 s = L(s, χ₋₄) = ∑ χ₋₄(n) n⁻ˢ`.
* `zetaOdd s = ζ(s)(1 - 2⁻ˢ)`, the zeta function over odd integers (`FixedOrderFactor.zetaN {2} s`).
* `mixedFactor k = L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))`, the correlation factor.
* `Ck k = (4/3) (π²/8)² mixedFactor k`, written with `zetaOdd 2 = π²/8`: the limiting mixed mean square.
* `localFactor k x ε = (1 - x²)⁻² (1 + ε x^{k+1})/(1 - ε x^{k+1})`, the local factor at an odd prime `l`
  with `x = 1/l` and `ε = χ₋₄(l)`.
* `survivalTerm k x ε (a, b, c, d) = ε^{c+d} x^{a+b+c+d}` if `a + k d = b + k c`, and `0` otherwise: the terms of
  `|1 - z x|⁻² |1 - ε z̄^k x|⁻² = ∑ x^{a+b} z^{a-b} ∑ (εx)^{c+d} z̄^{k(c-d)}` that survive averaging over `|z| = 1`.
-/

open Real

noncomputable section

namespace MixedMeanSquare

/-- `χ₋₄(n)`. -/
def chi4 (n : ℕ) : ℝ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- `L(s, χ₋₄)`. -/
def Lchi4 (s : ℕ) : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ s

/-- `ζ(s)(1 - 2⁻ˢ) = ∑_{n odd} n⁻ˢ`. -/
def zetaOdd (s : ℕ) : ℝ := FixedOrderFactor.zetaN {FixedOrderFactor.two} s

/-- `L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))`. -/
def mixedFactor (k : ℕ) : ℝ := Lchi4 (k + 1) ^ 2 / zetaOdd (2 * k + 2)

/-- The limiting mixed mean square `(4/3) (π²/8)² mixedFactor k`. -/
def Ck (k : ℕ) : ℝ := 4 / 3 * zetaOdd 2 ^ 2 * mixedFactor k

/-- `(1 - x²)⁻² (1 + ε x^{k+1})/(1 - ε x^{k+1})`. -/
def localFactor (k : ℕ) (x ε : ℝ) : ℝ := ((1 - x ^ 2)⁻¹) ^ 2 * ((1 + ε * x ^ (k + 1)) / (1 - ε * x ^ (k + 1)))

/-- The surviving terms: `ε^{c+d} x^{a+b+c+d}` when `a + k d = b + k c`. -/
def survivalTerm (k : ℕ) (x ε : ℝ) (v : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  if v.1 + k * v.2.2.2 = v.2.1 + k * v.2.2.1 then ε ^ (v.2.2.1 + v.2.2.2) * x ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2)
  else 0

end MixedMeanSquare
