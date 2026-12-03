module

public import Mathlib
public import FixedOrderFactor.Defs

@[expose] public section

/-!
# A mixed mean square of `L(1, χ)` (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `MixedMeanSquare/Defs.lean` and
states each result with `sorry`; `Solution.lean` proves every statement with the same name and type, using the development
in `MixedMeanSquare/`. `FixedOrderFactor` supplies `zetaN` (the zeta function with finitely many Euler factors removed)
and the prime `two`.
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


theorem local_hasSum (k : ℕ) {x ε : ℝ} (hx : |x| < 1) (hε : ε = 1 ∨ ε = -1) :
    HasSum (survivalTerm k x ε) (localFactor k x ε) := by
  sorry

theorem hasProd_Lchi4 {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({FixedOrderFactor.two} : Finset Nat.Primes)} =>
      (1 - chi4 q * (1 / (q : ℝ)) ^ s)⁻¹) (Lchi4 s) := by
  sorry

theorem hasProd_localFactor {k : ℕ} (hk : 1 ≤ k) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({FixedOrderFactor.two} : Finset Nat.Primes)} =>
      localFactor k (1 / (q : ℝ)) (chi4 q)) (zetaOdd 2 ^ 2 * mixedFactor k) := by
  sorry

theorem mixedFactor_pos {k : ℕ} (hk : 1 ≤ k) : 0 < mixedFactor k := by
  sorry

theorem mixedFactor_lt_one {k : ℕ} (hk : 1 ≤ k) : mixedFactor k < 1 := by
  sorry

theorem tendsto_mixedFactor : Filter.Tendsto mixedFactor Filter.atTop (nhds 1) := by
  sorry

theorem Lchi4_three : Lchi4 3 = π ^ 3 / 32 := by
  sorry

theorem zetaOdd_two : zetaOdd 2 = π ^ 2 / 8 := by
  sorry

theorem Ck_eq (k : ℕ) : Ck k = π ^ 4 / 48 * mixedFactor k := by
  sorry

theorem mixedFactor_two : mixedFactor 2 = 15 / 16 := by
  sorry

theorem Ck_two : Ck 2 = 5 * π ^ 4 / 256 := by
  sorry

theorem sum_odd_char {p : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : IsUnit a) (b : ZMod p) :
    2 * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1), χ a⁻¹ * χ b
      = (p - 1 : ℂ) * ((if a = b then 1 else 0) - (if -a = b then 1 else 0)) := by
  sorry

theorem sum_odd_char_small {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (ha : 1 ≤ a) (ha' : 2 * a < p)
    (hb' : 2 * b < p) :
    2 * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1), χ (a : ZMod p)⁻¹ * χ b
      = if a = b then (p - 1 : ℂ) else 0 := by
  sorry

end MixedMeanSquare
