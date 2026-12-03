module

public import Mathlib

@[expose] public section

/-!
# A mixed mean square of `L(1, χ)` (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `MixedMeanSquare/Defs.lean` and
states each result with `sorry`; `Solution.lean` proves every statement with the same name and type, using the development
in `MixedMeanSquare/`. The definitions `PrimeTo`, `zetaN` (the zeta function with finitely many Euler factors removed)
and `two` of the dependency FixedOrderFactor are restated verbatim in its namespace, so that this file imports only
Mathlib; Comparator checks them against FixedOrderFactor's own definitions, bodies included. The L-values in `mixedMean` are Mathlib's: `DirichletCharacter.LFunction` and `ZMod.LFunction`,
the analytic continuations, evaluated at `s = 1`.
-/

open Real

noncomputable section

namespace FixedOrderFactor

/-- `n` is divisible by no prime of `N`. -/
def PrimeTo (N : Finset Nat.Primes) (n : ℕ) : Prop := ∀ q ∈ N, ¬ (q : ℕ) ∣ n

instance instDecidablePrimeTo (N : Finset Nat.Primes) : DecidablePred (PrimeTo N) :=
  fun n => inferInstanceAs (Decidable (∀ q ∈ N, ¬ (q : ℕ) ∣ n))

/-- `ζ(s)` with the Euler factors at the primes of `N` removed, as a series over `n ≥ 1`. -/
def zetaN (N : Finset Nat.Primes) (s : ℕ) : ℝ :=
  ∑' n : ℕ, if 0 < n ∧ PrimeTo N n then 1 / (n : ℝ) ^ s else 0

/-- The prime `2` as an element of `Nat.Primes`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

end FixedOrderFactor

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

/-- `ψ_χ(x) = conj(χ(x))^k χ₋₄(x)` for `x` modulo `4p`. -/
def psi (k : ℕ) {p : ℕ} (χ : DirichletCharacter ℂ p) (x : ZMod (4 * p)) : ℂ :=
  star (χ (ZMod.castHom (dvd_mul_left p 4) (ZMod p) x)) ^ k *
    (chi4 (ZMod.castHom (dvd_mul_right 4 p) (ZMod 4) x).val : ℂ)

/-- The mixed mean square `M_k(p) = (2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, ψ_χ)|²` over the odd characters modulo a
prime `p`. -/
def mixedMean (k : ℕ) (p : Nat.Primes) : ℝ :=
  haveI : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  haveI : NeZero (4 * (p : ℕ)) := ⟨mul_ne_zero four_ne_zero p.2.ne_zero⟩
  2 / ((p : ℝ) - 1) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1),
    ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2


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

/-- **Theorem 1.1.** For every `k ≥ 1`, the mixed mean square
`M_k(p) = (2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, χ̄^k χ₋₄)|²` tends to
`C_k = (4/3) ζ_odd(2)² L(k+1, χ₋₄)² / ζ_odd(2k+2) = (π⁴/48) L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))`
as `p → ∞` over the primes. -/
theorem tendsto_mixedMean {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (mixedMean k) (Filter.comap (fun q : Nat.Primes => (q : ℕ)) Filter.atTop) (nhds (Ck k)) := by
  sorry

end MixedMeanSquare
