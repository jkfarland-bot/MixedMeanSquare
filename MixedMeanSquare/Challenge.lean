module

public import Mathlib

@[expose] public section

/-!
# A mixed mean square of `L(1, χ)` (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `MixedMeanSquare/Defs.lean` and
states each result with `sorry`; `MixedMeanSquare/Solution.lean` proves every statement with the same name and type,
using the development in `MixedMeanSquare/`. The definitions `PrimeTo`, `zetaN` (the zeta function with finitely many
Euler factors removed) and `two` of the dependency FixedOrderFactor are restated verbatim in its namespace, so that this
file imports only Mathlib; Comparator compares them with FixedOrderFactor's own definitions through the theorems listed
in comparator.json whose statements use them. The L-values in `mixedMean` are Mathlib's: `DirichletCharacter.LFunction`
and `ZMod.LFunction`, the analytic continuations, evaluated at `s = 1`.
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

/-- `L(s, χ₋₄) = ∑ χ₋₄(n) n⁻ˢ`, as an unconditional sum. It is the Dirichlet value only for `s ≥ 2`, where the series
converges absolutely, and every result here uses it only there. At `s = 1` the series converges only conditionally, so
the unconditional sum `∑'` is `0`, not `π/4`. -/
def Lchi4 (s : ℕ) : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ s

/-- `ζ(s)(1 - 2⁻ˢ) = ∑_{n odd} n⁻ˢ`, for `s ≥ 2`. -/
def zetaOdd (s : ℕ) : ℝ := FixedOrderFactor.zetaN {FixedOrderFactor.two} s

/-- `R_k = L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))`, for `k ≥ 1`. At `k = 0` the formal value is `0`, because
`Lchi4 1 = 0`, while the quotient with `L(1, χ₋₄) = π/4` would be `1/2`; no result here concerns `k = 0`. -/
def mixedFactor (k : ℕ) : ℝ := Lchi4 (k + 1) ^ 2 / zetaOdd (2 * k + 2)

/-- The limiting mixed mean square `C_k = (4/3) (π²/8)² mixedFactor k`, for `k ≥ 1`. -/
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

/-- The odd characters modulo `p`. -/
def oddChars (p : ℕ) : Finset (DirichletCharacter ℂ p) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1)

/-- The mixed mean square `M_k(p) = (2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, ψ_χ)|²` over the odd characters modulo a
prime `p`. -/
def mixedMean (k : ℕ) (p : Nat.Primes) : ℝ :=
  haveI : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  haveI : NeZero (4 * (p : ℕ)) := ⟨mul_ne_zero four_ne_zero p.2.ne_zero⟩
  2 / ((p : ℝ) - 1) * ∑ χ ∈ oddChars p,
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

theorem Ck_eq {k : ℕ} (_hk : 1 ≤ k) : Ck k = π ^ 4 / 48 * mixedFactor k := by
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

/-! ## Section 3: the lemmas of the proof of Theorem 1.1

The definitions below are those of `MixedMeanSquare/Model.lean`, `Moments.lean`, `Finite.lean` and `Main.lean`, restated
verbatim. -/

section lemmas

open Finset

/-- The term of `D_k`: `χ₋₄(n₃ n₄)/(n₁ n₂ n₃ n₄)` if `n₁ n₄^k = n₂ n₃^k`, and `0` otherwise. -/
def dTerm (k : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  if v.1 * v.2.2.2 ^ k = v.2.1 * v.2.2.1 ^ k then
    chi4 (v.2.2.1 * v.2.2.2) / ((v.1 : ℝ) * v.2.1 * v.2.2.1 * v.2.2.2) else 0

/-- `D_k(Y)`, the sum over `1 ≤ n₁, n₂, n₃, n₄ ≤ Y`. -/
def Dk (k Y : ℕ) : ℝ := ∑ v ∈ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y, dTerm k v

/-- Coprime pairs of positive integers. -/
def CP : Set (ℕ × ℕ) := {w | 0 < w.1 ∧ 0 < w.2 ∧ Nat.Coprime w.1 w.2}

/-- `χ₋₄(u) χ₋₄(v) / (uv)^s`. -/
def cpTerm (s : ℕ) (w : ℕ × ℕ) : ℝ := chi4 w.1 * chi4 w.2 / ((w.1 : ℝ) * w.2) ^ s

/-- The harmonic sum `H_X = ∑_{1 ≤ n ≤ X} 1/n`. -/
noncomputable def harm (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, (1 / (n : ℝ))

/-- The partial sum `P_Y(f) = ∑_{n=1}^{Y} f(n)/n`. -/
def partialSum (f : ℕ → ℂ) (Y : ℕ) : ℂ := ∑ n ∈ Icc 1 Y, f n / n

/-- **Theorem 1.2(1)**, the coprime-pair sum: `∑_{(u,v)=1} χ₋₄(u) χ₋₄(v) (uv)^{-s} = L(s, χ₋₄)² / ζ_odd(2s)`; at
`s = k + 1` the right side is `R_k`. -/
theorem hasSum_coprime {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun w : CP => cpTerm s w) (Lchi4 s ^ 2 / zetaOdd (2 * s)) := by
  sorry

/-- **Lemma 3.1**, the finite model is exact: if `2Y^{k+1} < p`, then
`2 ∑_{χ odd} |P_Y(χ)|² |P_Y(ψ_χ)|² = (p - 1) D_k(Y)`. -/
theorem finite_model {p : ℕ} [hp : Fact p.Prime] (k Y : ℕ) (hY : 2 * Y ^ (k + 1) < p) :
    2 * ∑ χ ∈ oddChars p, ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2
      = (p - 1) * Dk k Y := by
  sorry

/-- **Lemma 3.2** (convergence): the series of `D_k` converges absolutely to `C_k`. -/
theorem hasSum_dTerm {k : ℕ} (hk : 1 ≤ k) : HasSum (dTerm k) (Ck k) := by
  sorry

/-- **Lemma 3.2** (convergence): `D_k(Y) → C_k`. -/
theorem tendsto_Dk {k : ℕ} (hk : 1 ≤ k) : Filter.Tendsto (Dk k) Filter.atTop (nhds (Ck k)) := by
  sorry

/-- **Lemma 3.3**, the value at `1` as a limit of partial sums, with an explicit error: for `Φ` on `ZMod N` with
`‖Φ‖ ≤ 1` and `∑ Φ = 0`, `‖L(1, Φ) - ∑_{n=1}^{M} Φ(n)/n‖ ≤ N/(M+1)`. -/
theorem norm_LFunction_one_sub_le {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1)
    (hsum : ∑ x, Φ x = 0) (M : ℕ) :
    ‖ZMod.LFunction Φ 1 - ∑ n ∈ Icc 1 M, Φ n / n‖ ≤ N / (M + 1) := by
  sorry

/-- **Lemma 3.4**, the second moment over all characters. -/
theorem sum_norm_sq_le {p : ℕ} [hp : Fact p.Prime] (F : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ZMod p) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ n ∈ F, c n * χ (g n)‖ ^ 2
      ≤ (p - 1) * ∑ n ∈ F, ∑ n' ∈ F, if g n = g n' then ‖c n‖ * ‖c n'‖ else 0 := by
  sorry

/-- **Lemma 3.4**, the counting bound: `∑_{Y < n, n' ≤ X, n^k ≡ n'^k (p)} 1/(n n') ≤ k H_X (1/(Y+1) + H_X/p)`. -/
theorem powCount_le {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (Y X : ℕ) :
    ∑ n ∈ Ioc Y X, ∑ n' ∈ Ioc Y X,
        (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n : ℝ) * (1 / (n' : ℝ)) else 0)
      ≤ k * harm X * (1 / (Y + 1) + harm X / p) := by
  sorry

/-- `NeZero (4p)` for a prime `p`, as in `MixedMeanSquare/Main.lean`. -/
instance neZero_four_mul {p : ℕ} [hp : Fact p.Prime] : NeZero (4 * p) :=
  ⟨mul_ne_zero four_ne_zero hp.out.ne_zero⟩

/-- **Inequality (1)**, the error bound at a prime `p ≥ 5`: with `X = p²`, `Λ = H_X + 1` and `U = 1/(Y+1) + H_X/p`,
`|M_k(p) - D_k(Y)| ≤ 4Λ³ (2 √(kΛU) + 5p/(X+1))` whenever `2Y^{k+1} < p`. -/
theorem mean_bound {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) {Y : ℕ}
    (hY : 2 * Y ^ (k + 1) < p) :
    |2 / ((p : ℝ) - 1) * ∑ χ ∈ oddChars p,
        ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 - Dk k Y|
      ≤ 4 * (harm (p ^ 2) + 1) ^ 3 * (2 * Real.sqrt (k * (harm (p ^ 2) + 1) * (1 / (Y + 1) + harm (p ^ 2) / p))
          + 5 * p / ((p ^ 2 : ℕ) + 1)) := by
  sorry

end lemmas

end MixedMeanSquare
