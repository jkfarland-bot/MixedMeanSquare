module

public import MixedMeanSquare.Defs
public import MixedMeanSquare.Euler
public import MixedMeanSquare.Characters
public import MixedMeanSquare.Model
public import MixedMeanSquare.Tail
public import MixedMeanSquare.Moments

@[expose] public section

/-!
# The twisted character `ψ_χ` and the exact finite model

* `psi_natCast`: `ψ_χ(n) = conj(χ(n))^k χ₋₄(n)` for natural `n`.
* `norm_psi_le`, `sum_psi_eq_zero` (for odd `p`): `‖ψ_χ‖ ≤ 1` and `∑_{x mod 4p} ψ_χ(x) = 0`.
* `finite_model`: if `2Y^{k+1} < p`, then
  `2 ∑_{χ odd} |P_Y(χ)|² |P_Y(ψ_χ)|² = (p - 1) D_k(Y)`, with `P_Y(η) = ∑_{n ≤ Y} η(n)/n`.
-/

open Finset

noncomputable section

namespace MixedMeanSquare

variable {p : ℕ} [hp : Fact p.Prime]

lemma psi_natCast (k : ℕ) (χ : DirichletCharacter ℂ p) (n : ℕ) :
    psi k χ (n : ZMod (4 * p)) = star (χ n) ^ k * (chi4 n : ℂ) := by
  simp only [psi, map_natCast, ZMod.val_natCast]
  rw [← chi4_eq]

lemma norm_chi4_le (n : ℕ) : ‖(chi4 n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chi4_le n

omit hp in
lemma norm_psi_le (k : ℕ) (χ : DirichletCharacter ℂ p) (x : ZMod (4 * p)) : ‖psi k χ x‖ ≤ 1 := by
  unfold psi
  rw [norm_mul, norm_pow, norm_star]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)) (norm_nonneg _)
    (norm_chi4_le _)

lemma chi4_four_shifts (m q : ℕ) (hq : q % 2 = 1) :
    chi4 m + chi4 (q + m) + chi4 (2 * q + m) + chi4 (3 * q + m) = 0 := by
  rw [chi4_eq m, chi4_eq (q + m), chi4_eq (2 * q + m), chi4_eq (3 * q + m)]
  have h1 : (q + m) % 4 = (q % 4 + m % 4) % 4 := by omega
  have h2 : (2 * q + m) % 4 = (2 * (q % 4) + m % 4) % 4 := by omega
  have h3 : (3 * q + m) % 4 = (3 * (q % 4) + m % 4) % 4 := by omega
  rw [h1, h2, h3]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases hq4 with h | h <;> rw [h] <;> interval_cases (m % 4) <;> norm_num [chi4]

/-- `ψ_χ` has mean zero modulo `4p` for odd `p`. -/
lemma sum_psi_eq_zero (hp2 : p ≠ 2) (k : ℕ) (χ : DirichletCharacter ℂ p) :
    haveI : NeZero (4 * p) := ⟨mul_ne_zero four_ne_zero hp.out.ne_zero⟩
    ∑ x, psi k χ x = 0 := by
  have : NeZero (4 * p) := ⟨mul_ne_zero four_ne_zero hp.out.ne_zero⟩
  have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  rw [← sum_range_period (psi k χ) 0]
  simp only [zero_add, psi_natCast]
  rw [show 4 * p = p + p + p + p by ring, sum_range_add, sum_range_add, sum_range_add, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun m _ => ?_
  have hc : ∀ j : ℕ, ((j * p + m : ℕ) : ZMod p) = (m : ZMod p) := fun j => by
    push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
  have e1 : ((p + m : ℕ) : ZMod p) = m := by simpa using hc 1
  have e2 : ((p + p + m : ℕ) : ZMod p) = m := by rw [show p + p + m = 2 * p + m by ring]; exact hc 2
  have e3 : ((p + p + p + m : ℕ) : ZMod p) = m := by rw [show p + p + p + m = 3 * p + m by ring]; exact hc 3
  rw [e1, e2, e3, ← mul_add, ← mul_add, ← mul_add]
  have := chi4_four_shifts m p hodd
  rw [show p + p + m = 2 * p + m by ring, show p + p + p + m = 3 * p + m by ring]
  rw [show (chi4 m : ℂ) + chi4 (p + m) + chi4 (2 * p + m) + chi4 (3 * p + m)
      = ((chi4 m + chi4 (p + m) + chi4 (2 * p + m) + chi4 (3 * p + m) : ℝ) : ℂ) by push_cast; ring, this]
  simp

/-- An odd character is not trivial, so its values sum to zero. -/
lemma sum_odd_char_eq_zero {χ : DirichletCharacter ℂ p} (hχ : χ (-1) = -1) :
    ∑ x, χ x = 0 := by
  apply MulChar.sum_eq_zero_of_ne_one
  rintro rfl
  have h1 : (1 : DirichletCharacter ℂ p) (-1) = 1 := MulChar.one_apply (isUnit_one.neg)
  rw [h1] at hχ
  norm_num at hχ

lemma star_chi4 (n : ℕ) : star ((chi4 n : ℝ) : ℂ) = chi4 n := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The partial sum `P_Y(f) = ∑_{n=1}^{Y} f(n)/n`. -/
def partialSum (f : ℕ → ℂ) (Y : ℕ) : ℂ := ∑ n ∈ Icc 1 Y, f n / n

/-- The product of the four partial sums, as a sum over the box. -/
lemma normsq_mul_normsq (k Y : ℕ) (χ : DirichletCharacter ℂ p) :
    (((‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2 : ℝ)) : ℂ) =
      ∑ v ∈ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y,
        ((chi4 (v.2.2.1 * v.2.2.2) / ((v.1 : ℝ) * v.2.1 * v.2.2.1 * v.2.2.2) : ℝ) : ℂ) *
          (χ ((v.2.1 * v.2.2.1 ^ k : ℕ) : ZMod p)⁻¹ * χ ((v.1 * v.2.2.2 ^ k : ℕ) : ZMod p)) := by
  have key : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, key, key]
  simp only [partialSum, star_sum, star_div₀, star_natCast]
  rw [sum_mul_sum, sum_mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_product]
  refine sum_congr rfl fun n₁ hn₁ => sum_congr rfl fun n₂ hn₂ => sum_congr rfl fun n₃ hn₃ => sum_congr rfl
    fun n₄ hn₄ => ?_
  simp only [psi_natCast, star_mul', star_pow, star_chi4, star_char_eq, inv_inv]
  push_cast
  rw [mul_inv, ← inv_pow, map_mul, map_pow, map_mul, map_pow, chi4_mul]
  push_cast
  have h1 : (n₁ : ℂ) ≠ 0 := by have := (mem_Icc.1 hn₁).1; exact_mod_cast (by omega : n₁ ≠ 0)
  have h2 : (n₂ : ℂ) ≠ 0 := by have := (mem_Icc.1 hn₂).1; exact_mod_cast (by omega : n₂ ≠ 0)
  have h3 : (n₃ : ℂ) ≠ 0 := by have := (mem_Icc.1 hn₃).1; exact_mod_cast (by omega : n₃ ≠ 0)
  have h4 : (n₄ : ℂ) ≠ 0 := by have := (mem_Icc.1 hn₄).1; exact_mod_cast (by omega : n₄ ≠ 0)
  field_simp

/-- The odd characters modulo `p`. -/
def oddChars (p : ℕ) : Finset (DirichletCharacter ℂ p) := univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1)

lemma prod_le_pow {Y k a b : ℕ} (ha : a ∈ Icc 1 Y) (hb : b ∈ Icc 1 Y) : a * b ^ k ≤ Y ^ (k + 1) := by
  rw [pow_succ, mul_comm (Y ^ k)]
  exact Nat.mul_le_mul (mem_Icc.1 ha).2 (Nat.pow_le_pow_left (mem_Icc.1 hb).2 k)

/-- **The finite model is exact.** If `2Y^{k+1} < p`, then
`2 ∑_{χ odd} |P_Y(χ)|² |P_Y(ψ_χ)|² = (p - 1) D_k(Y)`. -/
theorem finite_model (k Y : ℕ) (hY : 2 * Y ^ (k + 1) < p) :
    2 * ∑ χ ∈ oddChars p, ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2
      = (p - 1) * Dk k Y := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [sum_congr rfl fun χ _ => normsq_mul_normsq k Y χ, sum_comm, mul_sum, Dk, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨n₁, n₂, n₃, n₄⟩ := v
  simp only [mem_product] at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  dsimp only
  rw [← mul_sum, mul_left_comm, oddChars, sum_odd_char_small (by
      have := (mem_Icc.1 h2).1; have := (mem_Icc.1 h3).1; exact Nat.mul_pos (by omega) (pow_pos (by omega) _))
    (by have := prod_le_pow (k := k) h2 h3; omega) (by have := prod_le_pow (k := k) h1 h4; omega)]
  simp only [dTerm]
  by_cases h : n₂ * n₃ ^ k = n₁ * n₄ ^ k
  · rw [if_pos h, if_pos h.symm]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; push_cast; ring

end MixedMeanSquare
