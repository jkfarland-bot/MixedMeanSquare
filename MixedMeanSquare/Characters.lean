module

public import Mathlib

public section

/-! # Orthogonality over the odd characters -/

open Finset

namespace MixedMeanSquare

variable {p : ℕ} [hp : Fact p.Prime]

lemma char_neg_one_sq (χ : DirichletCharacter ℂ p) : χ (-1) ^ 2 = 1 := by
  rw [← map_pow]; simp

lemma odd_indicator (χ : DirichletCharacter ℂ p) :
    (if χ (-1) = -1 then (1 : ℂ) else 0) = (1 - χ (-1)) / 2 := by
  rcases sq_eq_one_iff.1 (char_neg_one_sq χ) with h | h
  · rw [h, if_neg (by norm_num)]; ring
  · rw [h, if_pos rfl]; ring

/-- **Orthogonality over the odd characters.** For a unit `a` and any `b`,
`2 ∑_{χ odd} χ(a⁻¹) χ(b) = (p - 1) ([a = b] - [-a = b])`. -/
theorem sum_odd_char {a : ZMod p} (ha : IsUnit a) (b : ZMod p) :
    2 * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1), χ a⁻¹ * χ b
      = (p - 1 : ℂ) * ((if a = b then 1 else 0) - (if -a = b then 1 else 0)) := by
  have hall := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
  have hneg := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha.neg b
  rw [Nat.totient_prime hp.out] at hall hneg
  rw [sum_filter]
  have key : ∀ χ : DirichletCharacter ℂ p,
      (if χ (-1) = -1 then χ a⁻¹ * χ b else 0) = (χ a⁻¹ * χ b - χ (-a)⁻¹ * χ b) / 2 := by
    intro χ
    have e : χ (-a)⁻¹ = χ (-1) * χ a⁻¹ := by
      rw [show (-a)⁻¹ = -1 * a⁻¹ by rw [inv_neg, neg_eq_neg_one_mul], map_mul]
    rw [e]
    have := odd_indicator χ
    split_ifs at this ⊢ with h
    · rw [h]; ring
    · have h1 : χ (-1) = 1 := by
        rcases sq_eq_one_iff.1 (char_neg_one_sq χ) with h' | h'
        · exact h'
        · exact absurd h' h
      rw [h1]; ring
  simp_rw [key]
  rw [← sum_div, sum_sub_distrib, hall, hneg]
  have hp1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.out.one_le]; simp
  rw [hp1]
  split_ifs <;> ring

/-- For `1 ≤ a, b < p/2`, the sum over the odd characters detects `a = b` exactly. -/
theorem sum_odd_char_small {a b : ℕ} (ha : 1 ≤ a) (ha' : 2 * a < p) (hb' : 2 * b < p) :
    2 * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1), χ (a : ZMod p)⁻¹ * χ b
      = if a = b then (p - 1 : ℂ) else 0 := by
  have hua : IsUnit (a : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  rw [sum_odd_char hua]
  have e1 : ((a : ZMod p) = (b : ZMod p)) ↔ a = b := by
    constructor
    · intro h
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · rintro rfl; rfl
  have e2 : ¬ (-(a : ZMod p) = (b : ZMod p)) := by
    intro h
    have : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; rw [← h]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [if_neg e2]
  by_cases h : a = b
  · rw [if_pos (e1.2 h), if_pos h]; ring
  · rw [if_neg (fun h' => h (e1.1 h')), if_neg h]; ring

end MixedMeanSquare
