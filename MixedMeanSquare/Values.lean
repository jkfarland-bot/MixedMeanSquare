module

public import MixedMeanSquare.Euler

public section

/-! # The constants: `C_k = (π⁴/48) mixedFactor k`, and the case `k = 2` -/

open Real FixedOrderFactor

namespace MixedMeanSquare

lemma sin_eq_chi4 (n : ℕ) : Real.sin (π * n / 2) = chi4 n := by
  rw [chi4_eq]
  have hn : (n : ℝ) = (n % 4 : ℕ) + 4 * (n / 4 : ℕ) := by exact_mod_cast (Nat.mod_add_div n 4).symm
  have : π * n / 2 = π * (n % 4 : ℕ) / 2 + (n / 4 : ℕ) * (2 * π) := by rw [hn]; ring
  rw [this, Real.sin_add_nat_mul_two_pi]
  have hr := Nat.mod_lt n (by norm_num : 4 > 0)
  interval_cases (n % 4)
  · simp [chi4]
  · norm_num [chi4]
  · norm_num [chi4]
  · have : π * ((3 : ℕ) : ℝ) / 2 = π / 2 + π := by push_cast; ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num [chi4]

/-- `L(3, χ₋₄) = π³/32`. -/
theorem Lchi4_three : Lchi4 3 = π ^ 3 / 32 := by
  rw [← hasSum_L_function_mod_four_eval_three.tsum_eq]
  unfold Lchi4
  congr 1; funext n
  rw [sin_eq_chi4]; ring

lemma zetaN_empty_two : zetaN ∅ 2 = π ^ 2 / 6 := by
  rw [zetaN_empty_eq (by norm_num), hasSum_zeta_two.tsum_eq]

lemma zetaN_empty_six : zetaN ∅ 6 = π ^ 6 / 945 := by
  have h := zetaN_empty_two_mul (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), b6]
  rw [show 2 * 3 = 6 by rfl, hb] at h
  rw [h]; norm_num [Nat.factorial]; ring

lemma zetaOdd_eq {s : ℕ} (hs : 2 ≤ s) : zetaOdd s = zetaN ∅ s * (1 - (1 / 2 : ℝ) ^ s) := by
  unfold zetaOdd; rw [zetaN_eq _ hs, Finset.prod_singleton]; rfl

/-- `ζ_odd(2) = π²/8`. -/
theorem zetaOdd_two : zetaOdd 2 = π ^ 2 / 8 := by
  rw [zetaOdd_eq le_rfl, zetaN_empty_two]; ring

lemma zetaOdd_six : zetaOdd 6 = π ^ 6 / 960 := by
  rw [zetaOdd_eq (by norm_num), zetaN_empty_six]; ring

/-- `C_k = (π⁴/48) mixedFactor k` for `k ≥ 1`. -/
theorem Ck_eq {k : ℕ} (_hk : 1 ≤ k) : Ck k = π ^ 4 / 48 * mixedFactor k := by
  unfold Ck; rw [zetaOdd_two]; ring

/-- `mixedFactor 2 = 15/16`. -/
theorem mixedFactor_two : mixedFactor 2 = 15 / 16 := by
  unfold mixedFactor
  rw [show 2 + 1 = 3 by rfl, show 2 * 2 + 2 = 6 by rfl, Lchi4_three, zetaOdd_six]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- `C_2 = 5π⁴/256`. -/
theorem Ck_two : Ck 2 = 5 * π ^ 4 / 256 := by
  rw [Ck_eq (by norm_num), mixedFactor_two]; ring

end MixedMeanSquare
