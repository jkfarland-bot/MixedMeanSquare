module

public import MixedMeanSquare.Euler

public section

/-! # The correlation factor: `0 < mixedFactor k < 1` and `mixedFactor k → 1` -/

open Real Filter Topology FixedOrderFactor

namespace MixedMeanSquare

lemma summable_inv_lin {s : ℕ} (hs : 2 ≤ s) (d : ℕ) (hd : 1 ≤ d) :
    Summable (fun m : ℕ => 1 / ((4 * m + d : ℕ) : ℝ) ^ s) := by
  have hb : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ s) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < s))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hb
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (by omega : m + 1 ≤ 4 * m + d)

lemma summable_chi_term {s : ℕ} (hs : 2 ≤ s) : Summable (fun n : ℕ => chi4 n / (n : ℝ) ^ s) :=
  (summable_fchi hs).of_norm

lemma chi4_class (m r : ℕ) (_hr : r < 4) : chi4 (r + 4 * m) = chi4 r := by
  rw [chi4_eq, chi4_eq r]; congr 1; omega

/-- `L(s, χ₋₄) = ∑ (4m+1)⁻ˢ - ∑ (4m+3)⁻ˢ`. -/
lemma Lchi4_split {s : ℕ} (hs : 2 ≤ s) :
    Lchi4 s = (∑' m : ℕ, 1 / ((4 * m + 1 : ℕ) : ℝ) ^ s) - ∑' m : ℕ, 1 / ((4 * m + 3 : ℕ) : ℝ) ^ s := by
  unfold Lchi4
  rw [Nat.sumByResidueClasses (summable_chi_term hs) 4]
  have e4 : ∀ g : ZMod 4 → ℝ, ∑ j : ZMod 4, g j = g 0 + g 1 + g 2 + g 3 := fun g => by
    erw [Fin.sum_univ_four]; rfl
  rw [e4]
  have h0 : ∀ m : ℕ, chi4 ((0 : ZMod 4).val + 4 * m) / (((0 : ZMod 4).val + 4 * m : ℕ) : ℝ) ^ s = 0 := by
    intro m; rw [show (0 : ZMod 4).val = 0 from rfl, chi4_class m 0 (by norm_num)]; simp [chi4]
  have h2 : ∀ m : ℕ, chi4 ((2 : ZMod 4).val + 4 * m) / (((2 : ZMod 4).val + 4 * m : ℕ) : ℝ) ^ s = 0 := by
    intro m; rw [show (2 : ZMod 4).val = 2 from rfl, chi4_class m 2 (by norm_num)]; simp [chi4]
  have h1 : ∀ m : ℕ, chi4 ((1 : ZMod 4).val + 4 * m) / (((1 : ZMod 4).val + 4 * m : ℕ) : ℝ) ^ s
      = 1 / ((4 * m + 1 : ℕ) : ℝ) ^ s := by
    intro m; rw [show (1 : ZMod 4).val = 1 from rfl, chi4_class m 1 (by norm_num), add_comm 1 (4 * m)]
    norm_num [chi4]
  have h3 : ∀ m : ℕ, chi4 ((3 : ZMod 4).val + 4 * m) / (((3 : ZMod 4).val + 4 * m : ℕ) : ℝ) ^ s
      = -(1 / ((4 * m + 3 : ℕ) : ℝ) ^ s) := by
    intro m; rw [show (3 : ZMod 4).val = 3 from rfl, chi4_class m 3 (by norm_num), add_comm 3 (4 * m)]
    norm_num [chi4, neg_div]
  simp only [h0, h1, h2, h3, tsum_zero, tsum_neg]
  ring

lemma Lchi4_pos {s : ℕ} (hs : 2 ≤ s) : 0 < Lchi4 s := by
  rw [Lchi4_split hs, ← (summable_inv_lin hs 1 le_rfl).tsum_sub (summable_inv_lin hs 3 (by norm_num))]
  refine ((summable_inv_lin hs 1 le_rfl).sub (summable_inv_lin hs 3 (by norm_num))).tsum_pos
    (fun m => ?_) 0 ?_
  · rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : 4 * m + 1 ≤ 4 * m + 3)
  · rw [sub_pos]
    apply one_div_lt_one_div_of_lt (by positivity)
    apply pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)

lemma Lchi4_lt_one {s : ℕ} (hs : 2 ≤ s) : Lchi4 s < 1 := by
  have hA := summable_inv_lin hs 1 le_rfl
  have hB := summable_inv_lin hs 3 (by norm_num)
  have hA' : Summable (fun m : ℕ => 1 / ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ s) := (summable_nat_add_iff 1).2 hA
  rw [Lchi4_split hs, hA.tsum_eq_zero_add]
  have : ∑' m : ℕ, 1 / ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ s < ∑' m : ℕ, 1 / ((4 * m + 3 : ℕ) : ℝ) ^ s := by
    refine hA'.tsum_lt_tsum (i := 0) (fun m => ?_) ?_ hB
    · apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega : 4 * m + 3 ≤ 4 * (m + 1) + 1)
    · apply one_div_lt_one_div_of_lt (by positivity)
      apply pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
  norm_num at this ⊢
  linarith

/-- `L(s, χ₋₄) ≥ 2 - ζ(s)`. -/
lemma two_sub_zeta_le_Lchi4 {s : ℕ} (hs : 2 ≤ s) : 2 - zetaN ∅ s ≤ Lchi4 s := by
  have hB := summable_inv_lin hs 3 (by norm_num)
  have hA := summable_inv_lin hs 1 le_rfl
  have hZ : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := Real.summable_one_div_nat_pow.2 (by omega)
  have hZ2 : Summable (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ) ^ s) := (summable_nat_add_iff 2).2 hZ
  have hzeta : zetaN ∅ s = 1 + ∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ s := by
    have h := hZ.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    have e0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ s = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega), div_zero]
    have e1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ s = 1 := by rw [Nat.cast_one, one_pow, div_one]
    rw [e0, e1, zero_add] at h
    rw [zetaN_empty_eq (by omega), ← h]
  have hBle : ∑' m : ℕ, 1 / ((4 * m + 3 : ℕ) : ℝ) ^ s ≤ ∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ s := by
    refine hB.tsum_le_tsum (fun m => ?_) hZ2
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : m + 2 ≤ 4 * m + 3)
  have hA1 : 1 ≤ ∑' m : ℕ, 1 / ((4 * m + 1 : ℕ) : ℝ) ^ s := by
    rw [hA.tsum_eq_zero_add]
    have : 0 ≤ ∑' m : ℕ, 1 / ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ s := tsum_nonneg fun _ => by positivity
    have e : (1 : ℝ) / ((4 * 0 + 1 : ℕ) : ℝ) ^ s = 1 := by norm_num
    rw [e]; linarith
  rw [Lchi4_split hs, hzeta]
  linarith

lemma zetaOdd_le {s : ℕ} (hs : 2 ≤ s) : zetaOdd s ≤ zetaN ∅ s := by
  unfold zetaOdd
  rw [zetaN_eq {two} hs, Finset.prod_singleton]
  have h0 : 0 ≤ (1 / ((two : ℕ) : ℝ)) ^ s := by positivity
  have hz : 0 ≤ zetaN ∅ s := (zetaN_pos ∅ hs).le
  nlinarith

theorem mixedFactor_pos {k : ℕ} (hk : 1 ≤ k) : 0 < mixedFactor k := by
  unfold mixedFactor zetaOdd
  have := Lchi4_pos (by omega : 2 ≤ k + 1)
  exact div_pos (by positivity) (zetaN_pos _ (by omega))

/-- **Negative correlation.** For `k ≥ 1`, `mixedFactor k < 1`. -/
theorem mixedFactor_lt_one {k : ℕ} (hk : 1 ≤ k) : mixedFactor k < 1 := by
  unfold mixedFactor zetaOdd
  have h0 := Lchi4_pos (by omega : 2 ≤ k + 1)
  have h1 := Lchi4_lt_one (by omega : 2 ≤ k + 1)
  have hz := one_le_zetaN {two} (by omega : 2 ≤ 2 * k + 2)
  rw [div_lt_one (by linarith)]
  nlinarith

/-- `mixedFactor k → 1` as `k → ∞`. -/
theorem tendsto_mixedFactor : Tendsto mixedFactor atTop (𝓝 1) := by
  have hL : Tendsto (fun s => Lchi4 s) atTop (𝓝 1) := by
    have hlow : Tendsto (fun s => 2 - zetaN ∅ s) atTop (𝓝 1) := by
      have := tendsto_zetaN_empty.const_sub 2; norm_num at this; exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with s hs using two_sub_zeta_le_Lchi4 hs
    · filter_upwards [eventually_ge_atTop 2] with s hs using (Lchi4_lt_one hs).le
  have hZ : Tendsto (fun s => zetaOdd s) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_zetaN_empty ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with s hs using one_le_zetaN {two} hs
    · filter_upwards [eventually_ge_atTop 2] with s hs using zetaOdd_le hs
  have hL' : Tendsto (fun k : ℕ => Lchi4 (k + 1)) atTop (𝓝 1) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hZ' : Tendsto (fun k : ℕ => zetaOdd (2 * k + 2)) atTop (𝓝 1) :=
    hZ.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩)
  have h2 := (hL'.pow 2).div hZ' one_ne_zero
  rw [one_pow, div_one] at h2
  exact h2.congr fun k => by simp [mixedFactor]

end MixedMeanSquare
