module

public import MixedMeanSquare.Local
public import FixedOrderFactor

@[expose] public section

/-! # The Euler product of the local factors -/

open Real FixedOrderFactor

namespace MixedMeanSquare

lemma chi4_eq (n : ℕ) : chi4 n = chi4 (n % 4) := by
  unfold chi4
  have h2 : n % 2 = n % 4 % 2 := by omega
  rw [h2, Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 4)]

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  rw [chi4_eq (m * n), chi4_eq m, chi4_eq n, Nat.mul_mod]
  have hm := Nat.mod_lt m (by norm_num : 4 > 0)
  have hn := Nat.mod_lt n (by norm_num : 4 > 0)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num [chi4]

lemma chi4_one : chi4 1 = 1 := by norm_num [chi4]

lemma chi4_zero : chi4 0 = 0 := by norm_num [chi4]

lemma abs_chi4_le (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma chi4_odd {n : ℕ} (hn : n % 2 = 1) : chi4 n = 1 ∨ chi4 n = -1 := by
  unfold chi4; rw [if_neg (by omega)]; split_ifs <;> simp

lemma chi4_two : chi4 2 = 0 := by norm_num [chi4]

/-- `n ↦ χ₋₄(n) n⁻ˢ` as a completely multiplicative function. -/
noncomputable def fchi (s : ℕ) : ℕ →*₀ ℝ where
  toFun n := chi4 n / (n : ℝ) ^ s
  map_zero' := by simp [chi4_zero]
  map_one' := by simp [chi4_one]
  map_mul' m n := by rw [chi4_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm]

lemma summable_fchi {s : ℕ} (hs : 2 ≤ s) : Summable (fun n => ‖fchi s n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))
  show ‖chi4 n / (n : ℝ) ^ s‖ ≤ 1 / (n : ℝ) ^ s
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ s)]
  exact div_le_div_of_nonneg_right (abs_chi4_le n) (by positivity)

/-- Euler product for `L(s, χ₋₄)` over the odd primes. -/
theorem hasProd_Lchi4 {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
      (1 - chi4 q * (1 / (q : ℝ)) ^ s)⁻¹) (Lchi4 s) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd (summable_fchi hs)
  have hL : ∑' n, fchi s n = Lchi4 s := rfl
  rw [hL] at h
  have hsupp : Function.mulSupport (fun p : Nat.Primes => (1 - fchi s p)⁻¹) ⊆
      {q | q ∉ ({two} : Finset Nat.Primes)} := by
    intro q hq
    simp only [Set.mem_setOf_eq, Finset.mem_singleton]
    intro hq2
    apply hq
    subst hq2
    show (1 - chi4 2 / ((2 : ℕ) : ℝ) ^ s)⁻¹ = 1
    rw [chi4_two]; simp
  have h2 : HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} => (1 - fchi s q.1)⁻¹)
      (Lchi4 s) := (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr h
  convert h2 using 1
  funext q
  show _ = (1 - chi4 q.1 / ((q.1 : ℕ) : ℝ) ^ s)⁻¹
  rw [one_div, inv_pow, div_eq_mul_inv]

lemma q_odd (q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)}) : (q.1 : ℕ) % 2 = 1 := by
  have hq := q.2
  have hne : (q.1 : ℕ) ≠ 2 := by
    intro h; apply hq; rw [Finset.mem_singleton]; exact Subtype.ext h
  rcases q.1.prop.eq_two_or_odd with h | h
  · exact absurd h hne
  · exact h

lemma localFactor_eq (k : ℕ) {x ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hx0 : 0 < x) (hx1 : x < 1) :
    localFactor k x ε = (1 - x ^ 2)⁻¹ * (1 - x ^ 2)⁻¹ *
      ((1 - ε * x ^ (k + 1))⁻¹ * (1 - ε * x ^ (k + 1))⁻¹) * (1 - x ^ (2 * k + 2))⁻¹⁻¹ := by
  have hy1 : x ^ (k + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hy0 : 0 < x ^ (k + 1) := pow_pos hx0 _
  have e : x ^ (2 * k + 2) = (x ^ (k + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  rw [inv_inv, e]
  unfold localFactor
  generalize x ^ (k + 1) = y at hy1 hy0 ⊢
  have hx2 : 1 - x ^ 2 ≠ 0 := by
    have : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
    linarith
  rcases hε with rfl | rfl
  · have h1 : 1 - 1 * y ≠ 0 := by linarith
    field_simp
    ring
  · rw [show (1 : ℝ) - -1 * y = 1 + y by ring, show (1 : ℝ) + -1 * y = 1 - y by ring]
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : 1 - y ≠ 0 := by linarith
    field_simp
    ring

/-- **Euler product.** `∏_{l odd} localFactor k (1/l) χ₋₄(l) = ζ_odd(2)² L(k+1, χ₋₄)² / ζ_odd(2k+2)`. -/
theorem hasProd_localFactor {k : ℕ} (hk : 1 ≤ k) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
      localFactor k (1 / (q : ℝ)) (chi4 q)) (zetaOdd 2 ^ 2 * mixedFactor k) := by
  have hZ2 := hasProd_zetaN {two} (le_refl 2)
  have hZk := (hasProd_zetaN {two} (by omega : 2 ≤ 2 * k + 2)).inv₀
    (zetaN_pos {two} (s := 2 * k + 2) (by omega)).ne'
  have hL := hasProd_Lchi4 (by omega : 2 ≤ k + 1)
  have := ((hZ2.mul hZ2).mul (hL.mul hL)).mul hZk
  unfold mixedFactor zetaOdd
  convert this using 1
  · funext q
    exact localFactor_eq k (chi4_odd (q_odd q)) (FixedOrderFactor.inv_q_pos q.1)
      (FixedOrderFactor.inv_q_lt_one q.1)
  · ring

end MixedMeanSquare
