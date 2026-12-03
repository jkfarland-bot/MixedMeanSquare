module

public import MixedMeanSquare.Defs

public section

/-! # The local factor -/

open Real

namespace MixedMeanSquare

/-- The parametrization `(n, m, t) ↦ (a, b, c, d)` of the solutions of `a + k d = b + k c`. -/
def param (k : ℕ) (v : ℕ × ℕ × ℤ) : ℕ × ℕ × ℕ × ℕ :=
  (v.1 + k * v.2.2.toNat, v.1 + k * (-v.2.2).toNat, v.2.1 + v.2.2.toNat, v.2.1 + (-v.2.2).toNat)

lemma param_injective (k : ℕ) : Function.Injective (param k) := by
  rintro ⟨n, m, t⟩ ⟨n', m', t'⟩ h
  simp only [param, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht : t = t' := by omega
  subst ht
  have hm : m = m' := by omega
  subst hm
  have hn : n = n' := by omega
  subst hn; rfl

lemma survival_range (k : ℕ) (x ε : ℝ) (v : ℕ × ℕ × ℕ × ℕ) (hv : v ∉ Set.range (param k)) :
    survivalTerm k x ε v = 0 := by
  obtain ⟨a, b, c, d⟩ := v
  unfold survivalTerm
  simp only
  split_ifs with h
  · exfalso; apply hv
    rcases le_total d c with hdc | hcd
    · refine ⟨(a - k * (c - d), d, (c : ℤ) - d), ?_⟩
      have e1 : ((c : ℤ) - d).toNat = c - d := by omega
      have e2 : (-((c : ℤ) - d)).toNat = 0 := by omega
      have hk : k * (c - d) ≤ a := by
        have : k * (c - d) = k * c - k * d := Nat.mul_sub k c d
        have : k * d ≤ k * c := Nat.mul_le_mul_left k hdc
        omega
      simp only [param, e1, e2, mul_zero, add_zero, Prod.mk.injEq]
      refine ⟨by omega, ?_, by omega, by trivial⟩
      have : k * (c - d) = k * c - k * d := Nat.mul_sub k c d
      have : k * d ≤ k * c := Nat.mul_le_mul_left k hdc
      omega
    · refine ⟨(a, c, (c : ℤ) - d), ?_⟩
      have e1 : ((c : ℤ) - d).toNat = 0 := by omega
      have e2 : (-((c : ℤ) - d)).toNat = d - c := by omega
      simp only [param, e1, e2, mul_zero, add_zero, Prod.mk.injEq]
      refine ⟨by trivial, ?_, by trivial, by omega⟩
      have : k * (d - c) = k * d - k * c := Nat.mul_sub k d c
      have : k * c ≤ k * d := Nat.mul_le_mul_left k hcd
      omega
  · rfl

lemma survival_param (k : ℕ) (x ε : ℝ) (hε : ε ^ 2 = 1) (v : ℕ × ℕ × ℤ) :
    survivalTerm k x ε (param k v) = (x ^ 2) ^ v.1 * ((x ^ 2) ^ v.2.1 * (ε * x ^ (k + 1)) ^ v.2.2.natAbs) := by
  obtain ⟨n, m, t⟩ := v
  have hs := Int.toNat_add_toNat_neg_eq_natAbs t
  have hc : n + k * t.toNat + k * (m + (-t).toNat) = n + k * (-t).toNat + k * (m + t.toNat) := by ring
  unfold survivalTerm param
  simp only
  rw [if_pos hc]
  have e1 : m + t.toNat + (m + (-t).toNat) = 2 * m + t.natAbs := by omega
  have e2 : n + k * t.toNat + (n + k * (-t).toNat) + (m + t.toNat) + (m + (-t).toNat)
      = 2 * n + 2 * m + (k + 1) * t.natAbs := by
    rw [← hs]; ring
  have e3 : ε ^ (2 * m + t.natAbs) = ε ^ t.natAbs := by
    rw [pow_add, pow_mul, hε, one_pow, one_mul]
  rw [e1, e2, e3]
  ring

lemma hasSum_int_abs {q : ℝ} (hq : |q| < 1) :
    HasSum (fun t : ℤ => q ^ t.natAbs) ((1 + q) / (1 - q)) := by
  have g := hasSum_geometric_of_abs_lt_one hq
  have h1 : HasSum (fun n : ℕ => (fun t : ℤ => q ^ t.natAbs) (n : ℤ)) (1 - q)⁻¹ := by
    simp only [Int.natAbs_natCast]; exact g
  have h2 : HasSum (fun n : ℕ => (fun t : ℤ => q ^ t.natAbs) (-((n : ℤ) + 1))) (q * (1 - q)⁻¹) := by
    have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp only [e, pow_succ']
    exact g.mul_left q
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun t : ℤ => q ^ t.natAbs) h1 h2
  have hne : 1 - q ≠ 0 := by
    have := (abs_lt.1 hq).2; linarith
  have hv : (1 - q)⁻¹ + q * (1 - q)⁻¹ = (1 + q) / (1 - q) := by
    rw [div_eq_mul_inv]; ring
  rw [← hv]; exact h3

lemma triple_hasSum {A q : ℝ} (hA : |A| < 1) (hq : |q| < 1) :
    HasSum (fun v : ℕ × ℕ × ℤ => A ^ v.1 * (A ^ v.2.1 * q ^ v.2.2.natAbs))
      ((1 - A)⁻¹ * ((1 - A)⁻¹ * ((1 + q) / (1 - q)))) := by
  have gA : HasSum (fun n : ℕ => A ^ n) (1 - A)⁻¹ := hasSum_geometric_of_abs_lt_one hA
  have gB : HasSum (fun t : ℤ => q ^ t.natAbs) ((1 + q) / (1 - q)) := hasSum_int_abs hq
  have nA : Summable fun n : ℕ => ‖A ^ n‖ :=
    (summable_geometric_of_lt_one (abs_nonneg A) hA).congr fun n => by
      rw [Real.norm_eq_abs, abs_pow]
  have nB : Summable fun t : ℤ => ‖q ^ t.natAbs‖ :=
    (hasSum_int_abs (q := |q|) (by rwa [abs_abs])).summable.congr fun t => by
      rw [Real.norm_eq_abs, abs_pow]
  have hmn : HasSum (fun v : ℕ × ℤ => A ^ v.1 * q ^ v.2.natAbs) ((1 - A)⁻¹ * ((1 + q) / (1 - q))) :=
    HasSum.mul (f := fun n : ℕ => A ^ n) (g := fun t : ℤ => q ^ t.natAbs) gA gB
      (summable_mul_of_summable_norm (f := fun n : ℕ => A ^ n) (g := fun t : ℤ => q ^ t.natAbs) nA nB)
  have nMN : Summable fun v : ℕ × ℤ => ‖A ^ v.1 * q ^ v.2.natAbs‖ :=
    Summable.mul_norm (f := fun n : ℕ => A ^ n) (g := fun t : ℤ => q ^ t.natAbs) nA nB
  exact HasSum.mul (f := fun n : ℕ => A ^ n) (g := fun v : ℕ × ℤ => A ^ v.1 * q ^ v.2.natAbs) gA hmn
    (summable_mul_of_summable_norm (f := fun n : ℕ => A ^ n)
      (g := fun v : ℕ × ℤ => A ^ v.1 * q ^ v.2.natAbs) nA nMN)

/-- **The local factor.** For `|x| < 1` and `ε = ±1`, the surviving terms sum to
`(1 - x²)⁻² (1 + ε x^{k+1})/(1 - ε x^{k+1})`. -/
theorem local_hasSum (k : ℕ) {x ε : ℝ} (hx : |x| < 1) (hε : ε = 1 ∨ ε = -1) :
    HasSum (survivalTerm k x ε) (localFactor k x ε) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hq : |ε * x ^ (k + 1)| < 1 := by
    rw [abs_mul, abs_pow]
    have : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [this, one_mul]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
  have hv : localFactor k x ε
      = (1 - x ^ 2)⁻¹ * ((1 - x ^ 2)⁻¹ * ((1 + ε * x ^ (k + 1)) / (1 - ε * x ^ (k + 1)))) := by
    show ((1 - x ^ 2)⁻¹) ^ 2 * _ = _
    rw [sq, mul_assoc]
  have hfun : survivalTerm k x ε ∘ param k = fun v : ℕ × ℕ × ℤ =>
      (x ^ 2) ^ v.1 * ((x ^ 2) ^ v.2.1 * (ε * x ^ (k + 1)) ^ v.2.2.natAbs) := by
    funext v; exact survival_param k x ε hε2 v
  have key : HasSum (survivalTerm k x ε ∘ param k) (localFactor k x ε) := by
    rw [hfun, hv]; exact triple_hasSum hx2 hq
  exact (Function.Injective.hasSum_iff (f := survivalTerm k x ε) (a := localFactor k x ε)
    (param_injective k) (survival_range k x ε)).1 key

end MixedMeanSquare
