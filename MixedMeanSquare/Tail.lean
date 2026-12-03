module

public import Mathlib

@[expose] public section

/-!
# The value at `s = 1` as a limit of partial sums

For a function `Φ` on `ZMod N` with `‖Φ‖ ≤ 1` and `∑ Φ = 0`, the L-function `ZMod.LFunction Φ` (the analytic
continuation, which is regular at `1`) satisfies
`‖LFunction Φ 1 - ∑_{n=1}^{M} Φ(n)/n‖ ≤ N / (M + 1)`.

The proof: every block sum `∑_{a ≤ n < a + m} Φ(n)` has norm at most `N` (full periods vanish); summation by parts
bounds the tail of the Dirichlet series at real `σ > 1` by `N (M+1)^{-σ}`; and `σ → 1⁺` by continuity.
-/

open Finset Filter Topology Complex

namespace MixedMeanSquare

/-- Summation by parts, in the form used below. -/
lemma sum_mul_eq_abel (f : ℕ → ℂ) (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f i * g i =
      (∑ i ∈ range n, f i) * g n + ∑ i ∈ range n, (∑ j ∈ range (i + 1), f j) * (g i - g (i + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (∑ j ∈ range (i + 1), f j) * ((g i - g (i + 1) : ℝ) : ℂ)),
      sum_range_succ f n]
    push_cast; ring

/-- If all initial sums of `f` have norm `≤ B` and `g ≥ 0` is antitone, then `‖∑_{i<n} f i g i‖ ≤ B g 0`. -/
lemma norm_sum_mul_le_of_antitone (f : ℕ → ℂ) (g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ i, 0 ≤ g i) (B : ℝ)
    (hB : ∀ m, ‖∑ i ∈ range m, f i‖ ≤ B) (n : ℕ) :
    ‖∑ i ∈ range n, f i * g i‖ ≤ B * g 0 := by
  rw [sum_mul_eq_abel]
  have hd : ∀ i, 0 ≤ g i - g (i + 1) := fun i => sub_nonneg.2 (hg (Nat.le_succ i))
  calc ‖(∑ i ∈ range n, f i) * g n + ∑ i ∈ range n, (∑ j ∈ range (i + 1), f j) * ((g i - g (i + 1) : ℝ) : ℂ)‖
      ≤ B * g n + ∑ i ∈ range n, B * (g i - g (i + 1)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 n)]
          exact mul_le_mul_of_nonneg_right (hB n) (hg0 n)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
          exact mul_le_mul_of_nonneg_right (hB _) (hd i)
    _ = B * g 0 := by
        rw [← mul_sum, sum_range_sub' g n]; ring

variable {N : ℕ} [NeZero N]

/-- The sum of `Φ` over `N` consecutive integers is the sum over `ZMod N`. -/
lemma sum_range_period (Φ : ZMod N → ℂ) (a : ℕ) :
    ∑ i ∈ range N, Φ ((a + i : ℕ) : ZMod N) = ∑ x, Φ x := by
  refine sum_nbij' (fun i => ((a + i : ℕ) : ZMod N)) (fun x => (x - (a : ZMod N)).val) ?_ ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro i hi
    simp only [Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (mem_range.1 hi)
  · intro x _; simp
  · intro i _; rfl

/-- Block sums of a periodic function with zero mean are bounded by the period. -/
lemma norm_block_sum_le (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (hsum : ∑ x, Φ x = 0) (a m : ℕ) :
    ‖∑ i ∈ range m, Φ ((a + i : ℕ) : ZMod N)‖ ≤ N := by
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    by_cases hm : m < N
    · calc ‖∑ i ∈ range m, Φ ((a + i : ℕ) : ZMod N)‖ ≤ ∑ i ∈ range m, ‖Φ ((a + i : ℕ) : ZMod N)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => hΦ _
        _ ≤ N := by simp; exact_mod_cast hm.le
    · push Not at hm
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [sum_range_add, sum_range_period, hsum, zero_add]
      have := ih r (by omega) (a + N)
      simpa only [add_assoc] using this

/-- Partial sums of `Φ` starting anywhere are bounded by `N`. -/
lemma norm_sum_Ico_le (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (hsum : ∑ x, Φ x = 0) (a m : ℕ) :
    ‖∑ i ∈ range m, Φ ((a + i : ℕ) : ZMod N)‖ ≤ N :=
  norm_block_sum_le Φ hΦ hsum a m

/-- The tail of the Dirichlet series at a real `σ ≥ 1`: for `M < K`,
`‖∑_{M < n < K} Φ(n) n^{-σ}‖ ≤ N (M+1)^{-σ}`. -/
lemma norm_tail_le (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (hsum : ∑ x, Φ x = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (M K : ℕ) :
    ‖∑ i ∈ range K, Φ ((M + 1 + i : ℕ) : ZMod N) * (((M + 1 + i : ℕ) : ℝ) ^ (-σ) : ℝ)‖
      ≤ N * ((M + 1 : ℕ) : ℝ) ^ (-σ) := by
  have h := norm_sum_mul_le_of_antitone (fun i => Φ ((M + 1 + i : ℕ) : ZMod N))
    (fun i => ((M + 1 + i : ℕ) : ℝ) ^ (-σ)) ?_ (fun i => by positivity) N
    (fun m => norm_block_sum_le Φ hΦ hsum (M + 1) m) K
  · simpa using h
  · intro i j hij
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : M + 1 + i ≤ M + 1 + j))
      (by linarith)

/-- The partial sum `∑_{n=1}^{M} Φ(n) n^{-s}`. -/
noncomputable def partialL (Φ : ZMod N → ℂ) (M : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Icc 1 M, Φ n / (n : ℂ) ^ s

omit [NeZero N] in
lemma sum_range_term_eq (Φ : ZMod N → ℂ) (M : ℕ) (s : ℂ) :
    ∑ n ∈ range (M + 1), LSeries.term (fun n => Φ n) s n = partialL Φ M s := by
  rw [partialL, sum_range_succ', LSeries.term_zero, add_zero,
    show Icc 1 M = (range M).map ⟨(· + 1), add_left_injective 1⟩ by
      ext n; simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk, mem_Icc]
      constructor
      · intro h; exact ⟨n - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega, sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [LSeries.term_of_ne_zero (by omega)]
  simp

omit [NeZero N] in
lemma term_real_eq (Φ : ZMod N → ℂ) {σ : ℝ} {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n => Φ n) (σ : ℂ) n = Φ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
  simp

/-- At a real `σ ≥ 1` (here `σ > 1`), the Dirichlet series is within `N/(M+1)` of its `M`-th partial sum. -/
lemma norm_LSeries_sub_partialL_le (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (hsum : ∑ x, Φ x = 0) {σ : ℝ}
    (hσ : 1 < σ) (M : ℕ) :
    ‖LSeries (fun n => Φ n) σ - partialL Φ M σ‖ ≤ N / (M + 1) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum' := (ZMod.LSeriesSummable_of_one_lt_re Φ hs).hasSum
  have ht : Tendsto (fun K => ∑ n ∈ range (M + 1 + K), LSeries.term (fun n => Φ n) σ n) atTop
      (𝓝 (LSeries (fun n => Φ n) σ)) :=
    hsum'.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
      fun b => ⟨b, by omega⟩)
  have hb : ∀ K, ‖∑ n ∈ range (M + 1 + K), LSeries.term (fun n => Φ n) σ n - partialL Φ M σ‖ ≤ N / (M + 1) := by
    intro K
    rw [sum_range_add, sum_range_term_eq, add_sub_cancel_left]
    have e : ∑ i ∈ range K, LSeries.term (fun n => Φ n) σ (M + 1 + i)
        = ∑ i ∈ range K, Φ ((M + 1 + i : ℕ) : ZMod N) * (((M + 1 + i : ℕ) : ℝ) ^ (-σ) : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [term_real_eq Φ (by omega)]
    rw [e]
    refine (norm_tail_le Φ hΦ hsum (by linarith) M K).trans ?_
    have h1 : ((M + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((M + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    rw [Real.rpow_neg_one] at h1
    push_cast at h1 ⊢
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
  exact le_of_tendsto ((ht.sub_const _).norm) (Eventually.of_forall hb)

/-- **The value at `1` as a limit of partial sums**, with an explicit error: for `Φ` on `ZMod N` with `‖Φ‖ ≤ 1` and
`∑ Φ = 0`, `‖L(1, Φ) - ∑_{n=1}^{M} Φ(n)/n‖ ≤ N/(M+1)`. -/
theorem norm_LFunction_one_sub_le (Φ : ZMod N → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (hsum : ∑ x, Φ x = 0) (M : ℕ) :
    ‖ZMod.LFunction Φ 1 - ∑ n ∈ Icc 1 M, Φ n / n‖ ≤ N / (M + 1) := by
  have hP : Continuous (partialL Φ M) := by
    unfold partialL
    refine continuous_finsetSum _ fun n hn => ?_
    have : (n : ℂ) ≠ 0 := by have := (mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0)
    exact continuous_const.div (continuous_const_cpow' this) fun s => Complex.cpow_ne_zero_iff.2 (Or.inl this)
  have hL : ContinuousAt (ZMod.LFunction Φ) 1 :=
    (ZMod.differentiableAt_LFunction Φ 1 (Or.inr hsum)).continuousAt
  have hF : Tendsto (fun σ : ℝ => ‖ZMod.LFunction Φ σ - partialL Φ M σ‖) (𝓝[>] 1)
      (𝓝 ‖ZMod.LFunction Φ 1 - partialL Φ M 1‖) := by
    have hc : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    exact ((hL.tendsto.comp hc).sub (hP.continuousAt.tendsto.comp hc)).norm
  have hb : ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖ZMod.LFunction Φ σ - partialL Φ M σ‖ ≤ N / (M + 1) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [ZMod.LFunction_eq_LSeries Φ (by simpa using hσ)]
    exact norm_LSeries_sub_partialL_le Φ hΦ hsum hσ M
  have := le_of_tendsto hF hb
  have e : partialL Φ M 1 = ∑ n ∈ Icc 1 M, Φ n / n := by simp [partialL]
  rwa [e] at this

end MixedMeanSquare
