module

public import MixedMeanSquare.Finite

@[expose] public section

/-!
# The mean value: an error bound at each prime, and the limit

For a prime `p ≥ 5`, `1 ≤ k` and `2Y^{k+1} < p`, with `X = p²`, `Λ = H_X + 1` and `U = 1/(Y+1) + H_X/p`:

`|M_k(p) - D_k(Y)| ≤ 4Λ³ (2 √(kΛU) + 5p/(X+1))`.

The proof replaces each `L(1, η)` by its partial sum up to `X` (error `≤ N/(X+1)`, `N` the modulus), then by its
partial sum up to `Y`; the difference `T` is controlled in mean square by orthogonality (`sum_norm_sq_le`,
`powCount_le`), and every factor is bounded by `Λ`. Taking `Y` maximal with `2Y^{k+1} < p`, the bound tends to `0`
and `D_k(Y) → C_k`, so `M_k(p) → C_k`.
-/

open Finset Filter Topology Real

noncomputable section

namespace MixedMeanSquare

variable {p : ℕ} [hp : Fact p.Prime]

instance neZero_four_mul : NeZero (4 * p) := ⟨mul_ne_zero four_ne_zero hp.out.ne_zero⟩

/-! ### Elementary bounds -/

omit hp in
lemma norm_partialSum_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (Y : ℕ) : ‖partialSum f Y‖ ≤ harm Y := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)

omit hp in
lemma partialSum_sub (f : ℕ → ℂ) {Y X : ℕ} (h : Y ≤ X) :
    partialSum f X - partialSum f Y = ∑ n ∈ Ioc Y X, f n / n := by
  unfold partialSum
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right h)]
  refine sum_congr ?_ fun _ _ => rfl
  ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega

omit hp in
/-- `|a²b² - c²d²| ≤ 2Λ³ (|a - c| + |b - d|)` for `0 ≤ a, b, c, d ≤ Λ`. -/
lemma sq_mul_sq_sub_le {a b c d Λ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha' : a ≤ Λ)
    (hb' : b ≤ Λ) (hc' : c ≤ Λ) (hd' : d ≤ Λ) :
    |a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2| ≤ 2 * Λ ^ 3 * (|a - c| + |b - d|) := by
  have hΛ : 0 ≤ Λ := ha.trans ha'
  have e : a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 = (a - c) * (a + c) * b ^ 2 + c ^ 2 * ((b - d) * (b + d)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + c),
    abs_of_nonneg (by positivity : 0 ≤ b + d), abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg c)]
  have h1 : |a - c| * (a + c) * b ^ 2 ≤ |a - c| * (2 * Λ) * Λ ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) (pow_le_pow_left₀ hb hb' 2)
      (sq_nonneg b) (by positivity)
  have h2 : c ^ 2 * (|b - d| * (b + d)) ≤ Λ ^ 2 * (|b - d| * (2 * Λ)) :=
    mul_le_mul (pow_le_pow_left₀ hc hc' 2) (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      (by positivity) (by positivity)
  nlinarith [abs_nonneg (a - c), abs_nonneg (b - d)]

lemma card_oddChars_le : (#(oddChars p) : ℝ) ≤ p - 1 := by
  have h1 : #(oddChars p) ≤ #(univ : Finset (DirichletCharacter ℂ p)) := card_le_card (filter_subset _ _)
  rw [card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_prime hp.out] at h1
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  rw [← this]; exact_mod_cast h1

/-- Cauchy-Schwarz over the odd characters, with a second-moment bound over all characters. -/
lemma sum_odd_norm_le (G : DirichletCharacter ℂ p → ℝ) (_hG : ∀ χ, 0 ≤ G χ) {S : ℝ} (hS : 0 ≤ S)
    (h2 : ∑ χ : DirichletCharacter ℂ p, G χ ^ 2 ≤ (p - 1) * S) :
    ∑ χ ∈ oddChars p, G χ ≤ (p - 1) * Real.sqrt S := by
  have hp1 : (0 : ℝ) ≤ p - 1 := by have := hp.out.one_le; rw [sub_nonneg]; exact_mod_cast this
  have hsq := sq_sum_le_card_mul_sum_sq (s := oddChars p) (f := G)
  have hsub : ∑ χ ∈ oddChars p, G χ ^ 2 ≤ ∑ χ : DirichletCharacter ℂ p, G χ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have : (∑ χ ∈ oddChars p, G χ) ^ 2 ≤ ((p - 1) * Real.sqrt S) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS]
    calc (∑ χ ∈ oddChars p, G χ) ^ 2 ≤ #(oddChars p) * ∑ χ ∈ oddChars p, G χ ^ 2 := hsq
      _ ≤ (p - 1) * ((p - 1) * S) :=
          mul_le_mul card_oddChars_le (hsub.trans h2) (sum_nonneg fun _ _ => sq_nonneg _) hp1
      _ = (p - 1) ^ 2 * S := by ring
  exact (abs_le_of_sq_le_sq' this (by positivity)).2

/-! ### Tails and second moments -/

/-- The counting sum `S_k(Y, X) = ∑_{Y < n, n' ≤ X, n^k ≡ n'^k (p)} 1/(n n')`. -/
def powCount (p k Y X : ℕ) : ℝ :=
  ∑ n ∈ Ioc Y X, ∑ n' ∈ Ioc Y X,
    (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n : ℝ) * (1 / (n' : ℝ)) else 0)

lemma tail_chi {χ : DirichletCharacter ℂ p} (hχ : χ (-1) = -1) (X : ℕ) :
    ‖DirichletCharacter.LFunction χ 1 - partialSum (fun n => χ n) X‖ ≤ p / (X + 1) :=
  norm_LFunction_one_sub_le (N := p) (fun x => χ x) (fun x => DirichletCharacter.norm_le_one χ x)
    (sum_odd_char_eq_zero hχ) X

lemma tail_psi (hp2 : p ≠ 2) (k : ℕ) (χ : DirichletCharacter ℂ p) (X : ℕ) :
    ‖ZMod.LFunction (psi k χ) 1 - partialSum (fun n => psi k χ n) X‖ ≤ 4 * p / (X + 1) := by
  have := norm_LFunction_one_sub_le (N := 4 * p) (psi k χ) (norm_psi_le k χ) (sum_psi_eq_zero hp2 k χ) X
  push_cast at this
  exact this

lemma second_moment_chi (Y X : ℕ) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ n ∈ Ioc Y X, χ n / (n : ℂ)‖ ^ 2 ≤ (p - 1) * powCount p 1 Y X := by
  have h := sum_norm_sq_le (Ioc Y X) (fun n => 1 / (n : ℂ)) (fun n => (n : ZMod p))
  have e : ∀ χ : DirichletCharacter ℂ p, ∑ n ∈ Ioc Y X, χ n / (n : ℂ) =
      ∑ n ∈ Ioc Y X, 1 / (n : ℂ) * χ (n : ZMod p) := fun χ => sum_congr rfl fun n _ => by ring
  simp_rw [e]
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
  simp only [pow_one, one_div, norm_inv, Complex.norm_natCast]

lemma second_moment_psi (k Y X : ℕ) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ n ∈ Ioc Y X, psi k χ n / (n : ℂ)‖ ^ 2 ≤ (p - 1) * powCount p k Y X := by
  have h := sum_norm_sq_le (Ioc Y X) (fun n => (chi4 n : ℂ) / (n : ℂ)) (fun n => (n : ZMod p) ^ k)
  have e : ∀ χ : DirichletCharacter ℂ p, ‖∑ n ∈ Ioc Y X, psi k χ n / (n : ℂ)‖ =
      ‖∑ n ∈ Ioc Y X, (chi4 n : ℂ) / (n : ℂ) * χ ((n : ZMod p) ^ k)‖ := fun χ => by
    rw [← norm_star, star_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [star_div₀, star_natCast, psi_natCast, star_mul', star_pow, star_star, star_chi4, map_pow]
    ring
  simp_rw [e]
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => sum_le_sum fun n' _ => ?_)
    (by have := hp.out.one_le; rw [sub_nonneg]; exact_mod_cast this))
  split_ifs
  · have hn : ‖(chi4 n : ℂ) / (n : ℂ)‖ ≤ 1 / (n : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_chi4_le n) (Nat.cast_nonneg n)
    have hn' : ‖(chi4 n' : ℂ) / (n' : ℂ)‖ ≤ 1 / (n' : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_chi4_le n') (Nat.cast_nonneg n')
    exact mul_le_mul hn hn' (norm_nonneg _) (by positivity)
  · exact le_rfl

/-! ### The bound at a fixed prime -/

/-- **The error bound at a prime `p ≥ 5`.** With `X = p²`, `Λ = H_X + 1` and `U = 1/(Y+1) + H_X/p`,
`|M_k(p) - D_k(Y)| ≤ 4Λ³ (2 √(kΛU) + 5p/(X+1))` whenever `2Y^{k+1} < p`. -/
theorem mean_bound (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) {Y : ℕ} (hY : 2 * Y ^ (k + 1) < p) :
    |2 / ((p : ℝ) - 1) * ∑ χ ∈ oddChars p,
        ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 - Dk k Y|
      ≤ 4 * (harm (p ^ 2) + 1) ^ 3 * (2 * Real.sqrt (k * (harm (p ^ 2) + 1) * (1 / (Y + 1) + harm (p ^ 2) / p))
          + 5 * p / ((p ^ 2 : ℕ) + 1)) := by
  set X := p ^ 2 with hX
  set Λ := harm X + 1 with hΛ
  set U := 1 / ((Y : ℝ) + 1) + harm X / p with hU
  have hp2 : p ≠ 2 := by omega
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hYp : Y < p := by
    have : Y ≤ Y ^ (k + 1) := by
      rcases Nat.eq_zero_or_pos Y with h | h
      · simp [h]
      · exact Nat.le_self_pow (by omega) Y
    omega
  have hYX : Y ≤ X := by rw [hX]; nlinarith
  have hH : 0 ≤ harm X := harm_nonneg X
  have hΛ1 : 1 ≤ Λ := by linarith
  have hU0 : 0 ≤ U := by positivity
  have hXR : ((X : ℕ) : ℝ) = (p : ℝ) ^ 2 := by rw [hX]; push_cast; ring
  have hpX : (p : ℝ) / (X + 1) ≤ 1 := by
    rw [hXR, div_le_one (by positivity)]; nlinarith
  have hpX4 : 4 * (p : ℝ) / (X + 1) ≤ 1 := by
    rw [hXR, div_le_one (by positivity)]; nlinarith
  -- the counting sums
  have hS : ∀ j, 1 ≤ j → j ≤ k → powCount p j Y X ≤ k * Λ * U := by
    intro j hj1 hjk
    refine (powCount_le j hj1 Y X).trans ?_
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hUnn : 0 ≤ 1 / ((Y : ℝ) + 1) + harm X / p := hU0
    calc (j : ℝ) * harm X * (1 / ((Y : ℝ) + 1) + harm X / p) ≤ k * Λ * (1 / ((Y : ℝ) + 1) + harm X / p) := by
          gcongr; linarith
      _ = k * Λ * U := rfl
  have hS1 := hS 1 le_rfl hk
  have hSk := hS k hk le_rfl
  have hS1nn : 0 ≤ powCount p 1 Y X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hSknn : 0 ≤ powCount p k Y X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- pointwise bound
  set T : DirichletCharacter ℂ p → ℝ := fun χ => ‖∑ n ∈ Ioc Y X, χ n / (n : ℂ)‖ with hT
  set T' : DirichletCharacter ℂ p → ℝ := fun χ => ‖∑ n ∈ Ioc Y X, psi k χ n / (n : ℂ)‖ with hT'
  have point : ∀ χ ∈ oddChars p,
      |‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 -
        ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2|
        ≤ 2 * Λ ^ 3 * (T χ + T' χ + 5 * p / (X + 1)) := by
    intro χ hχ
    have hodd : χ (-1) = -1 := (mem_filter.1 hχ).2
    set A := DirichletCharacter.LFunction χ 1
    set B := ZMod.LFunction (psi k χ) 1
    have hA := tail_chi hodd X
    have hB := tail_psi hp2 k χ X
    have hQA : ‖partialSum (fun n => χ n) X‖ ≤ harm X :=
      norm_partialSum_le _ (fun n => DirichletCharacter.norm_le_one χ n) X
    have hQB : ‖partialSum (fun n => psi k χ n) X‖ ≤ harm X := norm_partialSum_le _ (fun n => norm_psi_le k χ n) X
    have hPA : ‖partialSum (fun n => χ n) Y‖ ≤ Λ :=
      (norm_partialSum_le _ (fun n => DirichletCharacter.norm_le_one χ n) Y).trans (by linarith [harm_mono hYX])
    have hPB : ‖partialSum (fun n => psi k χ n) Y‖ ≤ Λ :=
      (norm_partialSum_le _ (fun n => norm_psi_le k χ n) Y).trans (by linarith [harm_mono hYX])
    have hAΛ : ‖A‖ ≤ Λ := by
      have := norm_le_norm_add_norm_sub' A (partialSum (fun n => χ n) X)
      linarith [norm_sub_rev A (partialSum (fun n => χ n) X)]
    have hBΛ : ‖B‖ ≤ Λ := by
      have := norm_le_norm_add_norm_sub' B (partialSum (fun n => psi k χ n) X)
      linarith [norm_sub_rev B (partialSum (fun n => psi k χ n) X)]
    have hAP : |‖A‖ - ‖partialSum (fun n => χ n) Y‖| ≤ T χ + p / (X + 1) := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : A - partialSum (fun n => χ n) Y =
          (A - partialSum (fun n => χ n) X) + (partialSum (fun n => χ n) X - partialSum (fun n => χ n) Y) := by ring
      rw [e, partialSum_sub _ hYX]
      exact (norm_add_le _ _).trans (by simp only [hT]; linarith)
    have hBP : |‖B‖ - ‖partialSum (fun n => psi k χ n) Y‖| ≤ T' χ + 4 * p / (X + 1) := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : B - partialSum (fun n => psi k χ n) Y = (B - partialSum (fun n => psi k χ n) X) +
          (partialSum (fun n => psi k χ n) X - partialSum (fun n => psi k χ n) Y) := by ring
      rw [e, partialSum_sub _ hYX]
      exact (norm_add_le _ _).trans (by simp only [hT']; linarith)
    rw [norm_mul, mul_pow]
    refine (sq_mul_sq_sub_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hAΛ hBΛ hPA hPB).trans ?_
    have h5 : (p : ℝ) / (X + 1) + 4 * p / (X + 1) = 5 * p / (X + 1) := by ring
    have : |‖A‖ - ‖partialSum (fun n => χ n) Y‖| + |‖B‖ - ‖partialSum (fun n => psi k χ n) Y‖|
        ≤ T χ + T' χ + 5 * p / (X + 1) := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- sum over the odd characters
  have hfin := finite_model (p := p) k Y hY
  have hD : Dk k Y = 2 / ((p : ℝ) - 1) * ∑ χ ∈ oddChars p,
      ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2 := by
    field_simp; linarith [hfin]
  rw [hD, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((p : ℝ) - 1))]
  have hsumT := sum_odd_norm_le T (fun _ => norm_nonneg _) hS1nn (second_moment_chi Y X)
  have hsumT' := sum_odd_norm_le T' (fun _ => norm_nonneg _) hSknn (second_moment_psi k Y X)
  have hcard := card_oddChars_le (p := p)
  have hsum : |∑ χ ∈ oddChars p, (‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 -
        ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2)|
      ≤ 2 * Λ ^ 3 * ((p - 1) * Real.sqrt (powCount p 1 Y X) + (p - 1) * Real.sqrt (powCount p k Y X)
          + (p - 1) * (5 * p / (X + 1))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsumT hsumT')
      (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity)
  have hsq1 : Real.sqrt (powCount p 1 Y X) ≤ Real.sqrt (k * Λ * U) := Real.sqrt_le_sqrt hS1
  have hsqk : Real.sqrt (powCount p k Y X) ≤ Real.sqrt (k * Λ * U) := Real.sqrt_le_sqrt hSk
  calc 2 / ((p : ℝ) - 1) * |∑ χ ∈ oddChars p, (‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 -
        ‖partialSum (fun n => χ n) Y‖ ^ 2 * ‖partialSum (fun n => psi k χ n) Y‖ ^ 2)|
      ≤ 2 / ((p : ℝ) - 1) * (2 * Λ ^ 3 * ((p - 1) * Real.sqrt (powCount p 1 Y X) +
          (p - 1) * Real.sqrt (powCount p k Y X) + (p - 1) * (5 * p / (X + 1)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * Λ ^ 3 * (Real.sqrt (powCount p 1 Y X) + Real.sqrt (powCount p k Y X) + 5 * p / (X + 1)) := by
        field_simp; norm_num
    _ ≤ 4 * Λ ^ 3 * (2 * Real.sqrt (k * Λ * U) + 5 * p / ((p ^ 2 : ℕ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

/-! ### The limit -/

/-- The largest `Y ≤ p` with `2Y^{k+1} < p`. -/
def bestY (k p : ℕ) : ℕ := Nat.findGreatest (fun Y => 2 * Y ^ (k + 1) < p) p

omit hp in
lemma bestY_spec {k p : ℕ} (hp3 : 3 ≤ p) : 2 * bestY k p ^ (k + 1) < p :=
  Nat.findGreatest_spec (P := fun Y => 2 * Y ^ (k + 1) < p) (m := 1) (by omega) (by simp; omega)

omit hp in
lemma bestY_large {k p : ℕ} (hp3 : 3 ≤ p) : p ≤ 2 * (bestY k p + 1) ^ (k + 1) := by
  by_contra h
  push Not at h
  have hle : bestY k p + 1 ≤ p := by
    have h1 := bestY_spec (k := k) hp3
    have h2 : bestY k p ≤ bestY k p ^ (k + 1) := Nat.le_self_pow (by omega) _
    omega
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h

omit hp in
lemma tendsto_bestY (k : ℕ) : Tendsto (bestY k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨2 * (N + 1) ^ (k + 1) + 3, fun p hp => ?_⟩
  by_contra h
  push Not at h
  have h1 := bestY_large (k := k) (p := p) (by omega)
  have h2 : (bestY k p + 1) ^ (k + 1) ≤ (N + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  omega

lemma tendsto_logpow_mul_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (2 + 2 * Real.log x) ^ 8 * (2 / x) ^ c) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (8 : ℝ) hc).tendsto_div_nhds_zero
  have e : ∀ x : ℝ, Real.log x ^ (8 : ℝ) = Real.log x ^ 8 := fun x => by
    exact_mod_cast Real.rpow_natCast (Real.log x) 8
  simp_rw [e] at h1
  have h2 : Tendsto (fun x : ℝ => 4 ^ 8 * 2 ^ c * (Real.log x ^ 8 / x ^ c)) atTop (𝓝 0) := by
    simpa using h1.const_mul (4 ^ 8 * 2 ^ c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
    rw [Real.div_rpow (by norm_num) hx0.le]
    have h3 : (2 + 2 * Real.log x) ^ 8 ≤ (4 * Real.log x) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc (2 + 2 * Real.log x) ^ 8 * (2 ^ c / x ^ c) ≤ (4 * Real.log x) ^ 8 * (2 ^ c / x ^ c) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 4 ^ 8 * 2 ^ c * (Real.log x ^ 8 / x ^ c) := by rw [mul_pow]; ring

/-- The error term of `mean_bound` at `Y = bestY k p`. -/
def errTerm (k p : ℕ) : ℝ :=
  4 * (harm (p ^ 2) + 1) ^ 3 * (2 * Real.sqrt (k * (harm (p ^ 2) + 1) *
    (1 / ((bestY k p : ℝ) + 1) + harm (p ^ 2) / p)) + 5 * p / ((p ^ 2 : ℕ) + 1))

omit hp in
lemma errTerm_le {k p : ℕ} (hk : 1 ≤ k) (hp3 : 3 ≤ p) :
    errTerm k p ≤ 4 * (2 * Real.sqrt (2 * k) + 5) *
      Real.sqrt ((2 + 2 * Real.log p) ^ 8 * (2 / (p : ℝ)) ^ ((k + 1 : ℕ) : ℝ)⁻¹) := by
  set L := harm (p ^ 2) + 1 with hL
  set ℓ := 2 + 2 * Real.log p with hℓ
  set c : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹ with hc
  set W := (2 / (p : ℝ)) ^ c with hW
  set Y := bestY k p
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  have hH : 0 ≤ harm (p ^ 2) := harm_nonneg _
  have hL1 : 1 ≤ L := by linarith
  have hLℓ : L ≤ ℓ := by
    have := harm_le_log (p ^ 2)
    rw [Nat.cast_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc]; apply inv_le_one_of_one_le₀; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2p0 : 0 < 2 / (p : ℝ) := by positivity
  have h2p1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; linarith
  have hW0 : 0 < W := Real.rpow_pos_of_pos h2p0 _
  have hW1 : W ≤ 1 := Real.rpow_le_one h2p0.le h2p1 hc0.le
  have hpW : 1 / (p : ℝ) ≤ W := by
    calc 1 / (p : ℝ) ≤ 2 / p := by gcongr; norm_num
      _ = (2 / (p : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ W := Real.rpow_le_rpow_of_exponent_ge h2p0 h2p1 hc1
  have hYW : 1 / ((Y : ℝ) + 1) ≤ W := by
    have hbig := bestY_large (k := k) hp3
    have h1 : (p : ℝ) / 2 ≤ ((Y : ℝ) + 1) ^ (k + 1) := by
      have : (p : ℝ) ≤ 2 * ((Y : ℝ) + 1) ^ (k + 1) := by exact_mod_cast hbig
      linarith
    have h2 : ((p : ℝ) / 2) ^ c ≤ (Y : ℝ) + 1 := by
      calc ((p : ℝ) / 2) ^ c ≤ (((Y : ℝ) + 1) ^ (k + 1)) ^ c :=
            Real.rpow_le_rpow (by positivity) h1 hc0.le
        _ = (Y : ℝ) + 1 := by
            rw [hc, show k + 1 = (k + 1 : ℕ) from rfl]
            exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    have h2' : (p : ℝ) ^ c / 2 ^ c ≤ (Y : ℝ) + 1 := by rwa [Real.div_rpow hp0.le (by norm_num)] at h2
    have hpc : 0 < (p : ℝ) ^ c := Real.rpow_pos_of_pos hp0 _
    have h2c : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
    calc 1 / ((Y : ℝ) + 1) ≤ 1 / ((p : ℝ) ^ c / 2 ^ c) := one_div_le_one_div_of_le (by positivity) h2'
      _ = W := by rw [one_div_div, hW, Real.div_rpow (by norm_num) hp0.le]
  have hU : 1 / ((Y : ℝ) + 1) + harm (p ^ 2) / p ≤ 2 * L * W := by
    have : harm (p ^ 2) / p ≤ L * W := by
      calc harm (p ^ 2) / (p : ℝ) = harm (p ^ 2) * (1 / p) := by ring
        _ ≤ L * W := mul_le_mul (by linarith) hpW (by positivity) (by linarith)
    nlinarith
  have hsq1 : Real.sqrt (k * L * (1 / ((Y : ℝ) + 1) + harm (p ^ 2) / p)) ≤ L * Real.sqrt (2 * k * W) := by
    calc Real.sqrt (k * L * (1 / ((Y : ℝ) + 1) + harm (p ^ 2) / p)) ≤ Real.sqrt (k * L * (2 * L * W)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU (by positivity))
      _ = Real.sqrt (L ^ 2 * (2 * k * W)) := by ring_nf
      _ = L * Real.sqrt (2 * k * W) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hsqW : W ≤ Real.sqrt W := by
    have := Real.sqrt_le_sqrt (show W ^ 2 ≤ W by nlinarith)
    rwa [Real.sqrt_sq hW0.le] at this
  have h5 : 5 * (p : ℝ) / ((p ^ 2 : ℕ) + 1) ≤ 5 * Real.sqrt W := by
    have : 5 * (p : ℝ) / ((p ^ 2 : ℕ) + 1) ≤ 5 * (1 / p) := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (hpW.trans hsqW) (by norm_num : (0 : ℝ) ≤ 5)]
  have hsk : Real.sqrt (2 * k * W) = Real.sqrt (2 * k) * Real.sqrt W := Real.sqrt_mul (by positivity) _
  have hsW0 : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  have hsk0 : 0 ≤ Real.sqrt (2 * k) := Real.sqrt_nonneg _
  have hfinal : Real.sqrt (ℓ ^ 8 * W) = ℓ ^ 4 * Real.sqrt W := by
    rw [Real.sqrt_mul (by positivity), show ℓ ^ 8 = (ℓ ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  unfold errTerm
  rw [← hL, hfinal]
  calc 4 * L ^ 3 * (2 * Real.sqrt (k * L * (1 / ((Y : ℝ) + 1) + harm (p ^ 2) / p)) + 5 * p / ((p ^ 2 : ℕ) + 1))
      ≤ 4 * L ^ 3 * (2 * (L * (Real.sqrt (2 * k) * Real.sqrt W)) + 5 * Real.sqrt W) := by
        rw [← hsk]; gcongr
    _ ≤ 4 * L ^ 4 * (2 * Real.sqrt (2 * k) + 5) * Real.sqrt W := by
        have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        nlinarith [mul_nonneg hsk0 hsW0, pow_nonneg (by linarith : (0 : ℝ) ≤ L) 3]
    _ ≤ 4 * ℓ ^ 4 * (2 * Real.sqrt (2 * k) + 5) * Real.sqrt W := by
        gcongr
    _ = 4 * (2 * Real.sqrt (2 * k) + 5) * (ℓ ^ 4 * Real.sqrt W) := by ring

omit hp in
lemma tendsto_errTerm {k : ℕ} (hk : 1 ≤ k) : Tendsto (errTerm k) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have h1 := (tendsto_logpow_mul_rpow hc).comp tendsto_natCast_atTop_atTop
  have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (4 * (2 * Real.sqrt (2 * k) + 5))
  rw [Real.sqrt_zero, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards with p
    unfold errTerm
    have := harm_nonneg (p ^ 2)
    positivity
  · filter_upwards [eventually_ge_atTop 3] with p hp
    exact errTerm_le hk hp

lemma mixedMean_eq (k : ℕ) (q : Nat.Primes) :
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    mixedMean k q = 2 / ((q : ℝ) - 1) * ∑ χ ∈ oddChars (q : ℕ),
      ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 := rfl

/-- **Theorem.** For every `k ≥ 1`, `M_k(p) → C_k = (π⁴/48) L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))` as `p → ∞`
over the primes. -/
theorem tendsto_mixedMean {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (mixedMean k) (comap (fun q : Nat.Primes => (q : ℕ)) atTop) (𝓝 (Ck k)) := by
  have hval : Tendsto (fun q : Nat.Primes => (q : ℕ)) (comap (fun q : Nat.Primes => (q : ℕ)) atTop) atTop :=
    tendsto_comap
  have hD := ((tendsto_Dk hk).comp (tendsto_bestY k)).comp hval
  have hE := (tendsto_errTerm hk).comp hval
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun q : Nat.Primes => errTerm k q + ‖Dk k (bestY k q) - Ck k‖)
      (comap (fun q : Nat.Primes => (q : ℕ)) atTop) (𝓝 0) := by
    simpa using hE.add (tendsto_iff_norm_sub_tendsto_zero.1 hD)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum
  filter_upwards [hval.eventually (eventually_ge_atTop 5)] with q hq
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [mixedMean_eq]
  have hb := mean_bound (p := (q : ℕ)) hq hk (bestY_spec (k := k) (by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |2 / ((q : ℝ) - 1) * ∑ χ ∈ oddChars (q : ℕ),
        ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 - Ck k|
      ≤ |2 / ((q : ℝ) - 1) * ∑ χ ∈ oddChars (q : ℕ),
          ‖DirichletCharacter.LFunction χ 1 * ZMod.LFunction (psi k χ) 1‖ ^ 2 - Dk k (bestY k q)|
        + |Dk k (bestY k q) - Ck k| := abs_sub_le _ _ _
    _ ≤ errTerm k q + |Dk k (bestY k q) - Ck k| := by
        gcongr
        exact hb

end MixedMeanSquare
