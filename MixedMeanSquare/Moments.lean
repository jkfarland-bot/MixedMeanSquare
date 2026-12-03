module

public import Mathlib

@[expose] public section

/-!
# Second moments over the characters modulo `p`

* `norm_sum_char_mul_star_le`: `‖∑_χ χ(a) conj χ(b)‖ ≤ (p - 1) [a = b]`.
* `sum_norm_sq_le`: `∑_χ ‖∑_{n ∈ F} c_n χ(g n)‖² ≤ (p - 1) ∑_{n, n' ∈ F} ‖c_n‖ ‖c_{n'}‖ [g n = g n']`.
* `powCount_le`: for `Y < n ≤ X`, `∑_{Y < n, n' ≤ X, n^k ≡ n'^k (p)} 1/(n n') ≤ k H_X (1/(Y+1) + H_X/p)`, with
  `H_X = ∑_{n ≤ X} 1/n`.
-/

open Finset

namespace MixedMeanSquare

variable {p : ℕ} [hp : Fact p.Prime]

lemma star_char_eq (χ : DirichletCharacter ℂ p) (b : ZMod p) : star (χ b) = χ b⁻¹ := by
  rw [MulChar.star_apply']
  exact MulChar.inv_apply' χ b

/-- `‖∑_χ χ(a) conj χ(b)‖ ≤ (p - 1) [a = b]`. -/
lemma norm_sum_char_mul_star_le (a b : ZMod p) :
    ‖∑ χ : DirichletCharacter ℂ p, χ a * star (χ b)‖ ≤ if a = b then (p - 1 : ℝ) else 0 := by
  simp_rw [star_char_eq]
  rw [show (∑ χ : DirichletCharacter ℂ p, χ a * χ b⁻¹) = ∑ χ : DirichletCharacter ℂ p, χ b⁻¹ * χ a from
    sum_congr rfl fun χ _ => mul_comm _ _]
  by_cases hb : b = 0
  · subst hb
    simp only [inv_zero, MulChar.map_zero, zero_mul, sum_const_zero, norm_zero]
    split_ifs <;> [linarith [hp.out.two_le, (show (2 : ℝ) ≤ p by exact_mod_cast hp.out.two_le)]; rfl]
  · have hu : IsUnit b := isUnit_iff_ne_zero.2 hb
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu a, Nat.totient_prime hp.out]
    by_cases h : b = a
    · subst h
      rw [if_pos rfl, if_pos rfl, Complex.norm_natCast, Nat.cast_sub hp.out.one_le, Nat.cast_one]
    · rw [if_neg h, if_neg (Ne.symm h), norm_zero]

/-- **The second moment over all characters.** -/
lemma sum_norm_sq_le (F : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ZMod p) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ n ∈ F, c n * χ (g n)‖ ^ 2
      ≤ (p - 1) * ∑ n ∈ F, ∑ n' ∈ F, if g n = g n' then ‖c n‖ * ‖c n'‖ else 0 := by
  have key : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ p, ‖∑ n ∈ F, c n * χ (g n)‖ ^ 2 := by positivity
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [key, star_sum, star_mul', sum_mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n' _ => ?_
  have e : ∑ χ : DirichletCharacter ℂ p, c n * χ (g n) * (star (c n') * star (χ (g n'))) =
      c n * star (c n') * ∑ χ : DirichletCharacter ℂ p, χ (g n) * star (χ (g n')) := by
    rw [mul_sum]; refine sum_congr rfl fun χ _ => by ring
  rw [e, norm_mul, norm_mul, norm_star]
  refine (mul_le_mul_of_nonneg_left (norm_sum_char_mul_star_le _ _) (by positivity)).trans ?_
  split_ifs <;> [exact le_of_eq (by ring); simp]

/-- The harmonic sum `H_X = ∑_{1 ≤ n ≤ X} 1/n`. -/
noncomputable def harm (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, (1 / (n : ℝ))

lemma harm_nonneg (X : ℕ) : 0 ≤ harm X := sum_nonneg fun _ _ => by positivity

lemma harm_mono {Y X : ℕ} (h : Y ≤ X) : harm Y ≤ harm X :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun _ _ _ => by positivity

lemma harm_le_log (X : ℕ) : harm X ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [harm, one_div] using h

/-- The terms of one residue class in `(Y, X]` add up to at most `1/(Y+1) + H_X/p`. -/
lemma sum_class_le (Y X : ℕ) (r : ZMod p) :
    ∑ n ∈ (Ioc Y X).filter (fun n : ℕ => (n : ZMod p) = r), (1 / (n : ℝ)) ≤ 1 / (Y + 1) + harm X / p := by
  set s := (Ioc Y X).filter (fun n : ℕ => (n : ZMod p) = r)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [← sum_filter_add_sum_filter_not s (fun n : ℕ => n < p)]
  refine add_le_add ?_ ?_
  · -- at most one term, `n = r.val`
    have hcard : #(s.filter (fun n : ℕ => n < p)) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [s, mem_filter] at ha hb
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 (ha.1.2.trans hb.1.2.symm)
      rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this
    calc ∑ n ∈ s.filter (fun n : ℕ => n < p), (1 / (n : ℝ))
        ≤ ∑ n ∈ s.filter (fun n : ℕ => n < p), (1 / (Y + 1 : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          simp only [s, mem_filter, mem_Ioc] at hn
          have : (Y + 1 : ℝ) ≤ n := by exact_mod_cast hn.1.1.1
          exact one_div_le_one_div_of_le (by positivity) this
      _ = #(s.filter (fun n : ℕ => n < p)) * (1 / (Y + 1 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / (Y + 1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); exact_mod_cast hcard
      _ = 1 / (Y + 1) := one_mul _
  · -- the map `n ↦ n / p` is injective on the class and lands in `[1, X]`
    have hinj : Set.InjOn (fun n : ℕ => n / p) (s.filter (fun n : ℕ => ¬ n < p) : Set ℕ) := by
      intro a ha b hb hab
      simp only [s, coe_filter, Set.mem_setOf_eq, mem_filter] at ha hb
      have hmod : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).1 (ha.1.2.trans hb.1.2.symm)
      simp only at hab
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hab, hmod]
    calc ∑ n ∈ s.filter (fun n : ℕ => ¬ n < p), (1 / (n : ℝ))
        ≤ ∑ n ∈ s.filter (fun n : ℕ => ¬ n < p), (1 / (p : ℝ)) * (1 / ((n / p : ℕ) : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          simp only [s, mem_filter, not_lt] at hn
          have hq : 0 < n / p := Nat.div_pos hn.2 hp.out.pos
          have h1 : (p : ℝ) * (n / p : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) h1
      _ = (1 / (p : ℝ)) * ∑ n ∈ s.filter (fun n : ℕ => ¬ n < p), (1 / ((n / p : ℕ) : ℝ)) := by rw [mul_sum]
      _ = (1 / (p : ℝ)) * ∑ j ∈ (s.filter (fun n : ℕ => ¬ n < p)).image (fun n : ℕ => n / p), (1 / (j : ℝ)) := by
          rw [sum_image hinj]
      _ ≤ (1 / (p : ℝ)) * harm X := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
            (by positivity)
          intro j hj
          simp only [mem_image, s, mem_filter, mem_Ioc, not_lt] at hj
          obtain ⟨n, ⟨⟨⟨_, hnX⟩, _⟩, hnp⟩, rfl⟩ := hj
          exact mem_Icc.2 ⟨Nat.div_pos hnp hp.out.pos, (Nat.div_le_self n p).trans hnX⟩
      _ = harm X / p := by ring

/-- **The counting bound.** `∑_{Y < n, n' ≤ X, n^k ≡ n'^k (p)} 1/(n n') ≤ k H_X (1/(Y+1) + H_X/p)`. -/
lemma powCount_le (k : ℕ) (hk : 1 ≤ k) (Y X : ℕ) :
    ∑ n ∈ Ioc Y X, ∑ n' ∈ Ioc Y X,
        (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n : ℝ) * (1 / (n' : ℝ)) else 0)
      ≤ k * harm X * (1 / (Y + 1) + harm X / p) := by
  have hdeg : 0 < (Polynomial.X ^ k : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast hk
  have inner : ∀ n : ℕ, ∑ n' ∈ Ioc Y X,
      (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n' : ℝ) else 0) ≤ k * (1 / (Y + 1) + harm X / p) := by
    intro n
    set R := ((Polynomial.X ^ k : Polynomial (ZMod p)) - Polynomial.C ((n : ZMod p) ^ k)).roots.toFinset
    have hR : #R ≤ k := by
      refine (Multiset.toFinset_card_le _).trans ?_
      have := Polynomial.card_roots_sub_C (a := (n : ZMod p) ^ k) hdeg
      rw [Polynomial.degree_X_pow] at this
      exact_mod_cast this
    rw [← sum_filter]
    have hmaps : ∀ n' ∈ (Ioc Y X).filter (fun n' : ℕ => (n : ZMod p) ^ k = (n' : ZMod p) ^ k), (n' : ZMod p) ∈ R := by
      intro n' hn'
      simp only [mem_filter] at hn'
      simp only [R, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots_sub_C hdeg, Polynomial.eval_pow, Polynomial.eval_X]
      exact hn'.2.symm
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ r ∈ R, ∑ n' ∈ ((Ioc Y X).filter (fun n' : ℕ => (n : ZMod p) ^ k = (n' : ZMod p) ^ k)).filter
          (fun n' : ℕ => (n' : ZMod p) = r), (1 / (n' : ℝ))
        ≤ ∑ r ∈ R, (1 / (Y + 1 : ℝ) + harm X / p) := by
          refine sum_le_sum fun r _ => (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans
            (sum_class_le Y X r)
          intro m hm
          simp only [mem_filter] at hm ⊢
          exact ⟨hm.1.1, hm.2⟩
      _ = #R * (1 / (Y + 1 : ℝ) + harm X / p) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * (1 / (Y + 1) + harm X / p) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity [harm_nonneg X])
  calc ∑ n ∈ Ioc Y X, ∑ n' ∈ Ioc Y X,
        (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n : ℝ) * (1 / (n' : ℝ)) else 0)
      = ∑ n ∈ Ioc Y X, (1 / (n : ℝ)) * ∑ n' ∈ Ioc Y X,
          (if (n : ZMod p) ^ k = (n' : ZMod p) ^ k then 1 / (n' : ℝ) else 0) := by
        refine sum_congr rfl fun n _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun n' _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ n ∈ Ioc Y X, (1 / (n : ℝ)) * (k * (1 / (Y + 1) + harm X / p)) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (inner n) (by positivity)
    _ = (∑ n ∈ Ioc Y X, (1 / (n : ℝ))) * (k * (1 / (Y + 1) + harm X / p)) := by rw [sum_mul]
    _ ≤ harm X * (k * (1 / (Y + 1) + harm X / p)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity [harm_nonneg X])
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro n hn; simp only [mem_Ioc, mem_Icc] at hn ⊢; omega
    _ = k * harm X * (1 / (Y + 1) + harm X / p) := by ring

end MixedMeanSquare
