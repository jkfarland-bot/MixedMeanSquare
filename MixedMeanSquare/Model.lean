module

public import MixedMeanSquare.Defs
public import MixedMeanSquare.Euler
public import MixedMeanSquare.Shape
public import MixedMeanSquare.Values

@[expose] public section

/-!
# The finite model `D_k(Y)` and its limit `C_k`

`D_k(Y) = ∑_{n_i ≤ Y, n₁ n₄^k = n₂ n₃^k} χ₋₄(n₃ n₄) / (n₁ n₂ n₃ n₄)`. The solutions of `n₁ n₄^k = n₂ n₃^k` in positive
integers are `(t u^k, t v^k, d u, d v)` with `d, t ≥ 1` and `(u, v) = 1`, uniquely; this gives
`∑ = ζ(2) ζ_odd(2) ∑_{(u,v)=1} χ₋₄(u) χ₋₄(v) (uv)^{-k-1}`, and the same parametrization of pairs gives
`L(s, χ₋₄)² = ζ_odd(2s) ∑_{(u,v)=1} χ₋₄(u) χ₋₄(v) (uv)^{-s}`. Hence the full sum is `C_k`, and `D_k(Y) → C_k`.
-/

open Finset Filter Topology Real

noncomputable section

namespace MixedMeanSquare

/-- The term of `D_k`: `χ₋₄(n₃ n₄)/(n₁ n₂ n₃ n₄)` if `n₁ n₄^k = n₂ n₃^k`, and `0` otherwise. -/
def dTerm (k : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  if v.1 * v.2.2.2 ^ k = v.2.1 * v.2.2.1 ^ k then
    chi4 (v.2.2.1 * v.2.2.2) / ((v.1 : ℝ) * v.2.1 * v.2.2.1 * v.2.2.2) else 0

/-- `D_k(Y)`, the sum over `1 ≤ n₁, n₂, n₃, n₄ ≤ Y`. -/
def Dk (k Y : ℕ) : ℝ := ∑ v ∈ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y, dTerm k v

/-- Positive integers. -/
def PosN : Set ℕ := {d | 0 < d}

/-- Coprime pairs of positive integers. -/
def CP : Set (ℕ × ℕ) := {w | 0 < w.1 ∧ 0 < w.2 ∧ Nat.Coprime w.1 w.2}

/-- Pairs of positive integers. -/
def PP : Set (ℕ × ℕ) := {w | 0 < w.1 ∧ 0 < w.2}

/-- `χ₋₄(u) χ₋₄(v) / (uv)^s`. -/
def cpTerm (s : ℕ) (w : ℕ × ℕ) : ℝ := chi4 w.1 * chi4 w.2 / ((w.1 : ℝ) * w.2) ^ s

lemma chi4_sq (n : ℕ) : chi4 n ^ 2 = if n % 2 = 0 then 0 else 1 := by
  unfold chi4; split_ifs <;> norm_num

/-- `∑_d χ₋₄(d)² d^{-s} = ζ_odd(s)`. -/
lemma hasSum_odd {s : ℕ} (hs : 2 ≤ s) : HasSum (fun d : ℕ => chi4 d ^ 2 / (d : ℝ) ^ s) (zetaOdd s) := by
  have e : (fun d : ℕ => chi4 d ^ 2 / (d : ℝ) ^ s) = fun n =>
      if 0 < n ∧ FixedOrderFactor.PrimeTo {FixedOrderFactor.two} n then 1 / (n : ℝ) ^ s else 0 := by
    funext n
    rw [chi4_sq]
    have hP : FixedOrderFactor.PrimeTo {FixedOrderFactor.two} n ↔ ¬ 2 ∣ n :=
      ⟨fun h => h _ (mem_singleton_self _), fun h q hq => by rw [mem_singleton.1 hq]; exact h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · by_cases h : n % 2 = 0
      · rw [if_pos h, if_neg (by rw [hP]; omega)]; simp
      · rw [if_neg h, if_pos ⟨hn, by rw [hP]; omega⟩]
  rw [e]
  unfold zetaOdd FixedOrderFactor.zetaN
  refine (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))).hasSum
  split_ifs
  · exact le_rfl
  · positivity

lemma one_le_zetaOdd {s : ℕ} (hs : 2 ≤ s) : 1 ≤ zetaOdd s := by
  have h := hasSum_odd hs
  have := le_hasSum h 1 (fun j _ => by positivity)
  simpa [chi4_one] using this

lemma summable_norm_cpTerm {s : ℕ} (hs : 2 ≤ s) : Summable (fun w : ℕ × ℕ => ‖cpTerm s w‖) := by
  have h1 : Summable (fun n : ℕ => ‖chi4 n / (n : ℝ) ^ s‖) := summable_fchi hs
  have h2 := h1.mul_norm h1
  refine h2.congr fun w => ?_
  congr 1
  simp only [cpTerm, mul_pow]
  ring

lemma hasSum_Lchi4 {s : ℕ} (hs : 2 ≤ s) : HasSum (fun n : ℕ => chi4 n / (n : ℝ) ^ s) (Lchi4 s) := by
  unfold Lchi4; exact (summable_chi_term hs).hasSum

/-- `L(s, χ₋₄)² = ∑_{a, b} χ₋₄(a) χ₋₄(b) (ab)^{-s}`, over pairs of positive integers. -/
lemma hasSum_pairs {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun w : PP => cpTerm s w) (Lchi4 s ^ 2) := by
  have hL := hasSum_Lchi4 hs
  have hn : Summable (fun n : ℕ => ‖chi4 n / (n : ℝ) ^ s‖) := summable_fchi hs
  have hprod := hL.mul hL (summable_mul_of_summable_norm hn hn)
  have e : (fun x : ℕ × ℕ => chi4 x.1 / (x.1 : ℝ) ^ s * (chi4 x.2 / (x.2 : ℝ) ^ s)) = cpTerm s := by
    funext x; simp only [cpTerm, mul_pow]; ring
  rw [e, ← sq] at hprod
  have hsupp : Function.support (cpTerm s) ⊆ PP := by
    intro w hw
    rw [Function.mem_support] at hw
    refine ⟨Nat.pos_of_ne_zero fun h => hw ?_, Nat.pos_of_ne_zero fun h => hw ?_⟩
    · rw [cpTerm, h, chi4_zero, zero_mul, zero_div]
    · rw [cpTerm, h, chi4_zero, mul_zero, zero_div]
  exact (hasSum_subtype_iff_of_support_subset hsupp).2 hprod

/-- The parametrization of pairs `(d u, d v)` by `d ≥ 1` and coprime `(u, v)`. -/
def pairMap (x : PosN × CP) : PP :=
  ⟨(x.1.1 * x.2.1.1, x.1.1 * x.2.1.2), Nat.mul_pos x.1.2 x.2.2.1, Nat.mul_pos x.1.2 x.2.2.2.1⟩

lemma gcd_eq_of_coprime {d u v : ℕ} (h : Nat.Coprime u v) : Nat.gcd (d * u) (d * v) = d := by
  rw [Nat.gcd_mul_left, h, mul_one]

lemma pairMap_bijective : Function.Bijective pairMap := by
  constructor
  · rintro ⟨⟨d, hd⟩, ⟨⟨u, v⟩, hu, hv, huv⟩⟩ ⟨⟨d', hd'⟩, ⟨⟨u', v'⟩, hu', hv', huv'⟩⟩ h
    have h1 : d * u = d' * u' := congrArg (fun z : PP => z.1.1) h
    have h2 : d * v = d' * v' := congrArg (fun z : PP => z.1.2) h
    have hdd : d = d' := by
      rw [← gcd_eq_of_coprime (d := d) huv, ← gcd_eq_of_coprime (d := d') huv', h1, h2]
    subst hdd
    have := Nat.eq_of_mul_eq_mul_left hd h1
    have := Nat.eq_of_mul_eq_mul_left hd h2
    simp_all
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    set d := Nat.gcd a b with hd
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ ha
    refine ⟨(⟨d, hdpos⟩, ⟨(a / d, b / d), Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hdpos,
      Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hdpos, Nat.coprime_div_gcd_div_gcd hdpos⟩), ?_⟩
    apply Subtype.ext
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)) (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))

lemma cpTerm_pairMap (s : ℕ) (x : PosN × CP) :
    cpTerm s (pairMap x) = chi4 x.1.1 ^ 2 / (x.1.1 : ℝ) ^ (2 * s) * cpTerm s x.2 := by
  obtain ⟨⟨d, hd⟩, ⟨⟨u, v⟩, hu, hv, huv⟩⟩ := x
  simp only [pairMap, cpTerm, chi4_mul, Nat.cast_mul]
  rw [pow_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

lemma hasSum_odd_pos {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun d : PosN => chi4 d.1 ^ 2 / (d.1 : ℝ) ^ s) (zetaOdd s) := by
  have hsupp : Function.support (fun d : ℕ => chi4 d ^ 2 / (d : ℝ) ^ s) ⊆ PosN := by
    intro d hd
    rw [Function.mem_support] at hd
    exact Nat.pos_of_ne_zero fun h => hd (by rw [h, chi4_zero]; ring)
  exact (hasSum_subtype_iff_of_support_subset hsupp).2 (hasSum_odd hs)

lemma summable_cp {s : ℕ} (hs : 2 ≤ s) : Summable (fun w : CP => ‖cpTerm s w‖) :=
  (summable_norm_cpTerm hs).subtype _

/-- **The coprime-pair sum.** `∑_{(u,v)=1} χ₋₄(u) χ₋₄(v) (uv)^{-s} = L(s, χ₋₄)² / ζ_odd(2s)`. -/
theorem hasSum_coprime {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun w : CP => cpTerm s w) (Lchi4 s ^ 2 / zetaOdd (2 * s)) := by
  have hG := (summable_cp hs).of_norm.hasSum
  set G := ∑' w : CP, cpTerm s w
  have hD := hasSum_odd_pos (by omega : 2 ≤ 2 * s)
  have hDn : Summable (fun d : PosN => ‖chi4 d.1 ^ 2 / (d.1 : ℝ) ^ (2 * s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hD.summable
    rw [Real.norm_of_nonneg (by positivity)]
  have hprod := hD.mul hG (summable_mul_of_summable_norm
    (f := fun d : PosN => chi4 d.1 ^ 2 / (d.1 : ℝ) ^ (2 * s)) (g := fun w : CP => cpTerm s w) hDn (summable_cp hs))
  have h2 : HasSum (fun x : PosN × CP => cpTerm s (pairMap x)) (Lchi4 s ^ 2) :=
    (Equiv.ofBijective _ pairMap_bijective).hasSum_iff.2 (hasSum_pairs hs)
  have e : (fun x : PosN × CP => cpTerm s (pairMap x)) =
      fun x => chi4 x.1.1 ^ 2 / (x.1.1 : ℝ) ^ (2 * s) * cpTerm s x.2 := funext (cpTerm_pairMap s)
  rw [e] at h2
  have hEq := h2.unique hprod
  have hz : zetaOdd (2 * s) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_zetaOdd (by omega))).ne'
  rw [hEq, mul_div_cancel_left₀ _ hz]
  exact hG

/-- Solutions of `n₁ n₄^k = n₂ n₃^k` in positive integers. -/
def Sol (k : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {v | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2 ∧ v.1 * v.2.2.2 ^ k = v.2.1 * v.2.2.1 ^ k}

/-- The parametrization `(d, t, (u, v)) ↦ (t u^k, t v^k, d u, d v)`. -/
def tupMap (k : ℕ) (x : PosN × PosN × CP) : Sol k :=
  ⟨(x.2.1.1 * x.2.2.1.1 ^ k, x.2.1.1 * x.2.2.1.2 ^ k, x.1.1 * x.2.2.1.1, x.1.1 * x.2.2.1.2),
    Nat.mul_pos x.2.1.2 (pow_pos x.2.2.2.1 k), Nat.mul_pos x.2.1.2 (pow_pos x.2.2.2.2.1 k),
    Nat.mul_pos x.1.2 x.2.2.2.1, Nat.mul_pos x.1.2 x.2.2.2.2.1, by ring⟩

lemma tupMap_bijective (k : ℕ) : Function.Bijective (tupMap k) := by
  constructor
  · rintro ⟨⟨d, hd⟩, ⟨t, ht⟩, ⟨⟨u, v⟩, hu, hv, huv⟩⟩ ⟨⟨d', hd'⟩, ⟨t', ht'⟩, ⟨⟨u', v'⟩, hu2, hv2, huv'⟩⟩ h
    have h1 : t * u ^ k = t' * u' ^ k := congrArg (fun z : Sol k => z.1.1) h
    have h3 : d * u = d' * u' := congrArg (fun z : Sol k => z.1.2.2.1) h
    have h4 : d * v = d' * v' := congrArg (fun z : Sol k => z.1.2.2.2) h
    have hdd : d = d' := by
      rw [← gcd_eq_of_coprime (d := d) huv, ← gcd_eq_of_coprime (d := d') huv', h3, h4]
    subst hdd
    have hu' := Nat.eq_of_mul_eq_mul_left hd h3
    have hv' := Nat.eq_of_mul_eq_mul_left hd h4
    subst hu' hv'
    have htt : t = t' := Nat.eq_of_mul_eq_mul_right (pow_pos hu k) h1
    subst htt
    rfl
  · rintro ⟨⟨n₁, n₂, n₃, n₄⟩, h₁, h₂, h₃, h₄, heq⟩
    set d := Nat.gcd n₃ n₄
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ h₃
    set u := n₃ / d
    set v := n₄ / d
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd h₃ (Nat.gcd_dvd_left _ _)) hdpos
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd h₄ (Nat.gcd_dvd_right _ _)) hdpos
    have huv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hdpos
    have e3 : n₃ = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have e4 : n₄ = d * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have heq' : n₁ * v ^ k = n₂ * u ^ k := by
      rw [e3, e4, mul_pow, mul_pow] at heq
      have hdk : 0 < d ^ k := pow_pos hdpos k
      have : d ^ k * (n₁ * v ^ k) = d ^ k * (n₂ * u ^ k) := by linarith [heq]
      exact Nat.eq_of_mul_eq_mul_left hdk this
    have hdvd : u ^ k ∣ n₁ := by
      have h' : u ^ k ∣ n₁ * v ^ k := ⟨n₂, by rw [heq']; ring⟩
      exact (Nat.Coprime.pow k k huv).dvd_of_dvd_mul_right h'
    obtain ⟨t, ht⟩ := hdvd
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have e2 : n₂ = t * v ^ k := by
      have hk : 0 < u ^ k := pow_pos hu k
      rw [ht] at heq'
      apply Nat.eq_of_mul_eq_mul_right hk
      linarith [heq']
    refine ⟨(⟨d, hdpos⟩, ⟨t, htpos⟩, ⟨(u, v), hu, hv, huv⟩), ?_⟩
    apply Subtype.ext
    show (t * u ^ k, t * v ^ k, d * u, d * v) = (n₁, n₂, n₃, n₄)
    rw [ht, e2, ← e3, ← e4]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩

lemma dTerm_tupMap (k : ℕ) (x : PosN × PosN × CP) :
    dTerm k (tupMap k x) =
      chi4 x.1.1 ^ 2 / (x.1.1 : ℝ) ^ 2 * (1 / (x.2.1.1 : ℝ) ^ 2 * cpTerm (k + 1) x.2.2) := by
  obtain ⟨⟨d, hd⟩, ⟨t, ht⟩, ⟨⟨u, v⟩, hu, hv, huv⟩⟩ := x
  simp only [tupMap, dTerm, cpTerm]
  have hc : t * u ^ k * (d * v) ^ k = t * v ^ k * (d * u) ^ k := by ring
  simp only [hc, ↓reduceIte]
  simp only [chi4_mul, Nat.cast_mul, Nat.cast_pow]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

lemma dTerm_support (k : ℕ) : Function.support (dTerm k) ⊆ Sol k := by
  intro v hv
  obtain ⟨n₁, n₂, n₃, n₄⟩ := v
  rw [Function.mem_support, dTerm] at hv
  split_ifs at hv with h
  · refine ⟨Nat.pos_of_ne_zero fun h0 => hv ?_, Nat.pos_of_ne_zero fun h0 => hv ?_,
      Nat.pos_of_ne_zero fun h0 => hv ?_, Nat.pos_of_ne_zero fun h0 => hv ?_, h⟩
    · dsimp only at h0; rw [h0]; simp only [Nat.cast_zero, zero_mul, div_zero]
    · dsimp only at h0; rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
    · dsimp only at h0; rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
    · dsimp only at h0; rw [h0]; simp only [Nat.cast_zero, mul_zero, div_zero]
  · exact absurd rfl hv

/-- **The full sum is `C_k`.** -/
theorem hasSum_dTerm {k : ℕ} (hk : 1 ≤ k) : HasSum (dTerm k) (Ck k) := by
  have hs : 2 ≤ k + 1 := by omega
  have hD := hasSum_odd_pos (le_refl 2)
  have hT : HasSum (fun t : PosN => 1 / (t.1 : ℝ) ^ 2) (π ^ 2 / 6) := by
    have hsupp : Function.support (fun n : ℕ => 1 / (n : ℝ) ^ 2) ⊆ PosN := by
      intro t ht
      rw [Function.mem_support] at ht
      exact Nat.pos_of_ne_zero fun h => ht (by rw [h]; norm_num)
    exact (hasSum_subtype_iff_of_support_subset hsupp).2 hasSum_zeta_two
  have hC := hasSum_coprime hs
  have hTn : Summable (fun t : PosN => ‖1 / (t.1 : ℝ) ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hT.summable
    rw [Real.norm_of_nonneg (by positivity)]
  have hDn : Summable (fun d : PosN => ‖chi4 d.1 ^ 2 / (d.1 : ℝ) ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hD.summable
    rw [Real.norm_of_nonneg (by positivity)]
  have hTC := hT.mul hC (summable_mul_of_summable_norm (f := fun t : PosN => 1 / (t.1 : ℝ) ^ 2)
    (g := fun w : CP => cpTerm (k + 1) w) hTn (summable_cp hs))
  have hTCn : Summable (fun x : PosN × CP => ‖1 / (x.1.1 : ℝ) ^ 2 * cpTerm (k + 1) x.2‖) := by
    refine (hTn.mul_norm (summable_cp hs)).congr fun x => ?_
    rw [norm_mul]
  have hall := hD.mul hTC (summable_mul_of_summable_norm (f := fun d : PosN => chi4 d.1 ^ 2 / (d.1 : ℝ) ^ 2)
    (g := fun x : PosN × CP => 1 / (x.1.1 : ℝ) ^ 2 * cpTerm (k + 1) x.2) hDn hTCn)
  have h2 : HasSum (fun x : PosN × PosN × CP => dTerm k (tupMap k x))
      (zetaOdd 2 * (π ^ 2 / 6 * (Lchi4 (k + 1) ^ 2 / zetaOdd (2 * (k + 1))))) := by
    have e : (fun x : PosN × PosN × CP => dTerm k (tupMap k x)) =
        fun x => chi4 x.1.1 ^ 2 / (x.1.1 : ℝ) ^ 2 * (1 / (x.2.1.1 : ℝ) ^ 2 * cpTerm (k + 1) x.2.2) :=
      funext (dTerm_tupMap k)
    rw [e]; exact hall
  have h3 : HasSum (fun v : Sol k => dTerm k v)
      (zetaOdd 2 * (π ^ 2 / 6 * (Lchi4 (k + 1) ^ 2 / zetaOdd (2 * (k + 1))))) :=
    (Equiv.ofBijective _ (tupMap_bijective k)).hasSum_iff.1 h2
  have h4 := (hasSum_subtype_iff_of_support_subset (dTerm_support k)).1 h3
  convert h4 using 1
  rw [Ck_eq hk, zetaOdd_two, mixedFactor, show 2 * (k + 1) = 2 * k + 2 by ring]
  ring

lemma dTerm_eq_zero_of {k : ℕ} {v : ℕ × ℕ × ℕ × ℕ}
    (h : v.1 = 0 ∨ v.2.1 = 0 ∨ v.2.2.1 = 0 ∨ v.2.2.2 = 0) : dTerm k v = 0 := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := v
  unfold dTerm
  split_ifs
  · dsimp only at h ⊢
    rcases h with h | h | h | h <;> rw [h] <;> simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
  · rfl

/-- **`D_k(Y) → C_k`.** -/
theorem tendsto_Dk {k : ℕ} (hk : 1 ≤ k) : Tendsto (Dk k) atTop (𝓝 (Ck k)) := by
  have h := (hasSum_dTerm hk)
  let box : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun Y =>
    range (Y + 1) ×ˢ range (Y + 1) ×ˢ range (Y + 1) ×ˢ range (Y + 1)
  have hmono : Monotone box := by
    intro a b hab
    have hr : range (a + 1) ⊆ range (b + 1) := range_subset_range.2 (by omega)
    exact product_subset_product hr (product_subset_product hr (product_subset_product hr hr))
  have hbox : Tendsto box atTop atTop := by
    refine tendsto_atTop_finset_of_monotone hmono fun v => ⟨v.1 + v.2.1 + v.2.2.1 + v.2.2.2, ?_⟩
    simp only [box, mem_product, mem_range]
    omega
  have ht := h.comp hbox
  refine ht.congr fun Y => ?_
  simp only [Function.comp, Dk]
  symm
  apply sum_subset
  · intro v hv
    simp only [mem_product, mem_Icc, mem_range, box] at hv ⊢
    omega
  · intro v hv hv'
    apply dTerm_eq_zero_of
    simp only [mem_product, mem_Icc, mem_range, box] at hv hv'
    omega

end MixedMeanSquare
