/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Polynomial growth of common neighbours from Bennett's theorem

This module is Section 3 of the proof. Assume Bennett's Theorem 3.2, the hypothesis
`BennettTheorem32`, and let `n` be a nonzero integer throughout.

* `upsilon_bounds`: for integers `a₀ < a₁ < a₂`, Bennett's quantity satisfies
  `1 < Υ(a₀, a₁, a₂) < (a₂ - a₀)³ / 2`.
* `growth_bound` (Proposition 3.2 of the proof, which is Proposition 3.1 of Tsang and Yip,
  arXiv:2512.03441): let `n` be a nonzero integer, `0 < a₁ < a₂ < a₃` and `b₁ < b₂` natural
  numbers such that `aᵢ bⱼ + n` is a square for `i = 1, 2, 3` and `j = 1, 2`. If `a₃ ≥ 7` and
  `b₁ > a₃¹⁷ |n|¹⁰`, then `b₂ < b₁¹²⁰`.
* `commonNbrs_growth` (Corollary 3.3 of the proof): for `0 < a < b < c` and elements `d < e`
  of `𝒩_n(a, b, c)` with `d > (9c)¹⁷ (9|n|)¹⁰`, we have `e < d¹²⁰`.
* `growth_hyp_of_H`, `growth_hyp_shift_one`, `growth_hyp_shift_one_of_pow`: the size condition
  of Corollary 3.3 holds when `d > max {c, (10|n|)⁶}²²`, and for `n = 1` when `d > 9²⁷ c¹⁷`,
  which holds when `c ≥ 3` and `d > c⁷¹`.
-/

public section

namespace NoK1616DiophantineGraphs

open Real

/-- **Bounds on Bennett's `Υ`.** For integers `a₀ < a₁ < a₂`, the quantity
`Υ = bennettUpsilon a₀ a₁ a₂` satisfies `1 < Υ < (a₂ - a₀)³ / 2`. This is (3.4) of the proof,
there stated for the triple of Proposition 3.2. -/
theorem upsilon_bounds (a₀ a₁ a₂ : ℤ) (h01 : a₀ < a₁) (h12 : a₁ < a₂) :
    1 < bennettUpsilon a₀ a₁ a₂ ∧ bennettUpsilon a₀ a₁ a₂ < ((a₂ - a₀ : ℤ) : ℝ) ^ 3 / 2 := by
  have hA : (1 : ℝ) ≤ ((a₂ - a₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ a₂ - a₁)
  have hB : (1 : ℝ) ≤ ((a₁ - a₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ a₁ - a₀)
  have e1 : ((a₂ - a₀ : ℤ) : ℝ) = ((a₂ - a₁ : ℤ) : ℝ) + ((a₁ - a₀ : ℤ) : ℝ) := by
    push_cast; ring
  have e2 : ((2 * a₂ - a₀ - a₁ : ℤ) : ℝ) = 2 * ((a₂ - a₁ : ℤ) : ℝ) + ((a₁ - a₀ : ℤ) : ℝ) := by
    push_cast; ring
  have e3 : ((a₁ + a₂ - 2 * a₀ : ℤ) : ℝ) = ((a₂ - a₁ : ℤ) : ℝ) + 2 * ((a₁ - a₀ : ℤ) : ℝ) := by
    push_cast; ring
  unfold bennettUpsilon
  rw [e1, e2, e3]
  generalize ((a₂ - a₁ : ℤ) : ℝ) = A at hA ⊢
  generalize ((a₁ - a₀ : ℤ) : ℝ) = B at hB ⊢
  have hAB : (2 : ℝ) ≤ A + B := by linarith
  split_ifs
  · constructor
    · rw [lt_div_iff₀ (by positivity)]
      have h1 : (A + B) ^ 2 ≤ (A + B) ^ 2 * A ^ 2 := by
        have : (1 : ℝ) ≤ A ^ 2 := by nlinarith
        nlinarith [sq_nonneg (A + B)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have key : (A + B) ^ 3 * (2 * A + B) - (A + B) ^ 2 * A ^ 2 * 2 =
          (A + B) ^ 2 * (3 * A * B + B ^ 2) := by ring
      have : 0 < (A + B) ^ 2 * (3 * A * B + B ^ 2) := by positivity
      linarith
  · constructor
    · rw [lt_div_iff₀ (by positivity)]
      have h1 : (A + B) ^ 2 ≤ (A + B) ^ 2 * B ^ 2 := by
        have : (1 : ℝ) ≤ B ^ 2 := by nlinarith
        nlinarith [sq_nonneg (A + B)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have key : (A + B) ^ 3 * (A + 2 * B) - (A + B) ^ 2 * B ^ 2 * 2 =
          (A + B) ^ 2 * (A ^ 2 + 3 * A * B) := by ring
      have : 0 < (A + B) ^ 2 * (A ^ 2 + 3 * A * B) := by positivity
      linarith

/-- Step 1 of Proposition 3.2 of the proof: the approximation (3.2), for one of the two smaller
labels `a`. -/
theorem approx_step (n a a₁ a₃ b₁ b₂ r s t z : ℝ) (ha1 : 1 ≤ a₁) (ha : a₁ ≤ a) (ha3 : a < a₃)
    (hb1 : |n| < b₁) (hn : n ≠ 0) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hz : 0 < z)
    (hr2 : r ^ 2 = a * b₁ + n) (hs2 : s ^ 2 = a * b₂ + n) (ht2 : t ^ 2 = a₃ * b₁ + n)
    (hz2 : z ^ 2 = a₃ * b₂ + n) :
    |√(1 + n * (a₃ - a) / (a * t ^ 2)) - a₃ * r * s / (a * t * z)| <
      a₃ * |n| / (a₁ * z ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ha30 : 0 < a₃ := by linarith
  have hlin : a * t ^ 2 + n * (a₃ - a) = a₃ * r ^ 2 := by rw [hr2, ht2]; ring
  have key : 1 + n * (a₃ - a) / (a * t ^ 2) = a₃ * r ^ 2 / (a * t ^ 2) := by
    field_simp
    linarith
  set θ := √(1 + n * (a₃ - a) / (a * t ^ 2)) with hθ
  have hθ2 : θ ^ 2 = 1 + n * (a₃ - a) / (a * t ^ 2) :=
    Real.sq_sqrt (by rw [key]; positivity)
  have θpos : 0 < θ := Real.sqrt_pos.mpr (by rw [key]; positivity)
  set w := a₃ * r * s / (a * t * z) with hw
  have wpos : 0 < w := by positivity
  have hw2 : w ^ 2 = θ ^ 2 * (a₃ * s ^ 2 / (a * z ^ 2)) := by
    rw [hθ2, key, hw]; field_simp
  have hsz : a * z ^ 2 - a₃ * s ^ 2 = -(n * (a₃ - a)) := by rw [hs2, hz2]; ring
  have hdiff : θ ^ 2 - w ^ 2 = θ ^ 2 * ((a * z ^ 2 - a₃ * s ^ 2) / (a * z ^ 2)) := by
    rw [hw2]; field_simp
  rw [hsz] at hdiff
  set K := |n| * (a₃ - a) / (a * z ^ 2) with hK
  have Kpos : 0 < K := by
    have : 0 < |n| := abs_pos.mpr hn
    have : 0 < a₃ - a := by linarith
    positivity
  have habs : |θ - w| * (θ + w) = θ ^ 2 * K := by
    rw [← abs_of_pos (by positivity : 0 < θ + w), ← abs_mul,
      show (θ - w) * (θ + w) = θ ^ 2 - w ^ 2 by ring, hdiff, abs_mul,
      abs_of_pos (pow_pos θpos 2), abs_div, abs_neg, abs_mul,
      abs_of_pos (sub_pos.2 ha3), abs_of_pos (by positivity : 0 < a * z ^ 2)]
  have hb0 : 0 < b₁ := lt_of_le_of_lt (abs_nonneg n) hb1
  have hlt : θ ^ 2 < θ + w := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have : n * (a₃ - a) / (a * t ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (sub_pos.2 ha3)) (by positivity)
      have hθ1 : θ ^ 2 < 1 := by rw [hθ2]; linarith
      have hθlt : θ < 1 := by
        by_contra h
        push Not at h
        have : 1 ≤ θ ^ 2 := one_le_pow₀ h
        linarith
      have : θ * θ < θ * 1 := mul_lt_mul_of_pos_left hθlt θpos
      have e : θ ^ 2 = θ * θ := sq θ
      linarith
    · have hnb : n < b₁ := by rwa [abs_of_pos hpos] at hb1
      have hnt : n * (a₃ - a) < a * t ^ 2 := by
        rw [ht2]
        have h1 : 1 * (a₃ * b₁) ≤ a * (a₃ * b₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : a₃ * n < a₃ * b₁ := mul_lt_mul_of_pos_left hnb ha30
        have h3 : 0 < a * n := mul_pos ha0 hpos
        linarith
      have hθ2lt : θ ^ 2 < 2 := by
        rw [hθ2]
        have := (div_lt_one (by positivity : 0 < a * t ^ 2)).2 hnt
        linarith
      have hwθ : θ < w := by
        have hneg : θ ^ 2 - w ^ 2 < 0 := by
          rw [hdiff]
          have : 0 < n * (a₃ - a) := mul_pos hpos (sub_pos.2 ha3)
          have : -(n * (a₃ - a)) / (a * z ^ 2) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (by positivity)
          exact mul_neg_of_pos_of_neg (pow_pos θpos 2) this
        exact lt_of_pow_lt_pow_left₀ 2 wpos.le (by linarith)
      have e : θ ^ 2 = θ * θ := sq θ
      by_cases h1 : θ ≤ 1
      · have : θ * θ ≤ θ * 1 := mul_le_mul_of_nonneg_left h1 θpos.le
        linarith
      · push Not at h1
        linarith
  have hθK : |θ - w| < K := by
    have h1 : |θ - w| * (θ + w) < K * (θ + w) := by
      rw [habs]
      nlinarith [mul_lt_mul_of_pos_right hlt Kpos]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  refine lt_of_lt_of_le hθK ?_
  rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (a₃ - a) * a₁ ≤ a₃ * a := by nlinarith
  calc |n| * (a₃ - a) * (a₁ * z ^ 2) = (|n| * z ^ 2) * ((a₃ - a) * a₁) := by ring
    _ ≤ (|n| * z ^ 2) * (a₃ * a) := by gcongr
    _ = a₃ * |n| * (a * z ^ 2) := by ring

/-- Step 3 of Proposition 3.2 of the proof: the product of the three bracketed factors in the
estimate of the denominator of `Y`, which leads to (3.5), is at most `a₃¹⁴/64`. -/
theorem core_product_le (a₁ a₂ a₃ : ℝ) (ha1 : 1 ≤ a₁) (h12 : a₁ + 1 ≤ a₂) (h23 : a₂ + 1 ≤ a₃) :
    a₁ * a₂ ^ 4 * (a₃ - a₁) ^ 5 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2 ≤ a₃ ^ 14 / 64 := by
  have hu1 : a₁ * (a₃ - a₁) ≤ a₃ ^ 2 / 4 := by nlinarith [sq_nonneg (a₃ - 2 * a₁)]
  have hu2 : a₂ * (a₃ - a₂) ≤ a₃ ^ 2 / 4 := by nlinarith [sq_nonneg (a₃ - 2 * a₂)]
  have hw : a₂ * (a₃ - a₁) ^ 2 * (a₂ - a₁) ≤ a₃ ^ 4 := by
    have e1 : a₂ ≤ a₃ := by linarith
    have e2 : (a₃ - a₁) ^ 2 ≤ a₃ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e3 : a₂ - a₁ ≤ a₃ := by linarith
    calc a₂ * (a₃ - a₁) ^ 2 * (a₂ - a₁) ≤ a₃ * a₃ ^ 2 * a₃ :=
          mul_le_mul (mul_le_mul e1 e2 (sq_nonneg _) (by linarith)) e3 (by linarith)
            (mul_nonneg (by linarith) (sq_nonneg _))
      _ = a₃ ^ 4 := by ring
  have h0u1 : 0 ≤ a₁ * (a₃ - a₁) := by
    have : 0 ≤ a₃ - a₁ := by linarith
    positivity
  have h0u2 : 0 ≤ a₂ * (a₃ - a₂) := by
    have : 0 ≤ a₃ - a₂ := by linarith
    nlinarith
  have h0w : 0 ≤ a₂ * (a₃ - a₁) ^ 2 * (a₂ - a₁) := by
    have : 0 ≤ a₂ - a₁ := by linarith
    have : 0 ≤ a₂ := by linarith
    positivity
  calc a₁ * a₂ ^ 4 * (a₃ - a₁) ^ 5 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2
        = (a₁ * (a₃ - a₁)) * (a₂ * (a₃ - a₂)) ^ 2 * (a₂ * (a₃ - a₁) ^ 2 * (a₂ - a₁)) ^ 2 := by
          ring
    _ ≤ (a₃ ^ 2 / 4) * (a₃ ^ 2 / 4) ^ 2 * (a₃ ^ 4) ^ 2 := by gcongr
    _ = a₃ ^ 14 / 64 := by ring

/-- Step 3 of Proposition 3.2 of the proof: the lower bound (3.5) for `Y`, in the form
`Y¹⁰ > b₁`. -/
theorem core_Y (m a₁ a₂ a₃ b₁ T U : ℝ) (hm : 1 ≤ m) (ha1 : 1 ≤ a₁) (h12 : a₁ + 1 ≤ a₂)
    (h23 : a₂ + 1 ≤ a₃) (hbig : a₃ ^ 17 * m ^ 10 < b₁) (hT : a₃ * b₁ / 2 < T) (hU : 0 < U)
    (hU2 : U < (m * (a₃ - a₁) * a₂) ^ 3 / 2) :
    b₁ < (1.7 * (a₁ * a₂ * T) ^ 2 /
      (m ^ 6 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2)) /
      (33 * (a₁ * a₂ * T) * U)) ^ 10 := by
  have ha2 : 0 < a₂ := by linarith
  have ha3 : 0 < a₃ := by linarith
  have h31 : 0 < a₃ - a₁ := by linarith
  have h32 : 0 < a₃ - a₂ := by linarith
  have h21 : 0 < a₂ - a₁ := by linarith
  have hm0 : 0 < m := by linarith
  have hb0 : 0 < b₁ := lt_of_le_of_lt (by positivity) hbig
  have hT0 : 0 < T := lt_of_le_of_lt (by positivity) hT
  set Q := a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hYeq : 1.7 * (a₁ * a₂ * T) ^ 2 / (m ^ 6 * Q) / (33 * (a₁ * a₂ * T) * U) =
      1.7 * (a₁ * a₂ * T) / (33 * m ^ 6 * Q * U) := by
    field_simp
  rw [hYeq]
  have hP := core_product_le a₁ a₂ a₃ ha1 h12 h23
  have hQU : 33 * m ^ 6 * Q * U < (33 / 128) * m ^ 9 * a₁ * a₂ * a₃ ^ 16 := by
    calc 33 * m ^ 6 * Q * U < 33 * m ^ 6 * Q * ((m * (a₃ - a₁) * a₂) ^ 3 / 2) := by gcongr
      _ = (33 / 2) * m ^ 9 * (a₁ * a₂ * a₃ ^ 2) *
          (a₁ * a₂ ^ 4 * (a₃ - a₁) ^ 5 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2) := by rw [hQ]; ring
      _ ≤ (33 / 2) * m ^ 9 * (a₁ * a₂ * a₃ ^ 2) * (a₃ ^ 14 / 64) := by gcongr
      _ = (33 / 128) * m ^ 9 * a₁ * a₂ * a₃ ^ 16 := by ring
  set W := b₁ / (m ^ 9 * a₃ ^ 15) with hW
  have hW0 : 0 < W := by positivity
  have hWY : W < 1.7 * (a₁ * a₂ * T) / (33 * m ^ 6 * Q * U) := by
    rw [hW, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : b₁ * (33 * m ^ 6 * Q * U) < b₁ * ((33 / 128) * m ^ 9 * a₁ * a₂ * a₃ ^ 16) :=
      mul_lt_mul_of_pos_left hQU hb0
    have h2 : 1.7 * (a₁ * a₂ * (a₃ * b₁ / 2)) * (m ^ 9 * a₃ ^ 15) <
        1.7 * (a₁ * a₂ * T) * (m ^ 9 * a₃ ^ 15) := by gcongr
    have h3 : b₁ * ((33 / 128) * m ^ 9 * a₁ * a₂ * a₃ ^ 16) ≤
        1.7 * (a₁ * a₂ * (a₃ * b₁ / 2)) * (m ^ 9 * a₃ ^ 15) := by
      have : 0 ≤ b₁ * m ^ 9 * a₁ * a₂ * a₃ ^ 16 := by positivity
      nlinarith
    linarith
  have hW10 : b₁ ≤ W ^ 10 := by
    rw [hW, div_pow, le_div_iff₀ (by positivity)]
    have h1 : (a₃ ^ 17 * m ^ 10) ^ 9 ≤ b₁ ^ 9 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hbig) 9
    have h2 : a₃ ^ 150 ≤ a₃ ^ 153 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc b₁ * (m ^ 9 * a₃ ^ 15) ^ 10 = b₁ * (m ^ 90 * a₃ ^ 150) := by ring
      _ ≤ b₁ * (m ^ 90 * a₃ ^ 153) := by gcongr
      _ = b₁ * (a₃ ^ 17 * m ^ 10) ^ 9 := by ring
      _ ≤ b₁ * b₁ ^ 9 := by gcongr
      _ = b₁ ^ 10 := by ring
  exact lt_of_le_of_lt hW10 (pow_lt_pow_left₀ hWY (le_of_lt hW0) (by norm_num))

/-- Step 3 of Proposition 3.2 of the proof: the upper bound (3.6) for `X`. -/
theorem core_X (m a₁ a₂ a₃ b₁ T : ℝ) (hm : 1 ≤ m) (ha1 : 1 ≤ a₁) (h12 : a₁ + 1 ≤ a₂)
    (h23 : a₂ + 1 ≤ a₃) (h7 : 7 ≤ a₃) (hmb : m < b₁) (hT0 : 0 < T) (hT : T ≤ a₃ * b₁ + m) :
    1.7 * (a₁ * a₂ * T) ^ 2 /
      (m ^ 6 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2)) <
      b₁ ^ 2 := by
  have ha2 : 0 < a₂ := by linarith
  have ha3 : 0 < a₃ := by linarith
  have hb0 : 0 < b₁ := by linarith
  have h31 : 2 ≤ a₃ - a₁ := by linarith
  have h32 : 1 ≤ a₃ - a₂ := by linarith
  have h21 : 1 ≤ a₂ - a₁ := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have hT' : T < 8 / 7 * (a₃ * b₁) := by nlinarith
  have hT2 : T ^ 2 < (8 / 7 * (a₃ * b₁)) ^ 2 := pow_lt_pow_left₀ hT' hT0.le (by norm_num)
  have hm6 : 1 ≤ m ^ 6 := one_le_pow₀ hm
  have hD : 4 ≤ (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2 := by
    have e1 : 4 ≤ (a₃ - a₁) ^ 2 := by nlinarith
    have e2 : 1 ≤ (a₃ - a₂) ^ 2 := by nlinarith
    have e3 : 1 ≤ (a₂ - a₁) ^ 2 := by nlinarith
    calc (4 : ℝ) = 4 * 1 * 1 := by ring
      _ ≤ (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2 := by gcongr
  set S := (a₁ * a₂) ^ 2 with hS
  have hS0 : 0 < S := by positivity
  calc 1.7 * (a₁ * a₂ * T) ^ 2 = 1.7 * S * T ^ 2 := by rw [hS]; ring
    _ < 1.7 * S * (8 / 7 * (a₃ * b₁)) ^ 2 := by gcongr
    _ ≤ b₁ ^ 2 * (1 * (S * a₃ ^ 2 * 4)) := by
        have : 0 ≤ S * a₃ ^ 2 * b₁ ^ 2 := by positivity
        nlinarith
    _ ≤ b₁ ^ 2 * (m ^ 6 * (S * a₃ ^ 2 * ((a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2))) := by
        gcongr
    _ = b₁ ^ 2 * (m ^ 6 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 *
          (a₂ - a₁) ^ 2)) := by rw [hS]; ring

/-- Step 4 of Proposition 3.2 of the proof: the bound `Ω < b₁³`. -/
theorem core_Omega (m a₁ a₂ a₃ b₁ T U : ℝ) (hm : 1 ≤ m) (ha1 : 1 ≤ a₁) (h12 : a₁ + 1 ≤ a₂)
    (h23 : a₂ + 1 ≤ a₃) (h7 : 7 ≤ a₃) (hbig : a₃ ^ 17 * m ^ 10 < b₁) (hT0 : 0 < T)
    (hT : T < 2 * a₃ * b₁) (_hU : 0 < U) (hU2 : U < (m * (a₃ - a₁) * a₂) ^ 3 / 2) :
    130 * a₁ ^ 2 * a₂ ^ 3 * a₃ * T ^ 2 * m * U < b₁ ^ 3 := by
  have ha2 : 0 < a₂ := by linarith
  have ha3 : 0 < a₃ := by linarith
  have h31 : 0 < a₃ - a₁ := by linarith
  have hm0 : 0 < m := by linarith
  have hb0 : 0 < b₁ := lt_of_le_of_lt (by positivity) hbig
  have hprod : a₁ ^ 2 * a₂ ^ 6 * (a₃ - a₁) ^ 3 ≤ a₃ ^ 11 := by
    have e1 : a₁ ^ 2 ≤ a₃ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : a₂ ^ 6 ≤ a₃ ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have e3 : (a₃ - a₁) ^ 3 ≤ a₃ ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc a₁ ^ 2 * a₂ ^ 6 * (a₃ - a₁) ^ 3 ≤ a₃ ^ 2 * a₃ ^ 6 * a₃ ^ 3 :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
            (by positivity)
      _ = a₃ ^ 11 := by ring
  have hT2 : T ^ 2 < (2 * a₃ * b₁) ^ 2 := pow_lt_pow_left₀ hT hT0.le (by norm_num)
  have hb : 260 * a₃ ^ 14 * m ^ 4 < b₁ := by
    have h1 : 343 ≤ a₃ ^ 3 := by
      calc (343 : ℝ) = 7 ^ 3 := by norm_num
        _ ≤ a₃ ^ 3 := pow_le_pow_left₀ (by norm_num) h7 3
    have h2 : m ^ 4 ≤ m ^ 10 := pow_le_pow_right₀ hm (by norm_num)
    calc 260 * a₃ ^ 14 * m ^ 4 < 343 * a₃ ^ 14 * m ^ 4 := by
          have : 0 < a₃ ^ 14 * m ^ 4 := by positivity
          nlinarith
      _ ≤ a₃ ^ 3 * a₃ ^ 14 * m ^ 10 := by gcongr
      _ = a₃ ^ 17 * m ^ 10 := by ring
      _ < b₁ := hbig
  calc 130 * a₁ ^ 2 * a₂ ^ 3 * a₃ * T ^ 2 * m * U
        < 130 * a₁ ^ 2 * a₂ ^ 3 * a₃ * T ^ 2 * m * ((m * (a₃ - a₁) * a₂) ^ 3 / 2) := by gcongr
    _ = 65 * (a₁ ^ 2 * a₂ ^ 6 * (a₃ - a₁) ^ 3) * a₃ * m ^ 4 * T ^ 2 := by ring
    _ ≤ 65 * a₃ ^ 11 * a₃ * m ^ 4 * T ^ 2 := by gcongr
    _ < 65 * a₃ ^ 11 * a₃ * m ^ 4 * (2 * a₃ * b₁) ^ 2 := by gcongr
    _ = (260 * a₃ ^ 14 * m ^ 4) * b₁ ^ 2 := by ring
    _ < b₁ * b₁ ^ 2 := by gcongr
    _ = b₁ ^ 3 := by ring

/-- Steps 3 and 4 of Proposition 3.2 of the proof: from the inequality given by Bennett's
theorem to `z < b₁⁶⁰`. -/
theorem growth_core (n a₁ a₂ a₃ b₁ t z N q Pi U lam : ℝ) (hn : 1 ≤ |n|) (ha1 : 1 ≤ a₁)
    (h12 : a₁ + 1 ≤ a₂) (h23 : a₂ + 1 ≤ a₃) (h7 : 7 ≤ a₃) (hbig : a₃ ^ 17 * |n| ^ 10 < b₁)
    (ht2 : t ^ 2 = a₃ * b₁ + n) (ht : 0 < t) (hz : 1 ≤ z) (hN : N = a₁ * a₂ * t ^ 2)
    (hq : q = a₁ * a₂ * t * z)
    (hPi : Pi = (n * (a₃ - a₁) * a₂) ^ 2 * (n * (a₃ - a₂) * a₁) ^ 2 * (n * a₃ * (a₂ - a₁)) ^ 2)
    (hU1 : 1 < U) (hU2 : U < (|n| * (a₃ - a₁) * a₂) ^ 3 / 2)
    (hlam : lam = 1 + Real.log (33 * N * U) / Real.log (1.7 * N ^ 2 / Pi))
    (hB : (130 * N * U)⁻¹ * |q| ^ (-lam) < a₃ * |n| / (a₁ * z ^ 2)) : z < b₁ ^ 60 := by
  subst hN hq hPi
  set m := |n| with hm
  have ha2 : 0 < a₂ := by linarith
  have ha3 : 0 < a₃ := by linarith
  have hm0 : 0 < m := by linarith
  have hz0 : 0 < z := by linarith
  have hb0 : 0 < b₁ := lt_of_le_of_lt (by positivity) hbig
  have hmb : m < b₁ := by
    have h1 : m ≤ m ^ 10 := le_self_pow₀ hn (by norm_num)
    have h2 : 1 ≤ a₃ ^ 17 := one_le_pow₀ (by linarith)
    have h3 : m ^ 10 ≤ a₃ ^ 17 * m ^ 10 := le_mul_of_one_le_left (by positivity) h2
    linarith
  have hn1 : -m ≤ n := neg_abs_le n
  have hn2 : n ≤ m := le_abs_self n
  have h7b : 7 * b₁ ≤ a₃ * b₁ := mul_le_mul_of_nonneg_right h7 hb0.le
  have hT1 : a₃ * b₁ / 2 < t ^ 2 := by linarith
  have hT2 : t ^ 2 < 2 * a₃ * b₁ := by linarith
  have hT3 : t ^ 2 ≤ a₃ * b₁ + m := by linarith
  have hT0 : 0 < t ^ 2 := by positivity
  have hb1 : 1 < b₁ := by
    have : 1 ≤ a₃ ^ 17 * m ^ 10 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (one_le_pow₀ hn)
    linarith
  have hPi' : (n * (a₃ - a₁) * a₂) ^ 2 * (n * (a₃ - a₂) * a₁) ^ 2 * (n * a₃ * (a₂ - a₁)) ^ 2 =
      m ^ 6 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2) := by
    have e : n ^ 2 = m ^ 2 := (sq_abs n).symm
    calc (n * (a₃ - a₁) * a₂) ^ 2 * (n * (a₃ - a₂) * a₁) ^ 2 * (n * a₃ * (a₂ - a₁)) ^ 2
        = (n ^ 2) ^ 3 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 *
          (a₂ - a₁) ^ 2) := by ring
      _ = (m ^ 2) ^ 3 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 *
          (a₂ - a₁) ^ 2) := by rw [e]
      _ = _ := by ring
  rw [hPi'] at hlam
  have hY := core_Y m a₁ a₂ a₃ b₁ (t ^ 2) U hn ha1 h12 h23 hbig hT1 (by linarith) hU2
  have hX := core_X m a₁ a₂ a₃ b₁ (t ^ 2) hn ha1 h12 h23 h7 hmb hT0 hT3
  have hOm := core_Omega m a₁ a₂ a₃ b₁ (t ^ 2) U hn ha1 h12 h23 h7 hbig hT0 hT2 (by linarith) hU2
  set X := 1.7 * (a₁ * a₂ * t ^ 2) ^ 2 /
      (m ^ 6 * (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 2 * (a₃ - a₁) ^ 2 * (a₃ - a₂) ^ 2 * (a₂ - a₁) ^ 2))
    with hXdef
  set A := 33 * (a₁ * a₂ * t ^ 2) * U with hAdef
  have hX0 : 0 < X := by
    have : 0 < a₃ - a₁ := by linarith
    have : 0 < a₃ - a₂ := by linarith
    have : 0 < a₂ - a₁ := by linarith
    positivity
  have ht2one : 1 ≤ t ^ 2 := by linarith
  have ha12 : 1 ≤ a₁ * a₂ := one_le_mul_of_one_le_of_one_le ha1 (by linarith)
  have hNge : 1 ≤ a₁ * a₂ * t ^ 2 := one_le_mul_of_one_le_of_one_le ha12 ht2one
  have hA1 : 1 < A := by
    rw [hAdef]
    have := mul_lt_mul_of_pos_left hU1 (by linarith : (0 : ℝ) < 33 * (a₁ * a₂ * t ^ 2))
    linarith
  have hA0 : 0 < A := by linarith
  set Y := X / A with hYdef
  have hY0 : 0 < Y := by positivity
  have hY1 : 1 < Y := by
    by_contra h
    push Not at h
    have : Y ^ 10 ≤ 1 := pow_le_one₀ hY0.le h
    linarith
  have hXY : X = Y * A := by rw [hYdef]; field_simp
  have hlogX : Real.log X = Real.log Y + Real.log A := by
    rw [hXY, Real.log_mul hY0.ne' hA0.ne']
  have hlogY : Real.log b₁ < 10 * Real.log Y := by
    have := Real.log_lt_log hb0 hY
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogXb : Real.log X < 2 * Real.log b₁ := by
    have := Real.log_lt_log hX0 hX
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA1
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY1
  have hlogb : 0 < Real.log b₁ := Real.log_pos hb1
  have hlogX0 : 0 < Real.log X := by linarith
  have h2lam : 2 - lam = Real.log Y / Real.log X := by
    rw [hlam]
    field_simp
    linarith
  have hlam20 : 1 / 20 < 2 - lam := by
    rw [h2lam, lt_div_iff₀ hlogX0]
    linarith
  have hlam2 : lam < 2 := by linarith
  -- logarithm of Bennett's inequality
  set L := 130 * (a₁ * a₂ * t ^ 2) * U with hLdef
  have hL0 : 0 < L := by positivity
  have hq0 : 0 < a₁ * a₂ * t * z := by positivity
  rw [abs_of_pos hq0] at hB
  have hlhs0 : 0 < L⁻¹ * (a₁ * a₂ * t * z) ^ (-lam) := by positivity
  have hlog := Real.log_lt_log hlhs0 hB
  have e1 : Real.log (L⁻¹ * (a₁ * a₂ * t * z) ^ (-lam)) =
      -Real.log L + (-lam) * Real.log (a₁ * a₂ * t * z) := by
    rw [Real.log_mul (inv_pos.mpr hL0).ne' (Real.rpow_pos_of_pos hq0 _).ne', Real.log_inv,
      Real.log_rpow hq0]
  have e2 : Real.log (a₃ * m / (a₁ * z ^ 2)) =
      Real.log a₃ + Real.log m - (Real.log a₁ + 2 * Real.log z) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha3.ne' hm0.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have e3 : Real.log (a₁ * a₂ * t * z) = Real.log (a₁ * a₂ * t) + Real.log z :=
    Real.log_mul (by positivity) hz0.ne'
  rw [e1, e2, e3] at hlog
  have ht1 : 1 ≤ t := by
    by_contra h
    push Not at h
    have := pow_lt_one₀ ht.le h two_ne_zero
    linarith
  have hLt : 0 ≤ Real.log (a₁ * a₂ * t) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le ha12 ht1)
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  set Ω := L * (a₁ * a₂ * t) ^ 2 * (a₃ * m) / a₁ with hΩ
  have hΩeq : Ω = 130 * a₁ ^ 2 * a₂ ^ 3 * a₃ * (t ^ 2) ^ 2 * m * U := by
    rw [hΩ, hLdef]; field_simp
  have hΩ0 : 0 < Ω := by rw [hΩeq]; positivity
  have hlogΩ : Real.log Ω = Real.log L + 2 * Real.log (a₁ * a₂ * t) +
      (Real.log a₃ + Real.log m) - Real.log a₁ := by
    have f1 : Real.log Ω = Real.log (L * (a₁ * a₂ * t) ^ 2 * (a₃ * m)) - Real.log a₁ :=
      Real.log_div (by positivity) (by positivity)
    have f2 : Real.log (L * (a₁ * a₂ * t) ^ 2 * (a₃ * m)) =
        Real.log (L * (a₁ * a₂ * t) ^ 2) + Real.log (a₃ * m) :=
      Real.log_mul (by positivity) (by positivity)
    have f3 : Real.log (L * (a₁ * a₂ * t) ^ 2) = Real.log L + Real.log ((a₁ * a₂ * t) ^ 2) :=
      Real.log_mul hL0.ne' (by positivity)
    have f4 : Real.log ((a₁ * a₂ * t) ^ 2) = 2 * Real.log (a₁ * a₂ * t) := by
      rw [Real.log_pow]; push_cast; ring
    have f5 : Real.log (a₃ * m) = Real.log a₃ + Real.log m := Real.log_mul ha3.ne' hm0.ne'
    rw [f1, f2, f3, f4, f5]
  have hΩb : Real.log Ω < 3 * Real.log b₁ := by
    have := Real.log_lt_log hΩ0 (by rw [hΩeq]; exact hOm)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hstep : (2 - lam) * Real.log z < Real.log Ω := by
    rw [hlogΩ]
    have : lam * Real.log (a₁ * a₂ * t) ≤ 2 * Real.log (a₁ * a₂ * t) :=
      mul_le_mul_of_nonneg_right hlam2.le hLt
    linarith
  have h20 : 1 / 20 * Real.log z ≤ (2 - lam) * Real.log z :=
    mul_le_mul_of_nonneg_right hlam20.le hlogz
  have hz60 : Real.log z < Real.log (b₁ ^ 60) := by
    rw [Real.log_pow]; push_cast; linarith
  exact (Real.log_lt_log_iff hz0 (by positivity)).mp hz60

/-- Setup of Proposition 3.2 of the proof: a positive square root of a positive square. -/
theorem exists_pos_root {m : ℤ} (h : IsSquare m) (hm : 0 < m) : ∃ r : ℤ, 0 < r ∧ r ^ 2 = m := by
  obtain ⟨r, hr⟩ := h
  refine ⟨|r|, ?_, by rw [sq_abs, sq, hr]⟩
  rcases eq_or_ne r 0 with h0 | h0
  · subst h0; simp at hr; omega
  · exact abs_pos.mpr h0

/-- Step 2 of Proposition 3.2 of the proof: Bennett's condition `N > M⁹`, with
`M = |n| (a₃ - a₁) a₂`. -/
theorem growth_M9 (n : ℤ) (hn : n ≠ 0) (a₁ a₂ a₃ b₁ : ℕ) (ha : 0 < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h7 : 7 ≤ a₃) (t : ℤ) (et : t ^ 2 = (a₃ : ℤ) * b₁ + n)
    (habs : |n| < (b₁ : ℤ)) (hbigZ : (a₃ : ℤ) ^ 17 * |n| ^ 10 < b₁) :
    (|n| * ((a₃ : ℤ) - a₁) * a₂) ^ 9 < (a₁ : ℤ) * a₂ * t ^ 2 := by
  have hn1' : 1 ≤ |n| := Int.one_le_abs hn
  have h31 : (0 : ℤ) < (a₃ : ℤ) - a₁ := by omega
  have hM0 : 0 ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ := by positivity
  have hMlt : |n| * ((a₃ : ℤ) - a₁) * a₂ < |n| * (a₃ : ℤ) ^ 2 := by
    have h1 : ((a₃ : ℤ) - a₁) * a₂ < (a₃ : ℤ) * a₃ := by
      have e1 : (a₃ : ℤ) - a₁ < a₃ := by omega
      have e2 : (a₂ : ℤ) < a₃ := by omega
      calc ((a₃ : ℤ) - a₁) * a₂ < (a₃ : ℤ) * a₂ := mul_lt_mul_of_pos_right e1 (by omega)
        _ < (a₃ : ℤ) * a₃ := mul_lt_mul_of_pos_left e2 (by omega)
    calc |n| * ((a₃ : ℤ) - a₁) * a₂ = |n| * (((a₃ : ℤ) - a₁) * a₂) := by ring
      _ < |n| * ((a₃ : ℤ) * a₃) := mul_lt_mul_of_pos_left h1 (by omega)
      _ = |n| * (a₃ : ℤ) ^ 2 := by ring
  have hp1 : (|n| * ((a₃ : ℤ) - a₁) * a₂) ^ 9 < (|n| * (a₃ : ℤ) ^ 2) ^ 9 :=
    pow_lt_pow_left₀ hMlt hM0 (by norm_num)
  have hp2 : |n| ^ 9 ≤ |n| ^ 10 := pow_le_pow_right₀ hn1' (by norm_num)
  have hp3 : (|n| * (a₃ : ℤ) ^ 2) ^ 9 ≤ (a₃ : ℤ) * ((a₃ : ℤ) ^ 17 * |n| ^ 10) := by
    calc (|n| * (a₃ : ℤ) ^ 2) ^ 9 = (a₃ : ℤ) ^ 18 * |n| ^ 9 := by ring
      _ ≤ (a₃ : ℤ) ^ 18 * |n| ^ 10 := by gcongr
      _ = (a₃ : ℤ) * ((a₃ : ℤ) ^ 17 * |n| ^ 10) := by ring
  have hp4 : (a₃ : ℤ) * ((a₃ : ℤ) ^ 17 * |n| ^ 10) < (a₃ : ℤ) * b₁ :=
    mul_lt_mul_of_pos_left hbigZ (by omega)
  have hp5 : (a₃ : ℤ) * b₁ < 2 * t ^ 2 := by
    rw [et]
    have : (7 : ℤ) * b₁ ≤ (a₃ : ℤ) * b₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (by positivity)
    have := neg_abs_le n
    linarith
  have hp6 : 2 * t ^ 2 ≤ (a₁ : ℤ) * a₂ * t ^ 2 := by
    have : (2 : ℤ) ≤ (a₁ : ℤ) * a₂ := by
      have e1 : (1 : ℤ) ≤ a₁ := by omega
      have e2 : (2 : ℤ) ≤ a₂ := by omega
      calc (2 : ℤ) = 1 * 2 := by norm_num
        _ ≤ (a₁ : ℤ) * a₂ := mul_le_mul e1 e2 (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  linarith

/-- Step 1 of Proposition 3.2 of the proof: the approximations (3.2), written with the integers
`c⁽¹⁾, c⁽²⁾, N, P₁, P₂, q` to which Bennett's theorem is applied. -/
theorem growth_e_bounds (n : ℤ) (hn : n ≠ 0) (a₁ a₂ a₃ b₁ b₂ : ℕ) (ha : 0 < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (habs : |n| < (b₁ : ℤ)) (r₁ r₂ t s₁ s₂ z : ℤ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ht : 0 < t) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz : 0 < z)
    (er₁ : r₁ ^ 2 = (a₁ : ℤ) * b₁ + n) (er₂ : r₂ ^ 2 = (a₂ : ℤ) * b₁ + n)
    (et : t ^ 2 = (a₃ : ℤ) * b₁ + n) (es₁ : s₁ ^ 2 = (a₁ : ℤ) * b₂ + n)
    (es₂ : s₂ ^ 2 = (a₂ : ℤ) * b₂ + n) (ez : z ^ 2 = (a₃ : ℤ) * b₂ + n) :
    |√(1 + (((n * ((a₃ : ℤ) - a₁) * a₂ : ℤ) : ℝ)) / (((a₁ : ℤ) * a₂ * t ^ 2 : ℤ) : ℝ))
      - (((a₂ : ℤ) * a₃ * r₁ * s₁ : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ)| <
      (a₃ : ℝ) * |(n : ℝ)| / ((a₁ : ℝ) * (z : ℝ) ^ 2) ∧
    |√(1 + (((n * ((a₃ : ℤ) - a₂) * a₁ : ℤ) : ℝ)) / (((a₁ : ℤ) * a₂ * t ^ 2 : ℤ) : ℝ))
      - (((a₁ : ℤ) * a₃ * r₂ * s₂ : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ)| <
      (a₃ : ℝ) * |(n : ℝ)| / ((a₁ : ℝ) * (z : ℝ) ^ 2) := by
  have Er₁ : (r₁ : ℝ) ^ 2 = (a₁ : ℝ) * b₁ + n := by exact_mod_cast er₁
  have Er₂ : (r₂ : ℝ) ^ 2 = (a₂ : ℝ) * b₁ + n := by exact_mod_cast er₂
  have Et : (t : ℝ) ^ 2 = (a₃ : ℝ) * b₁ + n := by exact_mod_cast et
  have Es₁ : (s₁ : ℝ) ^ 2 = (a₁ : ℝ) * b₂ + n := by exact_mod_cast es₁
  have Es₂ : (s₂ : ℝ) ^ 2 = (a₂ : ℝ) * b₂ + n := by exact_mod_cast es₂
  have Ez : (z : ℝ) ^ 2 = (a₃ : ℝ) * b₂ + n := by exact_mod_cast ez
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hbR : |(n : ℝ)| < (b₁ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast habs
  have ha1R : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h12le : (a₁ : ℝ) ≤ a₂ := by exact_mod_cast h12.le
  have h13lt : (a₁ : ℝ) < a₃ := by exact_mod_cast h12.trans h23
  have h23lt : (a₂ : ℝ) < a₃ := by exact_mod_cast h23
  have ha1 : (a₁ : ℝ) ≠ 0 := by positivity
  have ha2 : (a₂ : ℝ) ≠ 0 := by have : (0 : ℝ) < a₂ := by linarith
                                exact this.ne'
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have ht0 : (t : ℝ) ≠ 0 := htR.ne'
  have hz0 : (z : ℝ) ≠ 0 := hzR.ne'
  have ap₁ := approx_step (n : ℝ) a₁ a₁ a₃ b₁ b₂ r₁ s₁ t z ha1R le_rfl h13lt hbR hnR
    (by exact_mod_cast hr₁) (by exact_mod_cast hs₁) htR hzR Er₁ Es₁ Et Ez
  have ap₂ := approx_step (n : ℝ) a₂ a₁ a₃ b₁ b₂ r₂ s₂ t z ha1R h12le h23lt hbR hnR
    (by exact_mod_cast hr₂) (by exact_mod_cast hs₂) htR hzR Er₂ Es₂ Et Ez
  have hc₁N : (((n * ((a₃ : ℤ) - a₁) * a₂ : ℤ) : ℝ)) / (((a₁ : ℤ) * a₂ * t ^ 2 : ℤ) : ℝ) =
      (n : ℝ) * ((a₃ : ℝ) - a₁) / ((a₁ : ℝ) * (t : ℝ) ^ 2) := by
    push_cast; field_simp
  have hc₂N : (((n * ((a₃ : ℤ) - a₂) * a₁ : ℤ) : ℝ)) / (((a₁ : ℤ) * a₂ * t ^ 2 : ℤ) : ℝ) =
      (n : ℝ) * ((a₃ : ℝ) - a₂) / ((a₂ : ℝ) * (t : ℝ) ^ 2) := by
    push_cast; field_simp
  have hP₁q : (((a₂ : ℤ) * a₃ * r₁ * s₁ : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ) =
      (a₃ : ℝ) * r₁ * s₁ / ((a₁ : ℝ) * t * z) := by
    push_cast; field_simp
  have hP₂q : (((a₁ : ℤ) * a₃ * r₂ * s₂ : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ) =
      (a₃ : ℝ) * r₂ * s₂ / ((a₂ : ℝ) * t * z) := by
    push_cast; field_simp
  rw [hc₁N, hP₁q, hc₂N, hP₂q]
  exact ⟨ap₁, ap₂⟩

/-- Step 2 of Proposition 3.2 of the proof: `|c⁽²⁾| ≤ |c⁽¹⁾| = M`. -/
theorem growth_c_abs (n : ℤ) (a₁ a₂ a₃ : ℕ) (ha : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    |n * ((a₃ : ℤ) - a₁) * a₂| = |n| * ((a₃ : ℤ) - a₁) * a₂ ∧
      |n * ((a₃ : ℤ) - a₂) * a₁| ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ := by
  constructor
  · rw [abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (a₃ : ℤ) - a₁),
      abs_of_pos (by omega : (0 : ℤ) < a₂)]
  · rw [abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (a₃ : ℤ) - a₂),
      abs_of_pos (by omega : (0 : ℤ) < a₁)]
    have h1 : ((a₃ : ℤ) - a₂) * a₁ ≤ ((a₃ : ℤ) - a₁) * a₂ := by
      have e : ((a₃ : ℤ) - a₁) * a₂ - ((a₃ : ℤ) - a₂) * a₁ = (a₃ : ℤ) * ((a₂ : ℤ) - a₁) := by ring
      have : 0 ≤ (a₃ : ℤ) * ((a₂ : ℤ) - a₁) :=
        mul_nonneg (by omega) (by omega)
      linarith
    calc |n| * ((a₃ : ℤ) - a₂) * a₁ = |n| * (((a₃ : ℤ) - a₂) * a₁) := by ring
      _ ≤ |n| * (((a₃ : ℤ) - a₁) * a₂) := mul_le_mul_of_nonneg_left h1 (abs_nonneg n)
      _ = |n| * ((a₃ : ℤ) - a₁) * a₂ := by ring

/-- Steps 2 to 4 of Proposition 3.2 of the proof: Bennett's theorem applied to the integers of
Step 1, in the two cases `n < 0` and `n > 0`, gives `z < b₁⁶⁰`. -/
theorem growth_z_bound (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a₁ a₂ a₃ b₁ b₂ : ℕ)
    (ha : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h7 : 7 ≤ a₃) (habs : |n| < (b₁ : ℤ))
    (hbigZ : (a₃ : ℤ) ^ 17 * |n| ^ 10 < b₁) (r₁ r₂ t s₁ s₂ z : ℤ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ht : 0 < t) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz : 0 < z)
    (er₁ : r₁ ^ 2 = (a₁ : ℤ) * b₁ + n) (er₂ : r₂ ^ 2 = (a₂ : ℤ) * b₁ + n)
    (et : t ^ 2 = (a₃ : ℤ) * b₁ + n) (es₁ : s₁ ^ 2 = (a₁ : ℤ) * b₂ + n)
    (es₂ : s₂ ^ 2 = (a₂ : ℤ) * b₂ + n) (ez : z ^ 2 = (a₃ : ℤ) * b₂ + n) :
    (z : ℝ) < (b₁ : ℝ) ^ 60 := by
  obtain ⟨e₁, e₂⟩ := growth_e_bounds n hn a₁ a₂ a₃ b₁ b₂ ha h12 h23 habs r₁ r₂ t s₁ s₂ z hr₁ hr₂
    ht hs₁ hs₂ hz er₁ er₂ et es₁ es₂ ez
  have hM9 := growth_M9 n hn a₁ a₂ a₃ b₁ ha h12 h23 h7 t et habs hbigZ
  obtain ⟨hc₁abs, hc₂abs⟩ := growth_c_abs n a₁ a₂ a₃ ha h12 h23
  have Et : (t : ℝ) ^ 2 = (a₃ : ℝ) * b₁ + n := by exact_mod_cast et
  have hn1R : 1 ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hbigR : (a₃ : ℝ) ^ 17 * |(n : ℝ)| ^ 10 < (b₁ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hbigZ
  have ha1R : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h12R : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast h12
  have h23R : (a₂ : ℝ) + 1 ≤ a₃ := by exact_mod_cast h23
  have h7R : (7 : ℝ) ≤ a₃ := by exact_mod_cast h7
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hq0 : ((a₁ : ℤ) * a₂ * t * z : ℤ) ≠ 0 := by
    have : (0 : ℤ) < a₁ := by omega
    have : (0 : ℤ) < a₂ := by omega
    positivity
  have hbound0 : (0 : ℝ) < (a₃ : ℝ) * |(n : ℝ)| / ((a₁ : ℝ) * (z : ℝ) ^ 2) := by
    have : (0 : ℝ) < a₃ := by linarith
    have : (0 : ℝ) < a₁ := by linarith
    have : (0 : ℝ) < |(n : ℝ)| := by linarith
    positivity
  have e₀ : |√(1 + ((0 : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t ^ 2 : ℤ) : ℝ))
      - (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ) / (((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ)| <
      (a₃ : ℝ) * |(n : ℝ)| / ((a₁ : ℝ) * (z : ℝ) ^ 2) := by
    rw [div_self (by exact_mod_cast hq0)]; simpa using hbound0
  have hmax : ∀ x y w : ℤ, |x| ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ →
      |y| ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ → |w| ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ →
      (max |x| (max |y| |w|)) ^ 9 < (a₁ : ℤ) * a₂ * t ^ 2 := by
    intro x y w hx hy hw
    exact lt_of_le_of_lt (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
      (max_le hx (max_le hy hw)) 9) hM9
  have h0abs : |(0 : ℤ)| ≤ |n| * ((a₃ : ℤ) - a₁) * a₂ := by
    rw [abs_zero, ← hc₁abs]; exact abs_nonneg _
  have hdpos : 0 < (a₃ : ℤ) * ((a₂ : ℤ) - a₁) := mul_pos (by omega) (by omega)
  have hdiff : n * ((a₃ : ℤ) - a₁) * a₂ - n * ((a₃ : ℤ) - a₂) * a₁ =
      n * ((a₃ : ℤ) * ((a₂ : ℤ) - a₁)) := by ring
  have hp2 : 0 < ((a₃ : ℤ) - a₂) * a₁ := mul_pos (by omega) (by omega)
  rcases lt_or_gt_of_ne hn with hneg | hposn
  · -- `n < 0`: the triple `(c⁽¹⁾, c⁽²⁾, 0)`
    have hc₁₂ : n * ((a₃ : ℤ) - a₁) * a₂ < n * ((a₃ : ℤ) - a₂) * a₁ := by
      have := mul_neg_of_neg_of_pos hneg hdpos
      linarith
    have hc₂0 : n * ((a₃ : ℤ) - a₂) * a₁ < 0 := by
      have := mul_neg_of_neg_of_pos hneg hp2
      linarith [show n * ((a₃ : ℤ) - a₂) * a₁ = n * (((a₃ : ℤ) - a₂) * a₁) by ring]
    have hBen := hB (n * ((a₃ : ℤ) - a₁) * a₂) (n * ((a₃ : ℤ) - a₂) * a₁) 0
      ((a₂ : ℤ) * a₃ * r₁ * s₁) ((a₁ : ℤ) * a₃ * r₂ * s₂) ((a₁ : ℤ) * a₂ * t * z)
      ((a₁ : ℤ) * a₂ * t * z) ((a₁ : ℤ) * a₂ * t ^ 2) hc₁₂ hc₂0 (Or.inr (Or.inr rfl)) hq0
      (hmax _ _ _ hc₁abs.le hc₂abs h0abs)
    have hU := upsilon_bounds _ _ _ hc₁₂ hc₂0
    have hrhs := max_lt e₁ (max_lt e₂ e₀)
    refine growth_core (n : ℝ) a₁ a₂ a₃ b₁ t z (((((a₁ : ℤ) * a₂ * t ^ 2) : ℤ) : ℝ))
      ((((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ))
      ((((n * ((a₃ : ℤ) - a₁) * a₂) - (n * ((a₃ : ℤ) - a₂) * a₁) : ℤ) : ℝ) ^ 2 * (((n * ((a₃ : ℤ) - a₁) * a₂) - 0 : ℤ) : ℝ) ^ 2 * (((n * ((a₃ : ℤ) - a₂) * a₁) - 0 : ℤ) : ℝ) ^ 2)
      (bennettUpsilon (n * ((a₃ : ℤ) - a₁) * a₂) (n * ((a₃ : ℤ) - a₂) * a₁) 0) (bennettLambda (n * ((a₃ : ℤ) - a₁) * a₂) (n * ((a₃ : ℤ) - a₂) * a₁) 0 ((a₁ : ℤ) * a₂ * t ^ 2))
      hn1R ha1R h12R h23R h7R hbigR Et htR hzR (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) hU.1 ?_ rfl (lt_trans hBen hrhs)
    have : ((0 - n * ((a₃ : ℤ) - a₁) * a₂ : ℤ) : ℝ) = |(n : ℝ)| * ((a₃ : ℝ) - a₁) * a₂ := by
      rw [abs_of_neg (by exact_mod_cast hneg)]; push_cast; ring
    rw [← this]; exact hU.2
  · -- `n > 0`: the triple `(0, c⁽²⁾, c⁽¹⁾)`
    have hc₂0 : 0 < n * ((a₃ : ℤ) - a₂) * a₁ := by
      have := mul_pos hposn hp2
      linarith [show n * ((a₃ : ℤ) - a₂) * a₁ = n * (((a₃ : ℤ) - a₂) * a₁) by ring]
    have hc₂₁ : n * ((a₃ : ℤ) - a₂) * a₁ < n * ((a₃ : ℤ) - a₁) * a₂ := by
      have := mul_pos hposn hdpos
      linarith
    have hBen := hB 0 (n * ((a₃ : ℤ) - a₂) * a₁) (n * ((a₃ : ℤ) - a₁) * a₂)
      ((a₁ : ℤ) * a₂ * t * z) ((a₁ : ℤ) * a₃ * r₂ * s₂) ((a₂ : ℤ) * a₃ * r₁ * s₁)
      ((a₁ : ℤ) * a₂ * t * z) ((a₁ : ℤ) * a₂ * t ^ 2) hc₂0 hc₂₁ (Or.inl rfl) hq0
      (hmax _ _ _ h0abs hc₂abs hc₁abs.le)
    have hU := upsilon_bounds _ _ _ hc₂0 hc₂₁
    have hrhs := max_lt e₀ (max_lt e₂ e₁)
    refine growth_core (n : ℝ) a₁ a₂ a₃ b₁ t z (((((a₁ : ℤ) * a₂ * t ^ 2) : ℤ) : ℝ))
      ((((a₁ : ℤ) * a₂ * t * z : ℤ) : ℝ))
      (((0 - (n * ((a₃ : ℤ) - a₂) * a₁) : ℤ) : ℝ) ^ 2 * ((0 - (n * ((a₃ : ℤ) - a₁) * a₂) : ℤ) : ℝ) ^ 2 * (((n * ((a₃ : ℤ) - a₂) * a₁) - (n * ((a₃ : ℤ) - a₁) * a₂) : ℤ) : ℝ) ^ 2)
      (bennettUpsilon 0 (n * ((a₃ : ℤ) - a₂) * a₁) (n * ((a₃ : ℤ) - a₁) * a₂)) (bennettLambda 0 (n * ((a₃ : ℤ) - a₂) * a₁) (n * ((a₃ : ℤ) - a₁) * a₂) ((a₁ : ℤ) * a₂ * t ^ 2))
      hn1R ha1R h12R h23R h7R hbigR Et htR hzR (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) hU.1 ?_ rfl (lt_trans hBen hrhs)
    have : ((n * ((a₃ : ℤ) - a₁) * a₂ - 0 : ℤ) : ℝ) = |(n : ℝ)| * ((a₃ : ℝ) - a₁) * a₂ := by
      rw [abs_of_pos (by exact_mod_cast hposn)]; push_cast; ring
    rw [← this]; exact hU.2

/-- **Proposition 3.2 of the proof** (Proposition 3.1 of Tsang and Yip, arXiv:2512.03441),
assuming Bennett's Theorem 3.2. Let `n` be a nonzero integer and `0 < a₁ < a₂ < a₃`,
`b₁ < b₂` natural numbers such that `aᵢ bⱼ + n` is the square of an integer for `i = 1, 2, 3`
and `j = 1, 2`. If `a₃ ≥ 7` and `b₁ > a₃¹⁷ |n|¹⁰`, then `b₂ < b₁¹²⁰`. -/
theorem growth_bound (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a₁ a₂ a₃ b₁ b₂ : ℕ)
    (ha : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (hb : b₁ < b₂)
    (h11 : IsSquare ((a₁ : ℤ) * b₁ + n)) (h21 : IsSquare ((a₂ : ℤ) * b₁ + n))
    (h31 : IsSquare ((a₃ : ℤ) * b₁ + n))
    (h12' : IsSquare ((a₁ : ℤ) * b₂ + n)) (h22 : IsSquare ((a₂ : ℤ) * b₂ + n))
    (h32 : IsSquare ((a₃ : ℤ) * b₂ + n))
    (h7 : 7 ≤ a₃) (hbig : a₃ ^ 17 * n.natAbs ^ 10 < b₁) : b₂ < b₁ ^ 120 := by
  have hk : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  have hkb : n.natAbs < b₁ := by
    calc n.natAbs ≤ n.natAbs ^ 10 := Nat.le_self_pow (by norm_num) _
      _ ≤ a₃ ^ 17 * n.natAbs ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)
      _ < b₁ := hbig
  have hnabs : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
  have habs : |n| < (b₁ : ℤ) := by rw [← hnabs]; exact_mod_cast hkb
  have hbigZ : (a₃ : ℤ) ^ 17 * |n| ^ 10 < b₁ := by rw [← hnabs]; exact_mod_cast hbig
  have hn1 : -|n| ≤ n := neg_abs_le n
  have hpos : ∀ a b : ℕ, 1 ≤ a → b₁ ≤ b → 0 < (a : ℤ) * b + n := by
    intro a b ha hb
    have h1 : (b₁ : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (1 : ℤ) * b ≤ (a : ℤ) * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    linarith
  obtain ⟨r₁, hr₁, er₁⟩ := exists_pos_root h11 (hpos a₁ b₁ (by omega) le_rfl)
  obtain ⟨r₂, hr₂, er₂⟩ := exists_pos_root h21 (hpos a₂ b₁ (by omega) le_rfl)
  obtain ⟨t, ht, et⟩ := exists_pos_root h31 (hpos a₃ b₁ (by omega) le_rfl)
  obtain ⟨s₁, hs₁, es₁⟩ := exists_pos_root h12' (hpos a₁ b₂ (by omega) hb.le)
  obtain ⟨s₂, hs₂, es₂⟩ := exists_pos_root h22 (hpos a₂ b₂ (by omega) hb.le)
  obtain ⟨z, hz, ez⟩ := exists_pos_root h32 (hpos a₃ b₂ (by omega) hb.le)
  have hzlt := growth_z_bound hB n hn a₁ a₂ a₃ b₁ b₂ ha h12 h23 h7 habs hbigZ r₁ r₂ t s₁ s₂ z
    hr₁ hr₂ ht hs₁ hs₂ hz er₁ er₂ et es₁ es₂ ez
  -- from `z < b₁⁶⁰` to `b₂ < b₁¹²⁰`
  have hzZ : z < (b₁ : ℤ) ^ 60 := by exact_mod_cast hzlt
  have hz2 : z ^ 2 ≤ (b₁ : ℤ) ^ 120 := by
    calc z ^ 2 ≤ ((b₁ : ℤ) ^ 60) ^ 2 := pow_le_pow_left₀ hz.le hzZ.le 2
      _ = (b₁ : ℤ) ^ 120 := by ring
  have hb1one : (1 : ℤ) ≤ b₁ := by exact_mod_cast (show 1 ≤ b₁ by omega)
  have hb1le : (b₁ : ℤ) ≤ (b₁ : ℤ) ^ 120 := le_self_pow₀ hb1one (by norm_num)
  have h7b : (7 : ℤ) * (b₁ : ℤ) ^ 120 ≤ (a₃ : ℤ) * (b₁ : ℤ) ^ 120 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (by positivity)
  have hlt : (a₃ : ℤ) * b₂ < (a₃ : ℤ) * (b₁ : ℤ) ^ 120 := by linarith
  have hltN : a₃ * b₂ < a₃ * b₁ ^ 120 := by exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_left hltN

/-- **Corollary 3.3 of the proof**, assuming Bennett's Theorem 3.2. Let `n` be a nonzero integer,
`0 < a < b < c` natural numbers, and `d < e` elements of `𝒩_n(a, b, c)` with
`d > (9c)¹⁷ (9|n|)¹⁰`. Then `e < d¹²⁰`. -/
theorem commonNbrs_growth (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c d e : ℕ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : d ∈ commonNbrs n a b c) (he : e ∈ commonNbrs n a b c) (hde : d < e)
    (hbig : (9 * c) ^ 17 * (9 * n.natAbs) ^ 10 < d) : e < d ^ 120 := by
  obtain ⟨-, ⟨ra, hra⟩, ⟨rb, hrb⟩, ⟨rc, hrc⟩⟩ := hd
  obtain ⟨-, ⟨sa, hsa⟩, ⟨sb, hsb⟩, ⟨sc, hsc⟩⟩ := he
  have sq9 : ∀ (l w : ℕ) (r : ℤ), (l : ℤ) * w + n = r * r →
      IsSquare (((9 * l : ℕ) : ℤ) * w + 9 * n) := by
    intro l w r h
    exact ⟨3 * r, by push_cast; linear_combination 9 * h⟩
  have hn9 : (9 * n).natAbs = 9 * n.natAbs := by
    rw [Int.natAbs_mul]; rfl
  exact growth_bound hB (9 * n) (by omega) (9 * a) (9 * b) (9 * c) d e (by omega) (by omega)
    (by omega) hde (sq9 a d ra hra) (sq9 b d rb hrb) (sq9 c d rc hrc) (sq9 a e sa hsa)
    (sq9 b e sb hsb) (sq9 c e sc hsc) (by omega) (by rw [hn9]; exact hbig)

/-- **The size condition of Corollary 3.3 from `H = max {c, (10|n|)⁶}`.** For a nonzero integer
`n` and natural numbers `c > 0` and `d > H²²`, we have `d > (9c)¹⁷ (9|n|)¹⁰`. -/
theorem growth_hyp_of_H (n : ℤ) (hn : n ≠ 0) (c d : ℕ) (hc : 0 < c)
    (hd : (max c ((10 * n.natAbs) ^ 6)) ^ 22 < d) :
    (9 * c) ^ 17 * (9 * n.natAbs) ^ 10 < d := by
  set k := n.natAbs with hk
  have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hn
  set H := max c ((10 * k) ^ 6) with hH
  have hH6 : 10 ^ 6 * k ^ 6 ≤ H :=
    le_trans (le_of_eq (mul_pow 10 k 6).symm) (le_max_right _ _)
  have hcH : c ≤ H := le_max_left _ _
  have hH1 : 10 ^ 6 ≤ H := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hH6
  have hHpos : 0 < H := by omega
  have hk10 : k ^ 10 ≤ k ^ 12 := Nat.pow_le_pow_right hk1 (by norm_num)
  have hH3 : 10 ^ 15 ≤ H ^ 3 := by
    calc 10 ^ 15 ≤ (10 ^ 6) ^ 3 := by norm_num
      _ ≤ H ^ 3 := Nat.pow_le_pow_left hH1 3
  have key : 10 ^ 12 * ((9 * c) ^ 17 * (9 * k) ^ 10) < 10 ^ 12 * H ^ 22 := by
    calc 10 ^ 12 * ((9 * c) ^ 17 * (9 * k) ^ 10) = 9 ^ 27 * c ^ 17 * (k ^ 10 * 10 ^ 12) := by
          ring
      _ ≤ 9 ^ 27 * H ^ 17 * (k ^ 12 * 10 ^ 12) := by gcongr
      _ = 9 ^ 27 * H ^ 17 * (10 ^ 6 * k ^ 6) ^ 2 := by ring
      _ ≤ 9 ^ 27 * H ^ 17 * H ^ 2 := by gcongr
      _ = 9 ^ 27 * H ^ 19 := by ring
      _ < 10 ^ 27 * H ^ 19 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 10 ^ 12 * (10 ^ 15 * H ^ 19) := by ring
      _ ≤ 10 ^ 12 * (H ^ 3 * H ^ 19) := by gcongr
      _ = 10 ^ 12 * H ^ 22 := by ring
  exact lt_trans (Nat.lt_of_mul_lt_mul_left key) hd

/-- **The size condition of Corollary 3.3 for `n = 1`.** If `d > 9²⁷ c¹⁷`, then
`d > (9c)¹⁷ (9 · |1|)¹⁰`. -/
theorem growth_hyp_shift_one (c d : ℕ) (hd : 9 ^ 27 * c ^ 17 < d) :
    (9 * c) ^ 17 * (9 * (1 : ℤ).natAbs) ^ 10 < d := by
  have : (9 * c) ^ 17 * (9 * (1 : ℤ).natAbs) ^ 10 = 9 ^ 27 * c ^ 17 := by
    simp only [Int.natAbs_one, mul_one]; ring
  rw [this]; exact hd

/-- **A simpler size condition for `n = 1`.** For natural numbers `c ≥ 3` and `d > c⁷¹`, we have
`d > 9²⁷ c¹⁷`. -/
theorem growth_hyp_shift_one_of_pow (c d : ℕ) (hc : 3 ≤ c) (hd : c ^ 71 < d) :
    9 ^ 27 * c ^ 17 < d := by
  have h1 : 9 ^ 27 ≤ c ^ 54 := by
    calc 9 ^ 27 = 3 ^ 54 := by norm_num
      _ ≤ c ^ 54 := Nat.pow_le_pow_left hc 54
  calc 9 ^ 27 * c ^ 17 ≤ c ^ 54 * c ^ 17 := Nat.mul_le_mul_right _ h1
    _ = c ^ 71 := by ring
    _ < d := hd

end NoK1616DiophantineGraphs
