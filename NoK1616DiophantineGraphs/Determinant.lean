/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# The determinant of square roots and the gap principle

For real numbers `n` and `0 < a < b < c`, `0 < x < y < z` let `D = sqrtDet n a b c x y z` be the
determinant of the `3 × 3` matrix with entries `√(ij + n)`, `i ∈ {a, b, c}` the rows and
`j ∈ {x, y, z}` the columns, and `Λ = cz / (a³ b x³ y)`. This file proves Section 2 of the proof:

* Lemma 2.1: `D ≠ 0` if `n ≠ 0` and `ax + n > 0` (`sqrtDet_ne_zero`);
* Lemma 2.2: `D² < (9/64)(1 + n/(ax)) n⁶ Λ` if `n > 0` (`sqrtDet_sq_lt_pos`), and
  `D² < (9/64)(1 - δ)⁻⁴ n⁶ Λ` with `δ = |n|/(ax)` if `n < 0` and `ax > |n|`
  (`sqrtDet_sq_lt_neg`); hence `D² < (9/4) n⁶ Λ` if `n ≠ 0` and `ax ≥ 2|n|`
  (`sqrtDet_sq_lt_of_two_le`), and `D² < (9/32) Λ` if `n = 1` and `ax ≥ 1`
  (`sqrtDet_sq_lt_one`);
* Corollary 2.3, the gap principle for three elements `x < y < z` of `𝒩_n(a, b, c)` with
  natural numbers `0 < a < b < c` (`gap_principle_a`, `gap_principle_b` and their consequences);
* Example 2.4 (`example_2_4`).

The proof of Lemma 2.1 here is algebraic rather than by Rolle's theorem: a vanishing combination
`α √(aj + n) + β √(bj + n) + γ √(cj + n)` at three values of `j`, squared twice, gives a
polynomial identity of degree two in `j` at three points, which forces `αβ = 0` and then
`α = β = γ = 0`. The proof of Lemma 2.2 uses the same column operations as the written proof,
but evaluates the divided differences of `f(t) = √(1 + mt)` exactly,
`f[t₁, t₂] = m / (f(t₁) + f(t₂))` and
`f[t₁, t₂, t₃] = -m² / ((f(t₁) + f(t₂)) (f(t₂) + f(t₃)) (f(t₁) + f(t₃)))`, in place of the mean
value forms of Lemma 1.1.
-/

public section

namespace NoK1616DiophantineGraphs

open Real Matrix

/-! ## Lemma 2.1 -/

/-- Lemma 2.1 of the proof (algebraic route): a polynomial of degree at most two vanishing at three
distinct points has zero coefficients. -/
theorem quad_coeffs_eq_zero {A B C x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A * x ^ 2 + B * x + C = 0) (hy : A * y ^ 2 + B * y + C = 0)
    (hz : A * z ^ 2 + B * z + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : A * (x + y) + B = 0 := by
    have : (x - y) * (A * (x + y) + B) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hxy
    · exact h
  have h2 : A * (x + z) + B = 0 := by
    have : (x - z) * (A * (x + z) + B) = 0 := by linear_combination hx - hz
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hxz
    · exact h
  have hA : A = 0 := by
    have : (y - z) * A = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hyz
    · exact h
  subst hA
  have hB : B = 0 := by linarith
  subst hB
  exact ⟨rfl, rfl, by linarith⟩

/-- Lemma 2.1 of the proof (algebraic route): one column of a vanishing row combination, squared
twice. -/
theorem col_relation {α β γ ra rb rc a b c j n : ℝ} (h : α * ra + β * rb + γ * rc = 0)
    (ha : ra ^ 2 = a * j + n) (hb : rb ^ 2 = b * j + n) (hc : rc ^ 2 = c * j + n) :
    (4 * α ^ 2 * β ^ 2 * a * b - (γ ^ 2 * c - α ^ 2 * a - β ^ 2 * b) ^ 2) * j ^ 2 +
      (4 * α ^ 2 * β ^ 2 * n * (a + b) -
        2 * (γ ^ 2 * c - α ^ 2 * a - β ^ 2 * b) * (n * (γ ^ 2 - α ^ 2 - β ^ 2))) * j +
      (4 * α ^ 2 * β ^ 2 * n ^ 2 - (n * (γ ^ 2 - α ^ 2 - β ^ 2)) ^ 2) = 0 := by
  set R := γ ^ 2 * (c * j + n) - α ^ 2 * (a * j + n) - β ^ 2 * (b * j + n) with hR
  have h1 : 2 * α * β * ra * rb = R := by
    rw [hR, ← ha, ← hb, ← hc]
    linear_combination (α * ra + β * rb - γ * rc) * h
  have h2 : 4 * α ^ 2 * β ^ 2 * (a * j + n) * (b * j + n) = R ^ 2 := by
    linear_combination (2 * α * β * ra * rb + R) * h1 - 4 * α ^ 2 * β ^ 2 * rb ^ 2 * ha -
      4 * α ^ 2 * β ^ 2 * (a * j + n) * hb
  rw [hR] at h2
  linear_combination h2

/-- Lemma 2.1 of the proof (algebraic route): the case of two rows. -/
theorem two_rows_zero {β γ b c n x y rbx rby rcx rcy : ℝ} (hn : n ≠ 0) (hbc : b ≠ c)
    (hxy : x ≠ y) (hx : β * rbx + γ * rcx = 0) (hy : β * rby + γ * rcy = 0)
    (hbx : rbx ^ 2 = b * x + n) (hby : rby ^ 2 = b * y + n) (hcx : rcx ^ 2 = c * x + n)
    (hcy : rcy ^ 2 = c * y + n) : β = 0 ∧ γ = 0 := by
  have ex : (β ^ 2 * b - γ ^ 2 * c) * x + (β ^ 2 - γ ^ 2) * n = 0 := by
    linear_combination (β * rbx - γ * rcx) * hx - β ^ 2 * hbx + γ ^ 2 * hcx
  have ey : (β ^ 2 * b - γ ^ 2 * c) * y + (β ^ 2 - γ ^ 2) * n = 0 := by
    linear_combination (β * rby - γ * rcy) * hy - β ^ 2 * hby + γ ^ 2 * hcy
  have hP : β ^ 2 * b - γ ^ 2 * c = 0 := by
    have : (x - y) * (β ^ 2 * b - γ ^ 2 * c) = 0 := by linear_combination ex - ey
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hxy
    · exact h
  have hQ : β ^ 2 = γ ^ 2 := by
    have : (β ^ 2 - γ ^ 2) * n = 0 := by linear_combination ex - x * hP
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hn
  have hβ : β = 0 := by
    have : β ^ 2 * (b - c) = 0 := by linear_combination hP - c * hQ
    rcases mul_eq_zero.1 this with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd (sub_eq_zero.1 h) hbc
  refine ⟨hβ, ?_⟩
  rw [hβ] at hQ
  exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hQ]; ring)

/-- **Lemma 2.1, general form.** Let `n ≠ 0`, let `ℓ₀, ℓ₁, ℓ₂` be three distinct real numbers and
`κ₀, κ₁, κ₂` three distinct real numbers, and let `M` be a real `3 × 3` matrix with
`M i j ^ 2 = ℓ i * κ j + n` for all `i, j`. Then `det M ≠ 0`. No sign condition is needed: the
entries may be either square root of `ℓ i κ j + n`. -/
theorem det_ne_zero_of_sq (n : ℝ) (hn : n ≠ 0) (ℓ κ : Fin 3 → ℝ) (hℓ : Function.Injective ℓ)
    (hκ : Function.Injective κ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ i j, M i j ^ 2 = ℓ i * κ j + n) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hcol : ∀ j, v 0 * M 0 j + v 1 * M 1 j + v 2 * M 2 j = 0 := by
    intro j
    have := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hne : ∀ {i j : Fin 3}, i ≠ j → ℓ i ≠ ℓ j := fun h e => h (hℓ e)
  have kne : ∀ {i j : Fin 3}, i ≠ j → κ i ≠ κ j := fun h e => h (hκ e)
  -- the quadratic identity in each column
  have hq : ∀ j, _ := fun j => col_relation (hcol j) (hM 0 j) (hM 1 j) (hM 2 j)
  obtain ⟨hA, hB, hC⟩ := quad_coeffs_eq_zero (kne (by decide : (0 : Fin 3) ≠ 1))
    (kne (by decide : (0 : Fin 3) ≠ 2)) (kne (by decide : (1 : Fin 3) ≠ 2)) (hq 0) (hq 1) (hq 2)
  set α := v 0
  set β := v 1
  set γ := v 2
  set P := γ ^ 2 * ℓ 2 - α ^ 2 * ℓ 0 - β ^ 2 * ℓ 1
  set Q := n * (γ ^ 2 - α ^ 2 - β ^ 2)
  have hαβ : α * β = 0 := by
    have key : 16 * (α * β) ^ 4 * n ^ 2 * (ℓ 0 - ℓ 1) ^ 2 = 0 := by
      linear_combination (4 * α ^ 2 * β ^ 2 * n * (ℓ 0 + ℓ 1) + 2 * P * Q) * hB -
        4 * Q ^ 2 * hA - 16 * α ^ 2 * β ^ 2 * ℓ 0 * ℓ 1 * hC
    have h01 : ℓ 0 - ℓ 1 ≠ 0 := sub_ne_zero.2 (hne (by decide))
    have : (α * β) ^ 4 = 0 := by
      have h16 : (16 : ℝ) ≠ 0 := by norm_num
      have := key
      simp only [mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        h16, false_or, hn, h01, or_false] at this
      simp [this]
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hv : v = 0 := by
    rcases mul_eq_zero.1 hαβ with h | h
    · -- `α = 0`: rows 1 and 2
      have hc' : ∀ j, β * M 1 j + γ * M 2 j = 0 := fun j => by
        have := hcol j; rw [h] at this; linarith
      obtain ⟨h1, h2⟩ := two_rows_zero hn (hne (by decide : (1 : Fin 3) ≠ 2))
        (kne (by decide : (0 : Fin 3) ≠ 1)) (hc' 0) (hc' 1) (hM 1 0) (hM 1 1) (hM 2 0) (hM 2 1)
      ext i; fin_cases i <;> first | exact h | exact h1 | exact h2
    · -- `β = 0`: rows 0 and 2
      have hc' : ∀ j, α * M 0 j + γ * M 2 j = 0 := fun j => by
        have := hcol j; rw [h] at this; linarith
      obtain ⟨h1, h2⟩ := two_rows_zero hn (hne (by decide : (0 : Fin 3) ≠ 2))
        (kne (by decide : (0 : Fin 3) ≠ 1)) (hc' 0) (hc' 1) (hM 0 0) (hM 0 1) (hM 2 0) (hM 2 1)
      ext i; fin_cases i <;> first | exact h | exact h1 | exact h2
  exact hv0 hv

/-- The determinant `D` of Section 2 of the proof: the `3 × 3` determinant with entries
`√(ij + n)`, rows `i = a, b, c` and columns `j = x, y, z` (real square roots). -/
noncomputable def sqrtDet (n a b c x y z : ℝ) : ℝ :=
  Matrix.det !![√(a * x + n), √(a * y + n), √(a * z + n);
    √(b * x + n), √(b * y + n), √(b * z + n);
    √(c * x + n), √(c * y + n), √(c * z + n)]

/-- **Lemma 2.1.** Let `n ≠ 0`, `0 < a < b < c` and `0 < x < y < z` be real numbers with
`ax + n > 0`. Then the determinant `D = sqrtDet n a b c x y z` of the numbers `√(ij + n)` is not
zero. -/
theorem sqrtDet_ne_zero {n a b c x y z : ℝ} (hn : n ≠ 0) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hax : 0 < a * x + n) :
    sqrtDet n a b c x y z ≠ 0 := by
  have hpos : ∀ i j : ℝ, a ≤ i → x ≤ j → 0 ≤ i * j + n := fun i j hi hj => by
    have : a * x ≤ i * j := mul_le_mul hi hj hx.le (ha.le.trans hi)
    linarith
  refine det_ne_zero_of_sq n hn ![a, b, c] ![x, y, z] ?_ ?_ _ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | linarith
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      exact Real.sq_sqrt (hpos _ _ (by linarith) (by linarith))

/-! ## Lemma 2.2 -/

/-- Lemma 2.2 of the proof: the column operations by divided differences that follow (2.3), as an
identity valid for every matrix. -/
theorem det_divided_differences (F₁₁ F₁₂ F₁₃ F₂₁ F₂₂ F₂₃ F₃₁ F₃₂ F₃₃ t₁ t₂ t₃ : ℝ)
    (h12 : t₂ - t₁ ≠ 0) (h23 : t₃ - t₂ ≠ 0) (h13 : t₃ - t₁ ≠ 0) :
    Matrix.det !![F₁₁, F₁₂, F₁₃; F₂₁, F₂₂, F₂₃; F₃₁, F₃₂, F₃₃] =
      (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁) *
        Matrix.det !![F₁₁, (F₁₂ - F₁₁) / (t₂ - t₁),
            ((F₁₃ - F₁₂) / (t₃ - t₂) - (F₁₂ - F₁₁) / (t₂ - t₁)) / (t₃ - t₁);
          F₂₁, (F₂₂ - F₂₁) / (t₂ - t₁),
            ((F₂₃ - F₂₂) / (t₃ - t₂) - (F₂₂ - F₂₁) / (t₂ - t₁)) / (t₃ - t₁);
          F₃₁, (F₃₂ - F₃₁) / (t₂ - t₁),
            ((F₃₃ - F₃₂) / (t₃ - t₂) - (F₃₂ - F₃₁) / (t₂ - t₁)) / (t₃ - t₁)] := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
  field_simp
  ring

/-- Lemma 2.2 of the proof: the first divided difference of `t ↦ √(1 + mt)`, in exact form (it
replaces the mean value form of Lemma 1.1). -/
theorem divided_difference_one {m t₁ t₂ F₁ F₂ : ℝ} (h₁ : F₁ ^ 2 = 1 + m * t₁)
    (h₂ : F₂ ^ 2 = 1 + m * t₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) (ht : t₂ - t₁ ≠ 0) :
    (F₂ - F₁) / (t₂ - t₁) = m / (F₁ + F₂) := by
  have hs : F₁ + F₂ ≠ 0 := by positivity
  rw [div_eq_div_iff ht hs]
  linear_combination h₂ - h₁

/-- Lemma 2.2 of the proof: the second divided difference of `t ↦ √(1 + mt)`, in exact form (it
replaces the second derivative form of Lemma 1.1). -/
theorem divided_difference_two {m t₁ t₂ t₃ F₁ F₂ F₃ : ℝ} (h₁ : F₁ ^ 2 = 1 + m * t₁)
    (h₂ : F₂ ^ 2 = 1 + m * t₂) (h₃ : F₃ ^ 2 = 1 + m * t₃) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
    (hF₃ : 0 < F₃) (h12 : t₂ - t₁ ≠ 0) (h23 : t₃ - t₂ ≠ 0) (h13 : t₃ - t₁ ≠ 0) :
    ((F₃ - F₂) / (t₃ - t₂) - (F₂ - F₁) / (t₂ - t₁)) / (t₃ - t₁) =
      -m ^ 2 / ((F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃)) := by
  rw [divided_difference_one h₂ h₃ hF₂ hF₃ h23, divided_difference_one h₁ h₂ hF₁ hF₂ h12]
  have hs12 : F₁ + F₂ ≠ 0 := by positivity
  have hs23 : F₂ + F₃ ≠ 0 := by positivity
  have hs13 : F₁ + F₃ ≠ 0 := by positivity
  have key : F₁ - F₃ = -(m * (t₃ - t₁)) / (F₁ + F₃) := by
    rw [eq_div_iff hs13]; linear_combination h₁ - h₃
  calc (m / (F₂ + F₃) - m / (F₁ + F₂)) / (t₃ - t₁)
      = m * (F₁ - F₃) / ((F₁ + F₂) * (F₂ + F₃) * (t₃ - t₁)) := by field_simp; ring
    _ = m * (-(m * (t₃ - t₁)) / (F₁ + F₃)) / ((F₁ + F₂) * (F₂ + F₃) * (t₃ - t₁)) := by rw [key]
    _ = -m ^ 2 / ((F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃)) := by field_simp

/-- Lemma 2.2 of the proof: a product of three entries bounded through their absolute values. -/
theorem abs_mul_three_le {p q r U Q R : ℝ} (hp : |p| ≤ U) (hq : |q| ≤ Q) (hr : |r| ≤ R) :
    |p * q * r| ≤ U * Q * R := by
  rw [abs_mul, abs_mul]
  have hU : 0 ≤ U := (abs_nonneg _).trans hp
  have hQ : 0 ≤ Q := (abs_nonneg _).trans hq
  exact mul_le_mul (mul_le_mul hp hq (abs_nonneg _) hU) hr (abs_nonneg _) (mul_nonneg hU hQ)

/-- Lemma 2.2 of the proof: the expansion of `det(C₁, E₁, E₃)` into six terms, each bounded by its
absolute value. -/
theorem abs_det_three_le (p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ U Q₁ Q₂ Q₃ R₁ R₂ R₃ : ℝ) (hp₁ : |p₁| ≤ U)
    (hp₂ : |p₂| ≤ U) (hp₃ : |p₃| ≤ U) (hq₁ : |q₁| ≤ Q₁) (hq₂ : |q₂| ≤ Q₂) (hq₃ : |q₃| ≤ Q₃)
    (hr₁ : |r₁| ≤ R₁) (hr₂ : |r₂| ≤ R₂) (hr₃ : |r₃| ≤ R₃) :
    |Matrix.det !![p₁, q₁, r₁; p₂, q₂, r₂; p₃, q₃, r₃]| ≤
      U * Q₂ * R₃ + U * Q₃ * R₂ + U * Q₁ * R₃ + U * Q₃ * R₁ + U * Q₁ * R₂ + U * Q₂ * R₁ := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
  have e1 := abs_le.1 (abs_mul_three_le hp₁ hq₂ hr₃)
  have e2 := abs_le.1 (abs_mul_three_le hp₁ hq₃ hr₂)
  have e3 := abs_le.1 (abs_mul_three_le hp₂ hq₁ hr₃)
  have e4 := abs_le.1 (abs_mul_three_le hp₃ hq₁ hr₂)
  have e5 := abs_le.1 (abs_mul_three_le hp₂ hq₃ hr₁)
  have e6 := abs_le.1 (abs_mul_three_le hp₃ hq₂ hr₁)
  rw [abs_le]
  constructor <;> nlinarith [e1, e2, e3, e4, e5, e6]

/-- Lemma 2.2 of the proof: the sum of `1/(j k²)` over the six ordered pairs of distinct labels is
less than `6/(a² b)`. -/
theorem sum_inv_pairs_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    1 / (b * c ^ 2) + 1 / (c * b ^ 2) + 1 / (a * c ^ 2) + 1 / (c * a ^ 2) + 1 / (a * b ^ 2) +
      1 / (b * a ^ 2) < 6 / (a ^ 2 * b) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have k : ∀ u : ℝ, a ^ 2 * b < u → 1 / u < 1 / (a ^ 2 * b) := fun u hu =>
    one_div_lt_one_div_of_lt (by positivity) hu
  have hac : a < c := hab.trans hbc
  have s1 : a ^ 2 < c ^ 2 := by nlinarith
  have s2 : a * a < c * b := mul_lt_mul'' hac hab ha.le ha.le
  have s3 : a * b < c * c := mul_lt_mul'' hac hbc ha.le hb.le
  have t1 := k (b * c ^ 2) (by nlinarith [mul_lt_mul_of_pos_left s1 hb])
  have t2 := k (c * b ^ 2) (by nlinarith [mul_lt_mul_of_pos_left s2 hb])
  have t3 := k (a * c ^ 2) (by nlinarith [mul_lt_mul_of_pos_left s3 ha])
  have t4 := k (c * a ^ 2) (by nlinarith [mul_lt_mul_of_pos_left hbc (mul_pos ha ha)])
  have t5 := k (a * b ^ 2) (by nlinarith [mul_lt_mul_of_pos_left hab (mul_pos ha hb)])
  have t6 : 1 / (b * a ^ 2) = 1 / (a ^ 2 * b) := by ring
  have : 6 / (a ^ 2 * b) = 6 * (1 / (a ^ 2 * b)) := by ring
  linarith

/-- Lemma 2.2 of the proof: inequality (2.4). -/
theorem vandermonde_lt {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    |(1 / y - 1 / x) * (1 / z - 1 / y) * (1 / z - 1 / x)| < 1 / (x ^ 2 * y) := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  have d1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  have d2 : 1 / z < 1 / y := one_div_lt_one_div_of_lt hy hyz
  have p3 : 0 < 1 / z := by positivity
  rw [show (1 / y - 1 / x) * (1 / z - 1 / y) * (1 / z - 1 / x) =
      -((1 / x - 1 / y) * (1 / y - 1 / z) * (1 / x - 1 / z)) by ring, abs_neg,
    abs_of_pos (by apply mul_pos; apply mul_pos <;> linarith; linarith)]
  calc (1 / x - 1 / y) * (1 / y - 1 / z) * (1 / x - 1 / z) < 1 / x * (1 / y) * (1 / x) := by
        apply mul_lt_mul'' (mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith))
          (by linarith) (by apply mul_nonneg <;> linarith) (by linarith)
    _ = 1 / (x ^ 2 * y) := by field_simp

/-- Lemma 2.2 of the proof: the row bounds for `f_i(t₁)`, `f_i[t₁, t₂]` and `f_i[t₁, t₂, t₃]`. -/
theorem row_bounds {n i x y z L U : ℝ} (hi : 0 < i) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hL : 0 < L) (hLx : L ^ 2 ≤ 1 + n / (i * x)) (hLy : L ^ 2 ≤ 1 + n / (i * y))
    (hLz : L ^ 2 ≤ 1 + n / (i * z)) (hU : 1 + n / (i * x) ≤ U ^ 2) (hU0 : 0 ≤ U) :
    |√(1 + n / (i * x))| ≤ U ∧
      |(√(1 + n / (i * y)) - √(1 + n / (i * x))) / (1 / y - 1 / x)| ≤ |n| / (2 * i * L) ∧
      |((√(1 + n / (i * z)) - √(1 + n / (i * y))) / (1 / z - 1 / y) -
          (√(1 + n / (i * y)) - √(1 + n / (i * x))) / (1 / y - 1 / x)) / (1 / z - 1 / x)| ≤
        n ^ 2 / (8 * i ^ 2 * L ^ 3) := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  set F₁ := √(1 + n / (i * x))
  set F₂ := √(1 + n / (i * y))
  set F₃ := √(1 + n / (i * z))
  have hL1 : L ≤ F₁ := Real.le_sqrt_of_sq_le hLx
  have hL2 : L ≤ F₂ := Real.le_sqrt_of_sq_le hLy
  have hL3 : L ≤ F₃ := Real.le_sqrt_of_sq_le hLz
  have hF₁ : 0 < F₁ := hL.trans_le hL1
  have hF₂ : 0 < F₂ := hL.trans_le hL2
  have hF₃ : 0 < F₃ := hL.trans_le hL3
  have e : ∀ j : ℝ, 0 < j → L ^ 2 ≤ 1 + n / (i * j) →
      √(1 + n / (i * j)) ^ 2 = 1 + n / i * (1 / j) := fun j hj h => by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg L])]; field_simp
  have h₁ := e x hx hLx
  have h₂ := e y hy hLy
  have h₃ := e z hz hLz
  have d12 : 1 / y - 1 / x ≠ 0 := sub_ne_zero.2 (one_div_lt_one_div_of_lt hx hxy).ne
  have d23 : 1 / z - 1 / y ≠ 0 := sub_ne_zero.2 (one_div_lt_one_div_of_lt hy hyz).ne
  have d13 : 1 / z - 1 / x ≠ 0 :=
    sub_ne_zero.2 ((one_div_lt_one_div_of_lt hy hyz).trans (one_div_lt_one_div_of_lt hx hxy)).ne
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hF₁]
    calc F₁ ≤ √(U ^ 2) := Real.sqrt_le_sqrt hU
      _ = U := Real.sqrt_sq hU0
  · rw [divided_difference_one h₁ h₂ hF₁ hF₂ d12, abs_div, abs_of_pos (by positivity : 0 < F₁ + F₂),
      abs_div, abs_of_pos hi, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * L ≤ F₁ + F₂ := by linarith
    have hn0 : 0 ≤ |n| := abs_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hn0 hi.le)]
  · rw [divided_difference_two h₁ h₂ h₃ hF₁ hF₂ hF₃ d12 d23 d13, abs_div,
      abs_of_pos (by positivity : 0 < (F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃)), abs_neg, abs_pow,
      abs_div, abs_of_pos hi, div_pow, sq_abs, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8 * L ^ 3 ≤ (F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃) := by
      have a1 : 2 * L ≤ F₁ + F₂ := by linarith
      have a2 : 2 * L ≤ F₂ + F₃ := by linarith
      have a3 : 2 * L ≤ F₁ + F₃ := by linarith
      calc 8 * L ^ 3 = (2 * L) * (2 * L) * (2 * L) := by ring
        _ ≤ (F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃) := by gcongr
    have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
    have hi2 : 0 < i ^ 2 := by positivity
    calc n ^ 2 * (8 * i ^ 2 * L ^ 3) = n ^ 2 * i ^ 2 * (8 * L ^ 3) := by ring
      _ ≤ n ^ 2 * i ^ 2 * ((F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃)) := by gcongr
      _ = n ^ 2 * (i ^ 2 * ((F₁ + F₂) * (F₂ + F₃) * (F₁ + F₃))) := by ring

/-- Lemma 2.2 of the proof: factoring `√i` from the rows and `√j` from the columns, as in (2.3). -/
theorem sqrt_entry {n i j : ℝ} (hi : 0 < i) (hj : 0 < j) :
    √(i * j + n) = √i * √j * √(1 + n / (i * j)) := by
  rw [← Real.sqrt_mul hi.le, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- **Lemma 2.2, general form.** Let `n ≠ 0`, `0 < a < b < c`, `0 < x < y < z`, `L > 0` and
`U ≥ 0` be real numbers such that `L² ≤ 1 + n/(ij)` for all `i ∈ {a, b, c}` and
`j ∈ {x, y, z}`, and `1 + n/(ix) ≤ U²` for all `i ∈ {a, b, c}`. Then
`D² < (9/64) n⁶ (U²/L⁸) Λ` with `D = sqrtDet n a b c x y z` and `Λ = cz/(a³ b x³ y)`. In the
notation of the written proof, `L ≤ f_i(t_k)` and `f_i(t₁) ≤ U`. The factor `U/L⁴` is the constant
`κ` there for the choices `L = 1`, `U = √(1 + n/(ax))` if `n > 0`, and `L = √(1 - |n|/(ax))`,
`U = 1` if `n < 0` and `ax > |n|`. -/
theorem sqrtDet_sq_lt_general {n a b c x y z L U : ℝ} (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hL : 0 < L)
    (hLb : ∀ i ∈ ({a, b, c} : Set ℝ), ∀ j ∈ ({x, y, z} : Set ℝ), L ^ 2 ≤ 1 + n / (i * j))
    (hUb : ∀ i ∈ ({a, b, c} : Set ℝ), 1 + n / (i * x) ≤ U ^ 2) (hU0 : 0 ≤ U) :
    sqrtDet n a b c x y z ^ 2 < 9 / 64 * n ^ 6 * (U ^ 2 / L ^ 8) * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  have mA : a ∈ ({a, b, c} : Set ℝ) := by simp
  have mB : b ∈ ({a, b, c} : Set ℝ) := by simp
  have mC : c ∈ ({a, b, c} : Set ℝ) := by simp
  have mX : x ∈ ({x, y, z} : Set ℝ) := by simp
  have mY : y ∈ ({x, y, z} : Set ℝ) := by simp
  have mZ : z ∈ ({x, y, z} : Set ℝ) := by simp
  have hUpos : 0 < U := by
    have h1 := hLb a mA x mX
    have h2 := hUb a mA
    nlinarith [sq_nonneg (U - L), sq_nonneg (U + L)]
  set f : ℝ → ℝ → ℝ := fun i j => √(1 + n / (i * j)) with hf
  -- (2.3): factor out `√i` and `√j`
  have hD : sqrtDet n a b c x y z = (√a * √b * √c) * (√x * √y * √z) *
      Matrix.det !![f a x, f a y, f a z; f b x, f b y, f b z; f c x, f c y, f c z] := by
    unfold sqrtDet
    rw [sqrt_entry ha hx, sqrt_entry ha hy, sqrt_entry ha hz, sqrt_entry hb hx, sqrt_entry hb hy,
      sqrt_entry hb hz, sqrt_entry hc hx, sqrt_entry hc hy, sqrt_entry hc hz]
    simp only [hf, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
    ring
  -- column operations
  have d12 : 1 / y - 1 / x ≠ 0 := sub_ne_zero.2 (one_div_lt_one_div_of_lt hx hxy).ne
  have d23 : 1 / z - 1 / y ≠ 0 := sub_ne_zero.2 (one_div_lt_one_div_of_lt hy hyz).ne
  have d13 : 1 / z - 1 / x ≠ 0 :=
    sub_ne_zero.2 ((one_div_lt_one_div_of_lt hy hyz).trans (one_div_lt_one_div_of_lt hx hxy)).ne
  rw [hD, det_divided_differences _ _ _ _ _ _ _ _ _ _ _ _ d12 d23 d13]
  set V := (1 / y - 1 / x) * (1 / z - 1 / y) * (1 / z - 1 / x) with hV
  set G := Matrix.det !![f a x, (f a y - f a x) / (1 / y - 1 / x),
      ((f a z - f a y) / (1 / z - 1 / y) - (f a y - f a x) / (1 / y - 1 / x)) / (1 / z - 1 / x);
      f b x, (f b y - f b x) / (1 / y - 1 / x),
      ((f b z - f b y) / (1 / z - 1 / y) - (f b y - f b x) / (1 / y - 1 / x)) / (1 / z - 1 / x);
      f c x, (f c y - f c x) / (1 / y - 1 / x),
      ((f c z - f c y) / (1 / z - 1 / y) - (f c y - f c x) / (1 / y - 1 / x)) / (1 / z - 1 / x)]
    with hG
  -- the bound on `G`
  obtain ⟨pa, qa, ra⟩ := row_bounds (n := n) ha hx hxy hyz hL (hLb a mA x mX) (hLb a mA y mY)
    (hLb a mA z mZ) (hUb a mA) hU0
  obtain ⟨pb, qb, rb⟩ := row_bounds (n := n) hb hx hxy hyz hL (hLb b mB x mX) (hLb b mB y mY)
    (hLb b mB z mZ) (hUb b mB) hU0
  obtain ⟨pc, qc, rc⟩ := row_bounds (n := n) hc hx hxy hyz hL (hLb c mC x mX) (hLb c mC y mY)
    (hLb c mC z mZ) (hUb c mC) hU0
  have hGle := abs_det_three_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pa pb pc qa qb qc ra rb rc
  set K := U * |n| ^ 3 / (16 * L ^ 4) with hK
  have hKpos : 0 < K := by have := abs_pos.2 hn; positivity
  have hsum : U * (|n| / (2 * b * L)) * (n ^ 2 / (8 * c ^ 2 * L ^ 3)) +
      U * (|n| / (2 * c * L)) * (n ^ 2 / (8 * b ^ 2 * L ^ 3)) +
      U * (|n| / (2 * a * L)) * (n ^ 2 / (8 * c ^ 2 * L ^ 3)) +
      U * (|n| / (2 * c * L)) * (n ^ 2 / (8 * a ^ 2 * L ^ 3)) +
      U * (|n| / (2 * a * L)) * (n ^ 2 / (8 * b ^ 2 * L ^ 3)) +
      U * (|n| / (2 * b * L)) * (n ^ 2 / (8 * a ^ 2 * L ^ 3)) =
      K * (1 / (b * c ^ 2) + 1 / (c * b ^ 2) + 1 / (a * c ^ 2) + 1 / (c * a ^ 2) +
        1 / (a * b ^ 2) + 1 / (b * a ^ 2)) := by
    rw [hK, ← sq_abs n]
    field_simp
    ring
  have hGlt : |G| < K * (6 / (a ^ 2 * b)) := by
    rw [hsum] at hGle
    exact hGle.trans_lt (mul_lt_mul_of_pos_left (sum_inv_pairs_lt ha hab hbc) hKpos)
  have hVlt : |V| < 1 / (x ^ 2 * y) := vandermonde_lt hx hxy hyz
  -- squaring
  have hV2 : V ^ 2 < (1 / (x ^ 2 * y)) ^ 2 := by
    rw [← sq_abs V]; exact pow_lt_pow_left₀ hVlt (abs_nonneg _) two_ne_zero
  have hG2 : G ^ 2 < (K * (6 / (a ^ 2 * b))) ^ 2 := by
    rw [← sq_abs G]; exact pow_lt_pow_left₀ hGlt (abs_nonneg _) two_ne_zero
  have hS : ((√a * √b * √c) * (√x * √y * √z)) ^ 2 = a * b * c * (x * y * z) := by
    simp only [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le,
      Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
  have hSpos : 0 < a * b * c * (x * y * z) := by positivity
  calc ((√a * √b * √c) * (√x * √y * √z) * (V * G)) ^ 2
      = a * b * c * (x * y * z) * (V ^ 2 * G ^ 2) := by rw [mul_pow, hS, mul_pow]
    _ < a * b * c * (x * y * z) * ((1 / (x ^ 2 * y)) ^ 2 * (K * (6 / (a ^ 2 * b))) ^ 2) := by
        gcongr
    _ = 9 / 64 * n ^ 6 * (U ^ 2 / L ^ 8) * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
        rw [hK, show |n| ^ 3 = |n| * |n| ^ 2 by ring, sq_abs]
        have : |n| ^ 2 = n ^ 2 := sq_abs n
        field_simp
        rw [this]
        ring

/-- **Lemma 2.2(a).** Let `n > 0`, `0 < a < b < c` and `0 < x < y < z` be real numbers. Then
`D² < (9/64)(1 + n/(ax)) n⁶ Λ`, with `D = sqrtDet n a b c x y z` and `Λ = cz/(a³ b x³ y)`. -/
theorem sqrtDet_sq_lt_pos {n a b c x y z : ℝ} (hn : 0 < n) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    sqrtDet n a b c x y z ^ 2 <
      9 / 64 * (1 + n / (a * x)) * n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have key := sqrtDet_sq_lt_general (L := 1) (U := √(1 + n / (a * x))) hn.ne' ha hab hbc hx hxy
    hyz one_pos ?_ ?_ (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (by positivity), one_pow, div_one] at key
    linarith
  · intro i hi j hj
    have hi0 : 0 < i := by rcases hi with rfl | rfl | rfl <;> assumption
    have hj0 : 0 < j := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have : 0 ≤ n / (i * j) := by positivity
    linarith
  · intro i hi
    have hai : a ≤ i := by rcases hi with rfl | rfl | rfl <;> linarith
    rw [Real.sq_sqrt (by positivity)]
    have : n / (i * x) ≤ n / (a * x) :=
      div_le_div_of_nonneg_left hn.le (by positivity) (by nlinarith)
    linarith

/-- **Lemma 2.2(b).** Let `n < 0`, `0 < a < b < c` and `0 < x < y < z` be real numbers with
`ax > |n|`, and put `δ = |n|/(ax) < 1`. Then `D² < (9/64)(1 - δ)⁻⁴ n⁶ Λ`, with
`D = sqrtDet n a b c x y z` and `Λ = cz/(a³ b x³ y)`. -/
theorem sqrtDet_sq_lt_neg {n a b c x y z : ℝ} (hn : n < 0) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hax : |n| < a * x) :
    sqrtDet n a b c x y z ^ 2 <
      9 / 64 * ((1 - |n| / (a * x)) ^ 4)⁻¹ * n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hax0 : 0 < a * x := by positivity
  have hδ : |n| / (a * x) < 1 := (div_lt_one hax0).2 hax
  have h1δ : 0 < 1 - |n| / (a * x) := by linarith
  have habs : |n| = -n := abs_of_neg hn
  have key := sqrtDet_sq_lt_general (L := √(1 - |n| / (a * x))) (U := 1) hn.ne ha hab hbc hx hxy
    hyz (Real.sqrt_pos.2 h1δ) ?_ ?_ zero_le_one
  · rw [one_pow, show √(1 - |n| / (a * x)) ^ 8 = (√(1 - |n| / (a * x)) ^ 2) ^ 4 by ring,
      Real.sq_sqrt h1δ.le] at key
    calc sqrtDet n a b c x y z ^ 2 < _ := key
      _ = _ := by rw [one_div]; ring
  · intro i hi j hj
    have hai : a ≤ i := by rcases hi with rfl | rfl | rfl <;> linarith
    have hxj : x ≤ j := by rcases hj with rfl | rfl | rfl <;> linarith
    rw [Real.sq_sqrt h1δ.le]
    have hij : a * x ≤ i * j := mul_le_mul hai hxj hx.le (ha.le.trans hai)
    have : |n| / (i * j) ≤ |n| / (a * x) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hax0 hij
    have e : n / (i * j) = -(|n| / (i * j)) := by rw [habs]; ring
    linarith
  · intro i hi
    have hi0 : 0 < i := by rcases hi with rfl | rfl | rfl <;> assumption
    have : n / (i * x) < 0 := div_neg_of_neg_of_pos hn (by positivity)
    linarith

/-- **Inequality (2.1).** Let `n ≠ 0`, `0 < a < b < c` and `0 < x < y < z` be real numbers with
`ax ≥ 2|n|`. Then `D² < (9/4) n⁶ Λ`, with `D = sqrtDet n a b c x y z` and
`Λ = cz/(a³ b x³ y)`. -/
theorem sqrtDet_sq_lt_of_two_le {n a b c x y z : ℝ} (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hax : 2 * |n| ≤ a * x) :
    sqrtDet n a b c x y z ^ 2 < 9 / 4 * n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  have hax0 : 0 < a * x := by positivity
  have hΛ : 0 < n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
    have : 0 < n ^ 6 := by positivity
    positivity
  have hn0 : 0 < |n| := abs_pos.2 hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have key := sqrtDet_sq_lt_neg hneg ha hab hbc hx hxy hyz (by linarith)
    have hδ : |n| / (a * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ hax0]; linarith
    have h4 : 1 / 16 ≤ (1 - |n| / (a * x)) ^ 4 := by
      have : 1 / 2 ≤ 1 - |n| / (a * x) := by linarith
      calc (1 : ℝ) / 16 = (1 / 2) ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    have hinv : ((1 - |n| / (a * x)) ^ 4)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc sqrtDet n a b c x y z ^ 2 < _ := key
      _ = 9 / 64 * ((1 - |n| / (a * x)) ^ 4)⁻¹ * (n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y))) := by
          ring
      _ ≤ 9 / 64 * 16 * (n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y))) := by gcongr
      _ = _ := by ring
  · have key := sqrtDet_sq_lt_pos hpos ha hab hbc hx hxy hyz
    have hδ : n / (a * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ hax0]; rw [abs_of_pos hpos] at hax; linarith
    calc sqrtDet n a b c x y z ^ 2 < _ := key
      _ = 9 / 64 * (1 + n / (a * x)) * (n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y))) := by ring
      _ ≤ 9 / 64 * (3 / 2) * (n ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y))) := by
          gcongr; linarith
      _ < _ := by nlinarith

/-- **Inequality (2.2).** Let `0 < a < b < c` and `0 < x < y < z` be real numbers with
`ax ≥ 1`. Then `D² < (9/32) Λ`, with `D = sqrtDet 1 a b c x y z` and `Λ = cz/(a³ b x³ y)`. -/
theorem sqrtDet_sq_lt_one {a b c x y z : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hax : 1 ≤ a * x) :
    sqrtDet 1 a b c x y z ^ 2 < 9 / 32 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  have key := sqrtDet_sq_lt_pos one_pos ha hab hbc hx hxy hyz
  have h2 : 1 / (a * x) ≤ 1 := by rw [div_le_one (by positivity)]; exact hax
  have hΛ : 0 < c * z / (a ^ 3 * b * x ^ 3 * y) := by positivity
  calc sqrtDet 1 a b c x y z ^ 2 < _ := key
    _ = 9 / 64 * (1 + 1 / (a * x)) * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by ring
    _ ≤ 9 / 64 * 2 * (c * z / (a ^ 3 * b * x ^ 3 * y)) := by gcongr; linarith
    _ = _ := by ring

/-! ## Corollary 2.3 -/

/-- Corollary 2.3 of the proof: the square root of a square of an integer is an integer. -/
theorem sqrt_cast_of_isSquare {m : ℤ} (h : IsSquare m) : ∃ r : ℤ, √(m : ℝ) = r := by
  obtain ⟨s, hs⟩ := h
  refine ⟨|s|, ?_⟩
  rw [hs, Int.cast_mul, Real.sqrt_mul_self_eq_abs, Int.cast_abs]

/-- Corollary 2.3 of the proof: for integer data whose nine numbers `ij + n` are squares, `D` is
an integer. -/
theorem sqrtDet_eq_int (n : ℤ) (a b c x y z : ℕ) (hax : IsSquare ((a : ℤ) * x + n))
    (hay : IsSquare ((a : ℤ) * y + n)) (haz : IsSquare ((a : ℤ) * z + n))
    (hbx : IsSquare ((b : ℤ) * x + n)) (hby : IsSquare ((b : ℤ) * y + n))
    (hbz : IsSquare ((b : ℤ) * z + n)) (hcx : IsSquare ((c : ℤ) * x + n))
    (hcy : IsSquare ((c : ℤ) * y + n)) (hcz : IsSquare ((c : ℤ) * z + n)) :
    ∃ k : ℤ, sqrtDet n a b c x y z = k := by
  obtain ⟨r₁₁, e₁₁⟩ := sqrt_cast_of_isSquare hax
  obtain ⟨r₁₂, e₁₂⟩ := sqrt_cast_of_isSquare hay
  obtain ⟨r₁₃, e₁₃⟩ := sqrt_cast_of_isSquare haz
  obtain ⟨r₂₁, e₂₁⟩ := sqrt_cast_of_isSquare hbx
  obtain ⟨r₂₂, e₂₂⟩ := sqrt_cast_of_isSquare hby
  obtain ⟨r₂₃, e₂₃⟩ := sqrt_cast_of_isSquare hbz
  obtain ⟨r₃₁, e₃₁⟩ := sqrt_cast_of_isSquare hcx
  obtain ⟨r₃₂, e₃₂⟩ := sqrt_cast_of_isSquare hcy
  obtain ⟨r₃₃, e₃₃⟩ := sqrt_cast_of_isSquare hcz
  push_cast at e₁₁ e₁₂ e₁₃ e₂₁ e₂₂ e₂₃ e₃₁ e₃₂ e₃₃
  refine ⟨Matrix.det !![r₁₁, r₁₂, r₁₃; r₂₁, r₂₂, r₂₃; r₃₁, r₃₂, r₃₃], ?_⟩
  unfold sqrtDet
  rw [e₁₁, e₁₂, e₁₃, e₂₁, e₂₂, e₂₃, e₃₁, e₃₂, e₃₃]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
  push_cast
  ring

/-- Corollary 2.3 of the proof: `D` is a nonzero integer, so `D² ≥ 1`. -/
theorem one_le_sqrtDet_sq (n : ℤ) (hn : n ≠ 0) (a b c x y z : ℕ) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hxy : x < y) (hyz : y < z) (hx : x ∈ commonNbrs n a b c)
    (hy : y ∈ commonNbrs n a b c) (hz : z ∈ commonNbrs n a b c) (hpos : 0 < (a : ℤ) * x + n) :
    1 ≤ sqrtDet n a b c x y z ^ 2 := by
  obtain ⟨hx0, hax, hbx, hcx⟩ := hx
  obtain ⟨-, hay, hby, hcy⟩ := hy
  obtain ⟨-, haz, hbz, hcz⟩ := hz
  obtain ⟨k, hk⟩ := sqrtDet_eq_int n a b c x y z hax hay haz hbx hby hbz hcx hcy hcz
  have hne : sqrtDet n a b c x y z ≠ 0 := sqrtDet_ne_zero (by exact_mod_cast hn)
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
    (by exact_mod_cast hx0) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    (by exact_mod_cast hpos)
  rw [hk] at hne ⊢
  have hk0 : k ≠ 0 := by exact_mod_cast hne
  have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk0, sq_abs k]
  exact_mod_cast this

/-- **Corollary 2.3(a), gap principle.** Let `n ≠ 0` be an integer, `0 < a < b < c` natural
numbers and `x < y < z` elements of `𝒩_n(a, b, c)` with `ax ≥ 2|n|`. Then
`4 a³ b x³ y < 9 |n|⁶ c z`. -/
theorem gap_principle_a (n : ℤ) (hn : n ≠ 0) (a b c x y z : ℕ) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hxy : x < y) (hyz : y < z) (hx : x ∈ commonNbrs n a b c)
    (hy : y ∈ commonNbrs n a b c) (hz : z ∈ commonNbrs n a b c) (hax : 2 * n.natAbs ≤ a * x) :
    4 * a ^ 3 * b * x ^ 3 * y < 9 * n.natAbs ^ 6 * c * z := by
  have hx0 : 0 < x := hx.1
  have hn' : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hpos : 0 < (a : ℤ) * x + n := by
    have h1 : (2 * n.natAbs : ℤ) ≤ (a : ℤ) * x := by exact_mod_cast hax
    have h2 : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
    have h3 : 0 < |n| := abs_pos.2 hn
    rw [h2] at h1
    linarith [neg_abs_le n]
  have h1 := one_le_sqrtDet_sq n hn a b c x y z ha hab hbc hxy hyz hx hy hz hpos
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 := sqrtDet_sq_lt_of_two_le (n := (n : ℝ)) (a := a) (b := b) (c := c) (x := x) (y := y)
    (z := z) (by exact_mod_cast hn) (by exact_mod_cast ha) (by exact_mod_cast hab)
    (by exact_mod_cast hbc) (by exact_mod_cast hx0) (by exact_mod_cast hxy)
    (by exact_mod_cast hyz) (by rw [← habs]; exact_mod_cast hax)
  have hn6 : (n : ℝ) ^ 6 = (n.natAbs : ℝ) ^ 6 := by
    rw [habs, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hn6] at h2
  have hden : (0 : ℝ) < a ^ 3 * b * x ^ 3 * y := by
    have : (0 : ℝ) < y := by exact_mod_cast hx0.trans hxy
    have : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
    have : (0 : ℝ) < x := by exact_mod_cast hx0
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have key : (4 * a ^ 3 * b * x ^ 3 * y : ℝ) < 9 * n.natAbs ^ 6 * c * z := by
    have h3 : 1 < 9 / 4 * (n.natAbs : ℝ) ^ 6 * (c * z / (a ^ 3 * b * x ^ 3 * y)) :=
      lt_of_le_of_lt h1 h2
    rw [mul_div_assoc', lt_div_iff₀ hden] at h3
    linarith
  exact_mod_cast key

/-- **Corollary 2.3(b), gap principle for `n = 1`.** Let `0 < a < b < c` be natural numbers and
`x < y < z` elements of `𝒩_1(a, b, c)`. Then `32 a³ b x³ y < 9 c z`. -/
theorem gap_principle_b (a b c x y z : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) (hx : x ∈ commonNbrs 1 a b c) (hy : y ∈ commonNbrs 1 a b c)
    (hz : z ∈ commonNbrs 1 a b c) : 32 * a ^ 3 * b * x ^ 3 * y < 9 * c * z := by
  have hx0 : 0 < x := hx.1
  have hpos : 0 < (a : ℤ) * x + 1 := by positivity
  have h1 := one_le_sqrtDet_sq 1 one_ne_zero a b c x y z ha hab hbc hxy hyz hx hy hz hpos
  have h2 := sqrtDet_sq_lt_one (a := a) (b := b) (c := c) (x := x) (y := y) (z := z)
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
    (by exact_mod_cast hx0) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    (by have : 1 ≤ a * x := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha.ne' hx0.ne')
        exact_mod_cast this)
  push_cast at h1
  have hden : (0 : ℝ) < a ^ 3 * b * x ^ 3 * y := by
    have : (0 : ℝ) < y := by exact_mod_cast hx0.trans hxy
    have : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
    have : (0 : ℝ) < x := by exact_mod_cast hx0
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have key : (32 * a ^ 3 * b * x ^ 3 * y : ℝ) < 9 * c * z := by
    have h3 : 1 < 9 / 32 * (c * z / (a ^ 3 * b * x ^ 3 * y) : ℝ) := lt_of_le_of_lt h1 h2
    rw [mul_div_assoc', lt_div_iff₀ hden] at h3
    linarith
  exact_mod_cast key

/-- Corollary 2.3 of the proof: `a³ b ≥ 2` for natural numbers `0 < a < b`. -/
theorem two_le_cube_mul {a b : ℕ} (ha : 0 < a) (hab : a < b) : 2 ≤ a ^ 3 * b := by
  have h1 : 1 ≤ a ^ 3 := Nat.one_le_pow _ _ ha
  nlinarith

/-- **Corollary 2.3(a), consequences.** Under the hypotheses of `gap_principle_a`,
`z > 8 x³ y / (9 |n|⁶ c)`; and if moreover `x > max {c, (10 |n|)⁶}`, then `x³ y < H² z` with
`H = max {c, (10 |n|)⁶}`, and `z > xy`. -/
theorem gap_principle_a_consequences (n : ℤ) (hn : n ≠ 0) (a b c x y z : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z) (hx : x ∈ commonNbrs n a b c)
    (hy : y ∈ commonNbrs n a b c) (hz : z ∈ commonNbrs n a b c) (hax : 2 * n.natAbs ≤ a * x) :
    (8 * x ^ 3 * y : ℝ) / (9 * n.natAbs ^ 6 * c) < z ∧
      (max c ((10 * n.natAbs) ^ 6) < x →
        x ^ 3 * y < (max c ((10 * n.natAbs) ^ 6)) ^ 2 * z ∧ x * y < z) := by
  have key := gap_principle_a n hn a b c x y z ha hab hbc hxy hyz hx hy hz hax
  have h2 := two_le_cube_mul ha hab
  have h8 : 8 * x ^ 3 * y < 9 * n.natAbs ^ 6 * c * z := by
    calc 8 * x ^ 3 * y = 4 * 2 * x ^ 3 * y := by ring
      _ ≤ 4 * (a ^ 3 * b) * x ^ 3 * y := by gcongr
      _ = 4 * a ^ 3 * b * x ^ 3 * y := by ring
      _ < _ := key
  have hn' : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hc : 0 < c := ha.trans (hab.trans hbc)
  refine ⟨?_, ?_⟩
  · have hden : (0 : ℝ) < 9 * n.natAbs ^ 6 * c := by positivity
    rw [div_lt_iff₀ hden]
    have : ((8 * x ^ 3 * y : ℕ) : ℝ) < ((9 * n.natAbs ^ 6 * c * z : ℕ) : ℝ) := by exact_mod_cast h8
    push_cast at this
    linarith
  · intro hH
    set H := max c ((10 * n.natAbs) ^ 6) with hHdef
    have hcH : c ≤ H := le_max_left _ _
    have hnH : 10 ^ 6 * n.natAbs ^ 6 ≤ H := by rw [← mul_pow]; exact le_max_right _ _
    have h9 : 10 ^ 6 * (9 * n.natAbs ^ 6 * c * z) ≤ 9 * H ^ 2 * z := by
      calc 10 ^ 6 * (9 * n.natAbs ^ 6 * c * z) = 9 * (10 ^ 6 * n.natAbs ^ 6) * c * z := by ring
        _ ≤ 9 * H * H * z := by gcongr
        _ = 9 * H ^ 2 * z := by ring
    have hlt : x ^ 3 * y < H ^ 2 * z := by
      have : 10 ^ 6 * (8 * x ^ 3 * y) < 9 * H ^ 2 * z :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h8 (by norm_num)) h9
      by_contra hc'
      push Not at hc'
      nlinarith
    refine ⟨hlt, ?_⟩
    have hx2 : H ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hH (by norm_num)
    have : x ^ 2 * (x * y) < x ^ 2 * z := by
      calc x ^ 2 * (x * y) = x ^ 3 * y := by ring
        _ < H ^ 2 * z := hlt
        _ ≤ x ^ 2 * z := by gcongr
    exact Nat.lt_of_mul_lt_mul_left this

/-- **Corollary 2.3(b), consequences.** Under the hypotheses of `gap_principle_b`,
`z > 64 x³ y / (9c)` and `7 x³ y < c z`; and if moreover `x > c`, then `z > 7 x² y`. -/
theorem gap_principle_b_consequences (a b c x y z : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) (hx : x ∈ commonNbrs 1 a b c) (hy : y ∈ commonNbrs 1 a b c)
    (hz : z ∈ commonNbrs 1 a b c) :
    (64 * x ^ 3 * y : ℝ) / (9 * c) < z ∧ 7 * x ^ 3 * y < c * z ∧ (c < x → 7 * x ^ 2 * y < z) := by
  have key := gap_principle_b a b c x y z ha hab hbc hxy hyz hx hy hz
  have h2 := two_le_cube_mul ha hab
  have h64 : 64 * x ^ 3 * y < 9 * c * z := by
    calc 64 * x ^ 3 * y = 32 * 2 * x ^ 3 * y := by ring
      _ ≤ 32 * (a ^ 3 * b) * x ^ 3 * y := by gcongr
      _ = 32 * a ^ 3 * b * x ^ 3 * y := by ring
      _ < _ := key
  have hc : 0 < c := ha.trans (hab.trans hbc)
  have h7 : 7 * x ^ 3 * y < c * z := by nlinarith
  refine ⟨?_, h7, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have : ((64 * x ^ 3 * y : ℕ) : ℝ) < ((9 * c * z : ℕ) : ℝ) := by exact_mod_cast h64
    push_cast at this
    linarith
  · intro hcx
    have hx0 : 0 < x := hc.trans hcx
    have : x * (7 * x ^ 2 * y) < x * z := by
      calc x * (7 * x ^ 2 * y) = 7 * x ^ 3 * y := by ring
        _ < c * z := h7
        _ ≤ x * z := by gcongr
    exact Nat.lt_of_mul_lt_mul_left this

/-! ## Example 2.4 -/

/-- **Example 2.4.** For `n = 3`, rows `(a, b, c) = (1, 6, 286)` and columns
`(x, y, z) = (1, 13, 253)`, the nine numbers `ij + 3` are squares, `D = -12`, and
`D² = 144` is below the bound `(9/64)(1 + n/(ax)) n⁶ Λ` of Lemma 2.2(a), which here is about
`3.80 · 10⁵`. -/
theorem example_2_4 :
    sqrtDet 3 1 6 286 1 13 253 = -12 ∧
      (144 : ℝ) < 9 / 64 * (1 + 3 / (1 * 1)) * 3 ^ 6 * (286 * 253 / (1 ^ 3 * 6 * 1 ^ 3 * 13)) := by
  have e : ∀ u k : ℝ, 0 ≤ k → u = k ^ 2 → √u = k := fun u k hk h => by
    rw [h, Real.sqrt_sq hk]
  refine ⟨?_, by norm_num⟩
  unfold sqrtDet
  rw [e (1 * 1 + 3) 2 (by norm_num) (by norm_num), e (1 * 13 + 3) 4 (by norm_num) (by norm_num),
    e (1 * 253 + 3) 16 (by norm_num) (by norm_num), e (6 * 1 + 3) 3 (by norm_num) (by norm_num),
    e (6 * 13 + 3) 9 (by norm_num) (by norm_num), e (6 * 253 + 3) 39 (by norm_num) (by norm_num),
    e (286 * 1 + 3) 17 (by norm_num) (by norm_num),
    e (286 * 13 + 3) 61 (by norm_num) (by norm_num),
    e (286 * 253 + 3) 269 (by norm_num) (by norm_num)]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons]
  norm_num

end NoK1616DiophantineGraphs
