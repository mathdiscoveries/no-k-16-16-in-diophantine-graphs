/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Products plus a constant that are squares modulo a prime

Let `p` be an odd prime and `n` a nonzero residue modulo `p`. If `U` and `V` are sets of residues
modulo `p` such that `uv + n` is a square in `ZMod p` (`0` included) for every `u` in `U` and `v`
in `V`, then `|U| |V| ≤ 16 p`. This is Lemma 5.1 of the proof, shown with the quadratic character
`χ` of `ZMod p`: a sum of `χ` over a quadratic polynomial, a second moment bound, and the
Cauchy–Schwarz inequality.
-/

public section

namespace NoK1616DiophantineGraphs

open Finset

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Change of variables `u ↦ a u + b` in the sums of Lemma 5.1 of the proof. -/
theorem sum_affine (g : F → ℤ) (a b : F) (ha : a ≠ 0) :
    ∑ u, g (a * u + b) = ∑ y, g y := by
  refine Fintype.sum_bijective (fun u => a * u + b) ?_ _ _ (fun _ => rfl)
  refine (Finite.injective_iff_bijective).mp ?_
  intro u u' h
  exact mul_left_cancel₀ ha (add_right_cancel h)

/-- The quadratic character is unchanged by a nonzero square factor, used in identity (5.1) of
Lemma 5.1 of the proof. -/
theorem quadraticChar_sq_mul (a x : F) (ha : a ≠ 0) :
    quadraticChar F (a ^ 2 * x) = quadraticChar F x := by
  rw [map_mul, quadraticChar_sq_one' ha, one_mul]

/-- The quadratic character of a square is `0` or `1`, used in the conclusion of Lemma 5.1 of the
proof. -/
theorem quadraticChar_nonneg_of_isSquare {x : F} (hx : IsSquare x) : 0 ≤ quadraticChar F x := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [(quadraticChar_one_iff_isSquare h0).mpr hx]; exact zero_le_one

/-- The sum of the quadratic character over the polynomial `y (y + d)`, the step behind
identity (5.1) of Lemma 5.1 of the proof. -/
theorem sum_quadraticChar_mul_add (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    ∑ y, quadraticChar F (y * (y + d)) = -1 := by
  have hterm : ∀ y : F, quadraticChar F (y * (y + d)) =
      quadraticChar F (1 + d * y⁻¹) - if y = 0 then 1 else 0 := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · rw [if_neg hy, sub_zero, ← quadraticChar_sq_mul y (1 + d * y⁻¹) hy]
      congr 1
      field_simp
  have hbij : Function.Bijective (fun y : F => 1 + d * y⁻¹) := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro a b h
    have h' : d * a⁻¹ = d * b⁻¹ := add_left_cancel h
    exact inv_inj.mp (mul_left_cancel₀ hd h')
  have hsum : ∑ y : F, quadraticChar F (1 + d * y⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun y => quadraticChar F (1 + d * y⁻¹))
      (fun w => quadraticChar F w) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  simp only [hterm, Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Identity (5.1) of Lemma 5.1 of the proof, together with its diagonal case. -/
theorem sum_quadraticChar_pair (hF : ringChar F ≠ 2) (n : F) (hn : n ≠ 0) {v v' : F}
    (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ∑ u, quadraticChar F ((u * v + n) * (u * v' + n)) =
      (if v = v' then (Fintype.card F : ℤ) else 0) - quadraticChar F v * quadraticChar F v' := by
  by_cases hvv : v = v'
  · subst hvv
    rw [if_pos rfl]
    have h1 : quadraticChar F v * quadraticChar F v = 1 := by
      rw [← sq]; exact quadraticChar_sq_one hv
    rw [h1]
    have h2 : ∑ u, quadraticChar F ((u * v + n) * (u * v + n)) =
        ∑ y, quadraticChar F (y * y) := by
      rw [← sum_affine (fun y => quadraticChar F (y * y)) v n hv]
      simp only [mul_comm v]
    rw [h2]
    have h3 : ∀ y : F, quadraticChar F (y * y) = 1 - if y = 0 then 1 else 0 := by
      intro y
      by_cases hy : y = 0
      · simp [hy]
      · rw [if_neg hy, ← sq, quadraticChar_sq_one' hy]; ring
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hvv, zero_sub]
    have hvv0 : v * v' ≠ 0 := mul_ne_zero hv hv'
    have he : n * (v - v') ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr hvv)
    have hterm : ∀ u : F, quadraticChar F ((u * v + n) * (u * v' + n)) =
        quadraticChar F (v * v') *
          quadraticChar F ((v' * v * u + v' * n) * ((v' * v * u + v' * n) + n * (v - v'))) := by
      intro u
      rw [← map_mul, ← quadraticChar_sq_mul (v * v') _ hvv0]
      congr 1
      ring
    simp only [hterm]
    rw [← Finset.mul_sum, sum_affine (fun y => quadraticChar F (y * (y + n * (v - v'))))
      (v' * v) (v' * n) (mul_ne_zero hv' hv), sum_quadraticChar_mul_add hF _ he, map_mul]
    ring

/-- The second moment bound (5.2) in Lemma 5.1 of the proof. -/
theorem sum_sq_charSum_le (hF : ringChar F ≠ 2) (n : F) (hn : n ≠ 0) (V : Finset F)
    (hV : ∀ v ∈ V, v ≠ 0) :
    ∑ u, (∑ v ∈ V, quadraticChar F (u * v + n)) ^ 2 ≤ V.card * Fintype.card F := by
  have hexp : ∀ u : F, (∑ v ∈ V, quadraticChar F (u * v + n)) ^ 2 =
      ∑ v ∈ V, ∑ v' ∈ V, quadraticChar F ((u * v + n) * (u * v' + n)) := by
    intro u
    rw [sq, Finset.sum_mul_sum]
    simp only [map_mul]
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ V, ∑ u, ∑ v' ∈ V, quadraticChar F ((u * v + n) * (u * v' + n)) =
      ∑ v' ∈ V, ((if v = v' then (Fintype.card F : ℤ) else 0) -
        quadraticChar F v * quadraticChar F v') := by
    intro v hv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v' hv' => ?_)
    exact sum_quadraticChar_pair hF n hn (hV v hv) (hV v' hv')
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsq : 0 ≤ (∑ i ∈ V, quadraticChar F i) * ∑ i ∈ V, quadraticChar F i :=
    mul_self_nonneg _
  have : ∑ v ∈ V, (if v ∈ V then (Fintype.card F : ℤ) else 0) =
      V.card * Fintype.card F := by
    rw [Finset.sum_congr rfl (fun v hv => if_pos hv)]
    simp
  rw [this]
  linarith

/-- The lower bound for the inner sums in the conclusion of Lemma 5.1 of the proof. -/
theorem charSum_ge (n : F) {u : F} (hu : u ≠ 0) (V : Finset F)
    (hsq : ∀ v ∈ V, IsSquare (u * v + n)) :
    (V.card : ℤ) - 1 ≤ ∑ v ∈ V, quadraticChar F (u * v + n) := by
  set v₀ := -n * u⁻¹
  have hsub : ∑ v ∈ V.erase v₀, quadraticChar F (u * v + n) ≤
      ∑ v ∈ V, quadraticChar F (u * v + n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun v hv _ => quadraticChar_nonneg_of_isSquare (hsq v hv))
  have hone : ∀ v ∈ V.erase v₀, quadraticChar F (u * v + n) = 1 := by
    intro v hv
    obtain ⟨hne, hvV⟩ := Finset.mem_erase.mp hv
    have h0 : u * v + n ≠ 0 := by
      intro h
      apply hne
      simp only [v₀]
      field_simp
      linear_combination h
    exact (quadraticChar_one_iff_isSquare h0).mpr (hsq v hvV)
  rw [Finset.sum_congr rfl hone] at hsub
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
  have hcard : V.card - 1 ≤ (V.erase v₀).card := Finset.pred_card_le_card_erase
  have : (V.card : ℤ) - 1 ≤ (V.erase v₀).card := by omega
  linarith

end Field

/-- **Lemma 5.1 of the proof.** Let `p` be an odd prime, `n` a nonzero residue modulo `p`, and
`U`, `V` sets of residues modulo `p` such that `uv + n` is a square in `ZMod p` (`0` included) for
every `u` in `U` and `v` in `V`. Then `|U| |V| ≤ 16 p`. -/
theorem residue_product_bound (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ZMod p) (hn : n ≠ 0)
    (U V : Finset (ZMod p)) (h : ∀ u ∈ U, ∀ v ∈ V, IsSquare (u * v + n)) :
    U.card * V.card ≤ 16 * p := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hcardF : Fintype.card (ZMod p) = p := ZMod.card p
  have hUp : U.card ≤ p := by
    have := Finset.card_le_univ U; rwa [hcardF] at this
  have hVp : V.card ≤ p := by
    have := Finset.card_le_univ V; rwa [hcardF] at this
  have hU : U.card ≤ (U.erase 0).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := U) (a := 0); omega
  have hV : V.card ≤ (V.erase 0).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := V) (a := 0); omega
  generalize hU'def : U.erase 0 = U' at hU
  generalize hV'def : V.erase 0 = V' at hV
  generalize hrdef : U'.card = r at hU
  generalize hs' : V'.card = s at hV
  -- small cases
  by_cases hs : s ≤ 1
  · calc U.card * V.card ≤ p * 2 := Nat.mul_le_mul hUp (by omega)
      _ ≤ 16 * p := by omega
  by_cases hr0 : r = 0
  · calc U.card * V.card ≤ 1 * p := Nat.mul_le_mul (by omega) hVp
      _ ≤ 16 * p := by omega
  -- main case: r ≥ 1, s ≥ 2
  set W : ZMod p → ℤ := fun u => ∑ v ∈ V', quadraticChar (ZMod p) (u * v + n)
  have hV'0 : ∀ v ∈ V', v ≠ 0 := fun v hv => (Finset.mem_erase.mp (hV'def ▸ hv)).1
  have hmom : ∑ u, W u ^ 2 ≤ s * p := by
    have := sum_sq_charSum_le hF n hn V' hV'0
    rw [hcardF, hs'] at this
    exact this
  have hlow : ∀ u ∈ U', (s : ℤ) - 1 ≤ W u := by
    intro u hu
    rw [← hU'def] at hu
    obtain ⟨hu0, huU⟩ := Finset.mem_erase.mp hu
    have := charSum_ge n hu0 V' (fun v hv => h u huU v
      (Finset.mem_erase.mp (hV'def ▸ hv)).2)
    rwa [hs'] at this
  have hSlow : (r : ℤ) * (s - 1) ≤ ∑ u ∈ U', W u := by
    have := Finset.sum_le_sum hlow
    rw [Finset.sum_const, nsmul_eq_mul, hrdef] at this
    linarith
  have hCS : (∑ u ∈ U', W u) ^ 2 ≤ r * ∑ u ∈ U', W u ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := U') (f := W); rwa [hrdef] at this
  have hsub : ∑ u ∈ U', W u ^ 2 ≤ ∑ u, W u ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hnn : (0 : ℤ) ≤ r * (s - 1) := by nlinarith
  have hkey : ((r : ℤ) * (s - 1)) ^ 2 ≤ r * (s * p) := by
    calc ((r : ℤ) * (s - 1)) ^ 2 ≤ (∑ u ∈ U', W u) ^ 2 := pow_le_pow_left₀ hnn hSlow 2
      _ ≤ r * ∑ u ∈ U', W u ^ 2 := hCS
      _ ≤ r * (s * p) := by
        apply mul_le_mul_of_nonneg_left (hsub.trans hmom); positivity
  -- r (s-1)^2 ≤ s p, and 4 (s-1)^2 ≥ s^2, so r s ≤ 4 p
  have hk2 : (r : ℤ) * (s - 1) ^ 2 ≤ s * p := by
    have hr0 : (0 : ℤ) < r := by linarith
    have : (r : ℤ) * (r * (s - 1) ^ 2) ≤ r * (s * p) := by nlinarith
    exact le_of_mul_le_mul_left this hr0
  have hrs : (r : ℤ) * s ≤ 4 * p := by
    have h4 : (s : ℤ) ^ 2 ≤ 4 * (s - 1) ^ 2 := by nlinarith
    have : (s : ℤ) * (r * s) ≤ s * (4 * p) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hrsN : r * s ≤ 4 * p := by exact_mod_cast hrs
  calc U.card * V.card ≤ (r + 1) * (s + 1) := Nat.mul_le_mul hU hV
    _ ≤ (2 * r) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (r * s) := by ring
    _ ≤ 16 * p := by omega

end NoK1616DiophantineGraphs
