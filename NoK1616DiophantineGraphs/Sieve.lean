/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Gallagher's larger sieve and Chebyshev's bounds

Two tools of Section 5.3 of the proof.

* `larger_sieve` and `larger_sieve_div` (Lemma 5.2, P. X. Gallagher, *A larger sieve*,
  Acta Arith. 18 (1971)): let `S` be a nonempty finite set of natural numbers in `[1, T]`, `𝒫` a
  finite set of primes, and `ν(p)` the number of residue classes modulo `p` that meet `S`. Then
  `|S| · ∑_{p ∈ 𝒫} log p / ν(p) ≤ ∑_{p ∈ 𝒫} log p + (|S| - 1) log T`, and so, when
  `∑_{p ∈ 𝒫} log p / ν(p) > log T`,
  `|S| ≤ (∑_{p ∈ 𝒫} log p - log T) / (∑_{p ∈ 𝒫} log p / ν(p) - log T)`.
* `theta_lt_mul_log_four` and `half_le_theta` (Lemma 5.3): for Chebyshev's function
  `θ(x) = ∑_{p ≤ x} log p` (Mathlib's `Chebyshev.theta`), `θ(x) < x log 4` for real `x ≥ 1`, and
  `θ(x) ≥ x / 2` for real `x ≥ 10⁴`.
-/

public section

namespace NoK1616DiophantineGraphs

open Finset Real

/-! ## Lemma 5.3 -/

/-- **Lemma 5.3 of the proof, upper bound.** For every real `x ≥ 1`, Chebyshev's function
`θ(x) = ∑_{p ≤ x} log p` satisfies `θ(x) < x log 4`. -/
theorem theta_lt_mul_log_four {x : ℝ} (hx : 1 ≤ x) : Chebyshev.theta x < x * log 4 := by
  rw [Chebyshev.theta_eq_log_primorial]
  have hm : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have h1 : (primorial ⌊x⌋₊ : ℝ) < 4 ^ ⌊x⌋₊ := by
    exact_mod_cast primorial_lt_four_pow _ (by omega)
  have hpos : (0 : ℝ) < primorial ⌊x⌋₊ := by exact_mod_cast primorial_pos _
  calc log (primorial ⌊x⌋₊) < log ((4 : ℝ) ^ ⌊x⌋₊) := log_lt_log hpos h1
    _ = ⌊x⌋₊ * log 4 := by rw [Real.log_pow]
    _ ≤ x * log 4 := by
      gcongr
      exact Nat.floor_le (by linarith)

/-- Step of Lemma 5.3 of the proof: a numerical bound for `log 100`. -/
theorem log_hundred_lt : log 100 < 4.621 := by
  have h2 := Real.log_two_lt_d9
  have h1 : log ((1000 : ℝ)) < log ((1024 : ℝ)) := log_lt_log (by norm_num) (by norm_num)
  have e1 : log ((1000 : ℝ)) = 3 * log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e2 : log ((1024 : ℝ)) = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have e3 : log ((100 : ℝ)) = 2 * log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [e3]
  linarith

/-- **Lemma 5.3 of the proof, lower bound.** For every real `x ≥ 10⁴`, Chebyshev's function
`θ(x) = ∑_{p ≤ x} log p` satisfies `θ(x) ≥ x / 2`. -/
theorem half_le_theta {x : ℝ} (hx : 10 ^ 4 ≤ x) : x / 2 ≤ Chebyshev.theta x := by
  have hx1 : 1 ≤ x := by linarith
  have hθ := Chebyshev.theta_ge' hx1
  set u := √x with hu
  have hx0 : 0 ≤ x := by linarith
  have hux : u ^ 2 = x := Real.sq_sqrt hx0
  have hu100 : 100 ≤ u := by
    rw [hu, show (100 : ℝ) = √(10 ^ 4) by
      rw [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hupos : 0 < u := by linarith
  have hlogx : log x = 2 * log u := by rw [← hux, Real.log_pow]; norm_num
  have hlu : log u ≤ 3.621 + u / 100 := by
    have h1 : log (u / 100) ≤ u / 100 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hupos.ne' (by norm_num)] at h1
    linarith [log_hundred_lt]
  have hlu0 : 0 ≤ log u := Real.log_nonneg (by linarith)
  have hlx2 : log (x + 2) ≤ log 2 + 2 * log u := by
    rw [← hlogx, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hmain : (2 + 4 * u) * log u ≤ (2 + 4 * u) * (3.621 + u / 100) :=
    mul_le_mul_of_nonneg_left hlu (by linarith)
  have hθ' : (u ^ 2 - 1) * log 2 - (log 2 + 2 * log u) - 4 * u * log u ≤ Chebyshev.theta x := by
    have : 2 * √x * log x = 4 * u * log u := by rw [← hu, hlogx]; ring
    rw [hux]; linarith
  have hpoly : u ^ 2 / 2 ≤ (u ^ 2 - 2) * 0.6931471803 - (2 + 4 * u) * (3.621 + u / 100) := by
    nlinarith
  have h22 : (u ^ 2 - 2) * 0.6931471803 ≤ (u ^ 2 - 2) * log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by nlinarith)
  have hx2 : x / 2 = u ^ 2 / 2 := by rw [hux]
  rw [hx2]
  linarith

/-! ## Lemma 5.2 -/

/-- Step of Lemma 5.2 of the proof: the Cauchy–Schwarz inequality over the residue classes modulo
`p` that meet `S`. -/
theorem sq_card_le_residues_mul_pairs (S : Finset ℕ) (p : ℕ) :
    S.card ^ 2 ≤ (S.image (fun s : ℕ => (s : ZMod p))).card *
      ((S ×ˢ S).filter (fun q => (q.1 : ZMod p) = q.2)).card := by
  set f : ℕ → ZMod p := fun s => (s : ZMod p)
  set R := S.image f
  have h1 : S.card = ∑ h ∈ R, (S.filter (fun s => f s = h)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f hx)
  have h2 : ((S ×ˢ S).filter (fun q => f q.1 = f q.2)).card =
      ∑ h ∈ R, (S.filter (fun s => f s = h)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun q => f q.1) (t := R)
      (fun q hq => mem_image_of_mem f (mem_product.mp (mem_filter.mp hq).1).1)]
    refine sum_congr rfl (fun h _ => ?_)
    rw [sq, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h3.symm⟩, h4⟩
  have hcs := sq_sum_le_card_mul_sum_sq (s := R) (f := fun h => (S.filter (fun s => f s = h)).card)
  calc S.card ^ 2 = (∑ h ∈ R, (S.filter (fun s => f s = h)).card) ^ 2 := by rw [← h1]
    _ ≤ R.card * ∑ h ∈ R, (S.filter (fun s => f s = h)).card ^ 2 := hcs
    _ = R.card * ((S ×ˢ S).filter (fun q => (q.1 : ZMod p) = q.2)).card := by rw [h2]

/-- Step of Lemma 5.2 of the proof: the pairs `(s, s')` with `s ≡ s' (mod p)` are the diagonal and
the off-diagonal pairs with `p ∣ s - s'`. -/
theorem card_pairs_eq (S : Finset ℕ) (p : ℕ) :
    ((S ×ˢ S).filter (fun q => (q.1 : ZMod p) = q.2)).card =
      S.card + (S.offDiag.filter (fun q => (q.1 : ZMod p) = q.2)).card := by
  rw [← diag_union_offDiag, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_diag_offDiag S))]
  congr 1
  rw [filter_true_of_mem (fun q hq => by rw [(mem_diag.mp hq).2]), diag_card]

/-- Step of Lemma 5.2 of the proof: for `s ≠ s'` in `[1, T]`, the primes of `𝒫` dividing `s - s'`
have product at most `|s - s'| < T`. -/
theorem sum_log_primes_dvd_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T s s' : ℕ)
    (hs : 1 ≤ s ∧ s ≤ T) (hs' : 1 ≤ s' ∧ s' ≤ T) (hne : s ≠ s') :
    ∑ p ∈ P.filter (fun p => (s : ZMod p) = s'), log p ≤ log T := by
  set d := ((s' : ℤ) - s).natAbs
  have hd0 : d ≠ 0 := by
    simp only [d, ne_eq, Int.natAbs_eq_zero, sub_eq_zero]; exact_mod_cast (Ne.symm hne)
  have hdT : d ≤ T := by simp only [d]; omega
  have hdvd : ∏ p ∈ P.filter (fun p => (s : ZMod p) = s'), p ∣ d := by
    refine prod_primes_dvd d (fun p hp => (hP p (mem_filter.mp hp).1).prime) (fun p hp => ?_)
    have h := (mem_filter.mp hp).2
    have : ((s : ℤ) : ZMod p) = ((s' : ℤ) : ZMod p) := by exact_mod_cast h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    exact Int.natCast_dvd.mp this
  have hle : ∏ p ∈ P.filter (fun p => (s : ZMod p) = s'), p ≤ T :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd).trans hdT
  have hpos : ∀ p ∈ P.filter (fun p => (s : ZMod p) = s'), (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (hP p (mem_filter.mp hp).1).ne_zero
  rw [← Real.log_prod hpos]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P.filter (fun p => (s : ZMod p) = s'), (p : ℝ) :=
    prod_pos (fun p hp => by exact_mod_cast (hP p (mem_filter.mp hp).1).pos)
  apply Real.log_le_log hprod_pos
  have := (Nat.cast_le (α := ℝ)).mpr hle
  simpa [Nat.cast_prod] using this

/-- **Lemma 5.2 of the proof (P. X. Gallagher, *A larger sieve*, Acta Arith. 18 (1971)).** Let
`S` be a nonempty finite set of natural numbers, each in `[1, T]`, and `𝒫` a finite set of primes.
For `p ∈ 𝒫` let `ν(p)` be the number of residue classes modulo `p` that meet `S`. Then
`|S| · ∑_{p ∈ 𝒫} log p / ν(p) ≤ ∑_{p ∈ 𝒫} log p + (|S| - 1) log T`. -/
theorem larger_sieve (S : Finset ℕ) (hS : S.Nonempty) (T : ℕ) (hST : ∀ s ∈ S, 1 ≤ s ∧ s ≤ T)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (S.card : ℝ) * ∑ p ∈ P, log p / (S.image (fun s : ℕ => (s : ZMod p))).card ≤
      ∑ p ∈ P, log p + ((S.card : ℝ) - 1) * log T := by
  set ν : ℕ → ℕ := fun p => (S.image (fun s : ℕ => (s : ZMod p))).card
  have hν : ∀ p, 0 < ν p := fun p => card_pos.mpr (hS.image _)
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  set F : ℕ → Finset (ℕ × ℕ) := fun p => S.offDiag.filter (fun q => (q.1 : ZMod p) = q.2)
  -- per prime: |S|² / ν(p) ≤ |S| + |F p|
  have hper : ∀ p ∈ P, log p * ((S.card : ℝ) ^ 2 / ν p) ≤ log p * (S.card + (F p).card) := by
    intro p hp
    have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
    apply mul_le_mul_of_nonneg_left _ hlog
    have h := sq_card_le_residues_mul_pairs S p
    rw [card_pairs_eq] at h
    have hνr : (0 : ℝ) < ν p := by exact_mod_cast hν p
    rw [div_le_iff₀ hνr]
    have : ((S.card ^ 2 : ℕ) : ℝ) ≤ ((ν p * (S.card + (F p).card) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    linarith
  -- the off-diagonal terms
  have hoff : ∑ p ∈ P, log p * ((F p).card : ℝ) ≤ ((S.card : ℝ) ^ 2 - S.card) * log T := by
    have e : ∀ p, ((F p).card : ℝ) = ∑ q ∈ S.offDiag, if (q.1 : ZMod p) = q.2 then 1 else 0 := by
      intro p; simp only [F]; rw [card_filter]; push_cast; rfl
    simp_rw [e, mul_sum]
    rw [sum_comm]
    have hq : ∀ q ∈ S.offDiag,
        ∑ p ∈ P, log p * (if (q.1 : ZMod p) = q.2 then (1 : ℝ) else 0) ≤ log T := by
      intro q hq
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hq
      have := sum_log_primes_dvd_le P hP T q.1 q.2 (hST _ h1) (hST _ h2) h3
      rw [sum_filter] at this
      simpa [mul_ite] using this
    calc ∑ q ∈ S.offDiag, ∑ p ∈ P, log p * (if (q.1 : ZMod p) = q.2 then (1 : ℝ) else 0)
        ≤ ∑ q ∈ S.offDiag, log (T : ℝ) := sum_le_sum hq
      _ = ((S.card : ℝ) ^ 2 - S.card) * log T := by
        rw [sum_const, offDiag_card, nsmul_eq_mul]
        congr 1
        have : S.card ≤ S.card * S.card := Nat.le_mul_self _
        push_cast [Nat.cast_sub this]
        ring
  have hsum := sum_le_sum hper
  have hrw : ∑ p ∈ P, log p * ((S.card : ℝ) ^ 2 / ν p) =
      (S.card : ℝ) * ((S.card : ℝ) * ∑ p ∈ P, log p / ν p) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl (fun p _ => ?_); ring
  have hrw2 : ∑ p ∈ P, log p * ((S.card : ℝ) + (F p).card) =
      (S.card : ℝ) * ∑ p ∈ P, log p + ∑ p ∈ P, log p * ((F p).card : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl (fun p _ => ?_); ring
  rw [hrw, hrw2] at hsum
  have key : (S.card : ℝ) * ((S.card : ℝ) * ∑ p ∈ P, log p / ν p) ≤
      (S.card : ℝ) * (∑ p ∈ P, log p + ((S.card : ℝ) - 1) * log T) := by
    nlinarith
  exact le_of_mul_le_mul_left key hS0

/-- **Lemma 5.2 of the proof, quotient form.** Let `S` be a nonempty finite set of natural numbers,
each in `[1, T]`, `𝒫` a finite set of primes, and `ν(p)` the number of residue classes modulo `p`
that meet `S`. If `∑_{p ∈ 𝒫} log p / ν(p) > log T`, then
`|S| ≤ (∑_{p ∈ 𝒫} log p - log T) / (∑_{p ∈ 𝒫} log p / ν(p) - log T)`. -/
theorem larger_sieve_div (S : Finset ℕ) (hS : S.Nonempty) (T : ℕ)
    (hST : ∀ s ∈ S, 1 ≤ s ∧ s ≤ T) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hgt : log T < ∑ p ∈ P, log p / (S.image (fun s : ℕ => (s : ZMod p))).card) :
    (S.card : ℝ) ≤ (∑ p ∈ P, log p - log T) /
      (∑ p ∈ P, log p / (S.image (fun s : ℕ => (s : ZMod p))).card - log T) := by
  have h := larger_sieve S hS T hST P hP
  rw [le_div_iff₀ (by linarith)]
  linarith

end NoK1616DiophantineGraphs
