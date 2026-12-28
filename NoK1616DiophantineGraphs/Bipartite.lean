/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Defs
public import NoK1616DiophantineGraphs.Residues
public import NoK1616DiophantineGraphs.Sieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Bipartite sets with all products plus `n` square

Proposition 5.4 and Theorem 2(ii) of the proof.

* `bounded_bipartite_bound` (Proposition 5.4): let `n` be a nonzero integer, `T = (10 |n|)⁶`,
  `L = log (2 + |n|)`, and `A'`, `B'` nonempty finite sets of natural numbers in `[1, T]` such
  that `a'b' + n` is a square for all `a' ∈ A'`, `b' ∈ B'`. Then
  `min {|A'|, |B'|} ≤ 102400 L / 3`. The proof sieves with the primes `p ≤ 102400 L²` that do
  not divide `2n`: Lemma 5.1 (`residue_product_bound`) bounds the residue counts, Chebyshev's
  bounds (`half_le_theta`, `theta_lt_mul_log_four`) control the primes, and Gallagher's larger
  sieve (`larger_sieve_div`) bounds one of the two sets.
* `bipartite_square_bound_of` (Theorem 2(ii)): for a nonzero integer `n`, assuming the bound
  `19` of Theorem 1(a) for `n`, nonempty finite sets `A`, `B` of positive integers, not
  necessarily disjoint, with `ab + n` a square for all `a ∈ A`, `b ∈ B`, satisfy
  `min {|A|, |B|} ≤ 34153 log (2 + |n|)`.
-/

public section

namespace NoK1616DiophantineGraphs

open Finset Real

/-! ## Proposition 5.4 -/

/-- Inequalities (5.3) of Proposition 5.4 of the proof, with `L > 1`. -/
theorem log_bounds (n : ℤ) (hn : n ≠ 0) :
    1 < log (2 + |(n : ℝ)|) ∧
      6 * log (2 + |(n : ℝ)|) ≤ log (((10 * n.natAbs) ^ 6 : ℕ) : ℝ) ∧
      log (((10 * n.natAbs) ^ 6 : ℕ) : ℝ) ≤ 19 * log (2 + |(n : ℝ)|) := by
  have hm : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hm1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← hm]; exact_mod_cast Int.natAbs_pos.mpr hn
  set m := |(n : ℝ)|
  have hT : (((10 * n.natAbs) ^ 6 : ℕ) : ℝ) = (10 * m) ^ 6 := by push_cast; rw [hm]
  rw [hT]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have := Real.log_le_log (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : 2 + m ≤ 10 * m) 6)
    rw [Real.log_pow, Real.log_pow] at this
    rw [Real.log_pow]
    push_cast at this ⊢
    linarith
  · suffices h : (10 * m) ^ 6 ≤ (2 + m) ^ 19 by
      have := Real.log_le_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at this
      rw [Real.log_pow]
      push_cast at this ⊢
      linarith
    have h1 : (10 * m) ^ 6 ≤ 3 ^ 13 * m ^ 6 := by
      rw [mul_pow]; gcongr; norm_num
    have h2 : (3 : ℝ) ^ 13 * m ^ 6 ≤ (2 + m) ^ 13 * (2 + m) ^ 6 := by
      gcongr <;> linarith
    calc (10 * m) ^ 6 ≤ _ := h1
      _ ≤ _ := h2
      _ = (2 + m) ^ 19 := by ring

/-- Step of Proposition 5.4 of the proof: the bound for `1/r_p + 1/s_p` from Lemma 5.1. -/
theorem inv_add_inv_ge (r s p : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : 0 < p) (h : r * s ≤ 16 * p) :
    1 / (2 * √(p : ℝ)) ≤ 1 / (r : ℝ) + 1 / s := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : (r : ℝ) * s ≤ 16 * p := by exact_mod_cast h
  have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp'.le
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp'
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  have e1 : (1 / (2 * √(p : ℝ))) ^ 2 = 1 / (4 * p) := by
    rw [div_pow, mul_pow, hsq]; norm_num
  rw [e1]
  have e2 : 4 / ((r : ℝ) * s) ≤ (1 / (r : ℝ) + 1 / s) ^ 2 := by
    have : (1 / (r : ℝ) + 1 / s) ^ 2 - 4 / ((r : ℝ) * s) = (1 / (r : ℝ) - 1 / s) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (1 / (r : ℝ) - 1 / s)]
  have e3 : 1 / (4 * (p : ℝ)) ≤ 4 / ((r : ℝ) * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-- Step of Proposition 5.4 of the proof: `∑_{p ≤ Q} log p / √p ≥ θ(Q) / √Q ≥ √Q / 2`. -/
theorem sum_log_div_sqrt_ge {Q : ℝ} (hQ : 10 ^ 4 ≤ Q) :
    √Q / 2 ≤ ∑ p ∈ (Ioc 0 ⌊Q⌋₊).filter Nat.Prime, log (p : ℝ) / √(p : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hsQ : 0 < √Q := Real.sqrt_pos.mpr hQ0
  have hθ := half_le_theta hQ
  have hθdef : Chebyshev.theta Q = ∑ p ∈ (Ioc 0 ⌊Q⌋₊).filter Nat.Prime, log (p : ℝ) := rfl
  have hle : Chebyshev.theta Q / √Q ≤
      ∑ p ∈ (Ioc 0 ⌊Q⌋₊).filter Nat.Prime, log (p : ℝ) / √(p : ℝ) := by
    rw [hθdef, sum_div]
    refine sum_le_sum (fun p hp => ?_)
    obtain ⟨hp1, hpp⟩ := mem_filter.mp hp
    have hpQ : (p : ℝ) ≤ Q := (Nat.cast_le.mpr (mem_Ioc.mp hp1).2).trans (Nat.floor_le hQ0.le)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    exact div_le_div_of_nonneg_left hlog (Real.sqrt_pos.mpr hp0) (Real.sqrt_le_sqrt hpQ)
  have h2 : √Q / 2 = (Q / 2) / √Q := by
    field_simp
    rw [Real.sq_sqrt hQ0.le]
  rw [h2]
  exact (div_le_div_of_nonneg_right hθ hsQ.le).trans hle

/-- Step of Proposition 5.4 of the proof: the primes up to `Q` that divide `2n`, bounded through
`∑ log p ≤ log (2 |n|) ≤ 2L` instead of by their number. -/
theorem sum_log_primes_dvd_two_n (n : ℤ) (hn : n ≠ 0) (N : ℕ) :
    ∑ p ∈ ((Ioc 0 N).filter Nat.Prime).filter (fun p : ℕ => (p : ℤ) ∣ 2 * n),
        log (p : ℝ) / √(p : ℝ) ≤ 2 * log (2 + |(n : ℝ)|) := by
  set F := ((Ioc 0 N).filter Nat.Prime).filter (fun p : ℕ => (p : ℤ) ∣ 2 * n)
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have h1 : ∑ p ∈ F, log (p : ℝ) / √(p : ℝ) ≤ ∑ p ∈ F, log (p : ℝ) := by
    refine sum_le_sum (fun p hp => ?_)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hFp p hp).one_lt.le
    have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg hp1
    have hs : 1 ≤ √(p : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
    exact div_le_self hlog hs
  have hd0 : (2 * n).natAbs ≠ 0 := by simp [hn]
  have hdvd : ∏ p ∈ F, p ∣ (2 * n).natAbs :=
    prod_primes_dvd _ (fun p hp => (hFp p hp).prime)
      (fun p hp => Int.natCast_dvd.mp (mem_filter.mp hp).2)
  have hle : ∏ p ∈ F, p ≤ (2 * n).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  have hpos : ∀ p ∈ F, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast (hFp p hp).ne_zero
  have h2 : ∑ p ∈ F, log (p : ℝ) ≤ log ((2 * n).natAbs : ℝ) := by
    rw [← Real.log_prod hpos]
    apply Real.log_le_log (prod_pos (fun p hp => by exact_mod_cast (hFp p hp).pos))
    have := (Nat.cast_le (α := ℝ)).mpr hle
    simpa [Nat.cast_prod] using this
  have hm : ((2 * n).natAbs : ℝ) = 2 * |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [abs_mul]; norm_num
  have hm1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hn
  have h3 : log ((2 * n).natAbs : ℝ) ≤ 2 * log (2 + |(n : ℝ)|) := by
    rw [hm]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * |(n : ℝ)| ≤ (2 + |(n : ℝ)|) ^ 2)
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  linarith

/-- Step of Proposition 5.4 of the proof: Lemma 5.2 applied to one of the two sets, without dividing
by `log T`. -/
theorem sieve_side (n : ℤ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S.Nonempty)
    (hST : ∀ s ∈ S, 1 ≤ s ∧ s ≤ (10 * n.natAbs) ^ 6)
    (P : Finset ℕ) (hPsub : P ⊆ (Ioc 0 ⌊102400 * log (2 + |(n : ℝ)|) ^ 2⌋₊).filter Nat.Prime)
    (h2 : 2 * log (((10 * n.natAbs) ^ 6 : ℕ) : ℝ) ≤
      ∑ p ∈ P, log (p : ℝ) / (S.image (fun s : ℕ => (s : ZMod p))).card) :
    (S.card : ℝ) ≤ 102400 * log (2 + |(n : ℝ)|) / 3 := by
  obtain ⟨hL1, hL6, -⟩ := log_bounds n hn
  set L := log (2 + |(n : ℝ)|)
  set T : ℕ := (10 * n.natAbs) ^ 6
  set Q : ℝ := 102400 * L ^ 2
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp (hPsub hp)).2
  have hlogT : 0 < log (T : ℝ) := by linarith
  have hsieve := larger_sieve_div S hS T hST P hP (by linarith)
  set σ := ∑ p ∈ P, log (p : ℝ) / (S.image (fun s : ℕ => (s : ZMod p))).card
  have hΘ : ∑ p ∈ P, log (p : ℝ) ≤ Chebyshev.theta Q := by
    show _ ≤ ∑ p ∈ (Ioc 0 ⌊Q⌋₊).filter Nat.Prime, log (p : ℝ)
    exact sum_le_sum_of_subset_of_nonneg hPsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
  have hQ1 : 1 ≤ Q := by nlinarith
  have hθQ := theta_lt_mul_log_four hQ1
  have hσ : log (T : ℝ) ≤ σ - log T := by linarith
  have hcard : (S.card : ℝ) * log T ≤ ∑ p ∈ P, log (p : ℝ) - log T := by
    rw [le_div_iff₀ (by linarith)] at hsieve
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hlog4 : log (4 : ℝ) < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hlog4' : 0 < log (4 : ℝ) := Real.log_pos (by norm_num)
  have key : (S.card : ℝ) * (6 * L) < 102400 * L ^ 2 * 2 := by
    calc (S.card : ℝ) * (6 * L) ≤ (S.card : ℝ) * log T :=
          mul_le_mul_of_nonneg_left hL6 (Nat.cast_nonneg _)
      _ < Q * log 4 := by linarith
      _ ≤ 102400 * L ^ 2 * 2 := by
          apply mul_le_mul_of_nonneg_left hlog4.le; positivity
  have hL0 : 0 < L := by linarith
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- **Proposition 5.4 of the proof.** Let `n` be a nonzero integer, `T = (10 |n|)⁶`,
`L = log (2 + |n|)` (natural logarithm), and `A'`, `B'` nonempty finite sets of natural numbers,
each element in `[1, T]`, such that `a'b' + n` is the square of an integer for every `a' ∈ A'`
and `b' ∈ B'`. Then `min {|A'|, |B'|} ≤ 102400 L / 3`. -/
theorem bounded_bipartite_bound (n : ℤ) (hn : n ≠ 0) (A' B' : Finset ℕ) (hA : A'.Nonempty)
    (hB : B'.Nonempty) (hAT : ∀ a ∈ A', 1 ≤ a ∧ a ≤ (10 * n.natAbs) ^ 6)
    (hBT : ∀ b ∈ B', 1 ≤ b ∧ b ≤ (10 * n.natAbs) ^ 6)
    (hsq : ∀ a ∈ A', ∀ b ∈ B', IsSquare ((a : ℤ) * b + n)) :
    (min A'.card B'.card : ℝ) ≤ 102400 * log (2 + |(n : ℝ)|) / 3 := by
  obtain ⟨hL1, hL6, hL19⟩ := log_bounds n hn
  set L := log (2 + |(n : ℝ)|)
  set T : ℕ := (10 * n.natAbs) ^ 6
  set Q : ℝ := 102400 * L ^ 2
  set Pall := (Ioc 0 ⌊Q⌋₊).filter Nat.Prime
  set P := Pall.filter (fun p : ℕ => ¬ (p : ℤ) ∣ 2 * n)
  set r : ℕ → ℕ := fun p => (A'.image (fun s : ℕ => (s : ZMod p))).card
  set s : ℕ → ℕ := fun p => (B'.image (fun s : ℕ => (s : ZMod p))).card
  have hPall : ∀ p ∈ Pall, p.Prime := fun p hp => (mem_filter.mp hp).2
  -- Lemma 5.1 at each prime of `P`
  have hrs : ∀ p ∈ P, r p * s p ≤ 16 * p := by
    intro p hp
    obtain ⟨hp1, hnd⟩ := mem_filter.mp hp
    have hpp := hPall p hp1
    have : Fact p.Prime := ⟨hpp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hnd ⟨n, by push_cast; ring⟩
    have hn0 : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => hnd (dvd_mul_of_dvd_right h 2)
    apply residue_product_bound p hp2 (n : ZMod p) hn0
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have := (hsq a ha b hb).map (Int.castRingHom (ZMod p))
    simpa using this
  -- the lower bound for the combined sum
  have hQ : 10 ^ 4 ≤ Q := by nlinarith
  have hsqrtQ : √Q = 320 * L := by
    rw [show Q = (320 * L) ^ 2 by simp only [Q]; ring]
    exact Real.sqrt_sq (by linarith)
  have hall := sum_log_div_sqrt_ge hQ
  have hdiv := sum_log_primes_dvd_two_n n hn ⌊Q⌋₊
  have hsplit := sum_filter_add_sum_filter_not Pall (fun p : ℕ => (p : ℤ) ∣ 2 * n)
    (fun p => log (p : ℝ) / √(p : ℝ))
  have hpoint : ∀ p ∈ P, log (p : ℝ) / √(p : ℝ) / 2 ≤
      log (p : ℝ) / r p + log (p : ℝ) / s p := by
    intro p hp
    have hpp := hPall p (mem_filter.mp hp).1
    have hr1 : 1 ≤ r p := card_pos.mpr (hA.image _)
    have hs1 : 1 ≤ s p := card_pos.mpr (hB.image _)
    have h := inv_add_inv_ge (r p) (s p) p hr1 hs1 hpp.pos (hrs p hp)
    have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have := mul_le_mul_of_nonneg_left h hlog
    calc log (p : ℝ) / √(p : ℝ) / 2 = log (p : ℝ) * (1 / (2 * √(p : ℝ))) := by ring
      _ ≤ log (p : ℝ) * (1 / (r p : ℝ) + 1 / s p) := this
      _ = _ := by ring
  have htot : 4 * log (T : ℝ) ≤
      ∑ p ∈ P, log (p : ℝ) / r p + ∑ p ∈ P, log (p : ℝ) / s p := by
    rw [← sum_add_distrib]
    have h1 := sum_le_sum hpoint
    rw [← sum_div] at h1
    have : ∑ p ∈ P, log (p : ℝ) / √(p : ℝ) ≥ 320 * L / 2 - 2 * L := by
      rw [← hsqrtQ]; linarith
    linarith
  have hPsub : P ⊆ Pall := filter_subset _ _
  rcases le_or_gt (2 * log (T : ℝ)) (∑ p ∈ P, log (p : ℝ) / r p) with h | h
  · have := sieve_side n hn A' hA hAT P hPsub h
    exact (min_le_left _ _).trans this
  · have h' : 2 * log (T : ℝ) ≤ ∑ p ∈ P, log (p : ℝ) / s p := by linarith
    have := sieve_side n hn B' hB hBT P hPsub h'
    exact (min_le_right _ _).trans this

/-! ## Theorem 2(ii) -/

/-- Step of the proof of Theorem 2(ii): the three smallest elements `u₁ < u₂ < u₃` of a finite set
with at least three elements. -/
theorem exists_three_smallest (S : Finset ℕ) (h : 3 ≤ S.card) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ u₃ ∈ S, u₁ < u₂ ∧ u₂ < u₃ ∧ ∀ s ∈ S, s < u₃ → s = u₁ ∨ s = u₂ := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  set u₁ := S.min' hS
  have hc1 : 2 ≤ (S.erase u₁).card := by rw [card_erase_of_mem (min'_mem S hS)]; omega
  have hS1 : (S.erase u₁).Nonempty := card_pos.mp (by omega)
  set u₂ := (S.erase u₁).min' hS1
  have hc2 : 1 ≤ ((S.erase u₁).erase u₂).card := by
    rw [card_erase_of_mem (min'_mem _ hS1)]; omega
  have hS2 : ((S.erase u₁).erase u₂).Nonempty := card_pos.mp (by omega)
  set u₃ := ((S.erase u₁).erase u₂).min' hS2
  have hu₂ := mem_erase.mp (min'_mem _ hS1)
  have hu₃ := mem_erase.mp (min'_mem _ hS2)
  have hu₃' := mem_erase.mp hu₃.2
  refine ⟨u₁, min'_mem S hS, u₂, hu₂.2, u₃, hu₃'.2, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (min'_le S _ hu₂.2) (Ne.symm hu₂.1)
  · exact lt_of_le_of_ne (min'_le _ _ hu₃.2) (Ne.symm hu₃.1)
  · intro t ht htl
    by_contra hne
    push Not at hne
    have : t ∈ (S.erase u₁).erase u₂ := mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, ht⟩⟩
    exact absurd (min'_le _ _ this) (not_le.mpr htl)

/-- Step of the proof of Theorem 2(ii): counting the elements above the third smallest one. -/
theorem card_filter_gt_third (S : Finset ℕ) (u₁ u₂ u₃ : ℕ)
    (hsm : ∀ s ∈ S, s < u₃ → s = u₁ ∨ s = u₂) :
    S.card - 3 ≤ (S.filter (fun s => u₃ < s)).card := by
  have hsub : S.filter (fun s => ¬ u₃ < s) ⊆ {u₁, u₂, u₃} := by
    intro t ht
    obtain ⟨ht, hle⟩ := mem_filter.mp ht
    rcases lt_or_eq_of_le (not_lt.mp hle) with hl | he
    · rcases hsm t ht hl with h | h <;> simp [h]
    · simp [he]
  have h1 := card_le_card hsub
  have h2 : ({u₁, u₂, u₃} : Finset ℕ).card ≤ 3 := card_le_three
  have h3 := card_filter_add_card_filter_not (s := S) (fun s => u₃ < s)
  omega

/-- Step of the proof of Theorem 2(ii): counting the elements from the third smallest one on. -/
theorem card_filter_ge_third (S : Finset ℕ) (u₁ u₂ u₃ : ℕ)
    (hsm : ∀ s ∈ S, s < u₃ → s = u₁ ∨ s = u₂) :
    S.card - 2 ≤ (S.filter (fun s => u₃ ≤ s)).card := by
  have hsub : S.filter (fun s => ¬ u₃ ≤ s) ⊆ {u₁, u₂} := by
    intro t ht
    obtain ⟨ht, hle⟩ := mem_filter.mp ht
    rcases hsm t ht (not_le.mp hle) with h | h <;> simp [h]
  have h1 := card_le_card hsub
  have h2 : ({u₁, u₂} : Finset ℕ).card ≤ 2 := card_le_two
  have h3 := card_filter_add_card_filter_not (s := S) (fun s => u₃ ≤ s)
  omega

/-- Step of the proof of Theorem 2(ii): a finite set inside a set with at most `k` elements has at
most `k` elements. -/
theorem finset_card_le_of_subset_set {X : Set ℕ} {k : ℕ} (hX : X.Finite ∧ X.ncard ≤ k)
    (F : Finset ℕ) (hF : ∀ x ∈ F, x ∈ X) : F.card ≤ k := by
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun x hx => hF x hx) hX.1).trans hX.2

/-- The proof of Theorem 2(ii) when the third smallest element of `A` is at most the third smallest
element of `B` and both sets have at least `23` elements. -/
theorem bipartite_core (n : ℤ) (hn : n ≠ 0)
    (h1a : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
        {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 19)
    (A B : Finset ℕ) (hApos : ∀ x ∈ A, 0 < x) (hBpos : ∀ y ∈ B, 0 < y)
    (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)) (hAc : 23 ≤ A.card)
    (hBc : 23 ≤ B.card) (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃)
    (hbsm : ∀ s ∈ B, s < b₃ → s = b₁ ∨ s = b₂) (hab : a₃ ≤ b₃) :
    (min A.card B.card : ℝ) ≤ 34153 * log (2 + |(n : ℝ)|) := by
  set T : ℕ := (10 * n.natAbs) ^ 6
  have hBN : ∀ y ∈ B, y ∈ commonNbrs n a₁ a₂ a₃ := fun y hy =>
    ⟨hBpos y hy, hsq a₁ ha₁ y hy, hsq a₂ ha₂ y hy, hsq a₃ ha₃ y hy⟩
  have hAN : ∀ x ∈ A, x ∈ commonNbrs n b₁ b₂ b₃ := fun x hx => by
    refine ⟨hApos x hx, ?_, ?_, ?_⟩ <;> rw [mul_comm]
    exacts [hsq x hx b₁ hb₁, hsq x hx b₂ hb₂, hsq x hx b₃ hb₃]
  have hXa := h1a a₁ a₂ a₃ (hApos a₁ ha₁) ha₁₂ ha₂₃
  have hXb := h1a b₁ b₂ b₃ (hBpos b₁ hb₁) hb₁₂ hb₂₃
  -- `a₃ ≤ T`
  have ha₃T : a₃ ≤ T := by
    by_contra hlt
    push Not at hlt
    have h1 := card_filter_gt_third B b₁ b₂ b₃ hbsm
    have h2 := finset_card_le_of_subset_set hXa (B.filter (fun s => b₃ < s)) (fun x hx => by
      obtain ⟨hx, hlt'⟩ := mem_filter.mp hx
      exact ⟨hBN x hx, by rw [max_eq_left hlt.le]; omega⟩)
    omega
  have hmaxa : max a₃ T = T := max_eq_right ha₃T
  -- at most `19` elements of `B` exceed `T`
  have hBbig : (B.filter (fun s => T < s)).card ≤ 19 :=
    finset_card_le_of_subset_set hXa _ (fun x hx => by
      obtain ⟨hx, hlt'⟩ := mem_filter.mp hx
      exact ⟨hBN x hx, by rw [hmaxa]; exact hlt'⟩)
  -- `b₃ ≤ T`
  have hb₃T : b₃ ≤ T := by
    by_contra hlt
    push Not at hlt
    have h1 := card_filter_ge_third B b₁ b₂ b₃ hbsm
    have h2 : (B.filter (fun s => b₃ ≤ s)).card ≤ (B.filter (fun s => T < s)).card :=
      card_le_card (fun x hx => by
        obtain ⟨hx, hle⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, by omega⟩)
    omega
  have hmaxb : max b₃ T = T := max_eq_right hb₃T
  have hAbig : (A.filter (fun s => T < s)).card ≤ 19 :=
    finset_card_le_of_subset_set hXb _ (fun x hx => by
      obtain ⟨hx, hlt'⟩ := mem_filter.mp hx
      exact ⟨hAN x hx, by rw [hmaxb]; exact hlt'⟩)
  -- the parts in `[1, T]`
  have hA'c := card_filter_add_card_filter_not (s := A) (fun s => T < s)
  have hB'c := card_filter_add_card_filter_not (s := B) (fun s => T < s)
  set A' := A.filter (fun s => ¬ T < s)
  set B' := B.filter (fun s => ¬ T < s)
  have hA'ne : A'.Nonempty := card_pos.mp (by omega)
  have hB'ne : B'.Nonempty := card_pos.mp (by omega)
  have hA'T : ∀ a ∈ A', 1 ≤ a ∧ a ≤ T := fun a ha => by
    obtain ⟨ha, hle⟩ := mem_filter.mp ha
    exact ⟨hApos a ha, by omega⟩
  have hB'T : ∀ b ∈ B', 1 ≤ b ∧ b ≤ T := fun b hb => by
    obtain ⟨hb, hle⟩ := mem_filter.mp hb
    exact ⟨hBpos b hb, by omega⟩
  have hP := bounded_bipartite_bound n hn A' B' hA'ne hB'ne hA'T hB'T
    (fun a ha b hb => hsq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  obtain ⟨hL1, -, -⟩ := log_bounds n hn
  have hmin : (min A.card B.card : ℝ) ≤ (min A'.card B'.card : ℝ) + 19 := by
    have : min A.card B.card ≤ min A'.card B'.card + 19 := by omega
    exact_mod_cast this
  linarith

/-- **Theorem 2(ii), from Theorem 1(a).** Let `n` be a nonzero integer, and assume the bound `19`
of Theorem 1(a) for this `n`: for all natural numbers `0 < a < b < c`, the elements of
`𝒩_n(a, b, c)` larger than `max {c, (10 |n|)⁶}` form a finite set with at most `19` elements.
Let `A`, `B` be nonempty finite sets of positive integers, not necessarily disjoint, such that
`xy + n` is the square of an integer for every `x ∈ A` and `y ∈ B`. Then
`min {|A|, |B|} ≤ 34153 log (2 + |n|)`, with the natural logarithm. -/
theorem bipartite_square_bound_of (n : ℤ) (hn : n ≠ 0)
    (h1a : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
        {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 19)
    (A B : Finset ℕ) (hA : A.Nonempty) (hB' : B.Nonempty) (hApos : ∀ x ∈ A, 0 < x)
    (hBpos : ∀ y ∈ B, 0 < y) (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)) :
    (min A.card B.card : ℝ) ≤ 34153 * Real.log (2 + |(n : ℝ)|) := by
  obtain ⟨hL1, -, -⟩ := log_bounds n hn
  by_cases hsmall : min A.card B.card ≤ 22
  · have : (min A.card B.card : ℝ) ≤ 22 := by exact_mod_cast hsmall
    linarith
  push Not at hsmall
  have hAc : 23 ≤ A.card := by omega
  have hBc : 23 ≤ B.card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ha₁₂, ha₂₃, hasm⟩ := exists_three_smallest A (by omega)
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hb₁₂, hb₂₃, hbsm⟩ := exists_three_smallest B (by omega)
  rcases le_total a₃ b₃ with hab | hba
  · exact bipartite_core n hn h1a A B hApos hBpos hsq hAc hBc a₁ a₂ a₃ b₁ b₂ b₃ ha₁ ha₂ ha₃
      ha₁₂ ha₂₃ hb₁ hb₂ hb₃ hb₁₂ hb₂₃ hbsm hab
  · have hsq' : ∀ y ∈ B, ∀ x ∈ A, IsSquare ((y : ℤ) * x + n) := fun y hy x hx => by
      rw [mul_comm]; exact hsq x hx y hy
    have := bipartite_core n hn h1a B A hBpos hApos hsq' hBc hAc b₁ b₂ b₃ a₁ a₂ a₃ hb₁ hb₂ hb₃
      hb₁₂ hb₂₃ ha₁ ha₂ ha₃ ha₁₂ ha₂₃ hasm hba
    rwa [min_comm] at this

end NoK1616DiophantineGraphs
