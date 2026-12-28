/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Main
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Positivity

/-!
# Witnesses and tests

Every hypothesis of a compared theorem, other than the cited `BennettTheorem32`, is met by an
explicit example. Each of the six definitions in `Challenge.lean` has a test that holds and a test
that fails; for `BennettTheorem32` these are consequences of assuming it. The running example is
the triple `1, 3, 8` with its common neighbour `120` at `n = 1`.
-/

public section

namespace NoK1616DiophantineGraphs

open scoped SimpleGraph

/-! ## The graphs `G_n` -/

/-- Adjacency in `G_n`, unfolded. -/
theorem shiftGraph_adj_iff (n : ℤ) (u v : ℕ+) :
    (shiftGraph n).Adj u v ↔ u ≠ v ∧ IsSquare ((u : ℤ) * (v : ℤ) + n) :=
  Iff.rfl

/-- `1 · 3 + 1 = 2²`, so `1` and `3` are adjacent in `G_1`. -/
theorem shiftGraph_one_adj_one_three : (shiftGraph 1).Adj 1 3 := by
  rw [shiftGraph_adj_iff]
  exact ⟨by decide, by norm_num⟩

/-- `1 · 2 + 1 = 3` is not a square, so `1` and `2` are not adjacent in `G_1`. -/
theorem not_shiftGraph_one_adj_one_two : ¬ (shiftGraph 1).Adj 1 2 := by
  rw [shiftGraph_adj_iff]
  norm_num

/-- `1 · 1 + 3 = 2²`, but `G_3` has no loops. -/
theorem not_shiftGraph_three_adj_self : ¬ (shiftGraph 3).Adj 1 1 := by
  rw [shiftGraph_adj_iff]
  exact fun h => h.1 rfl

/-- `1 · 2 - 1 = 1²`, so `1` and `2` are adjacent in `G_{-1}`. -/
theorem shiftGraph_neg_one_adj_one_two : (shiftGraph (-1)).Adj 1 2 := by
  rw [shiftGraph_adj_iff]
  exact ⟨by decide, by norm_num⟩

/-- `G_1` contains `K_{2,2}`, with parts `{1, 3}` and `{8, 120}`. -/
theorem completeBipartite_two_two_isContained_shiftGraph_one :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ shiftGraph 1 := by
  refine ⟨⟨⟨Sum.elim ![1, 3] ![8, 120], ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr] at h <;> simp at h <;>
      fin_cases i <;> fin_cases j <;> simp [shiftGraph_adj_iff] <;> norm_num
  · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp_all

/-! ## Diophantine graphs -/

/-- Adjacency in `D(V)`, unfolded. -/
theorem diophantineGraph_adj_iff (V : Finset ℕ+) (u v : (V : Set ℕ+)) :
    (diophantineGraph V).Adj u v ↔ (shiftGraph 1).Adj u v :=
  Iff.rfl

/-- In `D({1, 3, 8})` the vertices `1` and `3` are adjacent. -/
theorem diophantineGraph_adj_one_three :
    (diophantineGraph {1, 3, 8}).Adj ⟨1, by simp⟩ ⟨3, by simp⟩ :=
  shiftGraph_one_adj_one_three

/-- In `D({1, 2})` the vertices `1` and `2` are not adjacent. -/
theorem not_diophantineGraph_adj_one_two :
    ¬ (diophantineGraph {1, 2}).Adj ⟨1, by simp⟩ ⟨2, by simp⟩ :=
  not_shiftGraph_one_adj_one_two

/-- `D({1, 3, 8, 120})` contains `K_{2,2}`, with parts `{1, 3}` and `{8, 120}`. -/
theorem completeBipartite_two_two_isContained_diophantineGraph :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ diophantineGraph {1, 3, 8, 120} := by
  refine ⟨⟨⟨Sum.elim ![⟨1, by simp⟩, ⟨3, by simp⟩] ![⟨8, by simp⟩, ⟨120, by simp⟩], ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h <;> simp only [completeBipartiteGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr] at h <;> simp at h <;>
      fin_cases i <;> fin_cases j <;> simp [diophantineGraph_adj_iff, shiftGraph_adj_iff] <;>
      norm_num
  · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp_all

/-! ## The sets `𝒩_n(a, b, c)` -/

/-- `120 ∈ 𝒩_1(1, 3, 8)`: `121 = 11²`, `361 = 19²` and `961 = 31²`. -/
theorem mem_commonNbrs_one_three_eight : 120 ∈ commonNbrs 1 1 3 8 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> norm_num

/-- `0 ∉ 𝒩_1(1, 3, 8)`: the members are positive, although `1`, `1`, `1` are squares. -/
theorem zero_not_mem_commonNbrs : 0 ∉ commonNbrs 1 1 3 8 :=
  fun h => lt_irrefl 0 h.1

/-- `2 ∉ 𝒩_1(1, 3, 8)`: `1 · 2 + 1 = 3` is not a square. -/
theorem two_not_mem_commonNbrs : 2 ∉ commonNbrs 1 1 3 8 := by
  rintro ⟨-, h, -, -⟩
  norm_num at h

/-- `1 ∈ 𝒩_{-1}(1, 2, 5)`: `0`, `1` and `4` are squares, `0` included. -/
theorem one_mem_commonNbrs_neg_one : 1 ∈ commonNbrs (-1) 1 2 5 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Bennett's quantities -/

/-- For `(a₀, a₁, a₂) = (0, 1, 2)` the first case applies: `Υ = 2² · 1² / 3`. -/
theorem bennettUpsilon_zero_one_two : bennettUpsilon 0 1 2 = 4 / 3 := by
  norm_num [bennettUpsilon]

/-- For `(a₀, a₁, a₂) = (0, 2, 3)` the second case applies: `Υ = 3² · 2² / 5`. -/
theorem bennettUpsilon_zero_two_three : bennettUpsilon 0 2 3 = 36 / 5 := by
  norm_num [bennettUpsilon]

/-- For `(0, 2, 3)` the value is not the one the first case would give, `3² · 1² / 4`. -/
theorem bennettUpsilon_zero_two_three_ne : bennettUpsilon 0 2 3 ≠ 9 / 4 := by
  norm_num [bennettUpsilon]

/-- For `(0, 1, 2)` and `N = 1000`, both logarithms are positive, so `λ > 1`. -/
theorem one_lt_bennettLambda : 1 < bennettLambda 0 1 2 1000 := by
  rw [bennettLambda, bennettUpsilon_zero_one_two]
  have h1 : 0 < Real.log (33 * ((1000 : ℤ) : ℝ) * (4 / 3)) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log (1.7 * ((1000 : ℤ) : ℝ) ^ 2 /
      ((((0 : ℤ) - 1 : ℤ) : ℝ) ^ 2 * (((0 : ℤ) - 2 : ℤ) : ℝ) ^ 2 * (((1 : ℤ) - 2 : ℤ) : ℝ) ^ 2)) :=
    Real.log_pos (by norm_num)
  linarith [div_pos h1 h2]

/-- For `(0, 1, 2)` and `N = 1000`, `λ ≠ 1`. -/
theorem bennettLambda_ne_one : bennettLambda 0 1 2 1000 ≠ 1 :=
  one_lt_bennettLambda.ne'

/-! ## Bennett's theorem -/

/-- Bennett's theorem for `(a₀, a₁, a₂) = (0, 1, 2)`, `N = 1000 > 2⁹` and `p₀ = p₁ = p₂ = q = 1`. -/
theorem bennett_zero_one_two (h : BennettTheorem32) :
    (130 * ((1000 : ℤ) : ℝ) * bennettUpsilon 0 1 2)⁻¹ *
        |((1 : ℤ) : ℝ)| ^ (-bennettLambda 0 1 2 1000) <
      max |Real.sqrt (1 + ((0 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)|
        (max |Real.sqrt (1 + ((1 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)|
          |Real.sqrt (1 + ((2 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)|) :=
  h 0 1 2 1 1 1 1 1000 (by norm_num) (by norm_num) (Or.inl rfl) one_ne_zero (by norm_num)

/-- Bennett's theorem excludes fractions `p₀/q, p₁/q, p₂/q` equal to `√1`, `√1.001` and `√1.002`
all at once. -/
theorem bennett_excludes_exact : ¬ (BennettTheorem32 ∧ ∃ p₀ p₁ p₂ q : ℤ, q ≠ 0 ∧
    max |Real.sqrt (1 + ((0 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - (p₀ : ℝ) / (q : ℝ)|
      (max |Real.sqrt (1 + ((1 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - (p₁ : ℝ) / (q : ℝ)|
        |Real.sqrt (1 + ((2 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) - (p₂ : ℝ) / (q : ℝ)|) = 0) := by
  rintro ⟨h, p₀, p₁, p₂, q, hq, h0⟩
  have key := h 0 1 2 p₀ p₁ p₂ q 1000 (by norm_num) (by norm_num) (Or.inl rfl) hq (by norm_num)
  rw [h0] at key
  have hU : 0 < bennettUpsilon 0 1 2 := by rw [bennettUpsilon_zero_one_two]; norm_num
  have hq' : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have : 0 < (130 * ((1000 : ℤ) : ℝ) * bennettUpsilon 0 1 2)⁻¹ *
      |(q : ℝ)| ^ (-bennettLambda 0 1 2 1000) := by positivity
  linarith

/-! ## Witnesses for the hypotheses of the compared theorems

The cited hypothesis `BennettTheorem32` is left out of each witness. -/

set_option linter.unusedVariables false

theorem large_common_neighbours_nonvacuous :
    ∃ (n : ℤ) (_ : n ≠ 0) (a b c : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < c), True :=
  ⟨1, one_ne_zero, 1, 3, 8, by norm_num, by norm_num, by norm_num, trivial⟩

theorem common_neighbours_shift_one_nonvacuous :
    ∃ (a b c : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < c), True :=
  ⟨1, 3, 8, by norm_num, by norm_num, by norm_num, trivial⟩

theorem mem_commonNbrs_iff_adj_nonvacuous :
    ∃ (n : ℤ) (a b c x : ℕ+) (_ : a < b) (_ : b < c) (_ : c < x), True :=
  ⟨1, 1, 3, 8, 120, by decide, by decide, by decide, trivial⟩

theorem shiftGraph_one_free_nonvacuous :
    ∃ (s t : ℕ) (_ : 16 ≤ s) (_ : 16 ≤ t), True :=
  ⟨16, 16, le_rfl, le_rfl, trivial⟩

theorem diophantineGraph_free_nonvacuous :
    ∃ (s t : ℕ) (_ : 16 ≤ s) (_ : 16 ≤ t) (V : Finset ℕ+), True :=
  ⟨16, 16, le_rfl, le_rfl, {1, 3, 8, 120}, trivial⟩

/-- The sets `A = {1, 3}` and `B = {8, 120}` at `n = 1`: all four products plus one are squares. -/
theorem bipartite_square_bound_nonvacuous :
    ∃ (n : ℤ) (_ : n ≠ 0) (A B : Finset ℕ) (_ : A.Nonempty) (_ : B.Nonempty)
      (_ : ∀ x ∈ A, 0 < x) (_ : ∀ y ∈ B, 0 < y)
      (_ : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)), True := by
  refine ⟨1, one_ne_zero, {1, 3}, {8, 120}, by simp, by simp, by simp, by simp, ?_, trivial⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  norm_num

theorem diophantineGraph_edges_nonvacuous : ∃ (V : Finset ℕ+), True :=
  ⟨{1, 3, 8, 120}, trivial⟩

theorem diophantineGraph_colorable_nonvacuous : ∃ (V : Finset ℕ+), True :=
  ⟨{1, 3, 8, 120}, trivial⟩

theorem two_labels_common_neighbours_nonvacuous : ∃ (n : ℤ) (_ : n ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem two_labels_infinite_nonvacuous : ∃ (n : ℤ) (_ : n ≠ 0), True :=
  ⟨-1, by norm_num, trivial⟩

end NoK1616DiophantineGraphs
