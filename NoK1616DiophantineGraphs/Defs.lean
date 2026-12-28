/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card

/-!
# Definitions: the graphs `G_n`, Diophantine graphs, common neighbours, Bennett's theorem

The text of every definition here is the same as in `Challenge.lean`.
-/

@[expose] public section

namespace NoK1616DiophantineGraphs

/-- The graph `G_n` for an integer `n`: its vertices are the positive integers, and two distinct
positive integers `u, v` are adjacent exactly when `uv + n` is the square of an integer (`0`
included). The target uses it for nonzero `n`. -/
def shiftGraph (n : ℤ) : SimpleGraph ℕ+ where
  Adj u v := u ≠ v ∧ IsSquare ((u : ℤ) * (v : ℤ) + n)
  symm := ⟨fun u v h => ⟨h.1.symm, mul_comm (v : ℤ) (u : ℤ) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Diophantine graph `D(V)` of a finite set `V` of positive integers: the subgraph of
`G_1 = shiftGraph 1` induced on `V`. Two distinct members `u, v` of `V` are adjacent exactly when
`uv + 1` is a square. A Diophantine graph on `m` vertices is `diophantineGraph V` with
`V.card = m`. -/
def diophantineGraph (V : Finset ℕ+) : SimpleGraph (V : Set ℕ+) :=
  (shiftGraph 1).induce (V : Set ℕ+)

/-- The set `𝒩_n(a, b, c)` of positive integers `x` such that `ax + n`, `bx + n` and `cx + n`
are all squares of integers (`0` included). The theorems use it for positive integers
`a < b < c`. -/
def commonNbrs (n : ℤ) (a b c : ℕ) : Set ℕ :=
  {x | 0 < x ∧ IsSquare ((a : ℤ) * x + n) ∧ IsSquare ((b : ℤ) * x + n) ∧
    IsSquare ((c : ℤ) * x + n)}

/-- Bennett's quantity `Υ` for integers `a₀ < a₁ < a₂`: it is
`(a₂ - a₀)² (a₂ - a₁)² / (2a₂ - a₀ - a₁)` if `a₂ - a₁ ≥ a₁ - a₀`, and
`(a₂ - a₀)² (a₁ - a₀)² / (a₁ + a₂ - 2a₀)` if `a₂ - a₁ < a₁ - a₀`, computed in the reals. -/
noncomputable def bennettUpsilon (a₀ a₁ a₂ : ℤ) : ℝ :=
  if a₁ - a₀ ≤ a₂ - a₁ then
    ((a₂ - a₀ : ℤ) : ℝ) ^ 2 * ((a₂ - a₁ : ℤ) : ℝ) ^ 2 / ((2 * a₂ - a₀ - a₁ : ℤ) : ℝ)
  else
    ((a₂ - a₀ : ℤ) : ℝ) ^ 2 * ((a₁ - a₀ : ℤ) : ℝ) ^ 2 / ((a₁ + a₂ - 2 * a₀ : ℤ) : ℝ)

/-- Bennett's exponent
`λ = 1 + log (33 N Υ) / log (1.7 N² ∏_{0 ≤ i < j ≤ 2} (aᵢ - aⱼ)⁻²)`, with `Υ = bennettUpsilon`,
natural logarithms and real arithmetic. -/
noncomputable def bennettLambda (a₀ a₁ a₂ N : ℤ) : ℝ :=
  1 + Real.log (33 * (N : ℝ) * bennettUpsilon a₀ a₁ a₂) /
    Real.log (1.7 * (N : ℝ) ^ 2 /
      (((a₀ - a₁ : ℤ) : ℝ) ^ 2 * ((a₀ - a₂ : ℤ) : ℝ) ^ 2 * ((a₁ - a₂ : ℤ) : ℝ) ^ 2))

/-- **Theorem 3.2 of M. A. Bennett, On the number of solutions of simultaneous Pell equations,
J. reine angew. Math. 498 (1998)**, a published result that Mathlib does not contain. Let
`a₀, a₁, a₂, p₀, p₁, p₂, q, N` be integers with `a₀ < a₁ < a₂`, some `aⱼ = 0`, `q ≠ 0` and
`N > M⁹`, where `M = max |aᵢ|`. Then
`max_{0 ≤ i ≤ 2} |√(1 + aᵢ/N) - pᵢ/q| > (130 N Υ)⁻¹ |q|^(-λ)`, with `Υ = bennettUpsilon` and
`λ = bennettLambda`. The printed statement writes `q^(-λ)` with `q` nonzero. Its left side does
not change when `pᵢ, q` are replaced by `-pᵢ, -q`, so the printed statement for positive `q`
gives the statement with `|q|` for every nonzero `q`, which is the reading used here. -/
def BennettTheorem32 : Prop :=
  ∀ a₀ a₁ a₂ p₀ p₁ p₂ q N : ℤ, a₀ < a₁ → a₁ < a₂ → (a₀ = 0 ∨ a₁ = 0 ∨ a₂ = 0) → q ≠ 0 →
    (max |a₀| (max |a₁| |a₂|)) ^ 9 < N →
      (130 * (N : ℝ) * bennettUpsilon a₀ a₁ a₂)⁻¹ * |(q : ℝ)| ^ (-bennettLambda a₀ a₁ a₂ N) <
        max |Real.sqrt (1 + (a₀ : ℝ) / (N : ℝ)) - (p₀ : ℝ) / (q : ℝ)|
          (max |Real.sqrt (1 + (a₁ : ℝ) / (N : ℝ)) - (p₁ : ℝ) / (q : ℝ)|
            |Real.sqrt (1 + (a₂ : ℝ) / (N : ℝ)) - (p₂ : ℝ) / (q : ℝ)|)

end NoK1616DiophantineGraphs
