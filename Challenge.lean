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
# No Diophantine graph contains `K_{16,16}`: the statements

For every nonzero integer `n`, three positive integers `a < b < c` have at most `13` common
neighbours in `G_n` above `max {c, (10 |n|)⁶}`, and at most `13` above `c` when `n = 1`. Consequently `G_1`, and so every
Diophantine graph, contains no `K_{16,16}`, which answers Problem 6.5 of Batta, Hajdu and
Pongrácz in the negative; for nonzero `n`, two nonempty finite sets of positive integers with all
`xy + n` square have smaller side at most `34153 log (2 + |n|)`; a Diophantine graph on `m`
vertices has at most `2m + 15^(1/3) m^(5/3)` edges and chromatic number at most
`5 + 5 m^(2/3)`; and two labels can have infinitely many common neighbours. The one result used
without proof is Bennett's Theorem 3.2, the hypothesis `BennettTheorem32`. The proofs here are
placeholders; the proved statements are in the library.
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

open scoped SimpleGraph

/-! ## The compared theorems

Every theorem but `mem_commonNbrs_iff_adj` and the two-label theorems assumes Bennett's
Theorem 3.2, the hypothesis `hB : BennettTheorem32`. -/

/-- **Theorem 1(a).** Assume Bennett's Theorem 3.2. Let `n` be a nonzero integer and
`0 < a < b < c` natural numbers. The elements of `𝒩_n(a, b, c)` that exceed
`max {c, (10 |n|)⁶}` form a finite set with at most `13` elements. Since `13 < 19`, this gives
the bound `19` of Theorem 1(a) too. -/
theorem large_common_neighbours (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c : ℕ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 13 := by
  sorry

/-- **Theorem 1(b).** Assume Bennett's Theorem 3.2. For natural numbers `0 < a < b < c`, the
elements of `𝒩_1(a, b, c)` that exceed `c` form a finite set with at most `13` elements. Since
`13 < 15`, this gives the bound `15` of Theorem 1(b) too. -/
theorem common_neighbours_shift_one (hB : BennettTheorem32) (a b c : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 13 := by
  sorry

/-- For every integer `n` and positive integers `a < b < c < x`, the number `x` lies in
`𝒩_n(a, b, c)` exactly when `x` is adjacent to each of `a`, `b` and `c` in `G_n`: the elements
of `𝒩_n(a, b, c)` larger than `c` are the common neighbours of `a, b, c` in `G_n` larger
than `c`. -/
theorem mem_commonNbrs_iff_adj (n : ℤ) (a b c x : ℕ+) (hab : a < b) (hbc : b < c)
    (hx : c < x) :
    (x : ℕ) ∈ commonNbrs n a b c ↔
      (shiftGraph n).Adj a x ∧ (shiftGraph n).Adj b x ∧ (shiftGraph n).Adj c x := by
  sorry

/-- **Theorem 2(i), for `G_1`.** Assume Bennett's Theorem 3.2. For all natural numbers
`s, t ≥ 16`, the graph `G_1` contains no copy of the complete bipartite graph `K_{s,t}`, induced
or not. The case `s = t = 16` is `K_{16,16}`, and `s = t = 18` is `K_{18,18}`. -/
theorem shiftGraph_one_free (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t) :
    ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ shiftGraph 1 := by
  sorry

/-- **Theorem 2(i), for Diophantine graphs.** Assume Bennett's Theorem 3.2. For all natural
numbers `s, t ≥ 16` and every finite set `V` of positive integers, the Diophantine graph `D(V)`
contains no copy of `K_{s,t}`, induced or not. -/
theorem diophantineGraph_free (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t)
    (V : Finset ℕ+) :
    ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ diophantineGraph V := by
  sorry

/-- **Theorem 2(i), Problem 6.5 of Batta, Hajdu and Pongrácz.** Assume Bennett's Theorem 3.2.
It is false that for every positive integer `t` some Diophantine graph `D(V)`, with `V` a finite
set of positive integers, contains a copy of `K_{t,t}`. -/
theorem problem_6_5_negative (hB : BennettTheorem32) :
    ¬ ∀ t : ℕ, 0 < t → ∃ V : Finset ℕ+,
      completeBipartiteGraph (Fin t) (Fin t) ⊑ diophantineGraph V := by
  sorry

/-- **Theorem 2(i), as sets.** Assume Bennett's Theorem 3.2. There are no two finite sets `A`,
`B` of positive integers with `16` elements each such that `xy + 1` is a square for every `x` in
`A` and `y` in `B`. The sets are not required to be disjoint. -/
theorem no_square_product_sets (hB : BennettTheorem32) :
    ¬ ∃ A B : Finset ℕ, A.card = 16 ∧ B.card = 16 ∧ (∀ x ∈ A, 0 < x) ∧ (∀ y ∈ B, 0 < y) ∧
      ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + 1) := by
  sorry

/-- **Theorem 2(ii).** Assume Bennett's Theorem 3.2. Let `n` be a nonzero integer and `A`, `B`
nonempty finite sets of positive integers, not necessarily disjoint, such that `xy + n` is a
square for every `x` in `A` and `y` in `B`. Then
`min {|A|, |B|} ≤ 34153 log (2 + |n|)`, with the natural logarithm. -/
theorem bipartite_square_bound (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (A B : Finset ℕ)
    (hA : A.Nonempty) (hB' : B.Nonempty) (hApos : ∀ x ∈ A, 0 < x) (hBpos : ∀ y ∈ B, 0 < y)
    (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)) :
    (min A.card B.card : ℝ) ≤ 34153 * Real.log (2 + |(n : ℝ)|) := by
  sorry

/-- **Theorem 2(iii), edges.** Assume Bennett's Theorem 3.2. For every finite set `V` of
positive integers, with `m = |V|`, the Diophantine graph `D(V)` has at most
`2m + 15^(1/3) m^(5/3)` edges. -/
theorem diophantineGraph_edges (hB : BennettTheorem32) (V : Finset ℕ+) :
    ((diophantineGraph V).edgeSet.ncard : ℝ) ≤
      2 * V.card + (15 : ℝ) ^ ((1 : ℝ) / 3) * (V.card : ℝ) ^ ((5 : ℝ) / 3) := by
  sorry

/-- **Theorem 2(iii), chromatic number.** Assume Bennett's Theorem 3.2. For every finite set `V`
of positive integers, with `m = |V|`, the Diophantine graph `D(V)` has a proper colouring with
some number `k ≤ 5 + 5 m^(2/3)` of colours, so its chromatic number is at most
`5 + 5 m^(2/3)`. -/
theorem diophantineGraph_colorable (hB : BennettTheorem32) (V : Finset ℕ+) :
    ∃ k : ℕ, (k : ℝ) ≤ 5 + 5 * (V.card : ℝ) ^ ((2 : ℝ) / 3) ∧ (diophantineGraph V).Colorable k := by
  sorry

/-- **Theorem 3, in `G_n`.** For every nonzero integer `n` the positive integer
`b = (|n| + 1)² - n` is larger than `1`, the vertices `1` and `b` have infinitely many common
neighbours in `G_n`, and infinitely many of them are larger than both `1` and `b`. -/
theorem two_labels_common_neighbours (n : ℤ) (hn : n ≠ 0) :
    ∃ b : ℕ+, (b : ℤ) = ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ 1 < b ∧
      ((shiftGraph n).commonNeighbors 1 b).Infinite ∧
      {x | x ∈ (shiftGraph n).commonNeighbors 1 b ∧ 1 < x ∧ b < x}.Infinite := by
  sorry

/-- **Theorem 3, two labels.** For every nonzero integer `n`, with the two labels `1` and
`b = (|n| + 1)² - n > 1`, there are infinitely many natural numbers `x > max {b, (10 |n|)⁶}`
with `x + n` and `bx + n` both squares, and so also infinitely many `x > b`. So the conclusion
of Theorem 1(a) fails for every nonzero `n` with two labels in place of three, and for `n = 1`
the conclusion of Theorem 1(b) fails too. -/
theorem two_labels_infinite (n : ℤ) (hn : n ≠ 0) :
    ∃ b : ℕ, (b : ℤ) = ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ 1 < b ∧
      {x : ℕ | max b ((10 * n.natAbs) ^ 6) < x ∧ IsSquare ((1 : ℤ) * x + n) ∧
        IsSquare ((b : ℤ) * x + n)}.Infinite ∧
      {x : ℕ | b < x ∧ IsSquare ((1 : ℤ) * x + n) ∧ IsSquare ((b : ℤ) * x + n)}.Infinite := by
  sorry

/-- **Main theorem**, every part above in one statement. Assume Bennett's Theorem 3.2. Then, in
order: Theorem 1(a) with `13` for every nonzero `n` and `0 < a < b < c`; Theorem 1(b) with `13`;
the elements of `𝒩_n(a, b, c)` larger than `c` are the common neighbours of `a, b, c` in `G_n`
larger than `c`, for every integer `n`; `G_1` contains no `K_{s,t}` for `s, t ≥ 16`; no
Diophantine graph contains `K_{s,t}` for `s, t ≥ 16`; Problem 6.5 has a negative answer; no two
sets of `16` positive integers, disjoint or not, have all products plus one square; the bound
`min {|A|, |B|} ≤ 34153 log (2 + |n|)` of Theorem 2(ii); the edge bound and the colouring bound of
Theorem 2(iii); and both forms of Theorem 3. -/
theorem diophantine_graphs_main (hB : BennettTheorem32) :
    (∀ n : ℤ, n ≠ 0 → ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
        {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 13) ∧
    (∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 13) ∧
    (∀ n : ℤ, ∀ a b c x : ℕ+, a < b → b < c → c < x →
      ((x : ℕ) ∈ commonNbrs n a b c ↔
        (shiftGraph n).Adj a x ∧ (shiftGraph n).Adj b x ∧ (shiftGraph n).Adj c x)) ∧
    (∀ s t : ℕ, 16 ≤ s → 16 ≤ t → ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ shiftGraph 1) ∧
    (∀ s t : ℕ, 16 ≤ s → 16 ≤ t → ∀ V : Finset ℕ+,
      ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ diophantineGraph V) ∧
    (¬ ∀ t : ℕ, 0 < t → ∃ V : Finset ℕ+,
      completeBipartiteGraph (Fin t) (Fin t) ⊑ diophantineGraph V) ∧
    (¬ ∃ A B : Finset ℕ, A.card = 16 ∧ B.card = 16 ∧ (∀ x ∈ A, 0 < x) ∧ (∀ y ∈ B, 0 < y) ∧
      ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + 1)) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ A B : Finset ℕ, A.Nonempty → B.Nonempty → (∀ x ∈ A, 0 < x) →
      (∀ y ∈ B, 0 < y) → (∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)) →
        (min A.card B.card : ℝ) ≤ 34153 * Real.log (2 + |(n : ℝ)|)) ∧
    (∀ V : Finset ℕ+, ((diophantineGraph V).edgeSet.ncard : ℝ) ≤
      2 * V.card + (15 : ℝ) ^ ((1 : ℝ) / 3) * (V.card : ℝ) ^ ((5 : ℝ) / 3)) ∧
    (∀ V : Finset ℕ+, ∃ k : ℕ, (k : ℝ) ≤ 5 + 5 * (V.card : ℝ) ^ ((2 : ℝ) / 3) ∧
      (diophantineGraph V).Colorable k) ∧
    (∀ n : ℤ, n ≠ 0 → ∃ b : ℕ+, (b : ℤ) = ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ 1 < b ∧
      ((shiftGraph n).commonNeighbors 1 b).Infinite ∧
      {x | x ∈ (shiftGraph n).commonNeighbors 1 b ∧ 1 < x ∧ b < x}.Infinite) ∧
    (∀ n : ℤ, n ≠ 0 → ∃ b : ℕ, (b : ℤ) = ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ 1 < b ∧
      {x : ℕ | max b ((10 * n.natAbs) ^ 6) < x ∧ IsSquare ((1 : ℤ) * x + n) ∧
        IsSquare ((b : ℤ) * x + n)}.Infinite ∧
      {x : ℕ | b < x ∧ IsSquare ((1 : ℤ) * x + n) ∧ IsSquare ((b : ℤ) * x + n)}.Infinite) := by
  sorry

end NoK1616DiophantineGraphs
