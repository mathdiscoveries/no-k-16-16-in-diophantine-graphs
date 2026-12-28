/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Biclique
public import NoK1616DiophantineGraphs.Bipartite
public import NoK1616DiophantineGraphs.Edges
public import NoK1616DiophantineGraphs.TwoLabels

/-!
# The compared theorems

The statements of `Challenge.lean`, each proved from the library: Theorem 1 with the bound `13`
(`large_common_neighbours`, `common_neighbours_shift_one`), the description of the elements of
`𝒩_n(a, b, c)` above `c` as common neighbours (`mem_commonNbrs_iff_adj`), Theorem 2(i)
(`shiftGraph_one_free`, `diophantineGraph_free`, `problem_6_5_negative`,
`no_square_product_sets`), Theorem 2(ii) (`bipartite_square_bound`), Theorem 2(iii)
(`diophantineGraph_edges`, `diophantineGraph_colorable`), and the main theorem
`diophantine_graphs_main`, which joins them with the two forms of Theorem 3 proved in
`TwoLabels.lean` (`two_labels_common_neighbours`, `two_labels_infinite`). Every theorem here but
`mem_commonNbrs_iff_adj` assumes Bennett's Theorem 3.2, the hypothesis `hB : BennettTheorem32`.
Both forms of Theorem 3 assume `n ≠ 0` and require no external theorem hypothesis.
-/

public section

namespace NoK1616DiophantineGraphs

open scoped SimpleGraph

/-- **Theorem 1(a).** Assume Bennett's Theorem 3.2. Let `n` be a nonzero integer and
`0 < a < b < c` natural numbers. The elements of `𝒩_n(a, b, c)` that exceed
`max {c, (10 |n|)⁶}` form a finite set with at most `13` elements. Since `13 < 19`, this gives
the bound `19` of Theorem 1(a) too. -/
theorem large_common_neighbours (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c : ℕ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 13 :=
  common_neighbours_le_thirteen hB n hn a b c ha hab hbc

/-- **Theorem 1(b).** Assume Bennett's Theorem 3.2. For natural numbers `0 < a < b < c`, the
elements of `𝒩_1(a, b, c)` that exceed `c` form a finite set with at most `13` elements. Since
`13 < 15`, this gives the bound `15` of Theorem 1(b) too. -/
theorem common_neighbours_shift_one (hB : BennettTheorem32) (a b c : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 13 :=
  common_neighbours_shift_one_le_thirteen hB a b c ha hab hbc

/-- For every integer `n` and positive integers `a < b < c < x`, the number `x` lies in
`𝒩_n(a, b, c)` exactly when `x` is adjacent to each of `a`, `b` and `c` in `G_n`: the elements
of `𝒩_n(a, b, c)` larger than `c` are the common neighbours of `a, b, c` in `G_n` larger
than `c`. -/
theorem mem_commonNbrs_iff_adj (n : ℤ) (a b c x : ℕ+) (hab : a < b) (hbc : b < c)
    (hx : c < x) :
    (x : ℕ) ∈ commonNbrs n a b c ↔
      (shiftGraph n).Adj a x ∧ (shiftGraph n).Adj b x ∧ (shiftGraph n).Adj c x := by
  constructor
  · rintro ⟨-, ha, hb, hc⟩
    exact ⟨⟨(hab.trans (hbc.trans hx)).ne, ha⟩, ⟨(hbc.trans hx).ne, hb⟩, ⟨hx.ne, hc⟩⟩
  · rintro ⟨⟨-, ha⟩, ⟨-, hb⟩, ⟨-, hc⟩⟩
    exact ⟨x.pos, ha, hb, hc⟩

/-- **Theorem 2(i), for `G_1`.** Assume Bennett's Theorem 3.2. For all natural numbers
`s, t ≥ 16`, the graph `G_1` contains no copy of the complete bipartite graph `K_{s,t}`, induced
or not. The case `s = t = 16` is `K_{16,16}`, and `s = t = 18` is `K_{18,18}`. -/
theorem shiftGraph_one_free (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t) :
    ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ shiftGraph 1 :=
  shiftGraph_one_free_of hB s t hs ht

/-- **Theorem 2(i), for Diophantine graphs.** Assume Bennett's Theorem 3.2. For all natural
numbers `s, t ≥ 16` and every finite set `V` of positive integers, the Diophantine graph `D(V)`
contains no copy of `K_{s,t}`, induced or not. -/
theorem diophantineGraph_free (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t)
    (V : Finset ℕ+) :
    ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ diophantineGraph V :=
  diophantineGraph_free_of hB s t hs ht V

/-- **Theorem 2(i), Problem 6.5 of Batta, Hajdu and Pongrácz.** Assume Bennett's Theorem 3.2.
It is false that for every positive integer `t` some Diophantine graph `D(V)`, with `V` a finite
set of positive integers, contains a copy of `K_{t,t}`. -/
theorem problem_6_5_negative (hB : BennettTheorem32) :
    ¬ ∀ t : ℕ, 0 < t → ∃ V : Finset ℕ+,
      completeBipartiteGraph (Fin t) (Fin t) ⊑ diophantineGraph V :=
  problem_6_5_negative_of hB

/-- **Theorem 2(i), as sets.** Assume Bennett's Theorem 3.2. There are no two finite sets `A`,
`B` of positive integers with `16` elements each such that `xy + 1` is a square for every `x` in
`A` and `y` in `B`. The sets are not required to be disjoint. -/
theorem no_square_product_sets (hB : BennettTheorem32) :
    ¬ ∃ A B : Finset ℕ, A.card = 16 ∧ B.card = 16 ∧ (∀ x ∈ A, 0 < x) ∧ (∀ y ∈ B, 0 < y) ∧
      ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + 1) := by
  rintro ⟨A, B, hA, hB16, hApos, hBpos, hsq⟩
  exact no_square_product_sets_of_le hB A B hA.ge hB16.ge hApos hBpos hsq

/-- **Theorem 2(ii).** Assume Bennett's Theorem 3.2. Let `n` be a nonzero integer and `A`, `B`
nonempty finite sets of positive integers, not necessarily disjoint, such that `xy + n` is a
square for every `x` in `A` and `y` in `B`. Then
`min {|A|, |B|} ≤ 34153 log (2 + |n|)`, with the natural logarithm. -/
theorem bipartite_square_bound (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (A B : Finset ℕ)
    (hA : A.Nonempty) (hB' : B.Nonempty) (hApos : ∀ x ∈ A, 0 < x) (hBpos : ∀ y ∈ B, 0 < y)
    (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + n)) :
    (min A.card B.card : ℝ) ≤ 34153 * Real.log (2 + |(n : ℝ)|) :=
  bipartite_square_bound_of n hn
    (fun a b c ha hab hbc => common_neighbours_le_nineteen hB n hn a b c ha hab hbc) A B hA hB'
    hApos hBpos hsq

/-- **Theorem 2(iii), edges.** Assume Bennett's Theorem 3.2. For every finite set `V` of
positive integers, with `m = |V|`, the Diophantine graph `D(V)` has at most
`2m + 15^(1/3) m^(5/3)` edges. -/
theorem diophantineGraph_edges (hB : BennettTheorem32) (V : Finset ℕ+) :
    ((diophantineGraph V).edgeSet.ncard : ℝ) ≤
      2 * V.card + (15 : ℝ) ^ ((1 : ℝ) / 3) * (V.card : ℝ) ^ ((5 : ℝ) / 3) :=
  diophantineGraph_edges_of
    (fun a b c ha hab hbc => common_neighbours_shift_one_le_fifteen hB a b c ha hab hbc) V

/-- **Theorem 2(iii), chromatic number.** Assume Bennett's Theorem 3.2. For every finite set `V`
of positive integers, with `m = |V|`, the Diophantine graph `D(V)` has a proper colouring with
some number `k ≤ 5 + 5 m^(2/3)` of colours, so its chromatic number is at most
`5 + 5 m^(2/3)`. -/
theorem diophantineGraph_colorable (hB : BennettTheorem32) (V : Finset ℕ+) :
    ∃ k : ℕ, (k : ℝ) ≤ 5 + 5 * (V.card : ℝ) ^ ((2 : ℝ) / 3) ∧ (diophantineGraph V).Colorable k :=
  diophantineGraph_colorable_of
    (fun a b c ha hab hbc => common_neighbours_shift_one_le_fifteen hB a b c ha hab hbc) V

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
      {x : ℕ | b < x ∧ IsSquare ((1 : ℤ) * x + n) ∧ IsSquare ((b : ℤ) * x + n)}.Infinite) :=
  ⟨large_common_neighbours hB, common_neighbours_shift_one hB, mem_commonNbrs_iff_adj,
    shiftGraph_one_free hB, diophantineGraph_free hB, problem_6_5_negative hB,
    no_square_product_sets hB, bipartite_square_bound hB, diophantineGraph_edges hB,
    diophantineGraph_colorable hB, two_labels_common_neighbours, two_labels_infinite⟩

end NoK1616DiophantineGraphs
