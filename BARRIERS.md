# Formalization Status (`NoK1616DiophantineGraphs`)

**Remaining barriers: 0. External hypotheses: 1 (Bennett's Theorem 3.2), assumed by 10 of the 13
compared theorems.**

All 13 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `large_common_neighbours` | proved, assuming `BennettTheorem32` | `Determinant`, `Growth`, `ThreeLabels`, `Main` |
| 2 | `common_neighbours_shift_one` | proved, assuming `BennettTheorem32` | `Determinant`, `Growth`, `ThreeLabels`, `Main` |
| 3 | `mem_commonNbrs_iff_adj` | proved | `Main` |
| 4 | `shiftGraph_one_free` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Biclique`, `Main` |
| 5 | `diophantineGraph_free` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Biclique`, `Main` |
| 6 | `problem_6_5_negative` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Biclique`, `Main` |
| 7 | `no_square_product_sets` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Biclique`, `Main` |
| 8 | `bipartite_square_bound` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Residues`, `Sieve`, `Bipartite`, `Main` |
| 9 | `diophantineGraph_edges` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Edges`, `Main` |
| 10 | `diophantineGraph_colorable` | proved, assuming `BennettTheorem32` | `ThreeLabels`, `Edges`, `Main` |
| 11 | `two_labels_common_neighbours` | proved | `TwoLabels` |
| 12 | `two_labels_infinite` | proved | `TwoLabels` |
| 13 | `diophantine_graphs_main` | proved, assuming `BennettTheorem32` | `Main` |

## The external hypothesis

`BennettTheorem32` is Theorem 3.2 of M. A. Bennett, *On the number of solutions of simultaneous
Pell equations*, J. reine angew. Math. 498 (1998), 173–199 (doi:10.1515/crll.1998.049). For
integers `a₀ < a₁ < a₂` with some `aⱼ = 0`, integers `p₀, p₁, p₂`, a nonzero integer `q` and an
integer `N > M⁹` with `M = max |aᵢ|`, it bounds `max |√(1 + aᵢ/N) - pᵢ/q|` strictly from below by
`(130 N Υ)⁻¹ |q|^(-λ)`, with Bennett's `Υ` and `λ` (`bennettUpsilon`, `bennettLambda`). Its proof,
by hypergeometric Padé approximation, is absent from Mathlib. The proof of `growth_z_bound`
takes `hB : BennettTheorem32` as an explicit hypothesis. From this estimate, `growth_bound`
derives Proposition 3.1 of Tsang and Yip. The graph question is Batta, Hajdu and Pongrácz, Problem 6.5 (arXiv:2410.20120v1). The pair construction at shift one recovers the family of Dujella and Pethő, Theorem 1 (doi:10.1093/qmathj/49.3.291). Neither is an additional Lean hypothesis.

Lean proves the results needed for the compared theorems. It replaces the general mean value lemma
(Lemma 1.1 of the written proof) with exact divided differences for the square-root functions used
here. It also proves the determinant estimates, the growth bound assuming `BennettTheorem32`, the
residue bound and Gallagher's larger sieve for prime moduli. Mathlib supplies the prime estimates
behind Chebyshev's bounds, and Pell's equation. For comparison, Jain’s nonsingularity result
appears in Khare, Proposition 3.1, and Bugeaud and Gyarmati’s ordered edge bound appears in
Croot and Yip, Lemma 3.4. The Lean proofs derive the required facts directly.

## Outside the compared statements

- The compared edge bound has coefficient `15^(1/3)` on `m^(5/3)`. The article derives the
  sharper coefficient `13^(1/3)` by counting triples with the shift-one bound of 13.
- The computer checks that accompany the written proof are not formalized. No compared theorem
  uses them.
