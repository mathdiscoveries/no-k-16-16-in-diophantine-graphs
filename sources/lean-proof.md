# How the Lean proof follows `proof.md`

All names are in the namespace `NoK1616DiophantineGraphs`, in the files of the folder
`NoK1616DiophantineGraphs/`. The one result used without proof is Bennett's
Theorem 3.2 (Theorem 3.1 of `proof.md`), the hypothesis `hB : BennettTheorem32`. For the
remaining steps Lean proves the stated results or supplies replacements that are enough for the
argument. "Proved" below means Lean proves the step as written, or a stronger
form; "replaced" means Lean takes another route and proves what the next steps need, which is
described in the row.

## Table of lemmas and arguments

| Step of `proof.md` | Lean | Status |
|---|---|---|
| Lemma 1.1 (mean value forms of the divided differences) | `divided_difference_one`, `divided_difference_two` (`Determinant.lean`) | replaced. Lemma 1.1 is used only for `f(t) = √(1 + mt)`. For positive `F₁, F₂, F₃` with `Fₖ² = 1 + m tₖ` and distinct `tₖ`, Lean proves the exact values `f[t₁,t₂] = m / (F₁ + F₂)` and `f[t₁,t₂,t₃] = -m² / ((F₁+F₂)(F₂+F₃)(F₁+F₃))`, so no mean value theorem is needed. |
| Lemma 2.1 (`D ≠ 0`) | `sqrtDet_ne_zero` (`Determinant.lean`), from `det_ne_zero_of_sq` | proved, by another route. For real `n ≠ 0`, `0 < a < b < c`, `0 < x < y < z` and `ax + n > 0`, the determinant `sqrtDet n a b c x y z` of the matrix `(√(ij + n))` is nonzero. Instead of Rolle's theorem, `det_ne_zero_of_sq` shows: if `M i j² = ℓᵢ κⱼ + n` with `n ≠ 0` and `ℓ`, `κ` injective, then `det M ≠ 0`. A vanishing combination `α Mₐ + β M_b + γ M_c` of the rows gives, after squaring twice, a quadratic in `j` with three roots (`col_relation`, `quad_coeffs_eq_zero`); its three coefficients vanish, and from this and `two_rows_zero` (for two rows) `α = β = γ = 0`. |
| (2.3) factoring `√i` and `√j` | `sqrt_entry` | proved, for `i, j > 0`. |
| column operations and the matrix `(C₁, E₁, E₃)` | `det_divided_differences` | proved, for any nine entries and distinct `t₁, t₂, t₃`. |
| (2.4) | `vandermonde_lt` | proved, for `0 < x < y < z`. |
| row bounds for `f_i(t₁)`, `f_i'`, `½ f_i''` | `row_bounds` | replaced. With a lower bound `L > 0` for the three values `f_i` and an upper bound `U ≥ 0` for `f_i(t₁)`, Lean bounds the entries `f_i(t₁)`, `f_i[t₁,t₂]` and `f_i[t₁,t₂,t₃]` by `U`, `|n|/(2iL)` and `n²/(8i²L³)`, which is what the mean value bounds give. |
| the six terms and `∑ 1/(jk²) < 6/(a²b)` | `abs_det_three_le`, `sum_inv_pairs_lt` | proved. |
| Lemma 2.2, general form | `sqrtDet_sq_lt_general` | proved: for real `n ≠ 0`, `0 < a < b < c`, `0 < x < y < z`, and `L > 0`, `U ≥ 0` with `L ≤ f_i(t_k)` and `f_i(t₁) ≤ U` for each row `i` and `k = 1, 2, 3`, `D² < (9/64) n⁶ (U²/L⁸) Λ`. |
| Lemma 2.2(a) | `sqrtDet_sq_lt_pos` | proved, for `n > 0`. |
| Lemma 2.2(b) | `sqrtDet_sq_lt_neg` | proved, for `n < 0` and `|n| < ax`, with the factor `((1 - |n|/(ax))⁴)⁻¹`. |
| (2.1) | `sqrtDet_sq_lt_of_two_le` | proved, for `n ≠ 0` and `2|n| ≤ ax`. |
| (2.2) | `sqrtDet_sq_lt_one` | proved, for `n = 1` and `1 ≤ ax`. |
| Corollary 2.3, `D` is a nonzero integer | `sqrtDet_eq_int`, `one_le_sqrtDet_sq` | proved. |
| Corollary 2.3(a) | `gap_principle_a`, `gap_principle_a_consequences` | proved: for a nonzero integer `n` and `x < y < z` in `𝒩_n(a,b,c)` with `0 < a < b < c` and `2|n| ≤ ax`, `4a³bx³y < 9|n|⁶cz` and `z > 8x³y/(9|n|⁶c)`; if also `x > H = max{c, (10|n|)⁶}`, then `x³y < H²z` (this is (4.1)) and `xy < z`. |
| Corollary 2.3(b) | `gap_principle_b`, `gap_principle_b_consequences` | proved: for `n = 1`, `32a³bx³y < 9cz`, `z > 64x³y/(9c)`, `7x³y < cz`, and `7x²y < z` if `x > c`. |
| Example 2.4 | `example_2_4` | proved: `D = -12` and `144` is below the bound of Lemma 2.2(a). |
| Theorem 3.1 (Bennett) | `BennettTheorem32` | hypothesis. Stated with `|q|^(-λ)` for every nonzero `q`, which is the printed statement for positive `q` (see the docstring). |
| Proposition 3.2, Step 1, (3.1) and (3.2) | `approx_step`, `growth_e_bounds` | proved, both bounds of (3.2). |
| Step 2, hypotheses of Theorem 3.1 | `growth_c_abs`, `growth_M9` | proved: the largest `|aᵢ'|` is `|n|(a₃ - a₁)a₂`, and `N > M⁹`. |
| Step 3, (3.4) | `upsilon_bounds` | proved: `1 < Υ < (a₂ - a₀)³/2` for all integers `a₀ < a₁ < a₂`. |
| Step 3, (3.5), (3.6), (3.7) | `core_product_le`, `core_Y`, `core_X`, `growth_core` | proved, (3.5) in the form `b₁ < Y¹⁰` and (3.6) as `X < b₁²`; `growth_core` uses them for (3.7). For (3.5) Lean bounds the denominator of `Y` through `a₁ a₂⁴ (a₃-a₁)⁵ (a₃-a₂)² (a₂-a₁)² ≤ a₃¹⁴/64` (`core_product_le`), as in the written proof. |
| Step 4 | `core_Omega`, `growth_core`, `growth_z_bound` | proved: `Ω < b₁³` for `Ω = 130 a₁² a₂³ a₃ t⁴ |n| Υ` (`core_Omega`), and then `z < b₁⁶⁰` (`growth_z_bound`, with `hB`). |
| Proposition 3.2 | `growth_bound` | proved, with `hB`: for `n ≠ 0`, `0 < a₁ < a₂ < a₃`, `a₃ ≥ 7`, `b₁ < b₂`, all six `aᵢbⱼ + n` squares and `a₃¹⁷|n|¹⁰ < b₁`, `b₂ < b₁¹²⁰`. |
| Corollary 3.3 | `commonNbrs_growth`, `growth_hyp_of_H`, `growth_hyp_shift_one`, `growth_hyp_shift_one_of_pow` | proved, with `hB` for the first: for a nonzero integer `n`, natural numbers `0 < a < b < c` and `d < e` in `𝒩_n(a,b,c)`, `d > (9c)¹⁷(9|n|)¹⁰` gives `e < d¹²⁰`; `d > H²²` implies that hypothesis on `d`; for `n = 1`, `d > 9²⁷c¹⁷` is that hypothesis, and `d > c⁷¹` with `c ≥ 3` implies it. |
| Proposition 4.1, the chain `x₃ > H², …, x₇ > H³³` | `chain_step_H`, `chain_H` | proved. |
| Proposition 4.1, the chain from `d = x₇` | `chain_step_d`, `chain_phase_two` | replaced. The exponents `3.9, 6.8, 18.4, 38.7, 93.8, 209.8` are run in the natural numbers as tenth powers: Lean proves `d³⁹ < x₉¹⁰`, …, `d²⁰⁹⁸ < x₁₄¹⁰`, which contradicts `x₁₄ < d¹²⁰`. |
| Proposition 4.1 | `no_fourteen_large`, `common_neighbours_le_thirteen` | proved, with `hB`: for nonzero integers `n` and natural numbers `0 < a < b < c`, the elements of `𝒩_n(a,b,c)` above `max{c, (10|n|)⁶}` form a finite set with at most `13` elements. |
| Proposition 4.2 | `chain_step_c`, `chain_c`, `no_fourteen_shift_one`, `common_neighbours_shift_one_le_thirteen` | proved, with `hB`: for `n = 1`, the elements above `c` form a finite set with at most `13` elements. |
| Remark 4.3 (19 and 15 by a cruder chain) | `common_neighbours_le_nineteen`, `common_neighbours_shift_one_le_fifteen` | replaced: the bounds `19` and `15` are read off from the bound `13`. |
| Proof of Theorem 1 | `large_common_neighbours`, `common_neighbours_shift_one` (`Main.lean`) | proved, with `hB`. |
| Section 5.1 | `not_isSquare_mul_self_add_one`, `biclique_core`, `no_square_product_sets_of_le`, `shiftGraph_one_free_of`, `diophantineGraph_free_of`, `problem_6_5_negative_of` (`Biclique.lean`) | proved, with `hB`. The set form allows two sets of at least `16` positive integers each, disjoint or not; `x·x + 1` is never a square for `x > 0`, so they are disjoint anyway. The graph forms exclude `K_{s,t}` for all `s, t ≥ 16`. |
| Lemma 5.1 | `residue_product_bound` (`Residues.lean`), with `sum_quadraticChar_pair` for (5.1), `sum_sq_charSum_le` for (5.2) and `charSum_ge` | proved, for an odd prime `p` and `n ≠ 0` in `ZMod p`. |
| Lemma 5.2 | `larger_sieve`, `larger_sieve_div` (`Sieve.lean`) | proved, for a nonempty finite `S ⊆ {1, …, T}` and a finite set of primes; `T ≥ 2` is not needed. `larger_sieve` is the inequality before the division. `larger_sieve_div` is the quotient, and assumes `∑ log p / ν(p) > log T` as Lemma 5.2 does. |
| Lemma 5.3, upper bound | `theta_lt_mul_log_four` | proved, by another route: `θ(x) < x log 4` for real `x ≥ 1`, from Mathlib's `primorial_lt_four_pow` instead of the induction. |
| Lemma 5.3, lower bound | `half_le_theta` | proved, by another route: `θ(x) ≥ x/2` for real `x ≥ 10⁴`, from Mathlib's lower bound `Chebyshev.theta_ge'` (`θ(x) ≥ (x - 1) log 2 - log (x + 2) - 2√x log x` for `x ≥ 1`) instead of the estimate through `ψ` and `g`. |
| Proposition 5.4, (5.3) | `log_bounds` (`Bipartite.lean`) | proved: `1 < L` and `6L ≤ log T ≤ 19L`. |
| Proposition 5.4, the residue step | `inv_add_inv_ge` | proved. |
| Proposition 5.4, `∑ log p/√p ≥ √Q/2` | `sum_log_div_sqrt_ge` | proved, for real `Q ≥ 10⁴`. |
| Proposition 5.4, the primes dividing `2n` | `sum_log_primes_dvd_two_n` | replaced. Lean bounds `∑ log p/√p` over the primes dividing `2n` by `2L`, using `∑ log p ≤ log(2|n|) ≤ 2L`, instead of counting them. |
| Proposition 5.4, the sieve step | `sieve_side` | proved, without dividing by `log T`. |
| Proposition 5.4 | `bounded_bipartite_bound` | proved: for nonempty `A', B' ⊆ {1, …, (10|n|)⁶}` with all `a'b' + n` squares, `min{|A'|, |B'|} ≤ 102400 L / 3`. |
| Proof of Theorem 2(ii) | `exists_three_smallest`, `card_filter_gt_third`, `card_filter_ge_third`, `finset_card_le_of_subset_set`, `bipartite_core`, `bipartite_square_bound_of` | proved, from Theorem 1(a) with the bound `19`. The case `a₃ > b₃` is the same with the sets exchanged. |
| Section 5.5, edges | `edgeSet_ncard_eq`, `sum_choose_lowNbrs_le`, `sub_two_pow_three_le`, `six_mul_choose_three_le`, `le_cbrt_of_pow_three_le`, `sum_card_lowNbrs_le`, `diophantineGraph_edges_of` (`Edges.lean`) | replaced in one step. From Theorem 1(b) with the bound `15`: `∑ C(d_v, 3) ≤ 15 C(m, 3)`, `(d - 2)³ ≤ 6 C(d, 3)`, and then the power mean inequality (Mathlib's `pow_sum_le_card_mul_sum_pow`) in place of Hölder's inequality, which gives the same bound `2m + 15^(1/3) m^(5/3)`. |
| Section 5.5, colouring | `two_mul_cbrt_fifteen_le`, `exists_small_degree`, `diophantineGraph_colorable_of` | replaced in one step. Every nonempty `W ⊆ V` has a vertex with at most `4 + 5 m^(2/3)` neighbours in `W` (by averaging), and the colouring with at most `5 + 5 m^(2/3)` colours is built by strong induction on the number of vertices, on the vertex set, removing such a vertex, instead of the greedy order. |
| Lemma 6.1 (Pell's equation) | Mathlib's `Pell.exists_of_not_isSquare` | proved in Mathlib: for `0 < b` not a square there are integers `x, y` with `x² - by² = 1` and `y ≠ 0`; `|x|, |y|` are the positive solution. |
| Proof of Theorem 3 | `twoLabel_b_facts`, `twoLabelSeq`, `twoLabelSeq_spec`, `twoLabel_exists_gt`, `two_labels_common_neighbours`, `two_labels_infinite` (`TwoLabels.lean`) | Proved for `n ≠ 0` without an external theorem hypothesis. |
| Section 7 (computer checks) | none | not used: the Lean proof does not depend on any computation outside Lean. |

## Other routes

- **Lemma 2.1.** The written proof divides by `φ_a`, applies Rolle's theorem twice and uses
  that `ρ` is injective. Lean uses the algebraic argument of the table, which needs no
  calculus and no positivity of the entries beyond `M i j² = ℓᵢ κⱼ + n`.
- **Lemma 2.2.** Since `fᵢ(t) = √(1 + (n/i) t)`, its divided differences have the closed forms
  of `divided_difference_one` and `divided_difference_two`, and the bounds of the written proof
  follow from lower and upper bounds on the three values of `fᵢ`. This replaces Lemma 1.1.
- **The chains of Section 4** use only natural numbers. A bound `x > d^{e/10}` is stated as
  `d^e < x^{10}`, so each step `x_k > x_{k-2}³ x_{k-1} d^{-1/10}` becomes
  `x_{k-2}^{30} x_{k-1}^{10} < d x_k^{10}`.
- **Chebyshev's bounds and Pell's equation** come from Mathlib, so their written proofs are not
  repeated.
