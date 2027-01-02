# No K_{16,16} in Diophantine graphs (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

For an integer `n`, `G_n` is the graph on the positive integers in which two distinct `u, v` are
adjacent when `uv + n` is the square of an integer (`0` included). The *Diophantine graph* `D(V)`
of a finite set `V` of positive integers is the subgraph of `G_1` induced on `V`, and a Diophantine
graph on `m` vertices is a graph `D(V)` with `|V| = m`. For positive integers `a < b < c`,
`𝒩_n(a, b, c)` is the set of positive integers `x` with `ax + n`, `bx + n` and `cx + n` all squares.
Problem 6.5 of Batta, Hajdu and Pongrácz asks whether `K_{t,t}` is a subgraph of some Diophantine
graph for every positive integer `t`.

## Scope and Verified Claims

The source numbering in sources/target.md is Theorems 1–3. Three of the thirteen compared statements require no external theorem premise. Lemma 3 assumes positive integers a < b < c < x and allows any integer shift, including zero. Theorem 9 and Corollary 10 both assume a nonzero integer shift. Of article statements 1–10, the remaining seven (1, 2 and 4–8) use Bennett’s Theorem 3.2. The two additional written corollaries also use Bennett’s theorem.
The numbered list below follows the comparator order. Parenthetical theorem numbers refer to the source.

The package proves **13 of 13** compared theorems. They are stated in `Challenge.lean`, exported
by `Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean`
and no `native_decide`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
`NoK1616DiophantineGraphs/Verify.lean` prints the axioms of 153 theorems: 122 library
theorems, including the 13 compared ones, and the 31 theorems of `Sanity.lean`.

One published result is not in Mathlib and is assumed, not proved: Theorem 3.2 of M. A. Bennett,
*On the number of solutions of simultaneous Pell equations* (J. reine angew. Math. 498 (1998)), a
lower bound for simultaneous rational approximation to `√(1 + aᵢ/N)`. It is the hypothesis
`hB : BennettTheorem32`, stated with Bennett's printed hypotheses. Comparator entries 1, 2, 4–10 and 13 take this premise. Entries 3, 11 and 12 require no external theorem premise. Entry 3 assumes positive integers a < b < c < x and allows any integer shift, including zero. Entries 11 and 12 require a nonzero integer shift.

1. `large_common_neighbours` (Theorem 1(a)). For every nonzero integer `n` and natural numbers
   `0 < a < b < c`, the elements of `𝒩_n(a, b, c)` larger than `max {c, (10|n|)⁶}` form a finite
   set with at most `13` elements. Since `13 < 19`, this gives the bound `19` of Theorem 1(a).
2. `common_neighbours_shift_one` (Theorem 1(b)). For natural numbers `0 < a < b < c`, the elements
   of `𝒩_1(a, b, c)` larger than `c` form a finite set with at most `13` elements, which gives the
   bound `15` of Theorem 1(b).
3. `mem_commonNbrs_iff_adj`. For every integer `n` and positive integers `a < b < c < x`, `x` lies
   in `𝒩_n(a, b, c)` exactly when `x` is adjacent to `a`, `b` and `c` in `G_n`.
4. `shiftGraph_one_free` (Theorem 2(i)). For all natural numbers `s, t ≥ 16`, `G_1` contains no
   copy of `K_{s,t}`, induced or not. This includes `K_{16,16}` and `K_{18,18}`.
5. `diophantineGraph_free`. For all `s, t ≥ 16` and every finite set `V` of positive integers,
   `D(V)` contains no copy of `K_{s,t}`.
6. `problem_6_5_negative`. It is false that for every positive integer `t` some `D(V)` contains a
   copy of `K_{t,t}`: Problem 6.5 has a negative answer.
7. `no_square_product_sets`. There are no two sets of `16` positive integers each, disjoint or not,
   with `xy + 1` a square for every `x` in the first and `y` in the second.
8. `bipartite_square_bound` (Theorem 2(ii)). For every nonzero integer `n` and nonempty finite sets
   `A, B` of positive integers, not necessarily disjoint, with `xy + n` a square for all `x ∈ A`,
   `y ∈ B`: `min {|A|, |B|} ≤ 34153 log (2 + |n|)`, with the natural logarithm.
9. `diophantineGraph_edges` (Theorem 2(iii)). For every finite set `V` of positive integers with
   `m = |V|`, `D(V)` has at most `2m + 15^(1/3) m^(5/3)` edges.
10. `diophantineGraph_colorable` (Theorem 2(iii)). For every such `V`, `D(V)` has a proper colouring
    with some number `k ≤ 5 + 5 m^(2/3)` of colours, so its chromatic number is at most
    `5 + 5 m^(2/3)`.
11. `two_labels_common_neighbours` (Theorem 3). For every nonzero integer `n`, the positive integer
    `b = (|n| + 1)² - n` is larger than `1`, and `1` and `b` have infinitely many common neighbours
    in `G_n`, infinitely many of them larger than both.
12. `two_labels_infinite` (Theorem 3). For every nonzero integer `n`, with the same `b`, infinitely
    many natural numbers `x > max {b, (10|n|)⁶}` have `x + n` and `bx + n` both squares, and so
    infinitely many `x > b` do. So the bound of Theorem 1 fails for two labels.
13. `diophantine_graphs_main`. Theorems 1 to 12 in one statement.

## How the proof goes

- *Gap principle.* Let `n ≠ 0` and let `x < y < z` lie in `𝒩_n(a, b, c)`. The `3 × 3` determinant
  `D` of the numbers `√(ij + n)` is an integer. When `ax ≥ 2|n|` or `n = 1`, we have `ax + n > 0`,
  so `D` is nonzero (Lemma 2.1). It is also small (Lemma 2.2), which gives `4a³bx³y < 9|n|⁶cz` in
  the first case and `32a³bx³y < 9cz` in the second. Common neighbours above
  `max {c, (10|n|)⁶}` therefore grow very fast.
- *Polynomial growth.* Bennett's theorem gives the opposite bound: if `n ≠ 0`, `d < e` lie in
  `𝒩_n(a, b, c)` and `d > (9c)¹⁷(9|n|)¹⁰`, then `e < d¹²⁰`. This is Corollary 3.3, obtained by
  applying Proposition 3.2 (Proposition 3.1 of Tsang and Yip, proved here from Bennett's theorem)
  to the labels `9a, 9b, 9c` and the shift `9n`.
- *Theorem 1.* Fourteen common neighbours strictly above the applicable cutoff would make the
  fourteenth larger than `d¹²⁰`, with `d` the seventh. The exponent chains are run in the natural
  numbers, as tenth powers.
- *Theorem 2.* Part (i) applies Theorem 1(b) to the three smallest elements of one side. Part (ii)
  uses a character sum bound for residues modulo a prime, Gallagher's larger sieve and
  Chebyshev's bounds for the primes, which come from Mathlib. Part (iii) counts the triples below
  each vertex and uses the power mean inequality.
- *Theorem 3.* A starting solution of `X² - bY² = n(1 - b)` and Pell's equation, from Mathlib's
  `Pell.exists_of_not_isSquare`, give infinitely many `x = Y² - n`.

`sources/lean-proof.md` names the Lean theorem for each step of the written proof
`sources/proof.md`, and says where the Lean proof takes another route.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and comparator
  configuration.
- `NoK1616DiophantineGraphs/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Determinant.lean`: the determinant of square roots and the gap principle (Section 2).
- `Growth.lean`: polynomial growth from Bennett's theorem (Section 3).
- `ThreeLabels.lean`: the bound `13` (Section 4).
- `Biclique.lean`: `K_{16,16}` and Problem 6.5 (Section 5.1).
- `Residues.lean`, `Sieve.lean`, `Bipartite.lean`: Lemma 5.1, Lemmas 5.2 and 5.3, and Theorem 2(ii).
- `Edges.lean`: edges and colourings (Section 5.5).
- `TwoLabels.lean`: Theorem 3.
- `Main.lean`: the compared theorems.
- `Verify.lean`, `Sanity.lean`: printed axioms, and tests of the hypotheses and definitions.

## Encoding Conventions

- A square is `IsSquare` in `ℤ`, so `0` is a square. `G_n` is `shiftGraph n : SimpleGraph ℕ+`.
- `D(V)` is `diophantineGraph V = (shiftGraph 1).induce V` for `V : Finset ℕ+`.
- `𝒩_n(a, b, c)` is `commonNbrs n a b c : Set ℕ`. Labels and elements are natural numbers with
  positivity stated as a hypothesis.
- "Contains `K_{s,t}`" is `completeBipartiteGraph (Fin s) (Fin t) ⊑ G`, a copy that need not be
  induced.
- "At most `13` elements" is `S.Finite ∧ S.ncard ≤ 13`.
- The number of edges is `edgeSet.ncard`, and `m^(5/3)` and `m^(2/3)` are real powers.
- Bennett's printed `q^(-λ)` is read as `|q|^(-λ)` for nonzero `q`; replacing `pᵢ, q` by
  `-pᵢ, -q` does not change the fractions, so this is the printed statement for positive `q`.

## What This Work Adds

The new parts are the bound `13`, uniform in the labels, for the large common neighbours of any
three distinct labels in `G_n`, for every nonzero integer `n`; the exclusion of `K_{16,16}`
from every Diophantine graph and the negative answer to Problem 6.5; the bound
`34153 log (2 + |n|)`, which does not depend on the size of the labels; the edge and
colouring bounds for Diophantine graphs; and, for every nonzero
integer `n`, a pair of labels with infinitely many common neighbours, so that the bound fails for
two labels. No earlier result giving the bound `13` or the exclusion of `K_{16,16}` was found in
the searches logged. The searches were bounded.

## Prior Work and Antecedents

- **G. Batta, L. Hajdu and A. Pongrácz**, *"On Diophantine graphs"* (`https://arxiv.org/abs/2410.20120`; J. London Math. Soc., `https://doi.org/10.1112/jlms.70163`). Problem 6.5 asks whether `K_{t,t}` is a subgraph of a Diophantine graph for every `t`. Theorem 2.1(iii) gives, at shift one, infinitely many common neighbours of any two labels with different squarefree parts, in particular `1` and `3`, the case `n = 1` of Theorem 3.
- **M. A. Bennett** (1998), *"On the number of solutions of simultaneous Pell equations"* (`https://doi.org/10.1515/crll.1998.049`), J. reine angew. Math. 498, 173–199. Theorem 3.2 is the hypothesis `BennettTheorem32`.
- **K. M. Tsang and C. H. Yip**, *"Bipartite Diophantine tuples and their applications"* (`https://arxiv.org/abs/2512.03441`). Proposition 3.1 is the growth bound `b₂ < b₁¹²⁰`, proved here as `growth_bound`. The paper leaves boundedness open for squares, and its Theorem 1.4 assumes the ABC conjecture and exponent `k ≥ 3`. Assuming Bennett's theorem, the smaller side is at most `15` for `n = 1` and at most `34153 log (2 + |n|)` for every nonzero `n`, which bounds it at the shifts `1` and `-1` that the paper names.
- **P. X. Gallagher** (1971), *"A larger sieve"* (`https://doi.org/10.4064/aa-18-1-77-81`), Acta Arith. 18, 77–81. `larger_sieve_div` proves the prime-modulus case of Gallagher's Theorem 1 for a nonempty set of integers in `[1, T]`, when the denominator is positive.
- **E. Croot and C. H. Yip**, *"Diophantine tuples and product sets in shifted powers"* (`https://arxiv.org/abs/2504.04354`; J. London Math. Soc., `https://doi.org/10.1112/jlms.70499`). Theorem 2.7 allows squares but bounds the labels by `N`. Lemma 3.4 records the ordered bipartite edge estimate of Bugeaud and Gyarmati, *On generalizations of a problem of Diophantus*, Lemma 4.
- **Y. Bugeaud and K. Gyarmati** (2004), *"On generalizations of a problem of Diophantus"* (`https://doi.org/10.1215/ijm/1258138502`; read in the authors' copy, `https://irma.math.unistra.fr/~bugeaud/travaux/Illinois.pdf`), Illinois J. Math. 48, 1105–1115. Lemma 4 bounds the edges of a bipartite graph with labelled vertices that contains no `K_{r,t}` in which the `r` labels on one side are all smaller than the `t` labels on the other. With `r = 3` and `t = 16`, applied to two copies of `V` joined as in `D(V)`, it gives the edge bound of Theorem 2(iii) from the bound `15` of Theorem 1(b). Lean proves this case directly in `sum_card_lowNbrs_le`; like the proof of Lemma 4, it counts the smaller neighbours of each vertex.
- **C. H. Yip**, *"Multiplicatively reducible subsets of shifted perfect k-th powers and bipartite Diophantine tuples"* (`https://arxiv.org/abs/2312.14450`). Theorem 2.2 is a logarithmic bipartite bound for `k ≥ 3`.
- **C. H. Yip**, *"Multiplicative irreducibility of small perturbations of the set of shifted k-th powers"* (`https://arxiv.org/abs/2501.16620`; Combinatorica 46 (2026), `https://doi.org/10.1007/s00493-025-00193-9`). The methods do not cover `k = 2`. Row C7 of the dated search log `sources/litsearch.md` gives the year 2025 beside this DOI. The journal article appeared in 2026, and 2025 is the year of the preprint.
- **K. M. Tsang and C. H. Yip**, *"An absolute bound for generalized Diophantine tuples over polynomial rings"* (`https://arxiv.org/abs/2607.01165`). Theorem 1.1 is for polynomial rings and exponents `k ≥ 18`.
- **A. Dujella**, *"On the size of Diophantine m-tuples"* (`https://arxiv.org/abs/math/0002088`), Math. Proc. Cambridge Philos. Soc. 132 (2002). Theorem 1 counts large elements of one set in which all pairs satisfy the condition.
- **B. Hu and C. H. Yip**, *Additive and multiplicative irreducibility of arithmetic sets under small perturbations* (arXiv:2612.34858), use spacing for two comparable rows with bounded columns.
- **K. Gyarmati** (2001), *"On a problem of Diophantus"* (`https://www.impan.pl/shop/en/publication/transaction/download/product/82249`, doi:10.4064/aa97-1-3), Acta Arith. 97. Theorem 1(a) bounds the smaller side by `log N / log 2` for squares when the labels are at most `N`.
- **A. Dujella and A. Pethő**, *"A generalization of a theorem of Baker and Davenport"* (Q. J. Math. 49 (1998), 291–306, `https://doi.org/10.1093/qmathj/49.3.291`; read in the authors' copy, headed "Generalization of the theorem of Davenport and Baker", `https://arato.inf.unideb.hu/petho.attila/cikkek/78_DUPE.pdf`). Theorem 1 describes the extensions of the pair `1, 3` at `n = 1`; they give infinitely many common neighbours of `1` and `3`, the case `n = 1` of Theorem 3. Using Pell's equation, `two_labels_common_neighbours` and `two_labels_infinite` extend this infinitude to `1` and `(|n| + 1)² - n` for every nonzero integer `n`.
- **A. Dujella, M. Kazalicki and S. Slijepčević**, *"Determinants and the regularity of Diophantine quadruples"* (`https://hexagonmath.org/pdf/2612.04473v1`, arXiv:2612.32603). Theorem 1.1 concerns quadruples at shift one with all six pairs satisfying the condition.
- **M. Cipu, Y. Fujita and T. Miyazaki** (2018), *"On the number of extensions of a Diophantine triple"* (`https://doi.org/10.1142/S1793042118500549`), Int. J. Number Theory 14. Bounds the extensions of a Diophantine triple at shift one. Only the abstract was read.
- **A. V. Sutherland** (2026), *Verification files for Lean proofs of the Alpöge–Anonymous–Claude results* (`https://math.mit.edu/~drew/alpoge-anon-claude/`). The statement UniformMordellCount checked there, announced by L. Alpöge, an anonymous collaborator and an AI system in December 2026, is a uniform Mordell bound for curves of genus at least two. The product curve has genus two for five labels and genus one for three. Taking the roots separately also permits four labels as in Pineda Montoya. Row C12 of the dated search log `sources/litsearch.md` names only L. Alpöge and an anonymous collaborator for this announcement. The AI system belongs to the credit, as given here.

- **S. Pineda Montoya** (2026), *Shifted perfect powers and the size of Diophantine tuples with varying exponents* (`https://hexagonmath.org/abs/2612.02762v1`). Under rational-point uniformity, Pineda Montoya bounds the number of positive square columns using genus two for five fixed rows and genus five for four.

- **Jingzhi Chen** (2026), *The order of the largest Diophantine tuple with varying perfect-power exponents* (`https://doi.org/10.5281/zenodo.25480955`). Jingzhi Chen also uses genus two for five rows under rational-point uniformity.

- **A. Khare** (2021), *Multiply positive functions, critical exponent phenomena, and the Jain–Karlin–Schoenberg kernel* (`https://arxiv.org/abs/2008.05121v2`). After factoring the 3 × 3 square-root matrix, Jain's nonsingularity criterion (Khare, Proposition 3.1) gives Lemma 2.1. Lean proves this case independently in `sqrtDet_ne_zero` using the algebraic lemma `det_ne_zero_of_sq`. The gap principle also requires the upper bound in Lemma 2.2.

## Verification

```sh
lake exe cache get
lake build NoK1616DiophantineGraphs Challenge Solution
lake env lean NoK1616DiophantineGraphs/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/no-k-16-16-in-diophantine-graphs

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
