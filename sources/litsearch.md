# Search log

> This package omits the external script described here.

Claim: No Diophantine graph contains K_{16,16}: three labels have at most 13 large common neighbours
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T02:04:18Z | arxiv |  |  | all:"Diophantine graphs" AND all:"bipartite" |  | 0 | error: export.arxiv.org stopped until 2026-12-25T02:12:45Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-25T02:04:49Z | hexagon |  |  | Diophantine graphs complete bipartite square products | 0 | 0 | records/20261225T020449Z-hexagon-diophantine-graphs-complete-bipartite-sq.json |
| 2026-12-25T02:05:26Z | datacite |  |  | Batta AND (conjecture OR Diophantine) | 2 | 2 | records/20261225T020526Z-datacite-batta-and-conjecture-or-diophantine.json |
| 2026-12-25T02:06:23Z | oeis |  |  | Diophantine triples | 10+ | 10 | records/20261225T020623Z-oeis-diophantine-triples.json |
| 2026-12-25T02:06:57Z | scholar |  | novelty | simultaneous Pell equations uniform bounds integral solutions shifted squares |  | 10 | records/20261225T020654Z-scholar-simultaneous-pell-equations-uniform-boun.json |
| 2026-12-25T02:07:25Z | core |  | novelty | Zarankiewicz forbidden bicliques incidence matrix shifted square products | 8804653 | 10 | records/20261225T020723Z-core-zarankiewicz-forbidden-bicliques-inciden.json |
| 2026-12-25T02:08:44Z | datacite |  |  | Diophantine AND "1,3,8" AND quadruple | 0 | 0 | records/20261225T020844Z-datacite-diophantine-and-1-3-8-and-quadruple.json |
| 2026-12-25T02:09:06Z | datacite |  |  | Diophantine AND "1,8,15" AND quadruple | 0 | 0 | records/20261225T020906Z-datacite-diophantine-and-1-8-15-and-quadruple.json |
| 2026-12-25T02:09:52Z | datacite |  |  | "bipartite Diophantine tuples" | 2 | 2 | records/20261225T020952Z-datacite-bipartite-diophantine-tuples.json |
| 2026-12-25T02:10:20Z | datacite |  |  | "Diophantine graphs" | 8 | 8 | records/20261225T021020Z-datacite-diophantine-graphs.json |
| 2026-12-25T02:11:13Z | hexagon |  |  | 1,3,120 Diophantine triple Kedlaya Dujella Petho extension | 0 | 0 | records/20261225T021113Z-hexagon-1-3-120-diophantine-triple-kedlaya-dujel.json |
| 2026-12-25T02:11:35Z | hexagon |  |  | 1,3,8 Diophantine triple Baker Davenport extension | 0 | 0 | records/20261225T021135Z-hexagon-1-3-8-diophantine-triple-baker-davenport.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | arXiv:2410.20120 | On Diophantine graphs — arXiv:2410.20120 | relative | Problem 6.5, PDF p. 15 “Is 𝐾𝑡,𝑡 a subgraph of a Diophantine graph for all 𝑡 ∈ N?” Batta, Hajdu and Pongrácz pose the ordinary subgraph question. Their Section 2.2 explains the conditional edge consequence. |
| C2 | web | arXiv:2512.03441 | Bipartite Diophantine tuples and their applications — arXiv:2512.03441 | relative | PDF p. 2 before Theorem 1.1 and Question 1.3 “when k = 2, we do not know any upper bound on ℓ.” Tsang and Yip leave boundedness open even for shifts ±1. Theorem 1.4 assumes ABC and k≥3. |
| C3 | web | https://www.math.ubc.ca/~bennett/paper10.pdf | On the number of solutions of simultaneous Pell equations — 10.1515/crll.1998.049 | relative | PDF pp. 1, 3–4, Theorems 1.1–1.2 “possess at most three solutions in positive integers” Bennett requires both right sides to be one for this bound. With shared root u²=ax+n the transformed equations (av)²−ab u²=an(a−b) and its c analogue have distinct nonzero right sides varying with the labels. Theorem 1.2 depends on their size and prime divisors. |
| C4 | web | arXiv:2607.01165 | An absolute bound for generalized Diophantine tuples over polynomial rings — arXiv:2607.01165 | relative | Theorem 1.1, PDF p. 2 “Let F be an algebraically closed field of characteristic 0, let k ≥ 18” Tsang and Yip study polynomial tuples with a scalar-family exception. The exponent excludes squares and their nonconstant cross-ratio method excludes constant labels. |
| C5 | web | arXiv:2410.20120; doi:10.1112/jlms.70163 | G. Batta, L. Hajdu, A. Pongracz, On Diophantine graphs, arXiv:2410.20120; J. London Math. Soc., doi:10.1112/jlms.70163 (2025) | relative | Problem 6.5, arXiv PDF p. 15 “Is 𝐾𝑡,𝑡 a subgraph of a Diophantine graph for all 𝑡 ∈ N?” The same posing paper asks about all t. It gives no exclusion at 16 or ordered three-row estimate. |
| C6 | web | arXiv:2504.04354; doi:10.1112/jlms.70499 | E. Croot, C. H. Yip, Diophantine tuples and product sets in shifted powers, arXiv:2504.04354; J. London Math. Soc., doi:10.1112/jlms.70499 | relative | Theorem 2.7, PDF p. 6 and journal §2.2 “either \|A\| ≤ L1 log log N or” Croot and Yip permit k=2 with labels bounded by N and the second alternative is a power of log N. Theorems 2.5–2.6 require k≥3. Corollary 4.5 bounds density using a clique exclusion, which permits complete bipartite graphs. |
| C7 | web | arXiv:2501.16620; doi:10.1007/s00493-025-00193-9 | C. H. Yip, Multiplicative irreducibility of small perturbations of the set of shifted k-th powers, doi:10.1007/s00493-025-00193-9 (2025) | relative | Theorem 1.3 and following discussion, PDF p. 2 “Our proof techniques cannot handle the case k = 2 in Theorem 1.2.” Yip treats near equality to an infinite shifted power set for k≥3. Even irreducibility would not control arbitrary finite product subsets. |
| C8 | web | https://www.impan.pl/shop/en/publication/transaction/download/product/82249 | K. Gyarmati, On a problem of Diophantus, Acta Arith. 97 (2001) | relative | Theorem 1(a), PDF p. 2 “If A, B ⊆ {1, . . . , N} and ab + 1 is a kth power for all” Gyarmati bounds the smaller side by log N / log 2 for squares. N bounds the labels and cannot be fixed from the shift. The full paper supersedes the zbMATH review for this comparison. |
| C9 | web | 10.4064/aa-18-1-77-81 | P. X. Gallagher, A larger sieve, Acta Arith. 18 (1971) 77-81 | relative | Theorem 1, formula (2), PDF p. 1, printed p. 77 “then the number of integers which remain in any interval of length N is at most” Gallagher gives a quotient involving the retained residue counts for prime powers and log N, provided the denominator is positive. The requisite residue estimates and control beyond the interval are separate problems. |
| C10 | web | arXiv:math/0002088 | A. Dujella, On the size of Diophantine m-tuples, Math. Proc. Cambridge Philos. Soc. 132 (2002) | relative | Definition of Aₙ and Theorem 1, PDF pp. 2–3 “An ≤ 21 for all nonzero integers n.” Dujella counts elements at least \|n\|³ in a single pairwise D(n) set. Neither side of the proposed rectangle needs internal edges. |
| C11 | web | https://api.openaire.eu/search/publications?doi=10.1142%2FS1793042118500549&format=json | M. Cipu, Y. Fujita, T. Miyazaki, On the number of extensions of a Diophantine triple, Int. J. Number Theory 14 (2018) | relative | abstract only “In this paper, we show that the number is at most eight.” Cipu, Fujita and Miyazaki (abstract only, OpenAIRE original JATS description) bound larger extensions of an existing Diophantine triple at shift one, requiring the three internal edges absent from the general hypotheses. |
| C12 | web | https://math.mit.edu/~drew/alpoge-anon-claude/ | L. Alpoge and an anonymous collaborator, UniformMordellCount (uniform Mordell bound as Lean statements), announced 7 Dec 2026, math.mit.edu/~drew/alpoge-anon-claude/ | relative | Project 08, UniformMordellCount.lean lines 18 and 57–58 “2 ≤ C.genus →” Alpöge and collaborator bound point counts by degreeBound evaluated at genus plus field degree. Five labels give a squarefree quintic and a genus-two curve over Q, hence a qualitative bound, but three labels yield a genus-one cubic. This does not furnish 13, 16 or the stated logarithmic constant. |
| C13 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/yip-2309.10950-rem3.1/TARGET.md | Yip 2309.10950 rem3.1 | irrelevant | TARGET.md lines 171–182, Remark 3.3 in v2 “restricted sumsets, GPS(q,2), Paley sum graph” The refuter entry asks about sums of distinct field elements in a quadratic residue set for odd square q≥49. It does not treat integer products plus a shift. |
| C14 | web | https://arato.inf.unideb.hu/petho.attila/cikkek/78_DUPE.pdf | Generalization of the theorem of Davenport and Baker | relative | Theorem 1, PDF p. 1 “then d ∈ {0, ck−1, ck+1}.” Dujella and Pethő give c₀=0, c₁=8, c₂=120, c₃=1680 for the pair 1,3. Their family also supplies infinitely many common neighbours for Theorem 3 at n=1 only. |
| C15 | web | arXiv:2312.14450 | Multiplicatively reducible subsets of shifted perfect k-th powers and bipartite Diophantine tuples | relative | Theorem 2.2, PDF p. 3 “Let k ≥ 3. As \|n\| → ∞” Yip’s logarithmic bipartite estimate excludes k=2. |
| C16 | web | https://hexagonmath.org/pdf/2612.04473v1 | Determinants and the regularity of Diophantine quadruples | relative | Theorem 1.1, PDF p. 3 “There is no irregular Diophantine quadruple” Dujella, Kazalicki and Slijepčević claim regularity at shift one with all six edges. A common neighbour alone supplies only three. |
| C17 | datacite | 10.5281/zenodo.23682069 | A Logarithmic Upper Bound for Diameters of Finite Diophantine Graphs | irrelevant | DataCite description “by constructing explicit paths to a fixed finite subgraph.” Connectivity and diameter of initial segments do not bound common neighbours of triples. |

## Unavailable

## Not searched

- export.arxiv.org was in a 429 cooldown until 2026-12-25T02:12:45Z. Used web fallback and direct arXiv papers. Unindexed seminars and print-only monographs were outside coverage.
- The Zenodo diameter record was screened through its DataCite description only. The Springer and Wiley links did not all yield journal PDFs. Used the named preprints and checked the Wiley text of Croot–Yip.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Integral points on simultaneous Pell equations. For integers 0<a<b<c and nonzero integer n impose bu²−av²=(b−a)n and cu²−aw²=(c−a)n with nonnegative integer roots. Count distinct positive integral x=(u²−n)/a above max(c,(10|n|)^6), or above c for n=1. The bound is 13. Dropping w gives infinitely many x>b for a=1 and b=(|n|+1)^2−n.

B. Extremal incidence theory. In the positive integer matrix M(i,j)=1 iff ij+n is an integer square (zero allowed), any three distinct rows have at most 13 shared ones in columns above the same cutoff. Every finite all-one rectangle including possible diagonal entries has smaller dimension ≤34153 ln(2+|n|). At n=1 disjoint 16 by 16 rectangles are excluded and each m-row principal simple graph has ≤2m+15^(1/3)m^(5/3) edges and χ≤5+5m^(2/3).

- A searched Scholar for “simultaneous Pell equations uniform bounds integral solutions shifted squares”. Ten hits included Bennett, whose general bound varies with the two right sides.
- B searched CORE for “Zarankiewicz forbidden bicliques incidence matrix shifted square products”. Ten returned records concerned general bicliques or other settings. No shifted-square specialization appeared.

## arXiv (web search fallback)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-25T02:05Z | site:arxiv.org "Diophantine graphs" "bipartite" | 2 | ok |

## Additional searches

The two Hexagon queries for 1,3,8 and 1,3,120 were repeated verbatim on the web. The former led to the regularity preprint and the latter to the Dujella–Pethő family. Web searches for "Diophantine graphs" "Problem 6.5" bipartite Yip 2026 complete graphs and "Bipartite Diophantine tuples" squares 2026 "graphs" K t t problem Batta were supplemented by direct PDF searches. The two site-restricted fallback hits were unrelated.
