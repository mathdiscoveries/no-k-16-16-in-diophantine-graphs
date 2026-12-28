/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Determinant
public import NoK1616DiophantineGraphs.Growth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases

/-!
# Theorem 1: at most thirteen large common neighbours of three labels

Assume Bennett's Theorem 3.2 (`BennettTheorem32`). For a nonzero integer `n` and natural numbers
`0 < a < b < c`, the elements of `𝒩_n(a, b, c)` above `H = max {c, (10 |n|)⁶}` form a finite set
with at most `13` elements (`common_neighbours_le_thirteen`, Proposition 4.1 of the proof); and
for `n = 1` the elements of `𝒩_1(a, b, c)` above `c` form a finite set with at most `13`
elements (`common_neighbours_shift_one_le_thirteen`, Proposition 4.2). Since `13 < 15 < 19`, the
bounds `19` and `15` of Theorem 1 and of Remark 4.3 follow (`common_neighbours_le_nineteen`,
`common_neighbours_shift_one_le_fifteen`).

Fourteen such elements `x₀ < ⋯ < x₁₃` would satisfy the gap principle (Corollary 2.3) on each
consecutive triple and the growth bound `x₁₃ < x₆¹²⁰` (Corollary 3.3); the exponent chains of
Section 4 contradict this. The chains are run in natural numbers: the first phase tracks powers
of `H` (or of `7` and `c`), the second phase tracks the tenth powers `x_k¹⁰` against powers of
`d = x₆`, which replaces the real exponents `3.9, 6.8, …, 209.8` of the written proof by the
integers `39, 68, …, 2098`.
-/

public section

namespace NoK1616DiophantineGraphs

/-! ## The exponent chains -/

/-- Proposition 4.1 of the proof, first phase: one step `x_k > x_i³ x_j / H²` of the chain of
powers of `H`. -/
theorem chain_step_H {H xi xj xk ei ej ek : ℕ} (hH : 0 < H) (hi : H ^ ei ≤ xi) (hj : H ^ ej ≤ xj)
    (hk : xi ^ 3 * xj < H ^ 2 * xk) (he : 3 * ei + ej = ek + 2) : H ^ ek < xk := by
  have h1 : H ^ (ek + 2) ≤ xi ^ 3 * xj := by
    rw [← he, pow_add, mul_comm 3 ei, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hi 3) hj
  have h2 : H ^ ek * H ^ 2 < xk * H ^ 2 := by
    rw [← pow_add]; linarith [mul_comm (H ^ 2) xk]
  exact Nat.lt_of_mul_lt_mul_right h2

/-- Proposition 4.2 of the proof, first phase: one step `x_k > 7 x_i³ x_j / c` of the chain of
products `7^f c^e`. -/
theorem chain_step_c {c xi xj xk fi fj fk ei ej ek : ℕ} (hc : 0 < c) (hi : 7 ^ fi * c ^ ei ≤ xi)
    (hj : 7 ^ fj * c ^ ej ≤ xj) (hk : 7 * xi ^ 3 * xj < c * xk) (hf : 3 * fi + fj + 1 = fk)
    (he : 3 * ei + ej = ek + 1) : 7 ^ fk * c ^ ek < xk := by
  have h1 : c * (7 ^ fk * c ^ ek) ≤ 7 * xi ^ 3 * xj := by
    calc c * (7 ^ fk * c ^ ek) = 7 * (7 ^ fi * c ^ ei) ^ 3 * (7 ^ fj * c ^ ej) := by
          rw [← hf]
          have : c * c ^ ek = c ^ (3 * ei + ej) := by rw [he, pow_succ, mul_comm]
          calc c * (7 ^ (3 * fi + fj + 1) * c ^ ek)
              = 7 ^ (3 * fi + fj + 1) * (c * c ^ ek) := by ring
            _ = 7 ^ (3 * fi + fj + 1) * c ^ (3 * ei + ej) := by rw [this]
            _ = _ := by ring
      _ ≤ 7 * xi ^ 3 * xj := by gcongr
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hk)

/-- Section 4 of the proof, second phase: one step `x_k > x_i³ x_j d^(-1/10)` of the chain, in
tenth powers. -/
theorem chain_step_d {d xi xj xk ei ej ek : ℕ} (hi : d ^ ei ≤ xi ^ 10) (hj : d ^ ej ≤ xj ^ 10)
    (hk : xi ^ 30 * xj ^ 10 < d * xk ^ 10) (he : 3 * ei + ej = ek + 1) : d ^ ek < xk ^ 10 := by
  have h1 : d ^ (ek + 1) ≤ xi ^ 30 * xj ^ 10 := by
    rw [← he, pow_add, mul_comm 3 ei, pow_mul, show xi ^ 30 = (xi ^ 10) ^ 3 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hi 3) hj
  have h2 : d * d ^ ek < d * xk ^ 10 := by rw [← pow_succ']; exact lt_of_le_of_lt h1 hk
  exact Nat.lt_of_mul_lt_mul_left h2

/-- Section 4 of the proof, second phase: from `x₆ = d < x₇` the chain gives `x₁₃¹⁰ > d²⁰⁹⁸`,
which contradicts `x₁₃ < d¹²⁰`. -/
theorem chain_phase_two (d : ℕ) (hd : 1 ≤ d) (x : ℕ → ℕ) (h6 : x 6 = d) (h67 : x 6 < x 7)
    (hgap : ∀ i, 6 ≤ i → i + 2 < 14 → x i ^ 30 * x (i + 1) ^ 10 < d * x (i + 2) ^ 10)
    (hb : x 13 < d ^ 120) : False := by
  have e6 : d ^ 10 ≤ x 6 ^ 10 := by rw [h6]
  have e7 : d ^ 10 ≤ x 7 ^ 10 := Nat.pow_le_pow_left (h6 ▸ h67.le) 10
  have e8 := chain_step_d e6 e7 (hgap 6 le_rfl (by norm_num)) (by norm_num : 3 * 10 + 10 = 39 + 1)
  have e9 := chain_step_d e7 e8.le (hgap 7 (by norm_num) (by norm_num))
    (by norm_num : 3 * 10 + 39 = 68 + 1)
  have e10 := chain_step_d e8.le e9.le (hgap 8 (by norm_num) (by norm_num))
    (by norm_num : 3 * 39 + 68 = 184 + 1)
  have e11 := chain_step_d e9.le e10.le (hgap 9 (by norm_num) (by norm_num))
    (by norm_num : 3 * 68 + 184 = 387 + 1)
  have e12 := chain_step_d e10.le e11.le (hgap 10 (by norm_num) (by norm_num))
    (by norm_num : 3 * 184 + 387 = 938 + 1)
  have e13 := chain_step_d e11.le e12.le (hgap 11 (by norm_num) (by norm_num))
    (by norm_num : 3 * 387 + 938 = 2098 + 1)
  have h1 : x 13 ^ 10 < (d ^ 120) ^ 10 := Nat.pow_lt_pow_left hb (by norm_num)
  have h2 : (d ^ 120) ^ 10 ≤ d ^ 2098 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hd (by norm_num)
  have e13' : d ^ 2098 < x 13 ^ 10 := e13
  omega

/-- **The chain of Proposition 4.1.** Let `H ≥ 1` and let `x₀, …, x₁₃` be natural numbers with
`x₀, x₁ > H`, `x₆ < x₇`, `x_i³ x_{i+1} < H² x_{i+2}` for `i ≤ 11`, and `x₁₃ < x₆¹²⁰` whenever
`x₆ > H²²`. These conditions are contradictory. -/
theorem chain_H (H : ℕ) (hH : 1 ≤ H) (x : ℕ → ℕ) (h0 : H < x 0) (h1 : H < x 1)
    (h67 : x 6 < x 7) (hgap : ∀ i, i + 2 < 14 → x i ^ 3 * x (i + 1) < H ^ 2 * x (i + 2))
    (hb : H ^ 22 < x 6 → x 13 < x 6 ^ 120) : False := by
  have hH0 : 0 < H := hH
  have e0 : H ^ 1 ≤ x 0 := by rw [pow_one]; exact h0.le
  have e1 : H ^ 1 ≤ x 1 := by rw [pow_one]; exact h1.le
  have e2 := chain_step_H hH0 e0 e1 (hgap 0 (by norm_num)) (by norm_num : 3 * 1 + 1 = 2 + 2)
  have e3 := chain_step_H hH0 e1 e2.le (hgap 1 (by norm_num)) (by norm_num : 3 * 1 + 2 = 3 + 2)
  have e4 := chain_step_H hH0 e2.le e3.le (hgap 2 (by norm_num)) (by norm_num : 3 * 2 + 3 = 7 + 2)
  have e5 := chain_step_H hH0 e3.le e4.le (hgap 3 (by norm_num))
    (by norm_num : 3 * 3 + 7 = 14 + 2)
  have e6 := chain_step_H hH0 e4.le e5.le (hgap 4 (by norm_num))
    (by norm_num : 3 * 7 + 14 = 33 + 2)
  -- `d = x₆ > H³³`
  set d := x 6 with hd
  have hH22 : H ^ 22 < d := lt_of_le_of_lt (Nat.pow_le_pow_right hH (by norm_num)) e6
  have hH20 : H ^ 20 < d := lt_of_le_of_lt (Nat.pow_le_pow_right hH (by norm_num)) e6
  have hd1 : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) hH20
  have hpos : ∀ i, i + 2 < 14 → 0 < x (i + 2) := by
    intro i hi
    have := hgap i hi
    rcases Nat.eq_zero_or_pos (x (i + 2)) with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  refine chain_phase_two d hd1 x rfl h67 ?_ (hb hH22)
  intro i _ hi
  have hk := hgap i hi
  have hxk := hpos i hi
  calc x i ^ 30 * x (i + 1) ^ 10 = (x i ^ 3 * x (i + 1)) ^ 10 := by ring
    _ < (H ^ 2 * x (i + 2)) ^ 10 := Nat.pow_lt_pow_left hk (by norm_num)
    _ = H ^ 20 * x (i + 2) ^ 10 := by ring
    _ < d * x (i + 2) ^ 10 := Nat.mul_lt_mul_of_pos_right hH20 (by positivity)

/-- **The chain of Proposition 4.2.** Let `c ≥ 1` and let `x₀, …, x₁₃` be natural numbers with
`x₀, x₁ > c`, `x₆ < x₇`, `7 x_i³ x_{i+1} < c x_{i+2}` for `i ≤ 11`, and `x₁₃ < x₆¹²⁰` whenever
`x₆ > 9²⁷ c¹⁷`. These conditions are contradictory. -/
theorem chain_c (c : ℕ) (hc : 1 ≤ c) (x : ℕ → ℕ) (h0 : c < x 0) (h1 : c < x 1)
    (h67 : x 6 < x 7) (hgap : ∀ i, i + 2 < 14 → 7 * x i ^ 3 * x (i + 1) < c * x (i + 2))
    (hb : 9 ^ 27 * c ^ 17 < x 6 → x 13 < x 6 ^ 120) : False := by
  have hc0 : 0 < c := hc
  have e0 : 7 ^ 0 * c ^ 1 ≤ x 0 := by simpa using h0.le
  have e1 : 7 ^ 0 * c ^ 1 ≤ x 1 := by simpa using h1.le
  have e2 := chain_step_c hc0 e0 e1 (hgap 0 (by norm_num)) (by norm_num : 3 * 0 + 0 + 1 = 1)
    (by norm_num : 3 * 1 + 1 = 3 + 1)
  have e3 := chain_step_c hc0 e1 e2.le (hgap 1 (by norm_num)) (by norm_num : 3 * 0 + 1 + 1 = 2)
    (by norm_num : 3 * 1 + 3 = 5 + 1)
  have e4 := chain_step_c hc0 e2.le e3.le (hgap 2 (by norm_num))
    (by norm_num : 3 * 1 + 2 + 1 = 6) (by norm_num : 3 * 3 + 5 = 13 + 1)
  have e5 := chain_step_c hc0 e3.le e4.le (hgap 3 (by norm_num))
    (by norm_num : 3 * 2 + 6 + 1 = 13) (by norm_num : 3 * 5 + 13 = 27 + 1)
  have e6 := chain_step_c hc0 e4.le e5.le (hgap 4 (by norm_num))
    (by norm_num : 3 * 6 + 13 + 1 = 32) (by norm_num : 3 * 13 + 27 = 65 + 1)
  set d := x 6 with hd
  have hc17 : c ^ 17 ≤ c ^ 65 := Nat.pow_le_pow_right hc (by norm_num)
  have hc10 : c ^ 10 ≤ c ^ 65 := Nat.pow_le_pow_right hc (by norm_num)
  have h97 : 9 ^ 27 < 7 ^ 32 := by norm_num
  have hbig : 9 ^ 27 * c ^ 17 < d := by
    calc 9 ^ 27 * c ^ 17 < 7 ^ 32 * c ^ 65 :=
          Nat.mul_lt_mul_of_lt_of_le h97 hc17 (by positivity)
      _ < d := e6
  have hc10d : c ^ 10 < d := by
    calc c ^ 10 ≤ 7 ^ 32 * c ^ 65 := le_trans hc10 (Nat.le_mul_of_pos_left _ (by positivity))
      _ < d := e6
  have hd1 : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) hc10d
  have hpos : ∀ i, i + 2 < 14 → 0 < x (i + 2) := by
    intro i hi
    have := hgap i hi
    rcases Nat.eq_zero_or_pos (x (i + 2)) with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  refine chain_phase_two d hd1 x rfl h67 ?_ (hb hbig)
  intro i _ hi
  have hk := hgap i hi
  have hxk := hpos i hi
  calc x i ^ 30 * x (i + 1) ^ 10 ≤ 7 ^ 10 * (x i ^ 30 * x (i + 1) ^ 10) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ = (7 * x i ^ 3 * x (i + 1)) ^ 10 := by ring
    _ < (c * x (i + 2)) ^ 10 := Nat.pow_lt_pow_left hk (by norm_num)
    _ = c ^ 10 * x (i + 2) ^ 10 := by ring
    _ < d * x (i + 2) ^ 10 := Nat.mul_lt_mul_of_pos_right hc10d (by positivity)

/-! ## Fourteen elements give a contradiction -/

/-- Section 4 of the proof: fourteen elements of a set of natural numbers, listed increasingly. -/
theorem exists_increasing_of_card (F : Finset ℕ) (hF : F.card = 14) :
    ∃ x : ℕ → ℕ, (∀ i, i < 14 → x i ∈ F) ∧ ∀ i j, i < j → j < 14 → x i < x j := by
  set e := F.orderEmbOfFin hF
  refine ⟨fun i => if h : i < 14 then e ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    exact F.orderEmbOfFin_mem hF _
  · intro i j hij hj
    simp only [hj, lt_trans hij hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)

/-- Proposition 4.1 of the proof: no fourteen elements of `𝒩_n(a, b, c)` exceed
`max {c, (10 |n|)⁶}`. -/
theorem no_fourteen_large (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (F : Finset ℕ) (hF : F.card = 14)
    (hFS : ∀ x ∈ F, x ∈ commonNbrs n a b c ∧ max c ((10 * n.natAbs) ^ 6) < x) : False := by
  obtain ⟨x, hxF, hxlt⟩ := exists_increasing_of_card F hF
  set H := max c ((10 * n.natAbs) ^ 6) with hHdef
  have hn' : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hH : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) (le_max_right _ _)
  have hmem : ∀ i, i < 14 → x i ∈ commonNbrs n a b c := fun i hi => (hFS _ (hxF i hi)).1
  have hgt : ∀ i, i < 14 → H < x i := fun i hi => (hFS _ (hxF i hi)).2
  refine chain_H H hH x (hgt 0 (by norm_num)) (hgt 1 (by norm_num))
    (hxlt 6 7 (by norm_num) (by norm_num)) ?_ ?_
  · intro i hi
    have hax : 2 * n.natAbs ≤ a * x i := by
      have h1 : 2 * n.natAbs ≤ (10 * n.natAbs) ^ 6 := by
        calc 2 * n.natAbs ≤ 10 * n.natAbs := by omega
          _ ≤ (10 * n.natAbs) ^ 6 := Nat.le_self_pow (by norm_num) _
      have h2 : (10 * n.natAbs) ^ 6 ≤ H := le_max_right _ _
      have h3 : x i ≤ a * x i := Nat.le_mul_of_pos_left _ ha
      have h4 := hgt i (by omega)
      omega
    exact ((gap_principle_a_consequences n hn a b c (x i) (x (i + 1)) (x (i + 2)) ha hab hbc
      (hxlt _ _ (by omega) (by omega)) (hxlt _ _ (by omega) hi) (hmem i (by omega))
      (hmem _ (by omega)) (hmem _ hi) hax).2 (hgt i (by omega))).1
  · intro h22
    exact commonNbrs_growth hB n hn a b c (x 6) (x 13) ha hab hbc (hmem 6 (by norm_num))
      (hmem 13 (by norm_num)) (hxlt 6 13 (by norm_num) (by norm_num))
      (growth_hyp_of_H n hn c (x 6) (ha.trans (hab.trans hbc)) h22)

/-- Proposition 4.2 of the proof: no fourteen elements of `𝒩_1(a, b, c)` exceed `c`. -/
theorem no_fourteen_shift_one (hB : BennettTheorem32) (a b c : ℕ) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (F : Finset ℕ) (hF : F.card = 14)
    (hFS : ∀ x ∈ F, x ∈ commonNbrs 1 a b c ∧ c < x) : False := by
  obtain ⟨x, hxF, hxlt⟩ := exists_increasing_of_card F hF
  have hc : 1 ≤ c := by omega
  have hmem : ∀ i, i < 14 → x i ∈ commonNbrs 1 a b c := fun i hi => (hFS _ (hxF i hi)).1
  have hgt : ∀ i, i < 14 → c < x i := fun i hi => (hFS _ (hxF i hi)).2
  refine chain_c c hc x (hgt 0 (by norm_num)) (hgt 1 (by norm_num))
    (hxlt 6 7 (by norm_num) (by norm_num)) ?_ ?_
  · intro i hi
    exact (gap_principle_b_consequences a b c (x i) (x (i + 1)) (x (i + 2)) ha hab hbc
      (hxlt _ _ (by omega) (by omega)) (hxlt _ _ (by omega) hi) (hmem i (by omega))
      (hmem _ (by omega)) (hmem _ hi)).2.1
  · intro hbig
    exact commonNbrs_growth hB 1 one_ne_zero a b c (x 6) (x 13) ha hab hbc
      (hmem 6 (by norm_num)) (hmem 13 (by norm_num)) (hxlt 6 13 (by norm_num) (by norm_num))
      (growth_hyp_shift_one c (x 6) hbig)

/-- Section 4 of the proof: from the absence of fourteen elements to the bound `13`. -/
theorem finite_ncard_le_of_no_fourteen (S : Set ℕ)
    (h : ∀ F : Finset ℕ, F.card = 14 → (∀ x ∈ F, x ∈ S) → False) : S.Finite ∧ S.ncard ≤ 13 := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hF⟩ := Set.Infinite.exists_subset_card_eq hinf 14
    exact h F hF (fun x hx => hFS hx)
  refine ⟨hfin, ?_⟩
  by_contra hlt
  push Not at hlt
  rw [Set.ncard_eq_toFinset_card S hfin] at hlt
  obtain ⟨F, hFS, hF⟩ := Finset.exists_subset_card_eq (show 14 ≤ hfin.toFinset.card by omega)
  exact h F hF (fun x hx => (Set.Finite.mem_toFinset hfin).1 (hFS hx))

/-! ## Theorem 1 -/

/-- **Theorem 1(a) with `13` (Proposition 4.1).** Assume Bennett's Theorem 3.2. Let `n` be a
nonzero integer and `0 < a < b < c` natural numbers. The elements of `𝒩_n(a, b, c)` that exceed
`max {c, (10 |n|)⁶}` form a finite set with at most `13` elements. -/
theorem common_neighbours_le_thirteen (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c : ℕ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 13 :=
  finite_ncard_le_of_no_fourteen _ fun F hF hFS =>
    no_fourteen_large hB n hn a b c ha hab hbc F hF hFS

/-- **Theorem 1(b) with `13` (Proposition 4.2).** Assume Bennett's Theorem 3.2. For natural
numbers `0 < a < b < c`, the elements of `𝒩_1(a, b, c)` that exceed `c` form a finite set with
at most `13` elements. -/
theorem common_neighbours_shift_one_le_thirteen (hB : BennettTheorem32) (a b c : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 13 :=
  finite_ncard_le_of_no_fourteen _ fun F hF hFS =>
    no_fourteen_shift_one hB a b c ha hab hbc F hF hFS

/-- **Theorem 1(a) with `19`.** Assume Bennett's Theorem 3.2. Let `n` be a nonzero integer and
`0 < a < b < c` natural numbers. The elements of `𝒩_n(a, b, c)` that exceed
`max {c, (10 |n|)⁶}` form a finite set with at most `19` elements. It follows from the bound
`13`, and replaces the cruder chain of Remark 4.3. -/
theorem common_neighbours_le_nineteen (hB : BennettTheorem32) (n : ℤ) (hn : n ≠ 0) (a b c : ℕ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.Finite ∧
      {x ∈ commonNbrs n a b c | max c ((10 * n.natAbs) ^ 6) < x}.ncard ≤ 19 :=
  let h := common_neighbours_le_thirteen hB n hn a b c ha hab hbc
  ⟨h.1, h.2.trans (by norm_num)⟩

/-- **Theorem 1(b) with `15`.** Assume Bennett's Theorem 3.2. For natural numbers `0 < a < b < c`,
the elements of `𝒩_1(a, b, c)` that exceed `c` form a finite set with at most `15` elements. It
follows from the bound `13`, and replaces the cruder chain of Remark 4.3. -/
theorem common_neighbours_shift_one_le_fifteen (hB : BennettTheorem32) (a b c : ℕ) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) :
    {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15 :=
  let h := common_neighbours_shift_one_le_thirteen hB a b c ha hab hbc
  ⟨h.1, h.2.trans (by norm_num)⟩

end NoK1616DiophantineGraphs
