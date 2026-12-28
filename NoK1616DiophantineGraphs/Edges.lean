/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Edges and colourings of Diophantine graphs (Theorem 2(iii))

Assume that for all natural numbers `0 < a < b < c` the set of `x ∈ 𝒩_1(a, b, c)` with `c < x`
is finite with at most `15` elements (Theorem 1(b) with the constant `15`, strengthened to `13`
in the library under Bennett's Theorem 3.2). Then for every finite set `V` of positive
integers, with `m = |V|`:

* the Diophantine graph `D(V)` has at most `2m + 15^(1/3) m^(5/3)` edges
  (`diophantineGraph_edges_of`);
* `D(V)` has a proper colouring with some number `k ≤ 5 + 5 m^(2/3)` of colours
  (`diophantineGraph_colorable_of`).

This is Section 5.5 of the proof. For a finite set `W` of positive integers and `v ∈ W`,
`lowNbrs W v` is the set of neighbours of `v` in `G_1` that lie in `W` and are smaller than `v`.
Put `d_v = |lowNbrs W v|`. Under the assumption above, each `3`-subset `{a < b < c}` of `W` lies in
`lowNbrs W v` for at most `15` vertices `v ∈ W`, so `∑_{v ∈ W} C(d_v, 3) ≤ 15 C(|W|, 3)`. Taking
`W = V` gives the bound with `m = |V|`. The written proof then applies Hölder's inequality;
here the same estimate `(∑ w)³ ≤ m² ∑ w³` comes from Mathlib's power-mean inequality
`pow_sum_le_card_mul_sum_pow`. The colouring is the greedy colouring of the written proof, phrased
as an induction that removes a vertex of small degree.
-/

public section

namespace NoK1616DiophantineGraphs

open Finset
open scoped Classical

/-- The neighbours of `v` in `W`, for the graph `G_1`, that are smaller than `v`: the set `S_v`
of Section 5.5 of the proof. -/
noncomputable def lowNbrs (W : Finset ℕ+) (v : ℕ+) : Finset ℕ+ :=
  W.filter (fun u => (shiftGraph 1).Adj v u ∧ u < v)

/-- The neighbours of `v` in `W` for the graph `G_1`. -/
noncomputable def nbrsIn (W : Finset ℕ+) (v : ℕ+) : Finset ℕ+ :=
  W.filter (fun u => (shiftGraph 1).Adj v u)

/-- Section 5.5 of the proof: each edge is counted once in `e = ∑_v d_v`, and twice in the sum of
the degrees. -/
theorem sum_card_nbrsIn (W : Finset ℕ+) :
    ∑ v ∈ W, #(nbrsIn W v) = 2 * ∑ v ∈ W, #(lowNbrs W v) := by
  have hsplit : ∀ v ∈ W, #(nbrsIn W v) = #(lowNbrs W v) +
      #(W.filter (fun u => (shiftGraph 1).Adj v u ∧ ¬ u < v)) := by
    intro v _
    rw [nbrsIn, lowNbrs, ← Finset.filter_filter, ← Finset.filter_filter,
      Finset.card_filter_add_card_filter_not]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, two_mul]
  congr 1
  simp only [lowNbrs, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  have : ((shiftGraph 1).Adj v u ∧ ¬ u < v) ↔ ((shiftGraph 1).Adj u v ∧ v < u) := by
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h.symm, lt_of_le_of_ne (not_lt.mp h') (fun e => h.1 e)⟩
    · rintro ⟨h, h'⟩
      exact ⟨h.symm, not_lt.mpr h'.le⟩
  simp only [this]

/-- A `3`-element set of positive integers, listed in increasing order; used in Section 5.5 of
the proof. -/
theorem exists_lt_lt_of_card_eq_three {T : Finset ℕ+} (hT : #T = 3) :
    ∃ a b c : ℕ+, a < b ∧ b < c ∧ T = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
  have key : ∀ a b c : ℕ+, a < b → b < c → ∀ T' : Finset ℕ+,
      (∀ w, w ∈ T' ↔ w = a ∨ w = b ∨ w = c) → ∃ a b c : ℕ+, a < b ∧ b < c ∧ T' = {a, b, c} :=
    fun a b c hab hbc T' h => ⟨a, b, c, hab, hbc, by ext w; simp [h]⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact key x y z h1 h3 _ (by intro w; simp)
  · exact key x z y h2 h3 _ (by intro w; simp; tauto)
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact key z x y h2 h1 _ (by intro w; simp; tauto)
  · exact key y x z h1 h2 _ (by intro w; simp; tauto)
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact key y z x h3 h2 _ (by intro w; simp; tauto)
  · exact key z y x h3 h1 _ (by intro w; simp; tauto)

/-- Section 5.5 of the proof: a `3`-subset of `W` lies in `S_v` for at most `15` vertices `v`, by
Theorem 1(b). -/
theorem card_filter_subset_lowNbrs_le
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (W T : Finset ℕ+) (hT : #T = 3) :
    #(W.filter (fun v => T ⊆ lowNbrs W v)) ≤ 15 := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_lt_lt_of_card_eq_three hT
  obtain ⟨hfin, hcard⟩ := h1b a b c a.pos (PNat.coe_lt_coe _ _ |>.mpr hab)
    (PNat.coe_lt_coe _ _ |>.mpr hbc)
  set F := W.filter (fun v => {a, b, c} ⊆ lowNbrs W v)
  have hsub : ((F.image PNat.val : Finset ℕ) : Set ℕ) ⊆
      {x ∈ commonNbrs 1 (a : ℕ) (b : ℕ) (c : ℕ) | (c : ℕ) < x} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' := (Finset.mem_filter.mp hv).2
    have hmem : ∀ u ∈ ({a, b, c} : Finset ℕ+), (shiftGraph 1).Adj v u ∧ u < v := by
      intro u hu
      exact (Finset.mem_filter.mp (hv' hu)).2
    obtain ⟨⟨-, ha⟩, -⟩ := hmem a (by simp)
    obtain ⟨⟨-, hb⟩, -⟩ := hmem b (by simp)
    obtain ⟨⟨-, hc⟩, hcv⟩ := hmem c (by simp)
    refine ⟨⟨v.pos, ?_, ?_, ?_⟩, PNat.coe_lt_coe _ _ |>.mpr hcv⟩
    · simpa [mul_comm] using ha
    · simpa [mul_comm] using hb
    · simpa [mul_comm] using hc
  calc #F = #(F.image PNat.val) := (Finset.card_image_of_injective _ PNat.coe_injective).symm
    _ = ((F.image PNat.val : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin
    _ ≤ 15 := hcard

/-- Section 5.5 of the proof, for the vertex set `W`: `∑_{v ∈ W} C(d_v, 3) ≤ 15 C(|W|, 3)`. -/
theorem sum_choose_lowNbrs_le
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (W : Finset ℕ+) :
    ∑ v ∈ W, (#(lowNbrs W v)).choose 3 ≤ 15 * (#W).choose 3 := by
  have h1 : ∀ v ∈ W, (#(lowNbrs W v)).choose 3 =
      ∑ T ∈ W.powersetCard 3, if T ⊆ lowNbrs W v then 1 else 0 := by
    intro v _
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨h.trans (Finset.filter_subset _ _), h'⟩, h⟩
    · rintro ⟨⟨_, h'⟩, h⟩
      exact ⟨h, h'⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.card_powersetCard, mul_comm,
    Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_le_sum (fun T hT => ?_)
  rw [← Finset.card_filter]
  exact card_filter_subset_lowNbrs_le h1b W T (Finset.mem_powersetCard.mp hT).2

/-- Section 5.5 of the proof: `(d - 2)₊³ ≤ 6 C(d, 3)`. -/
theorem sub_two_pow_three_le (d : ℕ) : (d - 2) ^ 3 ≤ 6 * d.choose 3 := by
  have h : d.descFactorial 3 = 6 * d.choose 3 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  rw [pow_three]
  exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) (by omega))

/-- Section 5.5 of the proof: `6 C(m, 3) ≤ m³`. -/
theorem six_mul_choose_three_le (m : ℕ) : 6 * m.choose 3 ≤ m ^ 3 := by
  have h : m.descFactorial 3 = 6 * m.choose 3 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  rw [← h]
  exact Nat.descFactorial_le_pow m 3

/-- The last step of the edge bound in Section 5.5 of the proof: a cube root. -/
theorem le_cbrt_of_pow_three_le {S M : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) (h : S ^ 3 ≤ 15 * M ^ 5) :
    S ≤ (15 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((5 : ℝ) / 3) := by
  have hS' : S = (S ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [one_div, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.pow_rpow_inv_natCast hS
      (by norm_num)]
  rw [hS']
  calc (S ^ 3) ^ ((1 : ℝ) / 3) ≤ (15 * M ^ 5) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (15 : ℝ) ^ ((1 : ℝ) / 3) * M ^ ((5 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [show (M ^ 5 : ℝ) = M ^ ((5 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_mul hM]
        norm_num

/-- Section 5.5 of the proof: `∑_v d_v ≤ 2m + 15^(1/3) m^(5/3)`. -/
theorem sum_card_lowNbrs_le
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (W : Finset ℕ+) :
    ((∑ v ∈ W, #(lowNbrs W v) : ℕ) : ℝ) ≤
      2 * #W + (15 : ℝ) ^ ((1 : ℝ) / 3) * (#W : ℝ) ^ ((5 : ℝ) / 3) := by
  set w : ℕ+ → ℕ := fun v => #(lowNbrs W v) - 2
  have hcube : ∑ v ∈ W, w v ^ 3 ≤ 15 * #W ^ 3 := by
    calc ∑ v ∈ W, w v ^ 3 ≤ ∑ v ∈ W, 6 * (#(lowNbrs W v)).choose 3 :=
          Finset.sum_le_sum (fun v _ => sub_two_pow_three_le _)
      _ = 6 * ∑ v ∈ W, (#(lowNbrs W v)).choose 3 := by rw [Finset.mul_sum]
      _ ≤ 6 * (15 * (#W).choose 3) := Nat.mul_le_mul le_rfl (sum_choose_lowNbrs_le h1b W)
      _ = 15 * (6 * (#W).choose 3) := by ring
      _ ≤ 15 * #W ^ 3 := Nat.mul_le_mul le_rfl (six_mul_choose_three_le _)
  have hle : ∑ v ∈ W, #(lowNbrs W v) ≤ 2 * #W + ∑ v ∈ W, w v := by
    calc ∑ v ∈ W, #(lowNbrs W v) ≤ ∑ v ∈ W, (2 + w v) :=
          Finset.sum_le_sum (fun v _ => by simp only [w]; omega)
      _ = 2 * #W + ∑ v ∈ W, w v := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  have hpm : (∑ v ∈ W, (w v : ℝ)) ^ 3 ≤ (#W : ℝ) ^ 2 * ∑ v ∈ W, (w v : ℝ) ^ 3 :=
    pow_sum_le_card_mul_sum_pow (fun v _ => by positivity) 2
  have hcube' : ∑ v ∈ W, (w v : ℝ) ^ 3 ≤ 15 * (#W : ℝ) ^ 3 := by exact_mod_cast hcube
  have h5 : (∑ v ∈ W, (w v : ℝ)) ^ 3 ≤ 15 * (#W : ℝ) ^ 5 := by
    calc _ ≤ (#W : ℝ) ^ 2 * ∑ v ∈ W, (w v : ℝ) ^ 3 := hpm
      _ ≤ (#W : ℝ) ^ 2 * (15 * (#W : ℝ) ^ 3) := by gcongr
      _ = 15 * (#W : ℝ) ^ 5 := by ring
  have hroot := le_cbrt_of_pow_three_le (by positivity) (by positivity) h5
  have hle' : ((∑ v ∈ W, #(lowNbrs W v) : ℕ) : ℝ) ≤ 2 * #W + ∑ v ∈ W, (w v : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Section 5.5 of the proof: the number of edges of `D(V)` is `e = ∑_v d_v`. -/
theorem edgeSet_ncard_eq (V : Finset ℕ+) :
    (diophantineGraph V).edgeSet.ncard = ∑ v ∈ V, #(lowNbrs V v) := by
  set G := diophantineGraph V
  have hdeg : ∀ v : (V : Set ℕ+), G.degree v = #(nbrsIn V v.1) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter, nbrsIn, Finset.card_filter]
    exact Finset.sum_finset_coe (fun u => if (shiftGraph 1).Adj v.1 u then 1 else 0) V
  have h2 := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg] at h2
  rw [Finset.sum_finset_coe (fun v => #(nbrsIn V v)) V, sum_card_nbrsIn] at h2
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- **Theorem 2(iii), edges.** Assume that for all natural numbers `0 < a < b < c` the elements
of `𝒩_1(a, b, c)` larger than `c` form a finite set with at most `15` elements. Then for every
finite set `V` of positive integers, with `m = |V|`, the Diophantine graph `D(V)` has at most
`2m + 15^(1/3) m^(5/3)` edges. -/
theorem diophantineGraph_edges_of
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (V : Finset ℕ+) :
    ((diophantineGraph V).edgeSet.ncard : ℝ) ≤
      2 * V.card + (15 : ℝ) ^ ((1 : ℝ) / 3) * (V.card : ℝ) ^ ((5 : ℝ) / 3) := by
  rw [edgeSet_ncard_eq]
  exact sum_card_lowNbrs_le h1b V

/-- The constant of the colouring bound in Section 5.5 of the proof: `2 · 15^(1/3) ≤ 5`. -/
theorem two_mul_cbrt_fifteen_le : 2 * (15 : ℝ) ^ ((1 : ℝ) / 3) ≤ 5 := by
  have h : (15 : ℝ) ^ ((1 : ℝ) / 3) ≤ ((5 / 2 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [one_div, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h
  linarith

/-- Section 5.5 of the proof: the vertex of small degree, found by averaging, that the colouring
removes. -/
theorem exists_small_degree
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (V W : Finset ℕ+) (hWV : W ⊆ V) (hW : W.Nonempty) :
    ∃ v ∈ W, (#(nbrsIn W v) : ℝ) ≤ 4 + 5 * (#V : ℝ) ^ ((2 : ℝ) / 3) := by
  set w : ℝ := ((#W : ℕ) : ℝ)
  have hw : 0 < w := by simp only [w]; exact_mod_cast hW.card_pos
  have hwm : w ≤ #V := by simp only [w]; exact_mod_cast Finset.card_le_card hWV
  set B : ℝ := 4 + 2 * (15 : ℝ) ^ ((1 : ℝ) / 3) * w ^ ((2 : ℝ) / 3)
  have hsum : ∑ v ∈ W, (#(nbrsIn W v) : ℝ) ≤ ∑ v ∈ W, B := by
    have h1 : ∑ v ∈ W, (#(nbrsIn W v) : ℝ) = 2 * ((∑ v ∈ W, #(lowNbrs W v) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_card_nbrsIn]; push_cast; ring
    have h2 := sum_card_lowNbrs_le h1b W
    have h53 : w ^ ((5 : ℝ) / 3) = w ^ ((2 : ℝ) / 3) * w := by
      rw [show (5 : ℝ) / 3 = 2 / 3 + 1 by norm_num, Real.rpow_add hw, Real.rpow_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    change 2 * _ ≤ w * B
    rw [h53] at h2
    simp only [B]
    nlinarith
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le hW hsum
  refine ⟨v, hv, hle.trans ?_⟩
  simp only [B]
  have h23 : w ^ ((2 : ℝ) / 3) ≤ (#V : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hw.le hwm (by norm_num)
  have hc := two_mul_cbrt_fifteen_le
  have hpos : 0 ≤ w ^ ((2 : ℝ) / 3) := by positivity
  have hpos' : 0 ≤ (15 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  nlinarith

/-- **Theorem 2(iii), chromatic number.** Assume that for all natural numbers `0 < a < b < c`
the elements of `𝒩_1(a, b, c)` larger than `c` form a finite set with at most `15` elements.
Then for every finite set `V` of positive integers, with `m = |V|`, the Diophantine graph `D(V)`
has a proper colouring with some number `k ≤ 5 + 5 m^(2/3)` of colours. -/
theorem diophantineGraph_colorable_of
    (h1b : ∀ a b c : ℕ, 0 < a → a < b → b < c →
      {x ∈ commonNbrs 1 a b c | c < x}.Finite ∧ {x ∈ commonNbrs 1 a b c | c < x}.ncard ≤ 15)
    (V : Finset ℕ+) :
    ∃ k : ℕ, (k : ℝ) ≤ 5 + 5 * (V.card : ℝ) ^ ((2 : ℝ) / 3) ∧
      (diophantineGraph V).Colorable k := by
  set k : ℕ := ⌊4 + 5 * (#V : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hk0 : (0 : ℝ) ≤ 4 + 5 * (#V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hcol : ∀ W ⊆ V, ∃ f : ℕ+ → Fin (k + 1),
      ∀ u ∈ W, ∀ u' ∈ W, (shiftGraph 1).Adj u u' → f u ≠ f u' := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
      intro hWV
      rcases W.eq_empty_or_nonempty with rfl | hW
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := exists_small_degree h1b V W hWV hW
      have hdegk : #(nbrsIn W v) ≤ k := Nat.le_floor hdeg
      obtain ⟨f', hf'⟩ := ih (W.erase v) (Finset.erase_ssubset hv)
        ((Finset.erase_subset _ _).trans hWV)
      have hlt : #((nbrsIn W v).image f') < #(Finset.univ : Finset (Fin (k + 1))) := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans hdegk)
      obtain ⟨col, -, hcolv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨Function.update f' v col, ?_⟩
      intro u hu u' hu' hadj
      by_cases huv : u = v
      · subst huv
        have hu'v : u' ≠ u := fun e => hadj.1 e.symm
        rw [Function.update_self, Function.update_of_ne hu'v]
        intro e
        apply hcolv
        rw [e]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu', hadj⟩)
      · by_cases hu'v : u' = v
        · subst hu'v
          rw [Function.update_self, Function.update_of_ne huv]
          intro e
          apply hcolv
          rw [← e]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hadj.symm⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hu'v]
          exact hf' u (Finset.mem_erase.mpr ⟨huv, hu⟩) u' (Finset.mem_erase.mpr ⟨hu'v, hu'⟩)
            hadj
  obtain ⟨f, hf⟩ := hcol V subset_rfl
  refine ⟨k + 1, ?_, ⟨SimpleGraph.Coloring.mk (fun u => f u.1) ?_⟩⟩
  · push_cast
    have := Nat.floor_le hk0
    linarith
  · intro u u' h
    exact hf u.1 u.2 u'.1 u'.2 h

end NoK1616DiophantineGraphs
