/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.Defs
public import Mathlib.NumberTheory.Pell
public import Mathlib.Order.Preorder.Finite

/-!
# Two labels can have infinitely many common neighbours

For every nonzero integer `n`, put `p = |n|` and `b = (p + 1)² - n`. Then `b > 1`, `b` is not a
square, and there are infinitely many positive integers `x` with `x + n` and `bx + n` both
squares. So `1` and `b` have infinitely many common neighbours in `G_n`, infinitely many of
them larger than both `1` and `b`, and infinitely many larger than `max {b, (10 |n|)⁶}`. The
proof starts from `(X, Y) = (p + p² - n, p)`, a solution of `X² - bY² = n (1 - b)`, and moves
along the solutions with a nontrivial solution of Pell's equation `U² - bV² = 1`; each solution
gives `x = Y² - n`. This is Theorem 3 of the proof.
-/

public section

namespace NoK1616DiophantineGraphs

open scoped SimpleGraph

/-- Theorem 3 of the proof: the label `b` is at least `3` and is not a square. -/
theorem twoLabel_b_facts (n : ℤ) (hn : n ≠ 0) :
    3 ≤ ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ ¬ IsSquare (((n.natAbs : ℤ) + 1) ^ 2 - n) := by
  set p : ℤ := (n.natAbs : ℤ) with hp
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Int.natAbs_pos.mpr hn
  have hnp : n ≤ p := by rw [hp, Int.natCast_natAbs]; exact le_abs_self n
  have hnp' : -p ≤ n := by rw [hp, Int.natCast_natAbs]; exact neg_abs_le n
  refine ⟨by nlinarith, ?_⟩
  rintro ⟨r, hr⟩
  have hq : ((p + 1) - |r|) * ((p + 1) + |r|) = n := by
    have : |r| * |r| = r * r := abs_mul_abs_self r
    nlinarith
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hne : (p + 1) - |r| ≠ 0 := by
    intro h; rw [h, zero_mul] at hq; exact hn hq.symm
  have habs : |n| = p := by rw [hp, Int.natCast_natAbs]
  have h1 : |n| = abs ((p + 1) - |r|) * ((p + 1) + |r|) := by
    rw [← hq, abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ (p + 1) + |r|)]
  have h2 : 1 ≤ abs ((p + 1) - |r|) := Int.one_le_abs hne
  nlinarith

/-- The recursion of Theorem 3 of the proof: `(X₀, Y₀)` at step `0`, and
`(X, Y) ↦ (UX + bVY, VX + UY)` from each step to the next. The proof starts it at
`(p + p² - n, p)` with a solution `(U, V)` of Pell's equation `U² - bV² = 1`. -/
def twoLabelSeq (b U V X₀ Y₀ : ℤ) : ℕ → ℤ × ℤ
  | 0 => (X₀, Y₀)
  | k + 1 => (U * (twoLabelSeq b U V X₀ Y₀ k).1 + b * V * (twoLabelSeq b U V X₀ Y₀ k).2,
      V * (twoLabelSeq b U V X₀ Y₀ k).1 + U * (twoLabelSeq b U V X₀ Y₀ k).2)

/-- Theorem 3 of the proof: at step `k` the recursion gives `Xₖ > 0`, `Yₖ ≥ k + 1` and
`Xₖ² - bYₖ² = X₀² - bY₀²`. -/
theorem twoLabelSeq_spec (b U V X₀ Y₀ : ℤ) (hb : 0 < b) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U ^ 2 - b * V ^ 2 = 1) (hX₀ : 0 < X₀) (hY₀ : 1 ≤ Y₀) (k : ℕ) :
    0 < (twoLabelSeq b U V X₀ Y₀ k).1 ∧ (k : ℤ) + 1 ≤ (twoLabelSeq b U V X₀ Y₀ k).2 ∧
      (twoLabelSeq b U V X₀ Y₀ k).1 ^ 2 - b * (twoLabelSeq b U V X₀ Y₀ k).2 ^ 2 =
        X₀ ^ 2 - b * Y₀ ^ 2 := by
  induction k with
  | zero => simp [twoLabelSeq, hX₀, hY₀]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set X := (twoLabelSeq b U V X₀ Y₀ k).1
    set Y := (twoLabelSeq b U V X₀ Y₀ k).2
    simp only [twoLabelSeq]
    have hY : 0 < Y := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · push_cast
      nlinarith
    · rw [← h3]
      linear_combination (X ^ 2 - b * Y ^ 2) * hUV

/-- Theorem 3 of the proof: above every bound there is a natural number `x` with `x + n` and
`bx + n` both squares. -/
theorem twoLabel_exists_gt (n : ℤ) (hn : n ≠ 0) (M : ℕ) :
    ∃ x : ℕ, M < x ∧ IsSquare ((1 : ℤ) * x + n) ∧
      IsSquare ((((n.natAbs : ℤ) + 1) ^ 2 - n) * x + n) := by
  obtain ⟨hb3, hbsq⟩ := twoLabel_b_facts n hn
  set p : ℤ := (n.natAbs : ℤ) with hp
  set b : ℤ := (p + 1) ^ 2 - n with hbdef
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Int.natAbs_pos.mpr hn
  have hnp : n ≤ p := by rw [hp, Int.natCast_natAbs]; exact le_abs_self n
  obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (by omega : 0 < b) hbsq
  have hV : 1 ≤ |y| := Int.one_le_abs hy
  have hUV : |x| ^ 2 - b * |y| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hxy
  have hU : 1 ≤ |x| := by
    have : 1 ≤ |x| ^ 2 := by nlinarith
    nlinarith [abs_nonneg x]
  have hX₀ : 0 < p + p ^ 2 - n := by nlinarith
  obtain ⟨hX, hY, hval⟩ := twoLabelSeq_spec b |x| |y| (p + p ^ 2 - n) p (by omega) hU hV hUV
    hX₀ hp1 (M + n.natAbs)
  set X := (twoLabelSeq b |x| |y| (p + p ^ 2 - n) p (M + n.natAbs)).1
  set Y := (twoLabelSeq b |x| |y| (p + p ^ 2 - n) p (M + n.natAbs)).2
  have hYp : (M : ℤ) + p + 1 ≤ Y := by
    have hpn : p = |n| := by rw [hp, Int.natCast_natAbs]
    push_cast at hY; rw [hpn]; linarith
  have hw : (M : ℤ) < Y ^ 2 - n := by nlinarith
  refine ⟨(Y ^ 2 - n).toNat, ?_, ?_, ?_⟩
  · omega
  · refine ⟨Y, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · refine ⟨X, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    have hstart : (p + p ^ 2 - n) ^ 2 - b * p ^ 2 = n * (1 - b) := by
      rw [hbdef]; ring
    linear_combination -(hval + hstart)

/-- **Theorem 3, in `G_n`.** For every nonzero integer `n` the positive integer
`b = (|n| + 1)² - n` is larger than `1`, the vertices `1` and `b` have infinitely many common
neighbours in `G_n`, and infinitely many of them are larger than both `1` and `b`. -/
theorem two_labels_common_neighbours (n : ℤ) (hn : n ≠ 0) :
    ∃ b : ℕ+, (b : ℤ) = ((n.natAbs : ℤ) + 1) ^ 2 - n ∧ 1 < b ∧
      ((shiftGraph n).commonNeighbors 1 b).Infinite ∧
      {x | x ∈ (shiftGraph n).commonNeighbors 1 b ∧ 1 < x ∧ b < x}.Infinite := by
  obtain ⟨hb3, -⟩ := twoLabel_b_facts n hn
  set B : ℤ := ((n.natAbs : ℤ) + 1) ^ 2 - n with hB
  have hBpos : 0 < B.toNat := by omega
  refine ⟨⟨B.toNat, hBpos⟩, ?_, ?_, ?_⟩
  · simp only [PNat.mk_coe]; omega
  · exact (PNat.coe_lt_coe _ _).1 (by simp only [PNat.one_coe, PNat.mk_coe]; omega)
  have key : {x | x ∈ (shiftGraph n).commonNeighbors 1 ⟨B.toNat, hBpos⟩ ∧ 1 < x ∧
      ⟨B.toNat, hBpos⟩ < x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x, hx, h1, h2⟩ := twoLabel_exists_gt n hn ((a : ℕ) + B.toNat)
    have hx0 : 0 < x := by omega
    refine ⟨⟨x, hx0⟩, ?_, ?_⟩
    · have h1x : (1 : ℕ+) < ⟨x, hx0⟩ :=
        (PNat.coe_lt_coe _ _).1 (by simp only [PNat.one_coe, PNat.mk_coe]; omega)
      have hBx : (⟨B.toNat, hBpos⟩ : ℕ+) < ⟨x, hx0⟩ :=
        (PNat.coe_lt_coe _ _).1 (by simp only [PNat.mk_coe]; omega)
      refine ⟨?_, h1x, hBx⟩
      refine (SimpleGraph.mem_commonNeighbors (G := shiftGraph n)).2 ⟨⟨h1x.ne, ?_⟩, ⟨hBx.ne, ?_⟩⟩
      · simpa using h1
      · have : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg (by omega)
        show IsSquare (((B.toNat : ℕ) : ℤ) * ((x : ℕ) : ℤ) + n)
        rw [this, hB]; exact h2
    · exact (PNat.coe_lt_coe _ _).1 (by simp only [PNat.mk_coe]; omega)
  refine ⟨Set.Infinite.mono (fun x hx => hx.1) key, key⟩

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
  obtain ⟨hb3, -⟩ := twoLabel_b_facts n hn
  set B : ℤ := ((n.natAbs : ℤ) + 1) ^ 2 - n with hB
  have hBc : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have key : {x : ℕ | max B.toNat ((10 * n.natAbs) ^ 6) < x ∧ IsSquare ((1 : ℤ) * x + n) ∧
      IsSquare ((B.toNat : ℤ) * x + n)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x, hx, h1, h2⟩ :=
      twoLabel_exists_gt n hn (a + max B.toNat ((10 * n.natAbs) ^ 6))
    refine ⟨x, ⟨by omega, h1, by rw [hBc]; exact h2⟩, by omega⟩
  refine ⟨B.toNat, hBc, by omega, key, Set.Infinite.mono ?_ key⟩
  intro x hx
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩

end NoK1616DiophantineGraphs
