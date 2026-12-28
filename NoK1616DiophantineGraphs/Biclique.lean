/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoK1616DiophantineGraphs.ThreeLabels
public import NoK1616DiophantineGraphs.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Theorem 2(i): no `K_{16,16}` in `G_1` or in any Diophantine graph

Assume Bennett's Theorem 3.2 (`BennettTheorem32`). Two finite sets of positive integers with at
least `16` elements each cannot have `xy + 1` a square for all `x` in the first and `y` in the
second (`no_square_product_sets_of_le`); the sets need not be disjoint, since `x² + 1` is never a
square for `x > 0`. Hence `G_1` contains no copy of `K_{s,t}` for `s, t ≥ 16`
(`shiftGraph_one_free_of`), nor does any Diophantine graph `D(V)` (`diophantineGraph_free_of`),
and the answer to Problem 6.5 of Batta, Hajdu and Pongrácz is negative
(`problem_6_5_negative_of`). This is Section 5.1 of the proof: if `a₃` and `b₃` are the third
smallest elements of the two sets and `a₃ < b₃`, the at least `14` elements of the second set that
are at least `b₃` exceed `a₃` and lie in `𝒩_1(a₁, a₂, a₃)`, against Theorem 1(b).
-/

public section

namespace NoK1616DiophantineGraphs

open scoped SimpleGraph

/-- Section 5.1 of the proof: the two sets cannot share their third smallest element, because
`x² + 1` is not a square for `x > 0`. -/
theorem not_isSquare_mul_self_add_one {x : ℕ} (hx : 0 < x) : ¬ IsSquare ((x : ℤ) * x + 1) := by
  rintro ⟨r, hr⟩
  have hr' : |r| * |r| = (x : ℤ) * x + 1 := by rw [abs_mul_abs_self]; exact hr.symm
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have h0 : 0 ≤ |r| := abs_nonneg r
  rcases le_or_gt |r| x with h | h
  · nlinarith
  · have : (x : ℤ) + 1 ≤ |r| := h
    nlinarith

/-- Section 5.1 of the proof, when the third smallest element of `A` is below that of `B`. -/
theorem biclique_core (hB : BennettTheorem32) (A B : Finset ℕ) (hBc : 16 ≤ B.card)
    (hApos : ∀ x ∈ A, 0 < x) (hBpos : ∀ y ∈ B, 0 < y)
    (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + 1)) (a₁ a₂ a₃ : ℕ) (h₁ : a₁ ∈ A)
    (h₂ : a₂ ∈ A) (h₃ : a₃ ∈ A) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (b₁ b₂ b₃ : ℕ)
    (hsmB : ∀ s ∈ B, s < b₃ → s = b₁ ∨ s = b₂) (hab : a₃ < b₃) : False := by
  have hcard := card_filter_ge_third B b₁ b₂ b₃ hsmB
  have hle := finset_card_le_of_subset_set
    (common_neighbours_shift_one_le_thirteen hB a₁ a₂ a₃ (hApos a₁ h₁) h12 h23)
    (B.filter (fun s => b₃ ≤ s)) (by
      intro y hy
      obtain ⟨hyB, hy3⟩ := Finset.mem_filter.1 hy
      exact ⟨⟨hBpos y hyB, hsq a₁ h₁ y hyB, hsq a₂ h₂ y hyB, hsq a₃ h₃ y hyB⟩,
        lt_of_lt_of_le hab hy3⟩)
  omega

/-- **Theorem 2(i), sets of at least sixteen.** Assume Bennett's Theorem 3.2. There are no two
finite sets `A`, `B` of positive integers with at least `16` elements each such that `xy + 1` is
a square for every `x` in `A` and `y` in `B`. The sets are not required to be disjoint. -/
theorem no_square_product_sets_of_le (hB : BennettTheorem32) (A B : Finset ℕ)
    (hAc : 16 ≤ A.card) (hBc : 16 ≤ B.card) (hApos : ∀ x ∈ A, 0 < x) (hBpos : ∀ y ∈ B, 0 < y)
    (hsq : ∀ x ∈ A, ∀ y ∈ B, IsSquare ((x : ℤ) * y + 1)) : False := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, h12, h23, hsmA⟩ := exists_three_smallest A (by omega)
  obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, k12, k23, hsmB⟩ := exists_three_smallest B (by omega)
  rcases lt_trichotomy a₃ b₃ with h | h | h
  · exact biclique_core hB A B hBc hApos hBpos hsq a₁ a₂ a₃ h₁ h₂ h₃ h12 h23 b₁ b₂ b₃ hsmB h
  · subst h
    exact not_isSquare_mul_self_add_one (hApos a₃ h₃) (hsq a₃ h₃ a₃ k₃)
  · refine biclique_core hB B A hAc hBpos hApos (fun y hy x hx => ?_) b₁ b₂ b₃ k₁ k₂ k₃ k12 k23
      a₁ a₂ a₃ hsmA h
    rw [mul_comm]; exact hsq x hx y hy

/-- **Theorem 2(i), for `G_1`.** Assume Bennett's Theorem 3.2. For all natural numbers
`s, t ≥ 16`, the graph `G_1` contains no copy of `K_{s,t}`. -/
theorem shiftGraph_one_free_of (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t) :
    ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ shiftGraph 1 := by
  rintro ⟨f⟩
  set g : Fin s ⊕ Fin t → ℕ := fun v => ((f.toHom v : ℕ+) : ℕ) with hg
  have ginj : Function.Injective g := fun u v h => f.injective (PNat.coe_injective h)
  refine no_square_product_sets_of_le hB (Finset.univ.image (fun i => g (Sum.inl i)))
    (Finset.univ.image (fun j => g (Sum.inr j))) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => g (Sum.inl i)) from
      ginj.comp Sum.inl_injective)]; simpa using hs
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun j => g (Sum.inr j)) from
      ginj.comp Sum.inr_injective)]; simpa using ht
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact PNat.pos _
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact PNat.pos _
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (Sum.inl i) (Sum.inr j) := by
      simp [completeBipartiteGraph_adj]
    exact (f.toHom.map_adj hadj).2

/-- **Theorem 2(i), for Diophantine graphs.** Assume Bennett's Theorem 3.2. For all natural
numbers `s, t ≥ 16` and every finite set `V` of positive integers, the Diophantine graph `D(V)`
contains no copy of `K_{s,t}`. -/
theorem diophantineGraph_free_of (hB : BennettTheorem32) (s t : ℕ) (hs : 16 ≤ s) (ht : 16 ≤ t)
    (V : Finset ℕ+) : ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ diophantineGraph V := fun h =>
  shiftGraph_one_free_of hB s t hs ht
    (h.trans ⟨SimpleGraph.Copy.induce (shiftGraph 1) (V : Set ℕ+)⟩)

/-- **Theorem 2(i), Problem 6.5.** Assume Bennett's Theorem 3.2. It is false that for every
positive integer `t` some Diophantine graph `D(V)` contains a copy of `K_{t,t}`. -/
theorem problem_6_5_negative_of (hB : BennettTheorem32) :
    ¬ ∀ t : ℕ, 0 < t → ∃ V : Finset ℕ+,
      completeBipartiteGraph (Fin t) (Fin t) ⊑ diophantineGraph V := by
  intro h
  obtain ⟨V, hV⟩ := h 16 (by norm_num)
  exact diophantineGraph_free_of hB 16 16 le_rfl le_rfl V hV

end NoK1616DiophantineGraphs
