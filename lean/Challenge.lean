module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Partition.Finpartition

public section

/-!
# A sharp frequency bound for weighted union-closed families

A finite family `F` of finite sets is *union-closed* if `A ∪ B ∈ F` for all `A, B ∈ F`. Its union is written
`F.sup id`. Frankl's conjecture says that if `F` has a nonempty member, then some element of the union lies in at
least half of the members. The conjecture is open and is not proved here.

This file states what is proved instead. Give every element `a` a real weight `x a`, and every member `A` of `F`
the product of the weights of its elements, times a positive factor `v A` that does not decrease when `A` grows.
Let `s = 1.549595...` be the solution of `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1` with
`s ≥ 3 / 2`. If all weights `x a` are larger than `s`, then for some element `a` of the union, the members that
contain `a` have at least the share `x a / (1 + x a)` of the total weight (`theoremA`). With weights `x a = 1` and
`v = 1` this would be Frankl's conjecture. For the family of all subsets of a finite set there is equality
(`bound_attained`), so the share cannot be improved. It is not claimed that `s` is the smallest possible bound for
the weights.

For weights that are at least `2.29316...` Theorem A is due to Andres Aguilera (*Biased sampling and products of
frequencies in intersection-closed families*, 2026, doi:10.5281/zenodo.25533525).

The statements use only notions from Mathlib. The numbering is that of the paper with the same title.
-/

open Finset

namespace WeightedUnionClosed

variable {α : Type*} [DecidableEq α]

/-- The equation `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1` has exactly one solution `s ≥ 3 / 2`.
The paper calls it `s_*`. -/
theorem threshold_existsUnique :
    ∃! s : ℝ, 3 / 2 ≤ s ∧ s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1 := by
  sorry

/-- The solution `s ≥ 3 / 2` of `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1` is `1.549595...`. -/
theorem threshold_bounds (s : ℝ) (hs : 3 / 2 ≤ s)
    (h : s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1) : 1.549595 < s ∧ s < 1.549596 := by
  sorry

/-- **Theorem A.** Let `s ≥ 3 / 2` be the solution of `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1`.
Let `F` be a finite union-closed family of finite sets with a nonempty member, let `x a > s` for every element `a`
of the union, and let `v` be positive and increasing on `F`. The weight of a member `A` is `v A` times the product
of the weights `x i` of its elements. Then for some element `a` of the union, the members that contain `a` have at
least the share `x a / (1 + x a)` of the total weight. -/
theorem theoremA (s : ℝ) (hs : 3 / 2 ≤ s) (h : s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1)
    (F : Finset (Finset α)) (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nontrivial : ∃ A ∈ F, A.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ F.sup id, s < x a)
    (v : Finset α → ℝ) (v_pos : ∀ A ∈ F, 0 < v A) (v_mono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → v A ≤ v B) :
    ∃ a ∈ F.sup id,
      x a / (1 + x a) * ∑ A ∈ F, v A * ∏ i ∈ A, x i ≤ ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i := by
  sorry

/-- **Theorem A, the case of equality.** Under the assumptions of Theorem A the inequality is strict for some element
of the union, unless `v` is constant on `F` and `F` consists of all subsets of its union. -/
theorem theoremA_strict (s : ℝ) (hs : 3 / 2 ≤ s)
    (h : s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1)
    (F : Finset (Finset α)) (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nontrivial : ∃ A ∈ F, A.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ F.sup id, s < x a)
    (v : Finset α → ℝ) (v_pos : ∀ A ∈ F, 0 < v A) (v_mono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → v A ≤ v B) :
    (∃ a ∈ F.sup id,
      x a / (1 + x a) * ∑ A ∈ F, v A * ∏ i ∈ A, x i < ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i) ∨
    ((∀ A ∈ F, ∀ B ∈ F, v A = v B) ∧ F = (F.sup id).powerset) := by
  sorry

/-- The share in Theorem A is best possible: for the family of all subsets of a finite set `S` and any positive
weights, the subsets that contain `a` have exactly the share `x a / (1 + x a)` of the total weight, for every
`a ∈ S`. -/
theorem bound_attained (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 < x a) (a : α) (ha : a ∈ S) :
    ∑ A ∈ S.powerset with a ∈ A, ∏ i ∈ A, x i = x a / (1 + x a) * ∑ A ∈ S.powerset, ∏ i ∈ A, x i := by
  sorry

/-- **Corollary 1.1**, the case in which all weights are `2`. Let `F` be a finite union-closed family of finite sets
with a nonempty member. Then some element `a` of the union belongs to `A` for at least two thirds of the pairs
`(A, B)` with `A ∈ F` and `B ⊆ A`. -/
theorem corollary_1_1 (F : Finset (Finset α)) (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nontrivial : ∃ A ∈ F, A.Nonempty) :
    ∃ a ∈ F.sup id, (2 / 3 : ℚ) * #{p ∈ F ×ˢ (F.sup id).powerset | p.2 ⊆ p.1} ≤
      #{p ∈ F ×ˢ (F.sup id).powerset | p.2 ⊆ p.1 ∧ a ∈ p.1} := by
  sorry

/-- **Corollary 1.2**, a case of Frankl's conjecture. Let `F` be a finite union-closed family of finite sets with
a nonempty member. Let the union of `F` be partitioned into classes with at least two elements each, such that it
depends only on the classes that a set meets whether the set belongs to `F`. Then some element of the union lies
in at least half of the members of `F`. The weights in the proof are at least `3`, so this already
follows from Aguilera's theorem. -/
theorem corollary_1_2 (F : Finset (Finset α)) (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nontrivial : ∃ A ∈ F, A.Nonempty) (P : Finpartition (F.sup id)) (hP : ∀ C ∈ P.parts, 2 ≤ #C)
    (hF : ∀ A ⊆ F.sup id, ∀ B ⊆ F.sup id,
      (∀ C ∈ P.parts, (A ∩ C).Nonempty ↔ (B ∩ C).Nonempty) → (A ∈ F ↔ B ∈ F)) :
    ∃ a ∈ F.sup id, (#F : ℚ) / 2 ≤ #{A ∈ F | a ∈ A} := by
  sorry

end WeightedUnionClosed
