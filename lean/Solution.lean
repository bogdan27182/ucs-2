module

public import WeightedUnionClosed

public section

/-!
# The proofs of the statements in `Challenge.lean`

Every theorem below has the same statement as the theorem with the same name in `Challenge.lean`.
-/

open Finset

namespace WeightedUnionClosed

variable {α : Type*} [DecidableEq α]

/-- The equation `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1` has exactly one solution `s ≥ 3 / 2`.
The paper calls it `s_*`. -/
theorem threshold_existsUnique :
    ∃! s : ℝ, 3 / 2 ≤ s ∧ s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1 := by
  exact crit_existsUnique

/-- The solution `s ≥ 3 / 2` of `s ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1` is `1.549595...`. -/
theorem threshold_bounds (s : ℝ) (hs : 3 / 2 ≤ s)
    (h : s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2)) = 1) : 1.549595 < s ∧ s < 1.549596 := by
  exact crit_bounds hs h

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
  exact weights_le hs h F union_closed nontrivial x hx v v_pos v_mono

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
  obtain ⟨A, hA, -⟩ := nontrivial
  exact (weights_strict hs h F union_closed ⟨A, hA⟩ x hx v v_pos v_mono).imp_right And.symm

/-- The share in Theorem A is best possible: for the family of all subsets of a finite set `S` and any positive
weights, the subsets that contain `a` have exactly the share `x a / (1 + x a)` of the total weight, for every
`a ∈ S`. -/
theorem bound_attained (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 < x a) (a : α) (ha : a ∈ S) :
    ∑ A ∈ S.powerset with a ∈ A, ∏ i ∈ A, x i = x a / (1 + x a) * ∑ A ∈ S.powerset, ∏ i ∈ A, x i := by
  exact powerset_share S x a ha (hx a ha)

/-- **Corollary 1.1**, the case in which all weights are `2`. Let `F` be a finite union-closed family of finite sets
with a nonempty member. Then some element `a` of the union belongs to `A` for at least two thirds of the pairs
`(A, B)` with `A ∈ F` and `B ⊆ A`. -/
theorem corollary_1_1 (F : Finset (Finset α)) (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nontrivial : ∃ A ∈ F, A.Nonempty) :
    ∃ a ∈ F.sup id, (2 / 3 : ℚ) * #{p ∈ F ×ˢ (F.sup id).powerset | p.2 ⊆ p.1} ≤
      #{p ∈ F ×ˢ (F.sup id).powerset | p.2 ⊆ p.1 ∧ a ∈ p.1} := by
  have hcount : ∀ P : Finset α → Prop, ∀ [DecidablePred P],
      #{p ∈ F ×ˢ (F.sup id).powerset | p.2 ⊆ p.1 ∧ P p.1} = ∑ A ∈ F with P A, 2 ^ #A := fun P _ => by
    rw [card_filter, sum_product, sum_filter]
    refine sum_congr rfl fun A hA => ?_
    rw [← card_filter]
    by_cases h : P A
    · rw [ite_eq_left h, ← card_powerset]
      refine congrArg card (Finset.ext fun B => ?_)
      simp only [mem_filter, mem_powerset, h, and_true]
      exact ⟨fun hB => hB.2, fun hB => ⟨hB.trans (le_sup (f := id) hA), hB⟩⟩
    · simp [h]
  obtain ⟨s₀, ⟨hs₀, hcrit⟩, -⟩ := crit_existsUnique
  obtain ⟨a, ha, h⟩ := weights_one hs₀ hcrit F union_closed nontrivial (fun _ => 2) fun _ _ => by
    linarith [(crit_bounds hs₀ hcrit).2]
  refine ⟨a, ha, ?_⟩
  have h1 := hcount fun _ => True
  simp only [and_true, filter_true] at h1
  rw [h1, hcount fun A => a ∈ A]
  simp only [prod_const] at h
  norm_num at h
  have : ((2 / 3 * (∑ A ∈ F, 2 ^ #A : ℕ) : ℚ) : ℝ) ≤ (((∑ A ∈ F with a ∈ A, 2 ^ #A : ℕ) : ℚ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast this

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
  have hsub : ∀ A ∈ F, A ⊆ F.sup id := fun A hA => le_sup (f := id) hA
  obtain ⟨a, ha, h⟩ := half_of_classes P hP F hsub union_closed nontrivial fun A hA B hB h =>
    (hF A (hsub A hA) B hB fun C hC => by
      have := Finset.ext_iff.1 h C
      rw [mem_met, mem_met] at this
      simpa [hC] using this).1 hA
  refine ⟨a, ha, ?_⟩
  have : (#F : ℚ) ≤ 2 * #{A ∈ F | a ∈ A} := by exact_mod_cast h
  linarith

end WeightedUnionClosed
