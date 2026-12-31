module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The levels of a monotone weight

At the end of Section 3 of the paper an increasing function with finitely many values is written as a combination of
increasing indicator functions, one for every level. The gaps between the levels are the coefficients.
-/

public section

open Finset

namespace WeightedUnionClosed

/-- For a finite set `L` of positive numbers there are positive coefficients `g t`, `t ∈ L`, such that the
coefficients of all levels up to `v` add up to `v`, for every `v ∈ L`. -/
theorem exists_gaps (L : Finset ℝ) (hL : ∀ t ∈ L, 0 < t) :
    ∃ g : ℝ → ℝ, (∀ t, 0 ≤ g t) ∧ (∀ t ∈ L, 0 < g t) ∧ ∀ v ∈ L, ∑ t ∈ L with t ≤ v, g t = v := by
  induction L using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a L ha ih =>
    obtain ⟨g, hg0, hg1, hg2⟩ := ih fun t ht => hL t (mem_insert_of_mem ht)
    have haL : a ∉ L := fun h => lt_irrefl a (ha a h)
    have hM : ∑ t ∈ L, g t < a := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · simpa using hL a (mem_insert_self a ∅)
      · have := hg2 _ (L.max'_mem hne)
        rw [filter_true_of_mem fun t ht => L.le_max' t ht] at this
        rw [this]
        exact ha _ (L.max'_mem hne)
    set g' := Function.update g a (a - ∑ t ∈ L, g t) with hg'
    have hga : g' a = a - ∑ t ∈ L, g t := Function.update_self _ _ _
    have hup : ∀ t ∈ L, g' t = g t := fun t ht =>
      Function.update_of_ne (fun h : t = a => haL (h ▸ ht)) _ _
    refine ⟨g', fun t => ?_, fun t ht => ?_, fun v hv => ?_⟩
    · by_cases h : t = a
      · rw [h, hga]
        linarith
      · rw [hg', Function.update_of_ne h]
        exact hg0 t
    · rcases mem_insert.1 ht with h | h
      · rw [h, hga]
        linarith
      · rw [hup t h]
        exact hg1 t h
    · rcases mem_insert.1 hv with h | h
      · have : ∀ t ∈ insert a L, t ≤ v := fun t ht => by
          rcases mem_insert.1 ht with h' | h'
          · rw [h', h]
          · rw [h]
            exact (ha t h').le
        rw [filter_true_of_mem this, sum_insert haL, hga, sum_congr rfl hup, h]
        exact sub_add_cancel a _
      · rw [filter_insert, ite_eq_right (not_le.2 (ha v h)), ← hg2 v h]
        refine sum_congr ?_ fun t ht => hup t (mem_filter.1 ht).1
        rw [hg2 v h]

end WeightedUnionClosed
