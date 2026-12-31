module

public import WeightedUnionClosed.Family
public import WeightedUnionClosed.Threshold

/-!
# Theorem A

The one-variable inequality of `Threshold.lean` is inserted into the reduction of `Family.lean`.
-/

public section

open Finset

namespace WeightedUnionClosed

theorem claim_of_lt {s₀ s : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) (hs : s₀ < s) : Claim (1 / (1 + s)) := by
  intro c r hc0 hc1 hr0 hr ha hb
  have := term_le (hs₀.trans hs.le) (one_lt_crit hs₀ h hs) hc0 hc1 hr0 hr ha hb
  rwa [one_div, Real.log_inv, neg_neg, ← one_div]

/-- **Theorem 2.1**, the form for intersection-closed families in which the theorem is proved. The factor `1 / Z` is
omitted on both sides. -/
theorem theorem_2_1 {s₀ : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s₀ < s i)
    (K : Finset (Finset (Fin n))) (hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K) (hK0 : ∅ ∈ K) (ω : Finset (Fin n) → ℝ)
    (hω : ∀ x ∈ K, 0 < ω x) (hωa : ∀ x ∈ K, ∀ y ∈ K, x ⊆ y → ω y ≤ ω x) :
    (∃ i, ∑ x ∈ K with i ∈ x, wt (fun i => 1 / (1 + s i)) univ x * ω x <
      1 / (1 + s i) * ∑ x ∈ K, wt (fun i => 1 / (1 + s i)) univ x * ω x) ∨
    ((∀ x, x ∈ K) ∧ ∀ x ∈ K, ω x = ω ∅) := by
  by_cases hm : ∃ i, ∑ x ∈ K with i ∈ x, wt (fun i => 1 / (1 + s i)) univ x * ω x <
      1 / (1 + s i) * ∑ x ∈ K, wt (fun i => 1 / (1 + s i)) univ x * ω x
  · exact Or.inl hm
  · have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs i]
    refine Or.inr (dual_of_claim (q := fun i => 1 / (1 + s i)) (fun i => ?_) (fun i => ?_)
      (fun i => claim_of_lt hs₀ h (hs i)) hK hK0 hω hωa fun i => not_lt.1 fun h' => hm ⟨i, h'⟩)
    · have := hs0 i
      positivity
    · have := hs0 i
      rw [div_lt_one (by linarith)]
      linarith

variable {α : Type*} [DecidableEq α]

/-- Theorem A with strict inequality, apart from the exceptional case. -/
theorem weights_strict {s₀ : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : F.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ F.sup id, s₀ < x a)
    (v : Finset α → ℝ) (hv : ∀ A ∈ F, 0 < v A) (hva : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → v A ≤ v B) :
    (∃ a ∈ F.sup id, x a / (1 + x a) * ∑ A ∈ F, v A * ∏ i ∈ A, x i < ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i) ∨
      F = (F.sup id).powerset ∧ ∀ A ∈ F, ∀ B ∈ F, v A = v B :=
  family_of_claim F hU hne x (fun a ha => ⟨by linarith [hx a ha], claim_of_lt hs₀ h (hx a ha)⟩) v hv hva

/-- For the family of all subsets there is equality. -/
theorem powerset_share (S : Finset α) (x : α → ℝ) (a : α) (ha : a ∈ S) (hx : 0 < x a) :
    ∑ A ∈ S.powerset with a ∈ A, ∏ i ∈ A, x i = x a / (1 + x a) * ∑ A ∈ S.powerset, ∏ i ∈ A, x i := by
  obtain ⟨T, haT, rfl⟩ : ∃ T, a ∉ T ∧ insert a T = S := ⟨S.erase a, notMem_erase a S, insert_erase ha⟩
  have key : ∀ A ∈ T.powerset, a ∉ A := fun A hA h => haT (mem_powerset.1 hA h)
  have h1 : ∑ A ∈ T.powerset, ∏ i ∈ insert a A, x i = x a * ∑ A ∈ T.powerset, ∏ i ∈ A, x i := by
    rw [mul_sum]
    exact sum_congr rfl fun A hA => prod_insert (key A hA)
  have h2 : ∑ A ∈ T.powerset, (if a ∈ A then ∏ i ∈ A, x i else 0) = 0 :=
    sum_eq_zero fun A hA => ite_eq_right (key A hA)
  rw [sum_filter, sum_powerset_insert haT, sum_powerset_insert haT, h2]
  simp only [mem_insert_self, ite_true]
  rw [h1]
  field_simp
  ring

/-- Theorem A. -/
theorem weights_le {s₀ : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ F.sup id, s₀ < x a)
    (v : Finset α → ℝ) (hv : ∀ A ∈ F, 0 < v A) (hva : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → v A ≤ v B) :
    ∃ a ∈ F.sup id, x a / (1 + x a) * ∑ A ∈ F, v A * ∏ i ∈ A, x i ≤ ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i := by
  obtain ⟨A₀, hA₀, a, ha⟩ := hne
  rcases weights_strict hs₀ h F hU ⟨A₀, hA₀⟩ x hx v hv hva with ⟨b, hb, h'⟩ | ⟨h1, h2⟩
  · exact ⟨b, hb, h'.le⟩
  · have haV : a ∈ F.sup id := mem_sup.2 ⟨A₀, hA₀, ha⟩
    refine ⟨a, haV, le_of_eq ?_⟩
    have hs := powerset_share (F.sup id) x a haV (by linarith [hx a haV])
    rw [← h1] at hs
    have e1 : ∑ A ∈ F, v A * ∏ i ∈ A, x i = v A₀ * ∑ A ∈ F, ∏ i ∈ A, x i := by
      rw [mul_sum]
      exact sum_congr rfl fun A hA => by rw [h2 A hA A₀ hA₀]
    have e2 : ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i = v A₀ * ∑ A ∈ F with a ∈ A, ∏ i ∈ A, x i := by
      rw [mul_sum]
      exact sum_congr rfl fun A hA => by rw [h2 A (mem_filter.1 hA).1 A₀ hA₀]
    rw [e1, e2, hs]
    ring

/-- Theorem A for a family in which only the elements have weights. -/
theorem weights_one {s₀ : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) (F : Finset (Finset α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) (x : α → ℝ) (hx : ∀ a ∈ F.sup id, s₀ < x a) :
    ∃ a ∈ F.sup id, x a / (1 + x a) * ∑ A ∈ F, ∏ i ∈ A, x i ≤ ∑ A ∈ F with a ∈ A, ∏ i ∈ A, x i := by
  simpa using weights_le hs₀ h F hU hne x hx (fun _ => 1) (fun _ _ => one_pos) fun _ _ _ _ _ => le_rfl

end WeightedUnionClosed
