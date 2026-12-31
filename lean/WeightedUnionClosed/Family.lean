module

public import WeightedUnionClosed.Dual

/-!
# From the dual form to union-closed families

Taking complements in the union of the family turns Theorem 2.1 into Theorem A.
-/

public section

open Finset

namespace WeightedUnionClosed

variable {α : Type*} [DecidableEq α]

/-- A nonempty finite union-closed family contains its union. -/
theorem sup_mem_of_union {F : Finset (Finset α)} (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : F.Nonempty) :
    F.sup id ∈ F := by
  rw [← sup'_eq_sup hne]
  exact sup'_mem (F : Set (Finset α)) (fun A hA B hB => hU A hA B hB) F hne id fun A hA => hA

/-- Theorem A without the case of equality, with the one-variable inequality as a hypothesis. -/
theorem family_of_claim (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : F.Nonempty)
    (x : α → ℝ) (hx : ∀ a ∈ F.sup id, 0 < x a ∧ Claim (1 / (1 + x a))) (v : Finset α → ℝ)
    (hv : ∀ A ∈ F, 0 < v A) (hva : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → v A ≤ v B) :
    (∃ a ∈ F.sup id, x a / (1 + x a) * ∑ A ∈ F, v A * ∏ i ∈ A, x i < ∑ A ∈ F with a ∈ A, v A * ∏ i ∈ A, x i) ∨
      F = (F.sup id).powerset ∧ ∀ A ∈ F, ∀ B ∈ F, v A = v B := by
  classical
  by_contra! hcon
  obtain ⟨hle, hex⟩ := hcon
  set V := F.sup id with hV
  have hVF : V ∈ F := sup_mem_of_union hU hne
  have hsub : ∀ A ∈ F, A ⊆ V := fun A hA => le_sup (f := id) hA
  -- enumerate `V`
  set f : Fin #V ↪ α := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _) with hf
  have hfV : ∀ i, f i ∈ V := fun i => (V.equivFin.symm i).2
  have hfs : ∀ a ∈ V, ∃ i, f i = a := fun a ha => ⟨V.equivFin ⟨a, ha⟩, by simp [hf]⟩
  -- complements
  set c : Finset α → Finset (Fin #V) := fun A => {i | f i ∉ A} with hc
  set d : Finset (Fin #V) → Finset α := fun y => yᶜ.map f with hd
  have hci : ∀ A i, i ∈ c A ↔ f i ∉ A := fun A i => by simp [hc]
  have hcd : ∀ A ⊆ V, d (c A) = A := fun A hA => by
    ext a
    simp only [hd, mem_map, mem_compl, hci, not_not]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun ha => by
      obtain ⟨i, rfl⟩ := hfs a (hA ha)
      exact ⟨i, ha, rfl⟩⟩
  have hdc : ∀ y, c (d y) = y := fun y => by
    ext i
    simp [hci, hd]
  have hinj : Set.InjOn c F := fun A hA B hB h => by
    rw [← hcd A (hsub A hA), ← hcd B (hsub B hB), h]
  have hcV : c V = ∅ := by
    ext i
    simp [hci, hfV]
  set q : Fin #V → ℝ := fun i => 1 / (1 + x (f i)) with hq
  have hxp : ∀ i, 0 < x (f i) := fun i => (hx _ (hfV i)).1
  have hq0 : ∀ i, 0 < q i := fun i => by have := hxp i; positivity
  have hq1 : ∀ i, q i < 1 := fun i => by
    have := hxp i
    rw [hq, div_lt_one (by linarith)]
    linarith
  set Q : ℝ := ∏ i, q i with hQ
  have hQ0 : 0 < Q := prod_pos fun i _ => hq0 i
  have hwt : ∀ A ∈ F, wt q univ (c A) = Q * ∏ i ∈ A, x i := fun A hA => by
    have e1 : ∏ a ∈ A, x a = ∏ i, if f i ∈ A then x (f i) else 1 := by
      conv_lhs => rw [← hcd A (hsub A hA), hd]
      rw [prod_map, ← prod_filter]
      refine prod_congr ?_ fun _ _ => rfl
      ext i
      simp [hci]
    rw [e1, hQ, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hxp i
    by_cases h : f i ∈ A
    · rw [ite_eq_right fun h' => (hci A i).1 h' h, ite_eq_left h, hq]
      field_simp
      ring
    · rw [ite_eq_left ((hci A i).2 h), ite_eq_right h, mul_one]
  have hterm : ∀ A ∈ F, wt q univ (c A) * v (d (c A)) = Q * (v A * ∏ i ∈ A, x i) := fun A hA => by
    rw [hwt A hA, hcd A (hsub A hA)]
    ring
  set K : Finset (Finset (Fin #V)) := F.image c with hKdef
  have hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K := fun y hy z hz => by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hy
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hz
    refine mem_image.2 ⟨A ∪ B, hU A hA B hB, ?_⟩
    ext i
    simp [hci]
  have key := dual_of_claim (K := K) (q := q) (ω := fun y => v (d y)) hq0 hq1 (fun i => (hx _ (hfV i)).2) hK
    (mem_image.2 ⟨V, hVF, hcV⟩)
    (fun y hy => by
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hy
      rw [hcd A (hsub A hA)]
      exact hv A hA)
    (fun y hy z hz h => by
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hy
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hz
      rw [hcd A (hsub A hA), hcd B (hsub B hB)]
      refine hva B hB A hA fun a ha => ?_
      obtain ⟨i, rfl⟩ := hfs a (hsub B hB ha)
      by_contra hcon
      exact (hci B i).1 (h ((hci A i).2 hcon)) ha)
    (fun i => by
      have e1 : ∑ y ∈ K, wt q univ y * v (d y) = Q * ∑ A ∈ F, v A * ∏ i ∈ A, x i := by
        rw [hKdef, sum_image hinj, mul_sum]
        exact sum_congr rfl hterm
      have e2 : ∑ y ∈ K with i ∈ y, wt q univ y * v (d y) = Q * ∑ A ∈ F with f i ∉ A, v A * ∏ i ∈ A, x i := by
        rw [sum_filter, hKdef, sum_image hinj, mul_sum, sum_filter]
        refine sum_congr rfl fun A hA => ?_
        by_cases h : f i ∈ A
        · rw [ite_eq_right fun h' => (hci A i).1 h' h, ite_eq_right (not_not.2 h)]
        · rw [ite_eq_left ((hci A i).2 h), ite_eq_left h, hterm A hA]
      rw [e1, e2]
      have h1 := hle (f i) (hfV i)
      have h2 := sum_filter_add_sum_filter_not F (fun A => f i ∈ A) fun A => v A * ∏ i ∈ A, x i
      have h3 : q i = 1 - x (f i) / (1 + x (f i)) := by
        have := hxp i
        rw [hq]
        field_simp
        ring
      have h4 : q i * ∑ A ∈ F, v A * ∏ i ∈ A, x i ≤ ∑ A ∈ F with f i ∉ A, v A * ∏ i ∈ A, x i := by
        rw [h3, sub_mul, one_mul]
        linarith
      calc _ = Q * (q i * ∑ A ∈ F, v A * ∏ i ∈ A, x i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hQ0.le)
  have hF : F = V.powerset := by
    refine subset_antisymm (fun A hA => mem_powerset.2 (hsub A hA)) fun A hA => ?_
    obtain ⟨B, hB, h⟩ := mem_image.1 (key.1 (c A))
    rw [← hcd A (mem_powerset.1 hA), ← h, hcd B (hsub B hB)]
    exact hB
  have hconst : ∀ A ∈ F, v A = v (d ∅) := fun A hA => by
    have := key.2 (c A) (mem_image_of_mem c hA)
    simp only [hcd A (hsub A hA)] at this
    exact this
  obtain ⟨A, hA, B, hB, h⟩ := hex hF
  exact h ((hconst A hA).trans (hconst B hB).symm)

end WeightedUnionClosed
