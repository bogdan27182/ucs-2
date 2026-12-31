module

public import WeightedUnionClosed.TheoremA
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Finset.Pi

/-!
# Classes of interchangeable elements

The proof of Corollary 1.2 from Theorem A. The ground set `V` is partitioned by `P`, and `met P A` is the
set of the classes that `A` meets. A class `C` gets the weight `2 ^ #C - 1`, the number of its nonempty
subsets.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- The classes of `P` that `A` meets. -/
def met (P : Finpartition V) (A : Finset α) : Finset (Finset α) := {C ∈ P.parts | (A ∩ C).Nonempty}

theorem mem_met {P : Finpartition V} {A C : Finset α} :
    C ∈ met P A ↔ C ∈ P.parts ∧ (A ∩ C).Nonempty := mem_filter

/-- Two classes with a common element are equal. -/
theorem class_eq {P : Finpartition V} {C D : Finset α} (hC : C ∈ P.parts) (hD : D ∈ P.parts) {a : α}
    (haC : a ∈ C) (haD : a ∈ D) : C = D := by
  by_contra h
  exact disjoint_left.1 (P.disjoint hC hD h) haC haD

theorem met_union (P : Finpartition V) (A B : Finset α) : met P (A ∪ B) = met P A ∪ met P B := by
  ext C
  simp only [mem_union, mem_met, union_inter_distrib_right, union_nonempty]
  tauto

/-- A set `T` of classes is met by exactly `∏ C ∈ T, (2 ^ #C - 1)` subsets of `V`. -/
theorem card_met_eq (P : Finpartition V) {T : Finset (Finset α)} (hT : T ⊆ P.parts) :
    #{A ∈ V.powerset | met P A = T} = ∏ C ∈ T, (2 ^ #C - 1) := by
  have e : #{A ∈ V.powerset | met P A = T} = #(T.pi fun C => C.powerset.erase ∅) := by
    refine card_nbij' (fun A C _ => A ∩ C) (fun f => T.attach.biUnion fun C => f C.1 C.2) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨-, h⟩ := mem_filter.1 hA
      refine mem_pi.2 fun C hC => mem_erase.2 ⟨?_, mem_powerset.2 inter_subset_right⟩
      exact ((mem_met (P := P)).1 (h ▸ hC)).2.ne_empty
    · intro f hf
      have hf' : ∀ C (hC : C ∈ T), f C hC ≠ ∅ ∧ f C hC ⊆ C := fun C hC => by
        have := mem_erase.1 (mem_pi.1 hf C hC)
        exact ⟨this.1, mem_powerset.1 this.2⟩
      refine mem_filter.2 ⟨mem_powerset.2 (biUnion_subset.2 fun C _ =>
        (hf' C.1 C.2).2.trans (P.le (hT C.2))), ?_⟩
      ext C
      rw [mem_met]
      constructor
      · rintro ⟨hC, a, ha⟩
        obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
        obtain ⟨D, -, hD⟩ := mem_biUnion.1 ha1
        rw [class_eq hC (hT D.2) ha2 ((hf' D.1 D.2).2 hD)]
        exact D.2
      · intro hC
        obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.1 (hf' C hC).1
        exact ⟨hT hC, a, mem_inter.2 ⟨mem_biUnion.2 ⟨⟨C, hC⟩, mem_attach _ _, ha⟩, (hf' C hC).2 ha⟩⟩
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      ext a
      simp only [mem_biUnion, mem_attach, true_and, mem_inter]
      constructor
      · rintro ⟨_, h, -⟩; exact h
      · intro ha
        obtain ⟨C, hC, haC⟩ := P.exists_mem (mem_powerset.1 h1 ha)
        exact ⟨⟨C, h2 ▸ mem_met.2 ⟨hC, a, mem_inter.2 ⟨ha, haC⟩⟩⟩, ha, haC⟩
    · intro f hf
      have hf' : ∀ C (hC : C ∈ T), f C hC ⊆ C := fun C hC =>
        mem_powerset.1 (mem_erase.1 (mem_pi.1 hf C hC)).2
      funext C hC
      ext a
      simp only [mem_inter, mem_biUnion, mem_attach, true_and]
      constructor
      · rintro ⟨⟨D, hD⟩, haC⟩
        have := class_eq (hT hC) (hT D.2) haC (hf' D.1 D.2 hD)
        subst this
        exact hD
      · intro ha
        exact ⟨⟨⟨C, hC⟩, ha⟩, hf' C hC ha⟩
  rw [e, card_pi]
  exact prod_congr rfl fun C _ => by
    rw [card_erase_of_mem (empty_mem_powerset C), card_powerset]

/-- Corollary 1.2 for a family on `V`. -/
theorem half_of_classes (P : Finpartition V) (hP : ∀ C ∈ P.parts, 2 ≤ #C) (F : Finset (Finset α))
    (hFV : ∀ A ∈ F, A ⊆ V) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ⊆ V, met P A = met P B → B ∈ F) :
    ∃ a ∈ V, #F ≤ 2 * #{A ∈ F | a ∈ A} := by
  have hmet : ∀ A, met P A ⊆ P.parts := fun A => filter_subset _ _
  -- the number of members that meet exactly the classes in `T`
  have hcount : ∀ T ∈ F.image (met P), (∏ C ∈ T, ((2 : ℝ) ^ #C - 1)) = #{A ∈ F | met P A = T} := by
    intro T hT
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 hT
    have e : ({A ∈ F | met P A = met P A₀} : Finset (Finset α)) =
        {A ∈ V.powerset | met P A = met P A₀} := by
      ext A
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨hFV A h.1, h.2⟩, fun h => ⟨hF A₀ hA₀ A h.1 h.2.symm, h.2⟩⟩
    rw [e, card_met_eq P (hmet A₀)]
    push_cast [Nat.one_le_two_pow]
    rfl
  -- Theorem A for the family of the sets of classes
  obtain ⟨s₀, ⟨hs₀, hcrit⟩, -⟩ := crit_existsUnique
  obtain ⟨C, hCU, hmain⟩ := weights_one hs₀ hcrit (F.image (met P))
    (by
      intro S hS T hT
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hS
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hT
      exact mem_image.2 ⟨A ∪ B, hU A hA B hB, met_union P A B⟩)
    (by
      obtain ⟨A, hA, a, ha⟩ := hne
      obtain ⟨C, hC, haC⟩ := P.exists_mem (hFV A hA ha)
      exact ⟨met P A, mem_image_of_mem _ hA, C, mem_met.2 ⟨hC, a, mem_inter.2 ⟨ha, haC⟩⟩⟩)
    (fun C => (2 : ℝ) ^ #C - 1)
    (by
      intro C hC
      obtain ⟨T, hT, hC⟩ := mem_sup.1 hC
      obtain ⟨A, -, rfl⟩ := mem_image.1 hT
      have h2 : (2 : ℝ) ^ 2 ≤ 2 ^ #C := pow_le_pow_right₀ (by norm_num) (hP C (hmet A hC))
      have := (crit_bounds hs₀ hcrit).2
      norm_num at h2 this ⊢
      linarith)
  obtain ⟨T₀, hT₀, hCT⟩ := mem_sup.1 hCU
  have hC : C ∈ P.parts := by
    obtain ⟨A, -, rfl⟩ := mem_image.1 hT₀
    exact hmet A hCT
  rw [sum_congr rfl hcount, sum_congr rfl fun T hT => hcount T (mem_filter.1 hT).1,
    ← Nat.cast_sum, ← Nat.cast_sum, ← card_eq_sum_card_image] at hmain
  have hmeet : ∑ T ∈ F.image (met P) with C ∈ T, #{A ∈ F | met P A = T} =
      #{A ∈ F | (A ∩ C).Nonempty} := by
    rw [card_eq_sum_card_fiberwise (f := met P) (t := {T ∈ F.image (met P) | C ∈ T})]
    · refine sum_congr rfl fun T hT => congrArg card ?_
      ext A
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨⟨h1, (mem_met.1 (mem_filter.1 hT).2).2⟩, rfl⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      exact mem_filter.2 ⟨mem_image_of_mem _ h1, mem_met.2 ⟨hC, h2⟩⟩
  rw [hmeet] at hmain
  -- now count inside the class `C`
  have hCV : C ⊆ V := P.le hC
  have hC2 := hP C hC
  obtain ⟨a, ha⟩ : C.Nonempty := card_pos.1 (by omega)
  refine ⟨a, hCV ha, ?_⟩
  -- changing a member inside `C` keeps it in `F` as long as it meets `C`
  have hchange : ∀ A ∈ F, (A ∩ C).Nonempty → ∀ B ⊆ V, (B ∩ C).Nonempty → B \ C = A \ C → B ∈ F := by
    intro A hA hAC B hB hBC h
    refine hF A hA B hB ?_
    ext D
    rw [mem_met, mem_met]
    refine and_congr_right fun hD => ?_
    by_cases hDC : D = C
    · subst hDC; exact ⟨fun _ => hBC, fun _ => hAC⟩
    · have hd : ∀ X : Finset α, X ∩ D = X \ C ∩ D := fun X => by
        ext i
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun hi => ⟨⟨hi.1, fun h' => hDC (class_eq hD hC hi.2 h')⟩, hi.2⟩, fun hi => ⟨hi.1.1, hi.2⟩⟩
      rw [hd A, hd B, h]
  have insC : ∀ A : Finset α, insert a A \ C = A \ C := fun A => insert_sdiff_of_mem _ ha
  -- `E` counts the members that contain only `a` from `C`
  have h1 : #{A ∈ F | (A ∩ C).Nonempty} + #{A ∈ F | A ∩ C = {a}} ≤ 2 * #{A ∈ F | a ∈ A} := by
    have s1 : #{A ∈ F | (A ∩ C).Nonempty} ≤ #{A ∈ F | a ∈ A} +
        #{A ∈ F | (A ∩ C).Nonempty ∧ a ∉ A} := by
      refine (card_le_card fun A hA => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      by_cases h : a ∈ A
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, h⟩)
    have s2 : #{A ∈ F | (A ∩ C).Nonempty ∧ a ∉ A} ≤ #{A ∈ F | a ∈ A ∧ A ∩ C ≠ {a}} := by
      refine card_le_card_of_injOn (insert a ·) (fun A hA => ?_) fun A hA B hB h => ?_
      · obtain ⟨h1, ⟨b, hb⟩, h3⟩ := mem_filter.1 hA
        obtain ⟨hbA, hbC⟩ := mem_inter.1 hb
        refine mem_coe.2 (mem_filter.2 ⟨?_, mem_insert_self _ _, fun h => h3 ?_⟩)
        · exact hchange A h1 ⟨b, hb⟩ _ (insert_subset (hCV ha) (hFV A h1))
            ⟨a, mem_inter.2 ⟨mem_insert_self _ _, ha⟩⟩ (insC A)
        · have : b ∈ ({a} : Finset α) := h ▸ mem_inter.2 ⟨mem_insert_of_mem hbA, hbC⟩
          rwa [mem_singleton.1 this] at hbA
      · have hA3 := (mem_filter.1 hA).2.2
        have hB3 := (mem_filter.1 hB).2.2
        rw [← erase_insert hA3, ← erase_insert hB3]
        exact congrArg (erase · a) h
    have s3 : #{A ∈ F | a ∈ A ∧ A ∩ C ≠ {a}} + #{A ∈ F | A ∩ C = {a}} ≤ #{A ∈ F | a ∈ A} := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun A _ h h' => h.2 h')]
      refine card_le_card (union_subset (monotone_filter_right _ fun A _ h => h.1) ?_)
      intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      have : a ∈ A ∩ C := h2 ▸ mem_singleton_self a
      exact mem_filter.2 ⟨h1, (mem_inter.1 this).1⟩
    omega
  have h2 : #{A ∈ F | (A ∩ C).Nonempty} ≤ (2 ^ #C - 1) * #{A ∈ F | A ∩ C = {a}} := by
    rw [← card_powerset, ← card_erase_of_mem (empty_mem_powerset C), ← card_product]
    refine card_le_card_of_injOn (fun A => (A ∩ C, insert a (A \ C))) (fun A hA => ?_)
      fun A hA B hB h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hA
      have e : insert a (A \ C) ∩ C = {a} := by
        ext i
        simp only [mem_inter, mem_insert, mem_sdiff, mem_singleton]
        exact ⟨fun h => h.1.resolve_right fun h' => h'.2 h.2, fun h => ⟨Or.inl h, h ▸ ha⟩⟩
      refine mem_coe.2 (mem_product.2 ⟨mem_erase.2 ⟨h2.ne_empty, mem_powerset.2 inter_subset_right⟩,
        mem_filter.2 ⟨?_, e⟩⟩)
      refine hchange A h1 h2 _ (insert_subset (hCV ha) (sdiff_subset.trans (hFV A h1))) ?_ ?_
      · rw [e]; exact singleton_nonempty a
      · rw [insC, Finset.sdiff_idem]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      have e3 : A \ C = B \ C := by
        have := congrArg (· \ C) e2
        simpa only [insC, Finset.sdiff_idem] using this
      rw [← sdiff_union_inter A C, ← sdiff_union_inter B C, e1, e3]
  -- the two shares multiply to one half
  have k1 : (1 : ℝ) < 2 ^ #C := one_lt_pow₀ (by norm_num) (by omega)
  have h1' : (#{A ∈ F | (A ∩ C).Nonempty} : ℝ) + #{A ∈ F | A ∩ C = {a}} ≤ 2 * #{A ∈ F | a ∈ A} := by
    exact_mod_cast h1
  have h2' : (#{A ∈ F | (A ∩ C).Nonempty} : ℝ) ≤ (2 ^ #C - 1) * #{A ∈ F | A ∩ C = {a}} := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.one_le_two_pow] at this
    exact this
  have h3 : ((2 : ℝ) ^ #C - 1) * #F ≤ 2 ^ #C * #{A ∈ F | (A ∩ C).Nonempty} := by
    rw [add_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hmain
    linarith
  have h4 : ((2 : ℝ) ^ #C - 1) * #F ≤ (2 ^ #C - 1) * (2 * #{A ∈ F | a ∈ A}) := by
    have := mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ 2 ^ #C - 1)
    linarith
  exact_mod_cast le_of_mul_le_mul_left h4 (by linarith)

end WeightedUnionClosed
