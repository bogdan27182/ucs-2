module

public import WeightedUnionClosed.Generator
public import WeightedUnionClosed.Layers
public import WeightedUnionClosed.Main
public import Mathlib.Data.Finset.Sum

/-!
# The dual form

This is Theorem 2.1 of the paper. The one-variable inequality at the end of its proof is a hypothesis here; it is
proved in `Threshold.lean`.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

/-- If the bound `massAt_le` is attained for a down-set `E` and an element `i`, then `i` can be added to every
member of `E`. -/
theorem insert_mem_of_eq {ι : Type*} [DecidableEq ι] {q : ι → ℝ} (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1)
    {S : Finset ι} {E : Set (Finset ι)} (hE : IsLowerSet E) {i : ι} (hi : i ∈ S)
    (h : massAt q S E i = q i * mass q S E) {A : Finset ι} (hA : A ⊆ S) (hiA : i ∉ A) (hAE : A ∈ E) :
    insert i A ∈ E := by
  obtain ⟨T, hT, rfl⟩ : ∃ T, i ∉ T ∧ insert i T = S := ⟨S.erase i, notMem_erase i S, insert_erase hi⟩
  rw [massAt_insert_self hT, mass_insert hT] at h
  have h2 := mul_left_cancel₀ (h0 i).ne' h
  have h3 : mass q T (sec E i) = mass q T E := by
    have : (1 - q i) * (mass q T (sec E i) - mass q T E) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_pos.2 (h1 i)).ne')
  have hle : ∀ B ∈ T.powerset, wt q T B * ind (sec E i) B ≤ wt q T B * ind E B := fun B _ => by
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 T B)
    unfold ind
    by_cases hB : B ∈ sec E i
    · rw [ite_eq_left hB, ite_eq_left (sec_subset hE i hB)]
    · rw [ite_eq_right hB]
      split_ifs <;> simp
  have hAT : A ∈ T.powerset := mem_powerset.2 fun a ha =>
    (mem_insert.1 (hA ha)).resolve_left fun e => hiA (e ▸ ha)
  have h4 := (sum_eq_sum_iff_of_le hle).1 h3 A hAT
  have h5 := mul_left_cancel₀ (wt_pos h0 h1 T A).ne' h4
  by_contra hcon
  unfold ind at h5
  rw [ite_eq_right (show A ∉ sec E i from hcon), ite_eq_left hAE] at h5
  exact zero_ne_one h5

variable {n : ℕ} {K : Finset (Finset (Fin n))} {q : Fin n → ℝ} {ω : Finset (Fin n) → ℝ}

/-- `u(y) - u(∅)` for the function `u(y) = -ln ω(cl y)` of the paper. -/
noncomputable def lev (K : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℝ) (y : Finset (Fin n)) : ℝ :=
  Real.log (ω ∅) - Real.log (ω (cl K y))

/-- The functions `G_j`: one for every element of the ground set and one for every level of `ω`. -/
def GG (K : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℝ) : Fin n ⊕ ℝ → Finset (Fin n) → Prop
  | .inl i, y => G K i y
  | .inr t, y => 0 < t ∧ (y ∈ low K → t ≤ lev K ω y)

/-- The one-variable inequality in the proof of Theorem 2.1: here `c` and `r` are the probabilities of `G_i(Y) = 1`
and of `i ∈ Y`. -/
def Claim (q : ℝ) : Prop :=
  ∀ c r, 0 ≤ c → c < 1 → 0 ≤ r → r ≤ q → q ≤ r + (1 - q) * c → q * c ≤ r →
    (1 - r / q) * term q r ≤ -Real.log q * (c * (1 - c)) ∧
      ((1 - r / q) * term q r = -Real.log q * (c * (1 - c)) → c = 0 ∧ r = q)

/-- **Theorem 2.1**, with the one-variable inequality as the hypothesis `hq`. -/
theorem dual_of_claim (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1)
    (hq : ∀ i, Claim (q i))
    (hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K) (hK0 : ∅ ∈ K) (hω : ∀ x ∈ K, 0 < ω x)
    (hωa : ∀ x ∈ K, ∀ y ∈ K, x ⊆ y → ω y ≤ ω x)
    (hm : ∀ i, q i * ∑ x ∈ K, wt q univ x * ω x ≤ ∑ x ∈ K with i ∈ x, wt q univ x * ω x) :
    (∀ x, x ∈ K) ∧ ∀ x ∈ K, ω x = ω ∅ := by
  classical
  have hcl : ∀ {y}, y ∈ low K → cl K y ∈ K := fun hy => cl_mem hK hy
  have hcl0 : cl K ∅ = ∅ := cl_empty hK0
  have h0low : ∅ ∈ low K := empty_mem_low hK0
  have hdown : ∀ {y y'}, y ⊆ y' → y' ∈ low K → y ∈ low K := fun h hy => low_down hy h
  -- the levels of `ω` and their gaps
  have hlev_mono : ∀ {y y'}, y ⊆ y' → y' ∈ low K → lev K ω y ≤ lev K ω y' := fun {y y'} h hy =>
    sub_le_sub_left (Real.log_le_log (hω _ (hcl hy))
      (hωa _ (hcl (hdown h hy)) _ (hcl hy) (cl_mono h))) _
  have hlev0 : lev K ω ∅ = 0 := by rw [lev, hcl0, sub_self]
  have hlev_nonneg : ∀ {y}, y ∈ low K → 0 ≤ lev K ω y := fun {y} hy =>
    hlev0 ▸ hlev_mono (empty_subset y) hy
  set L : Finset ℝ := {t ∈ (low K).image (lev K ω) | 0 < t} with hL
  obtain ⟨g, hg0, hgpos, hgsum⟩ := exists_gaps L fun t ht => (mem_filter.1 ht).2
  set h : Fin n ⊕ ℝ → ℝ := Sum.elim (fun i => -Real.log (q i)) g with hh
  have hhn : ∀ j, 0 ≤ h j := by
    rintro (i | t)
    · exact neg_nonneg.2 (Real.log_nonpos (hq0 i).le (hq1 i).le)
    · exact hg0 t
  set T : Finset (Fin n ⊕ ℝ) := univ.disjSum L with hT
  set H : Set (Finset (Fin n)) := {y | y ∈ low K} with hHdef
  have hH : IsLowerSet H := fun _ _ hy h => hdown hy h
  have hG : ∀ j y y', y ⊆ y' → GG K ω j y → GG K ω j y' := by
    rintro (i | t) y y' hy hj
    · exact G_mono hy hj
    · exact ⟨hj.1, fun hy' => (hj.2 (hdown hy hy')).trans (hlev_mono hy hy')⟩
  have hG0 : ∀ j, ¬ GG K ω j ∅ := by
    rintro (i | t) hj
    · exact not_G_empty hK0 hj
    · exact absurd (hj.2 h0low) (by rw [hlev0]; exact not_le.2 hj.1)
  -- the law of `Y`
  set φ : Finset (Fin n) → ℝ := fun x => if x ∈ K then ω x else 0 with hφ
  have hφK : ∀ x ∈ K, φ x = ω x := fun x hx => ite_eq_left hx
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by
    simp only [hφ]
    split_ifs with hx
    exacts [(hω x hx).le, le_rfl]
  set D : Finset (Fin n) → ℝ := dens q H (GG K ω) h T with hD
  set C : ℝ := ω ∅ * Real.exp (-∑ j ∈ T, h j) with hC
  have hC0 : 0 < C := mul_pos (hω ∅ hK0) (Real.exp_pos _)
  have hWD : ∀ y ∈ low K, W K q φ y = C * D y := fun y hy => by
    have e1 : ∏ i, (if G K i y then q i else 1) =
        Real.exp (-∑ i, -Real.log (q i)) * Real.exp (∑ i, b (GG K ω) h (.inl i) y) := by
      rw [← Real.exp_add, ← sum_neg_distrib, ← sum_add_distrib, Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      unfold b
      by_cases hi : G K i y
      · rw [ite_eq_left hi, ite_eq_left (show GG K ω (.inl i) y from hi), add_zero, neg_neg, Real.exp_log (hq0 i)]
      · rw [ite_eq_right hi, ite_eq_right (show ¬ GG K ω (.inl i) y from hi)]
        simp [hh]
    have e2 : ω (cl K y) = ω ∅ * (Real.exp (-∑ t ∈ L, g t) * Real.exp (∑ t ∈ L, b (GG K ω) h (.inr t) y)) := by
      have : ∑ t ∈ L, b (GG K ω) h (.inr t) y = ∑ t ∈ L, g t - lev K ω y := by
        have hv : ∑ t ∈ L with t ≤ lev K ω y, g t = lev K ω y := by
          rcases (hlev_nonneg hy).eq_or_lt with h' | h'
          · rw [← h']
            refine sum_eq_zero fun t ht => ?_
            exact absurd (mem_filter.1 ht).2 (not_le.2 (mem_filter.1 (mem_filter.1 ht).1).2)
          · exact hgsum _ (mem_filter.2 ⟨mem_image_of_mem _ hy, h'⟩)
        rw [← hv, sum_filter (fun t => t ≤ lev K ω y), ← sum_sub_distrib]
        refine sum_congr rfl fun t ht => ?_
        have ht0 : 0 < t := (mem_filter.1 ht).2
        have : GG K ω (.inr t) y ↔ t ≤ lev K ω y := ⟨fun h => h.2 hy, fun h => ⟨ht0, fun _ => h⟩⟩
        unfold b
        by_cases h' : t ≤ lev K ω y
        · rw [ite_eq_left (this.2 h'), ite_eq_left h', sub_self]
        · rw [ite_eq_right fun h => h' (this.1 h), ite_eq_right h', sub_zero]
          rfl
      rw [this, ← Real.exp_add, lev, show -∑ t ∈ L, g t + (∑ t ∈ L, g t - (Real.log (ω ∅) - Real.log (ω (cl K y)))) =
        Real.log (ω (cl K y)) - Real.log (ω ∅) by ring, Real.exp_sub, Real.exp_log (hω _ (hcl hy)),
        Real.exp_log (hω _ hK0)]
      have := (hω _ hK0).ne'
      field_simp
    rw [W, hφK _ (hcl hy), e1, e2, hD, hC, dens, ind, ite_eq_left (show y ∈ H from hy), hT, sum_disjSum, sum_disjSum,
      neg_add, Real.exp_add, Real.exp_add]
    simp only [hh, Sum.elim_inl, Sum.elim_inr]
    ring
  have hD0 : ∀ y ∉ low K, D y = 0 := fun y hy => dens_eq_zero T hy
  have hDpos : ∀ y ∈ low K, 0 < D y := fun y hy => dens_pos hq0 hq1 T hy
  have hDn : ∀ y, 0 ≤ D y := fun y => dens_nonneg hq0 hq1 T y
  have hsumD : ∀ (P : Finset (Fin n) → Prop) [DecidablePred P],
      ∑ y ∈ low K with P y, W K q φ y = C * ∑ y with P y, D y := fun P _ => by
    rw [mul_sum, sum_filter, sum_filter]
    refine sum_subset_zero_on_sdiff (subset_univ _) (fun y hy => ?_) fun y hy => ?_
    · rw [hD0 y (mem_sdiff.1 hy).2, mul_zero, ite_self]
    · rw [hWD y hy]
  -- the numbers `N`, `r_i` and `c_j`
  set N : ℝ := ∑ y, D y with hN
  have hN0 : 0 < N := sum_pos' (fun y _ => hDn y) ⟨∅, mem_univ _, hDpos ∅ h0low⟩
  set r : Fin n → ℝ := fun i => (∑ y with i ∈ y, D y) / N with hr
  have hrN : ∀ i, r i * N = ∑ y with i ∈ y, D y := fun i => div_mul_cancel₀ _ hN0.ne'
  set c : Fin n ⊕ ℝ → ℝ := fun j => (∑ y with GG K ω j y, D y) / N with hc
  have hcN : ∀ j, c j * N = ∑ y with GG K ω j y, D y := fun j => div_mul_cancel₀ _ hN0.ne'
  have hcG : ∀ i, ∑ y with G K i y, D y = c (.inl i) * N := fun i => by
    rw [hcN]
    exact sum_congr (filter_congr fun y _ => Iff.rfl) fun _ _ => rfl
  have hc0 : ∀ j, 0 ≤ c j := fun j => div_nonneg (sum_nonneg fun y _ => hDn y) hN0.le
  have hcc : ∀ j, (1 - c j) * N = ∑ y with ¬ GG K ω j y, D y := fun j => by
    rw [sub_mul, one_mul, hcN, hN, ← sum_filter_add_sum_filter_not univ (GG K ω j)]
    ring
  have hc1 : ∀ j, c j < 1 := fun j => by
    have : 0 < (1 - c j) * N := by
      rw [hcc]
      exact sum_pos' (fun y _ => hDn y) ⟨∅, mem_filter.2 ⟨mem_univ _, hG0 j⟩, hDpos ∅ h0low⟩
    exact sub_pos.1 (pos_of_mul_pos_left this hN0.le)
  have hcpos : ∀ j y, y ∈ low K → GG K ω j y → 0 < c j := fun j y hy hj =>
    div_pos (sum_pos' (fun y _ => hDn y) ⟨y, mem_filter.2 ⟨mem_univ _, hj⟩, hDpos y hy⟩) hN0
  have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (sum_nonneg fun y _ => hDn y) hN0.le
  have hrq : ∀ i, r i ≤ q i := fun i => (div_le_iff₀ hN0).2 (dens_at_le hq0 hq1 hH hG hhn T i)
  have hrc : ∀ i, q i * c (.inl i) ≤ r i := fun i => by
    have := gen_le (K := K) hq0 hq1 hφ0 i
    rw [hsumD (fun y => G K i y), hsumD (fun y => i ∈ y), ← hrN i, hcG i] at this
    have h2 : C * N * (q i * c (.inl i)) ≤ C * N * r i := by linarith
    exact le_of_mul_le_mul_left h2 (mul_pos hC0 hN0)
  have hmq : ∀ i, q i ≤ r i + (1 - q i) * c (.inl i) := fun i => by
    have e1 : ∑ x ∈ K, wt q univ x * ω x = C * N := by
      have h1 := gen_total hK q φ
      have h2 := hsumD fun _ => True
      simp only [filter_true] at h2
      rw [← hN, ← h1] at h2
      rw [← h2]
      exact sum_congr rfl fun x hx => by rw [hφK x hx]
    have e2 : ∑ x ∈ K with i ∈ x, wt q univ x * ω x = C * N * (r i + (1 - q i) * c (.inl i)) := by
      have h1 := gen_marginal hK q φ i
      rw [hsumD (fun y => G K i y), hsumD (fun y => i ∈ y), ← hrN i, hcG i] at h1
      rw [show C * N * (r i + (1 - q i) * c (.inl i)) = C * (r i * N) + (1 - q i) * (C * (c (.inl i) * N)) by ring,
        ← h1]
      exact sum_congr rfl fun x hx => by rw [hφK x (mem_filter.1 hx).1]
    have := hm i
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hC0 hN0)
  -- the main inequality
  have hmain := main_inequality hq0 hq1 hH h0low hG hG0 hhn hN hrN (fun i => (hrq i).trans_lt (hq1 i)) (c := c)
    fun j => by
      rw [show (1 - c j) * (h j * N) = (1 - c j) * N * h j by ring, hcc, sum_mul, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      unfold b
      split_ifs <;> simp [hD]
  have hclaim := fun i => hq i (c (.inl i)) (r i) (hc0 _) (hc1 _) (hr0 i) (hrq i) (hmq i) (hrc i)
  rw [hT, sum_disjSum] at hmain
  have hterm : ∀ t ∈ L, 0 ≤ h (.inr t) * (c (.inr t) * (1 - c (.inr t))) := fun t _ =>
    mul_nonneg (hhn _) (mul_nonneg (hc0 _) (sub_nonneg.2 (hc1 _).le))
  have hs1 := sum_le_sum fun i (_ : i ∈ univ) => (hclaim i).1
  have hs2 := sum_nonneg hterm
  have heq1 : ∑ i, (1 - r i / q i) * term (q i) (r i) = ∑ i, -Real.log (q i) * (c (.inl i) * (1 - c (.inl i))) :=
    le_antisymm hs1 (by
      have : ∑ i, h (.inl i) * (c (.inl i) * (1 - c (.inl i))) =
        ∑ i, -Real.log (q i) * (c (.inl i) * (1 - c (.inl i))) := rfl
      linarith)
  have heq2 : ∑ t ∈ L, h (.inr t) * (c (.inr t) * (1 - c (.inr t))) = 0 :=
    le_antisymm (by
      have : ∑ i, h (.inl i) * (c (.inl i) * (1 - c (.inl i))) =
        ∑ i, -Real.log (q i) * (c (.inl i) * (1 - c (.inl i))) := rfl
      linarith) hs2
  have hcr : ∀ i, c (.inl i) = 0 ∧ r i = q i := fun i =>
    (hclaim i).2 ((sum_eq_sum_iff_of_le fun i _ => (hclaim i).1).1 heq1 i (mem_univ i))
  -- the exceptional case
  have hL0 : L = ∅ := by
    by_contra hne
    obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.1 hne
    have h1 := (sum_eq_zero_iff_of_nonneg hterm).1 heq2 t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
    have h2 := hcpos (.inr (lev K ω y)) y hy ⟨(mem_filter.1 ht).2, fun _ => le_rfl⟩
    have h3 := mul_pos (hgpos _ ht) (mul_pos h2 (sub_pos.2 (hc1 (.inr (lev K ω y)))))
    exact h3.ne' h1
  have hnoG : ∀ i, ∀ y ∈ low K, ¬ G K i y := fun i y hy hi =>
    (hcpos (.inl i) y hy hi).ne' (hcr i).1
  have hKlow : ∀ y ∈ low K, y ∈ K := fun y hy => by
    have : cl K y = y := by
      ext i
      rw [mem_cl_iff]
      exact ⟨fun h => h.resolve_right (hnoG i y hy), Or.inl⟩
    exact this ▸ hcl hy
  have hDc : ∀ y, D y = Real.exp (∑ j ∈ T, h j) * (wt q univ y * ind H y) := fun y => by
    by_cases hy : y ∈ low K
    · rw [hD, dens, hT, hL0]
      have : ∀ i, b (GG K ω) h (.inl i) y = h (.inl i) := fun i => ite_eq_right (hnoG i y hy)
      simp only [sum_disjSum, this, sum_empty]
      ring
    · rw [hD0 y hy, ind, ite_eq_right (show y ∉ H from hy), mul_zero, mul_zero]
  have hmass : ∀ i, massAt q univ H i = q i * mass q univ H := fun i => by
    have h1 := hrN i
    rw [(hcr i).2, hN, sum_congr rfl fun y _ => hDc y, sum_congr rfl fun y _ => hDc y, ← mul_sum, ← mul_sum,
      sum_filter] at h1
    have h2 : Real.exp (∑ j ∈ T, h j) * (q i * mass q univ H) = Real.exp (∑ j ∈ T, h j) * massAt q univ H i := by
      unfold mass massAt ex
      rw [powerset_univ]
      simp only [mul_ite, mul_zero]
      linarith
    exact (mul_left_cancel₀ (Real.exp_pos _).ne' h2).symm
  have hall : ∀ y : Finset (Fin n), y ∈ H := fun y => by
    induction y using Finset.induction_on with
    | empty => exact h0low
    | insert i y hi ih => exact insert_mem_of_eq hq0 hq1 hH (mem_univ i) (hmass i) (subset_univ y) hi ih
  refine ⟨fun x => hKlow x (hall x), fun x hx => ?_⟩
  have h1 : lev K ω x = 0 := by
    rcases (hlev_nonneg (hall x)).eq_or_lt with h' | h'
    · exact h'.symm
    · have : lev K ω x ∈ L := mem_filter.2 ⟨mem_image_of_mem _ (hall x), h'⟩
      rw [hL0] at this
      exact absurd this (notMem_empty _)
  rw [lev, cl_eq_self hx, sub_eq_zero] at h1
  exact (Real.log_injOn_pos (hω _ hK0) (hω _ hx) h1).symm

end WeightedUnionClosed
