module

public import WeightedUnionClosed.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The random generator

This is Lemma 3.1 of the paper, which is due to A. Aguilera (doi:10.5281/zenodo.25533525). The law (3.1) of
`Y` is given by its weights `W`, without the factor `1 / Z`, and the relations (3.2) between `m_i`, `r_i` and `c_i`
are proved for these weights by induction, without a random process.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

variable {n : ℕ} {K : Finset (Finset (Fin n))} {x y y' : Finset (Fin n)} {i j : Fin n}

/-! ### The closure and the down-set -/

theorem mem_cl : i ∈ cl K y ↔ ∀ x ∈ K, y ⊆ x → i ∈ x := by simp [cl]

theorem mem_low : y ∈ low K ↔ ∃ x ∈ K, y ⊆ x := by simp [low]

theorem subset_cl : y ⊆ cl K y := fun _ hi => mem_cl.2 fun _ _ hx => hx hi

theorem cl_subset (hx : x ∈ K) (h : y ⊆ x) : cl K y ⊆ x := fun _ hi => mem_cl.1 hi x hx h

theorem cl_mono (h : y ⊆ y') : cl K y ⊆ cl K y' :=
  fun _ hi => mem_cl.2 fun x hx hy => mem_cl.1 hi x hx (h.trans hy)

theorem cl_eq_self (hx : x ∈ K) : cl K x = x := (cl_subset hx Subset.rfl).antisymm subset_cl

theorem cl_empty (h0 : ∅ ∈ K) : cl K ∅ = ∅ := cl_eq_self h0

/-- If `K` is closed under intersection, then `cl K y` is a member of `K`. -/
theorem cl_mem (hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K) (hy : y ∈ low K) : cl K y ∈ K := by
  obtain ⟨x, hx, hyx⟩ := mem_low.1 hy
  have hne : {x ∈ K | y ⊆ x}.Nonempty := ⟨x, mem_filter.2 ⟨hx, hyx⟩⟩
  have h : cl K y = {x ∈ K | y ⊆ x}.inf' hne id := by
    ext i
    simp [mem_cl, mem_inf']
  rw [h]
  exact inf'_mem (K : Set (Finset (Fin n))) hK _ _ _ fun x hx => (mem_filter.1 hx).1

theorem low_down (hy : y ∈ low K) (h : y' ⊆ y) : y' ∈ low K := by
  obtain ⟨x, hx, hyx⟩ := mem_low.1 hy
  exact mem_low.2 ⟨x, hx, h.trans hyx⟩

theorem subset_low : K ⊆ low K := fun x hx => mem_low.2 ⟨x, hx, Subset.rfl⟩

theorem empty_mem_low (h0 : ∅ ∈ K) : ∅ ∈ low K := subset_low h0

/-! ### The functions `G` -/

/-- Every `G_i` is increasing. -/
theorem G_mono (h : y ⊆ y') (hG : G K i y) : G K i y' :=
  cl_mono (union_subset_union (filter_subset_filter _ h) (filter_subset_filter _ (cl_mono h))) hG

theorem not_G_empty (h0 : ∅ ∈ K) : ¬ G K i ∅ := by simp [G, cl_empty h0]

/-- Lemma 3.1(a). -/
theorem mem_cl_iff : i ∈ cl K y ↔ i ∈ y ∨ G K i y := by
  constructor
  · intro hi
    by_cases hy : i ∈ y
    · exact Or.inl hy
    · refine Or.inr (cl_mono (fun l hl => ?_) hi)
      rcases lt_trichotomy l i with h | h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hl, h⟩)
      · exact absurd (h ▸ hl) hy
      · exact mem_union_right _ (mem_filter.2 ⟨subset_cl hl, h⟩)
  · rintro (h | h)
    · exact subset_cl h
    · refine mem_cl.2 fun x hx hyx => mem_cl.1 h x hx (union_subset ?_ ?_)
      · exact (filter_subset _ _).trans hyx
      · exact (filter_subset _ _).trans (cl_subset hx hyx)

/-! ### One step of the induction -/

private theorem insert_subset_iff_of_mem_cl (hj : j ∈ cl K y) (hx : x ∈ K) : insert j y ⊆ x ↔ y ⊆ x :=
  ⟨(subset_insert j y).trans, fun h => insert_subset (mem_cl.1 hj x hx h) h⟩

private theorem cl_insert (hj : j ∈ cl K y) : cl K (insert j y) = cl K y := by
  ext i
  rw [mem_cl, mem_cl]
  exact forall₂_congr fun x hx => by rw [insert_subset_iff_of_mem_cl hj hx]

private theorem insert_mem_low (hj : j ∈ cl K y) : insert j y ∈ low K ↔ y ∈ low K := by
  rw [mem_low, mem_low]
  exact exists_congr fun x => and_congr_right fun hx => insert_subset_iff_of_mem_cl hj hx

private theorem G_insert (hj : j ∈ cl K y) (hij : i ≤ j) : G K i (insert j y) ↔ G K i y := by
  unfold G
  rw [cl_insert hj, filter_insert, ite_eq_right hij.not_gt]

private theorem wt_insert (q : Fin n → ℝ) (hj : j ∉ y) :
    wt q univ (insert j y) * (1 - q j) = wt q univ y * q j := by
  unfold wt
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => if i ∈ y then q i else 1 - q i)
    (mem_univ j), ite_eq_left (mem_insert_self j y), ite_eq_right hj,
    prod_congr rfl fun i hi => if_congr (mem_insert.trans (or_iff_right (ne_of_mem_erase hi))) rfl rfl]
  ring

/-- The possible states after the first `k` places have been visited. -/
private def St (K : Finset (Finset (Fin n))) (k : ℕ) : Finset (Finset (Fin n)) :=
  {y ∈ low K | ∀ i : Fin n, k ≤ i.val → i ∈ cl K y → i ∈ y}

/-- The weights of the states after the first `k` places have been visited. -/
private noncomputable def Wk (K : Finset (Finset (Fin n))) (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) (k : ℕ)
    (y : Finset (Fin n)) : ℝ :=
  wt q univ y * φ (cl K y) * ∏ i : Fin n, if i.val < k ∧ G K i y then q i else 1

/-- At a state after `j` steps, a coin is tossed at `j` only if `j` is present, and `j` is in the closure of the
rest. -/
private theorem coin (hy : y ∈ St K j) (hG : G K j y) : j ∈ y ∧ j ∈ cl K (y.erase j) := by
  have h := (mem_filter.1 hy).2
  refine ⟨h j le_rfl (mem_cl_iff.2 (Or.inr hG)), cl_mono (fun l hl => ?_) hG⟩
  rcases mem_union.1 hl with hl | hl
  · exact mem_erase.2 ⟨(mem_filter.1 hl).2.ne, (mem_filter.1 hl).1⟩
  · obtain ⟨hl, hjl⟩ := mem_filter.1 hl
    exact mem_erase.2 ⟨hjl.ne', h l (Fin.le_def.1 hjl.le) hl⟩

private theorem Wk_succ (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) :
    Wk K q φ (j + 1) y = Wk K q φ j y * if G K j y then q j else 1 := by
  unfold Wk
  rw [mul_assoc _ _ (ite _ _ _), ← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase univ (fun i : Fin n => if i.val < j.val ∧ G K i y then q i else 1) (mem_univ j),
    prod_congr rfl fun i hi => if_congr (and_congr_left fun _ => show i.val < j.val + 1 ↔ i.val < j.val from
      ⟨fun h => lt_of_le_of_ne (Nat.lt_succ_iff.1 h) (Fin.val_ne_of_ne (ne_of_mem_erase hi)), Nat.lt_succ_of_lt⟩)
      rfl rfl]
  simp [mul_comm]

private theorem Wk_insert (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) (hj : j ∈ cl K y) (hy : j ∉ y) :
    Wk K q φ (j + 1) y = Wk K q φ j (insert j y) * (1 - q j) := by
  have hG : G K j y := (mem_cl_iff.1 hj).resolve_left hy
  have hp : (∏ i : Fin n, if i.val < j.val ∧ G K i (insert j y) then q i else 1) =
      ∏ i : Fin n, if i.val < j.val ∧ G K i y then q i else 1 :=
    prod_congr rfl fun i _ => if_congr (and_congr_right fun h => G_insert hj (Fin.le_def.2 h.le)) rfl rfl
  rw [Wk_succ, ite_eq_left hG]
  unfold Wk
  rw [cl_insert hj, hp]
  linear_combination (-(φ (cl K y) * ∏ i : Fin n, if i.val < j.val ∧ G K i y then q i else 1)) * wt_insert q hy

/-- One step of the induction: the place `j` is visited. -/
private theorem step (q : Fin n → ℝ) (φ ψ : Finset (Fin n) → ℝ) (j : Fin n) :
    ∑ y ∈ St K (j + 1), Wk K q φ (j + 1) y * ψ y =
      ∑ y ∈ St K j, Wk K q φ j y * if G K j y then q j * ψ y + (1 - q j) * ψ (y.erase j) else ψ y := by
  have h1 : {y ∈ St K (j + 1) | j ∈ cl K y → j ∈ y} = St K j := by
    ext y
    simp only [St, mem_filter, and_assoc]
    refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h j le_rfl⟩⟩
    rcases hi.eq_or_lt with hi | hi
    · exact Fin.ext hi ▸ h.2
    · exact h.1 i hi
  have h2 : ∑ y ∈ St K (j + 1) with ¬ (j ∈ cl K y → j ∈ y), Wk K q φ (j + 1) y * ψ y =
      ∑ y ∈ St K j with G K j y, Wk K q φ j y * ((1 - q j) * ψ (y.erase j)) := by
    refine sum_nbij' (insert j) (fun y => y.erase j) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hy, hj⟩ := mem_filter.1 hy
      obtain ⟨hj, hjy⟩ := Classical.not_imp.1 hj
      obtain ⟨hl, hy⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_filter.2 ⟨(insert_mem_low hj).2 hl, fun i hi hiy => ?_⟩,
        (G_insert hj le_rfl).2 ((mem_cl_iff.1 hj).resolve_left hjy)⟩
      rcases hi.eq_or_lt with hi | hi
      · exact Fin.ext hi ▸ mem_insert_self j y
      · exact mem_insert_of_mem (hy i hi (cl_insert hj ▸ hiy))
    · intro y hy
      obtain ⟨hy, hG⟩ := mem_filter.1 hy
      obtain ⟨hj, hjy⟩ := coin hy hG
      obtain ⟨hl, hy⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_filter.2 ⟨low_down hl (erase_subset _ _), fun i hi hiy => ?_⟩,
        Classical.not_imp.2 ⟨hjy, notMem_erase j y⟩⟩
      exact mem_erase.2 ⟨fun h => by subst h; omega, hy i (by omega) (cl_mono (erase_subset _ _) hiy)⟩
    · intro y hy
      exact erase_insert (Classical.not_imp.1 (mem_filter.1 hy).2).2
    · intro y hy
      exact insert_erase (coin (mem_filter.1 hy).1 (mem_filter.1 hy).2).1
    · intro y hy
      obtain ⟨hj, hjy⟩ := Classical.not_imp.1 (mem_filter.1 hy).2
      rw [Wk_insert q φ hj hjy, erase_insert hjy, mul_assoc]
  rw [← sum_filter_add_sum_filter_not (St K (j + 1)) (fun y => j ∈ cl K y → j ∈ y), h1, h2, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Wk_succ]
  split_ifs <;> ring

/-! ### Lemma 3.1(b) -/

/-- The weight of `y` in the law (3.1) of `Y`, without the factor `1 / Z`; `φ` is `ω` in the paper. -/
noncomputable def W (K : Finset (Finset (Fin n))) (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) (y : Finset (Fin n)) :
    ℝ :=
  wt q univ y * φ (cl K y) * ∏ i, if G K i y then q i else 1

private theorem sum_last (q : Fin n → ℝ) (φ ψ : Finset (Fin n) → ℝ) :
    ∑ y ∈ St K n, Wk K q φ n y * ψ y = ∑ y ∈ low K, W K q φ y * ψ y := by
  have h : St K n = low K := filter_true_of_mem fun y _ i hi => absurd i.isLt hi.not_gt
  rw [h]
  exact sum_congr rfl fun y _ => by simp [Wk, W]

/-- The weights of `Y` and the weights of `X` have the same sum `Z`. -/
theorem gen_total (hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K) (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) :
    ∑ x ∈ K, wt q univ x * φ x = ∑ y ∈ low K, W K q φ y := by
  have h : ∀ k ≤ n, ∑ y ∈ St K k, Wk K q φ k y * 1 = ∑ x ∈ K, wt q univ x * φ x := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : St K 0 = K := by
        ext y
        refine ⟨fun hy => ?_, fun hy => mem_filter.2 ⟨subset_low hy, fun i _ hi => cl_eq_self hy ▸ hi⟩⟩
        obtain ⟨hl, hy⟩ := mem_filter.1 hy
        have hc : cl K y = y := Subset.antisymm (fun i hi => hy i (Nat.zero_le _) hi) subset_cl
        exact hc ▸ cl_mem hK hl
      rw [h0]
      exact sum_congr rfl fun y hy => by simp [Wk, cl_eq_self hy]
    | succ k ih =>
      intro hk
      rw [← ih (Nat.le_of_succ_le hk), step q φ (fun _ => 1) ⟨k, hk⟩]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
  rw [← h n le_rfl, sum_last q φ fun _ => 1]
  simp

/-- Given that a coin is tossed at `i`, it shows `1` with probability `q i` (proof of Lemma 3.1(b)). -/
theorem gen_coin (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) (i : Fin n) :
    ∑ y ∈ low K with (G K i y ∧ i ∈ y), W K q φ y = q i * ∑ y ∈ low K with G K i y, W K q φ y := by
  let ψ : Finset (Fin n) → ℝ := fun y => if G K i y then (if i ∈ y then 1 else 0) - q i else 0
  have h : ∀ k, i.val + 1 ≤ k → k ≤ n → ∑ y ∈ St K k, Wk K q φ k y * ψ y = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [step q φ ψ i]
      refine sum_eq_zero fun y hy => ?_
      by_cases hG : G K i y
      · obtain ⟨hi, hc⟩ := coin hy hG
        have hG' : G K i (y.erase i) := (mem_cl_iff.1 hc).resolve_left (notMem_erase i y)
        simp only [ψ, ite_eq_left hG, ite_eq_left hG', ite_eq_left hi, ite_eq_right (notMem_erase i y)]
        ring
      · simp [ψ, hG]
    | succ k hk ih =>
      intro hkn
      rw [← ih (Nat.le_of_succ_le hkn), step q φ ψ ⟨k, hkn⟩]
      refine sum_congr rfl fun y hy => ?_
      split_ifs with hG
      · obtain ⟨hj, hc⟩ := coin (j := ⟨k, hkn⟩) hy hG
        have hik : i < ⟨k, hkn⟩ := Fin.lt_def.2 hk
        have hψ : ψ (y.erase ⟨k, hkn⟩) = ψ y := by
          have hGi := G_insert hc hik.le
          rw [insert_erase hj] at hGi
          simp only [ψ, hGi, mem_erase, hik.ne, ne_eq, not_false_eq_true, true_and]
        rw [hψ]
        ring
      · rfl
  have h' := h n i.isLt le_rfl
  rw [sum_last q φ ψ] at h'
  rw [← sub_eq_zero, ← h', mul_sum, ← filter_filter, sum_filter, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp only [ψ]
  split_ifs <;> ring

/-- The identity `m_i = r_i + p_i c_i` in (3.2), multiplied by `Z`. -/
theorem gen_marginal (hK : ∀ A ∈ K, ∀ B ∈ K, A ∩ B ∈ K) (q : Fin n → ℝ) (φ : Finset (Fin n) → ℝ) (i : Fin n) :
    ∑ x ∈ K with i ∈ x, wt q univ x * φ x =
      ∑ y ∈ low K with i ∈ y, W K q φ y + (1 - q i) * ∑ y ∈ low K with G K i y, W K q φ y := by
  have h := gen_total hK q fun x => if i ∈ x then φ x else 0
  have hl : ∑ x ∈ K with i ∈ x, wt q univ x * φ x = ∑ x ∈ K, wt q univ x * if i ∈ x then φ x else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hl, h, sub_mul, one_mul, ← gen_coin q φ i, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : i ∈ y <;> by_cases h2 : G K i y <;> simp [W, mem_cl_iff, h1, h2]

/-- The inequality `r_i ≥ q_i c_i` in (3.2), multiplied by `Z`. -/
theorem gen_le {q : Fin n → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {φ : Finset (Fin n) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (i : Fin n) :
    q i * ∑ y ∈ low K with G K i y, W K q φ y ≤ ∑ y ∈ low K with i ∈ y, W K q φ y := by
  rw [← gen_coin q φ i]
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun y _ h => h.2) fun y _ _ => ?_
  refine mul_nonneg (mul_nonneg (prod_nonneg fun l _ => ?_) (hφ _)) (prod_nonneg fun l _ => ?_)
  · split_ifs
    · exact (hq0 l).le
    · exact sub_nonneg.2 (hq1 l).le
  · split_ifs
    · exact (hq0 l).le
    · exact zero_le_one

end WeightedUnionClosed
