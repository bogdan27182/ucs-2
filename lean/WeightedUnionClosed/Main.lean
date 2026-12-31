module

public import WeightedUnionClosed.Correlation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The main inequality

This is Theorem 5.1 of the paper. It sharpens Lemma 3 of A. Aguilera (doi:10.5281/zenodo.25533525), and the sets `EU`
and the expansion `sum_EU` are also used in the proof of that lemma.

The index set `J` contains one index for every element of the ground set and further indices for the monotone weight.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J] {q : ι → ℝ}

/-- `ln x ≤ x - 1` in the form that is used here. -/
theorem one_add_log_le {t x : ℝ} (hx : 0 < x) : 1 + (t + Real.log x) ≤ Real.exp t * x := by
  have h := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos t) hx)
  rw [Real.log_mul (Real.exp_pos t).ne' hx.ne', Real.log_exp] at h
  linarith

section

variable (q) (H : Set (Finset ι)) (G : J → Finset ι → Prop) (h : J → ℝ)

open scoped Classical in
/-- `b G h j y` is `h j` if `G j y` does not hold, and `0` otherwise. -/
noncomputable def b (j : J) (y : Finset ι) : ℝ := if G j y then 0 else h j

/-- The mass of `y` before normalization, equation (3.4) of the paper up to a constant factor. -/
noncomputable def dens (T : Finset J) (y : Finset ι) : ℝ := wt q univ y * (ind H y * Real.exp (∑ j ∈ T, b G h j y))

/-- The down-set `E_U` of the paper. -/
def EU (U : Finset J) : Set (Finset ι) := {y | y ∈ H ∧ ∀ j ∈ U, ¬ G j y}

end

variable {H : Set (Finset ι)} {G : J → Finset ι → Prop} {h : J → ℝ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem EU_lower (hH : IsLowerSet H) (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (U : Finset J) :
    IsLowerSet (EU H G U) :=
  fun _ _ hba ha => ⟨hH hba ha.1, fun j hj hb => ha.2 j hj (hG j _ _ hba hb)⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
/-- Equation (5.2) of the paper. -/
theorem sum_EU (S : Finset J) (y : Finset ι) :
    ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * ind (EU H G U) y =
      ind H y * Real.exp (∑ j ∈ S, b G h j y) := by
  classical
  have e1 : ∀ U, (∏ j ∈ U, (Real.exp (h j) - 1)) * ind (EU H G U) y =
      ind H y * ∏ j ∈ U, (Real.exp (b G h j y) - 1) := fun U => by
    by_cases hy : y ∈ EU H G U
    · have : ∏ j ∈ U, (Real.exp (b G h j y) - 1) = ∏ j ∈ U, (Real.exp (h j) - 1) :=
        prod_congr rfl fun j hj => by rw [b, ite_eq_right (hy.2 j hj)]
      rw [this, ind, ind, ite_eq_left hy, ite_eq_left hy.1]
      ring
    · rw [ind, ite_eq_right hy, mul_zero]
      by_cases hH : y ∈ H
      · obtain ⟨j, hj, hGj⟩ : ∃ j ∈ U, G j y := by
          by_contra hcon
          exact hy ⟨hH, fun j hj hGj => hcon ⟨j, hj, hGj⟩⟩
        rw [prod_eq_zero hj (by rw [b, ite_eq_left hGj, Real.exp_zero, sub_self]), mul_zero]
      · rw [ind, ite_eq_right hH, zero_mul]
  rw [sum_congr rfl fun U _ => e1 U, ← mul_sum, ← prod_one_add, Real.exp_sum]
  exact congrArg _ (prod_congr rfl fun j _ => by ring)

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem b_anti (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (hh : ∀ j, 0 ≤ h j) (j : J) {y y' : Finset ι} (hy : y ⊆ y') :
    b G h j y' ≤ b G h j y := by
  unfold b
  by_cases h' : G j y
  · rw [ite_eq_left h', ite_eq_left (hG j y y' hy h')]
  · rw [ite_eq_right h']
    split_ifs
    exacts [hh j, le_rfl]

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem factor_anti (hH : IsLowerSet H) (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (hh : ∀ j, 0 ≤ h j) (T : Finset J) :
    Antitone fun y => ind H y * Real.exp (∑ j ∈ T, b G h j y) := fun y y' hy => by
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (sum_le_sum fun j _ => b_anti hG hh j hy)) (Real.exp_pos _).le
    (ind_nonneg H y)
  unfold ind
  by_cases h' : y' ∈ H
  · rw [ite_eq_left h', ite_eq_left (hH hy h')]
  · rw [ite_eq_right h']
    split_ifs <;> simp

omit [DecidableEq J] in
theorem dens_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (T : Finset J) (y : Finset ι) : 0 ≤ dens q H G h T y :=
  mul_nonneg (wt_nonneg h0 h1 _ _) (mul_nonneg (ind_nonneg H y) (Real.exp_pos _).le)

omit [DecidableEq J] in
theorem dens_pos (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (T : Finset J) {y : Finset ι} (hy : y ∈ H) :
    0 < dens q H G h T y := by
  unfold dens ind
  rw [ite_eq_left hy, one_mul]
  exact mul_pos (wt_pos h0 h1 _ _) (Real.exp_pos _)

omit [DecidableEq J] in
theorem dens_eq_zero (T : Finset J) {y : Finset ι} (hy : y ∉ H) : dens q H G h T y = 0 := by
  unfold dens ind
  rw [ite_eq_right hy, zero_mul, mul_zero]

/-- The function `g_i` of Lemma 4.1 in the proof of Theorem 5.1, at the set `y`. -/
noncomputable def gg (q r : ι → ℝ) (i : ι) (y : Finset ι) : ℝ := if i ∈ y then (1 - q i) * r i / q i else 1 - r i

omit [DecidableEq J] in
/-- The mean of `ln g_i`. -/
theorem sum_log_gg {T : Finset J} {N : ℝ} (hN : N = ∑ y, dens q H G h T y) {r : ι → ℝ}
    (hr : ∀ i, r i * N = ∑ y with i ∈ y, dens q H G h T y) (i : ι) :
    ∑ y, dens q H G h T y * Real.log (gg q r i y) = -(N * term (q i) (r i)) := by
  have e : ∀ y, dens q H G h T y * Real.log (gg q r i y) =
      (if i ∈ y then dens q H G h T y else 0) * (Real.log ((1 - q i) * r i / q i) - Real.log (1 - r i)) +
        dens q H G h T y * Real.log (1 - r i) := fun y => by
    unfold gg
    split_ifs <;> ring
  rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, ← hr, ← hN, term]
  ring

/-- **Lemma 5.2**, the inequality for a fixed set `S` of indices. Here `N` is the normalizing constant
and `r i * N` is the mass of the sets that contain `i`. -/
theorem fixed_set (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (hH : IsLowerSet H) (hH0 : ∅ ∈ H)
    (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (hG0 : ∀ j, ¬ G j ∅) (hh : ∀ j, 0 ≤ h j) {T S : Finset J}
    (hS : S ⊆ T) {N : ℝ} (hN : N = ∑ y, dens q H G h T y) {r : ι → ℝ}
    (hr : ∀ i, r i * N = ∑ y with i ∈ y, dens q H G h T y) (hr1 : ∀ i, r i < 1) :
    Real.exp (∑ j ∈ S, h j) * ∑ y, dens q H G h T y * ∑ j ∈ S, (h j - b G h j y) ≤
      ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) *
        ∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i)) := by
  have hN0 : 0 < N := by
    rw [hN]
    exact sum_pos' (fun y _ => dens_nonneg h0 h1 T y) ⟨∅, mem_univ _, dens_pos h0 h1 T hH0⟩
  have hrpos : ∀ i, 0 ≤ r i := fun i =>
    nonneg_of_mul_nonneg_left (by rw [hr i]; exact sum_nonneg fun y _ => dens_nonneg h0 h1 T y) hN0
  have hrpos' : ∀ i, ∀ y ∈ H, i ∈ y → 0 < r i := fun i y hy hi =>
    pos_of_mul_pos_left (by
      rw [hr i]
      exact sum_pos' (fun y _ => dens_nonneg h0 h1 T y) ⟨y, mem_filter.2 ⟨mem_univ _, hi⟩, dens_pos h0 h1 T hy⟩) hN0.le
  have hσ : ∀ U : Finset J, 0 ≤ ∏ j ∈ U, (Real.exp (h j) - 1) := fun U =>
    prod_nonneg fun j _ => sub_nonneg.2 (Real.one_le_exp (hh j))
  -- the decreasing function to which Lemma 4.1 is applied
  set f : Finset ι → ℝ := fun y => ind H y * Real.exp (∑ j ∈ T \ S, b G h j y) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => mul_nonneg (ind_nonneg H y) (Real.exp_pos _).le
  have hW : ∀ y, dens q H G h T y = wt q univ y * (f y * Real.exp (∑ j ∈ S, b G h j y)) := fun y => by
    rw [dens, hf, ← sum_sdiff hS, Real.exp_add]
    ring
  set ψ : Finset J → Finset ι → ℝ := fun U y => ∏ i, gg q r i y ^ dd q univ (EU H G U) i with hψ
  have hcor : ∀ U, ex q univ (fun y => f y * ψ U y) ≤ ex q univ fun y => f y * ind (EU H G U) y := fun U =>
    correlation (g₀ := fun i => 1 - r i) (g₁ := fun i => (1 - q i) * r i / q i) h0 h1
      (fun i => (sub_pos.2 (hr1 i)).le)
      (fun i => div_nonneg (mul_nonneg (sub_pos.2 (h1 i)).le (hrpos i)) (h0 i).le)
      (fun i => by have := h0 i; field_simp; ring) univ _ (EU_lower hH hG U) ⟨hH0, fun j _ => hG0 j⟩ f hf0
      (factor_anti hH hG hh _)
  have htot : ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * ex q univ (fun y => f y * ind (EU H G U) y) = N := by
    unfold ex
    rw [hN, powerset_univ]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [hW y]
    have : ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * (wt q univ y * (f y * ind (EU H G U) y)) =
        wt q univ y * f y * ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * ind (EU H G U) y := by
      rw [mul_sum]
      exact sum_congr rfl fun U _ => by ring
    rw [this, sum_EU]
    have : f y * ind H y = f y := by
      simp only [hf, ind]
      split_ifs <;> simp
    linear_combination (wt q univ y * Real.exp (∑ j ∈ S, b G h j y)) * this
  have hone : ∑ U ∈ S.powerset, ∏ j ∈ U, (Real.exp (h j) - 1) = Real.exp (∑ j ∈ S, h j) := by
    rw [← prod_one_add, Real.exp_sum]
    exact prod_congr rfl fun j _ => by ring
  -- `ln x ≤ x - 1` for every pair `(U, y)`
  have hpt : ∀ U y, dens q H G h T y * (1 + (∑ j ∈ S, (h j - b G h j y) + ∑ i, dd q univ (EU H G U) i *
      Real.log (gg q r i y))) ≤ Real.exp (∑ j ∈ S, h j) * (wt q univ y * (f y * ψ U y)) := fun U y => by
    by_cases hy : y ∈ H
    · have hgp : ∀ i, 0 < gg q r i y := fun i => by
        unfold gg
        split_ifs with hi
        · exact div_pos (mul_pos (sub_pos.2 (h1 i)) (hrpos' i y hy hi)) (h0 i)
        · exact sub_pos.2 (hr1 i)
      have hlog : Real.log (ψ U y) = ∑ i, dd q univ (EU H G U) i * Real.log (gg q r i y) := by
        rw [hψ, Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hgp i) _).ne']
        exact sum_congr rfl fun i _ => Real.log_rpow (hgp i) _
      have := one_add_log_le (t := ∑ j ∈ S, (h j - b G h j y))
        (prod_pos fun i (_ : i ∈ univ) => Real.rpow_pos_of_pos (hgp i) (dd q univ (EU H G U) i))
      rw [← hlog]
      refine (mul_le_mul_of_nonneg_left this (dens_nonneg h0 h1 T y)).trans (le_of_eq ?_)
      rw [hW y, sum_sub_distrib, Real.exp_sub]
      have := (Real.exp_pos (∑ j ∈ S, b G h j y)).ne'
      field_simp
      rfl
    · rw [dens_eq_zero T hy, zero_mul]
      have : f y = 0 := by simp only [hf, ind, ite_eq_right hy, zero_mul]
      rw [this, zero_mul, mul_zero, mul_zero]
  have hsum : ∀ U, N + ∑ y, dens q H G h T y * ∑ j ∈ S, (h j - b G h j y) -
      ∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i)) ≤
        Real.exp (∑ j ∈ S, h j) * ex q univ (fun y => f y * ind (EU H G U) y) := fun U => by
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun y (_ : y ∈ univ) => hpt U y).trans ?_)
    · have e1 : ∑ y, dens q H G h T y * ∑ i, dd q univ (EU H G U) i * Real.log (gg q r i y) =
          -∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i)) := by
        simp only [mul_sum]
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_neg, ← sum_log_gg hN hr i, mul_sum]
        exact sum_congr rfl fun y _ => by ring
      simp only [mul_add, mul_one, sum_add_distrib]
      rw [e1, ← hN]
      ring
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have := hcor U
      unfold ex at this ⊢
      rw [powerset_univ] at this ⊢
      exact this
  have := sum_le_sum fun U (_ : U ∈ S.powerset) => mul_le_mul_of_nonneg_left (hsum U) (hσ U)
  have e2 : ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) *
      (Real.exp (∑ j ∈ S, h j) * ex q univ (fun y => f y * ind (EU H G U) y)) = Real.exp (∑ j ∈ S, h j) * N := by
    rw [← htot, mul_sum]
    exact sum_congr rfl fun U _ => by ring
  have e3 : ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) *
      (N + ∑ y, dens q H G h T y * ∑ j ∈ S, (h j - b G h j y) -
      ∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i))) =
      Real.exp (∑ j ∈ S, h j) * (N + ∑ y, dens q H G h T y * ∑ j ∈ S, (h j - b G h j y)) -
        ∑ U ∈ S.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) *
          ∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i)) := by
    rw [← hone, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun U _ => by ring
  rw [e2, e3] at this
  linarith

omit [DecidableEq J] in
/-- Summation over all pairs `(U, y)` with `y ∈ E_U`. -/
theorem sum_pairs (T : Finset J) (F : Finset ι → ℝ) :
    ∑ U ∈ T.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * ∑ y, wt q univ y * (F y * ind (EU H G U) y) =
      ∑ y, F y * dens q H G h T y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  unfold dens
  rw [← sum_EU, mul_sum, mul_sum]
  exact sum_congr rfl fun U _ => by ring

omit [DecidableEq J] in
theorem sum_mass (T : Finset J) :
    ∑ U ∈ T.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * mass q univ (EU H G U) = ∑ y, dens q H G h T y := by
  have := sum_pairs (q := q) (H := H) (G := G) (h := h) T fun _ => 1
  simp only [one_mul] at this
  rw [← this]
  unfold mass ex
  rw [powerset_univ]

omit [DecidableEq J] in
theorem sum_massAt (T : Finset J) (i : ι) :
    ∑ U ∈ T.powerset, (∏ j ∈ U, (Real.exp (h j) - 1)) * massAt q univ (EU H G U) i =
      ∑ y with i ∈ y, dens q H G h T y := by
  have := sum_pairs (q := q) (H := H) (G := G) (h := h) T fun y => if i ∈ y then 1 else 0
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [sum_filter, ← this]
  unfold massAt ex
  rw [powerset_univ]

omit [DecidableEq J] in
/-- `r_i ≤ q_i`, the consequence of (5.3) in the paper. -/
theorem dens_at_le (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (hH : IsLowerSet H)
    (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (hh : ∀ j, 0 ≤ h j) (T : Finset J) (i : ι) :
    ∑ y with i ∈ y, dens q H G h T y ≤ q i * ∑ y, dens q H G h T y := by
  rw [← sum_massAt, ← sum_mass, mul_sum]
  refine sum_le_sum fun U _ => ?_
  have := mul_le_mul_of_nonneg_left (massAt_le h0 h1 (EU_lower hH hG U) (mem_univ i))
    (prod_nonneg fun j (_ : j ∈ U) => sub_nonneg.2 (Real.one_le_exp (hh j)))
  linarith

/-- **Theorem 5.1.** The law of `Y` is `dens / N`; `c j` and `r i` are the probabilities of `G j Y` and of `i ∈ Y`. -/
theorem main_inequality (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (hH : IsLowerSet H) (hH0 : ∅ ∈ H)
    (hG : ∀ j y y', y ⊆ y' → G j y → G j y') (hG0 : ∀ j, ¬ G j ∅) (hh : ∀ j, 0 ≤ h j) {T : Finset J}
    {N : ℝ} (hN : N = ∑ y, dens q H G h T y) {r : ι → ℝ} (hr : ∀ i, r i * N = ∑ y with i ∈ y, dens q H G h T y)
    (hr1 : ∀ i, r i < 1) {c : J → ℝ}
    (hc : ∀ j, (1 - c j) * (h j * N) = ∑ y, dens q H G h T y * b G h j y) :
    ∑ j ∈ T, h j * (c j * (1 - c j)) ≤ ∑ i, (1 - r i / q i) * term (q i) (r i) := by
  classical
  have hN0 : 0 < N := by
    rw [hN]
    exact sum_pos' (fun y _ => dens_nonneg h0 h1 T y) ⟨∅, mem_univ _, dens_pos h0 h1 T hH0⟩
  -- the set `A(y)` of the paper
  set A : Finset ι → Finset J := fun y => {j ∈ T | ¬ G j y} with hA
  have hAb : ∀ (F : J → ℝ) y, ∑ j ∈ A y, h j * F j = ∑ j ∈ T, b G h j y * F j := fun F y => by
    rw [hA, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    unfold b
    split_ifs <;> simp
  have hAh : ∀ y, ∑ j ∈ A y, h j = ∑ j ∈ T, b G h j y := fun y => by simpa using hAb (fun _ => 1) y
  set σ : Finset J → ℝ := fun U => ∏ j ∈ U, (Real.exp (h j) - 1)
  set X : Finset J → ℝ := fun U => ∑ i, dd q univ (EU H G U) i * (N * term (q i) (r i)) with hX
  -- the inequality for `S = A(y)`, multiplied by the mass of `y`
  have key : ∀ y, dens q H G h T y * ∑ j ∈ T, b G h j y * (c j * N) ≤
      ∑ U ∈ T.powerset, σ U * X U * (wt q univ y * ind (EU H G U) y) := fun y => by
    have h2 := fixed_set (S := A y) h0 h1 hH hH0 hG hG0 hh (filter_subset _ _) hN hr hr1
    have h3 : ∑ y', dens q H G h T y' * ∑ j ∈ A y, (h j - b G h j y') = ∑ j ∈ T, b G h j y * (c j * N) := by
      rw [← hAb]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, ← hN, ← hc]
      ring
    rw [h3, hAh] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (wt_nonneg h0 h1 univ y) (ind_nonneg H y))
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
    · unfold dens
      ring
    · have h5 : (A y).powerset = {U ∈ T.powerset | ∀ j ∈ U, ¬ G j y} := by
        ext U
        simp only [hA, mem_powerset, mem_filter, subset_iff]
        exact ⟨fun hU => ⟨fun j hj => (hU hj).1, fun j hj => (hU hj).2⟩, fun hU j hj => ⟨hU.1 hj, hU.2 j hj⟩⟩
      rw [h5, sum_filter, mul_sum]
      refine sum_congr rfl fun U _ => ?_
      by_cases hU : ∀ j ∈ U, ¬ G j y
      · have : ind (EU H G U) y = ind H y := by
          unfold ind
          by_cases hy : y ∈ H
          · rw [ite_eq_left hy, ite_eq_left (show y ∈ EU H G U from ⟨hy, hU⟩)]
          · rw [ite_eq_right hy, ite_eq_right fun h : y ∈ EU H G U => hy h.1]
        rw [ite_eq_left hU, this]
        ring
      · have : ind (EU H G U) y = 0 := ite_eq_right fun h : y ∈ EU H G U => hU h.2
        rw [ite_eq_right hU, this]
        ring
  have hsum := sum_le_sum fun y (_ : y ∈ univ) => key y
  have hl : ∑ y, dens q H G h T y * ∑ j ∈ T, b G h j y * (c j * N) =
      N ^ 2 * ∑ j ∈ T, h j * (c j * (1 - c j)) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have : ∑ y, dens q H G h T y * (b G h j y * (c j * N)) = (∑ y, dens q H G h T y * b G h j y) * (c j * N) := by
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by ring
    rw [this, ← hc]
    ring
  have hmass : ∑ U ∈ T.powerset, σ U * mass q univ (EU H G U) = N := by rw [hN, ← sum_mass]
  have hmassAt : ∀ i, ∑ U ∈ T.powerset, σ U * massAt q univ (EU H G U) i = r i * N := fun i => by
    rw [hr, ← sum_massAt]
  have hright : ∑ y, ∑ U ∈ T.powerset, σ U * X U * (wt q univ y * ind (EU H G U) y) =
      N ^ 2 * ∑ i, (1 - r i / q i) * term (q i) (r i) := by
    rw [sum_comm]
    have h6 : ∀ U, ∑ y, σ U * X U * (wt q univ y * ind (EU H G U) y) =
        ∑ i, N * term (q i) (r i) * (σ U * mass q univ (EU H G U) - σ U * massAt q univ (EU H G U) i / q i) :=
      fun U => by
        have hM : 0 < mass q univ (EU H G U) := mass_pos h0 h1 ⟨hH0, fun j _ => hG0 j⟩
        have : ∑ y, σ U * X U * (wt q univ y * ind (EU H G U) y) = σ U * X U * mass q univ (EU H G U) := by
          unfold mass ex
          rw [powerset_univ, ← mul_sum]
        rw [this, hX, mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have := h0 i
        unfold dd
        field_simp
    rw [sum_congr rfl fun U _ => h6 U, sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, sum_sub_distrib, hmass, ← sum_div, hmassAt]
    ring
  rw [hl, hright] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end WeightedUnionClosed
