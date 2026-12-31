module

public import WeightedUnionClosed.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The correlation inequality

This is Lemma 4.1 of the paper, proved by induction on the ground set.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

variable {ι : Type*} [DecidableEq ι] {q : ι → ℝ} {S : Finset ι} {j : ι}

/-- The expectation of `f` under the product law on the subsets of `S`. -/
noncomputable def ex (q : ι → ℝ) (S : Finset ι) (f : Finset ι → ℝ) : ℝ := ∑ A ∈ S.powerset, wt q S A * f A

theorem wt_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (S A : Finset ι) : 0 ≤ wt q S A :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

theorem wt_pos (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (S A : Finset ι) : 0 < wt q S A :=
  prod_pos fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

/-- Conditioning on one coordinate. -/
theorem ex_insert (hj : j ∉ S) (f : Finset ι → ℝ) :
    ex q (insert j S) f = (1 - q j) * ex q S f + q j * ex q S fun A => f (insert j A) := by
  unfold ex
  rw [sum_powerset_insert hj, mul_sum, mul_sum]
  have hw : ∀ A ⊆ S, wt q (insert j S) A = (1 - q j) * wt q S A := fun A hA => by
    unfold wt
    rw [prod_insert hj, ite_eq_right fun h => hj (hA h)]
  have hw' : ∀ A ⊆ S, wt q (insert j S) (insert j A) = q j * wt q S A := fun A hA => by
    unfold wt
    rw [prod_insert hj, ite_eq_left (mem_insert_self j A)]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [this]
  refine congrArg₂ _ (sum_congr rfl fun A hA => ?_) (sum_congr rfl fun A hA => ?_)
  · rw [hw A (mem_powerset.1 hA), mul_assoc]
  · rw [hw' A (mem_powerset.1 hA), mul_assoc]

theorem ex_mono (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {f g : Finset ι → ℝ} (h : ∀ A, f A ≤ g A) :
    ex q S f ≤ ex q S g :=
  sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (wt_nonneg h0 h1 S A)

theorem ex_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {f : Finset ι → ℝ} (h : ∀ A, 0 ≤ f A) : 0 ≤ ex q S f :=
  sum_nonneg fun A _ => mul_nonneg (wt_nonneg h0 h1 S A) (h A)

open scoped Classical in
/-- The indicator function of a family. -/
noncomputable def ind (E : Set (Finset ι)) (A : Finset ι) : ℝ := if A ∈ E then 1 else 0

omit [DecidableEq ι] in
theorem ind_nonneg (E : Set (Finset ι)) (A : Finset ι) : 0 ≤ ind E A := by unfold ind; split_ifs <;> simp

/-- The section of `E` at `j`: the sets `A` such that `insert j A` belongs to `E`. -/
def sec (E : Set (Finset ι)) (j : ι) : Set (Finset ι) := {A | insert j A ∈ E}

theorem sec_lower {E : Set (Finset ι)} (hE : IsLowerSet E) (j : ι) : IsLowerSet (sec E j) :=
  fun _ _ h hA => hE (insert_subset_insert j h) hA

theorem sec_subset {E : Set (Finset ι)} (hE : IsLowerSet E) (j : ι) : sec E j ⊆ E :=
  fun A hA => hE (subset_insert j A) hA

/-- The probability of `E`. -/
noncomputable def mass (q : ι → ℝ) (S : Finset ι) (E : Set (Finset ι)) : ℝ := ex q S (ind E)

/-- The probability that the random set belongs to `E` and contains `i`. -/
noncomputable def massAt (q : ι → ℝ) (S : Finset ι) (E : Set (Finset ι)) (i : ι) : ℝ :=
  ex q S fun A => if i ∈ A then ind E A else 0

/-- `D_i(E) = 1 - π(y_i = 1 | E) / q_i`, equation (2.2) of the paper. -/
noncomputable def dd (q : ι → ℝ) (S : Finset ι) (E : Set (Finset ι)) (i : ι) : ℝ :=
  1 - massAt q S E i / (q i * mass q S E)

theorem mass_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (E : Set (Finset ι)) : 0 ≤ mass q S E :=
  ex_nonneg h0 h1 (ind_nonneg E)

theorem massAt_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) (E : Set (Finset ι)) (i : ι) :
    0 ≤ massAt q S E i :=
  ex_nonneg h0 h1 fun A => by split_ifs <;> simp [ind_nonneg]

theorem mass_pos (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {E : Set (Finset ι)} (hE : ∅ ∈ E) : 0 < mass q S E := by
  refine sum_pos' (fun A _ => mul_nonneg (wt_nonneg h0 h1 S A) (ind_nonneg E A)) ⟨∅, empty_mem_powerset S, ?_⟩
  simp only [ind, ite_eq_left hE, mul_one]
  exact wt_pos h0 h1 S ∅

theorem mass_insert (hj : j ∉ S) (E : Set (Finset ι)) :
    mass q (insert j S) E = (1 - q j) * mass q S E + q j * mass q S (sec E j) := ex_insert hj _

theorem massAt_insert_self (hj : j ∉ S) (E : Set (Finset ι)) :
    massAt q (insert j S) E j = q j * mass q S (sec E j) := by
  unfold massAt mass
  rw [ex_insert hj]
  have : ex q S (fun A => if j ∈ A then ind E A else 0) = 0 :=
    sum_eq_zero fun A hA => by
      simp only [ite_eq_right fun h => hj (mem_powerset.1 hA h), mul_zero]
  rw [this, mul_zero, zero_add]
  simp only [mem_insert_self, ite_true]
  rfl

theorem massAt_insert (hj : j ∉ S) {i : ι} (hi : i ≠ j) (E : Set (Finset ι)) :
    massAt q (insert j S) E i = (1 - q j) * massAt q S E i + q j * massAt q S (sec E j) i := by
  unfold massAt
  rw [ex_insert hj]
  simp only [mem_insert, hi, false_or]
  rfl

theorem mass_sec_le (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {E : Set (Finset ι)} (hE : IsLowerSet E) :
    mass q S (sec E j) ≤ mass q S E :=
  ex_mono h0 h1 fun A => by
    unfold ind
    by_cases h : A ∈ sec E j
    · rw [ite_eq_left h, ite_eq_left (sec_subset hE j h)]
    · rw [ite_eq_right h]; split_ifs <;> simp

/-- In a down-set every element is present with probability at most `q i`. -/
theorem massAt_le (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {E : Set (Finset ι)} (hE : IsLowerSet E) {i : ι}
    (hi : i ∈ S) : massAt q S E i ≤ q i * mass q S E := by
  obtain ⟨T, hT, rfl⟩ : ∃ T, i ∉ T ∧ insert i T = S := ⟨S.erase i, notMem_erase i S, insert_erase hi⟩
  rw [massAt_insert_self hT, mass_insert hT]
  have := mass_sec_le (S := T) (j := i) h0 h1 hE
  refine mul_le_mul_of_nonneg_left ?_ (h0 i).le
  nlinarith [h1 i]

theorem dd_nonneg (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {E : Set (Finset ι)} (hE : IsLowerSet E) {i : ι}
    (hi : i ∈ S) : 0 ≤ dd q S E i :=
  sub_nonneg.2 <| div_le_one_of_le₀ (massAt_le h0 h1 hE hi) (mul_nonneg (h0 i).le (mass_nonneg h0 h1 E))

omit [DecidableEq ι] in
theorem prod_rpow {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) {t : ℝ} : ∏ i ∈ S, f i ^ t = (∏ i ∈ S, f i) ^ t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj, ih fun i hi => hf i (mem_insert_of_mem hi),
      Real.mul_rpow (hf j (mem_insert_self j S)) (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))]

/-- Hölder's inequality for two functions, in the form that is used here. -/
theorem holder (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {a b : Finset ι → ℝ} (ha : ∀ A, 0 ≤ a A) (hb : ∀ A, 0 ≤ b A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ex q S (fun A => a A ^ (1 - t) * b A ^ t) ≤ ex q S a ^ (1 - t) * ex q S b ^ t := by
  have hA := ex_nonneg (S := S) h0 h1 ha
  have hB := ex_nonneg (S := S) h0 h1 hb
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have zero : ∀ f : Finset ι → ℝ, (∀ A, 0 ≤ f A) → ex q S f = 0 → ∀ A ∈ S.powerset, f A = 0 := fun f hf h A hA => by
    have := (sum_eq_zero_iff_of_nonneg fun A _ => mul_nonneg (wt_nonneg h0 h1 S A) (hf A)).1 h A hA
    exact (mul_eq_zero.1 this).resolve_left (wt_pos h0 h1 S A).ne'
  rcases eq_or_lt_of_le hA with hA | hA
  · rw [← hA, Real.zero_rpow (sub_pos.2 ht1').ne', zero_mul]
    refine (sum_eq_zero fun A h => ?_).le
    simp only [zero a ha hA.symm A h, Real.zero_rpow (sub_pos.2 ht1').ne', zero_mul, mul_zero]
  rcases eq_or_lt_of_le hB with hB | hB
  · rw [← hB, Real.zero_rpow ht0'.ne', mul_zero]
    refine (sum_eq_zero fun A h => ?_).le
    simp only [zero b hb hB.symm A h, Real.zero_rpow ht0'.ne', mul_zero]
  have key : ∀ A, a A ^ (1 - t) * b A ^ t ≤
      (ex q S a ^ (1 - t) * ex q S b ^ t) * ((1 - t) * (a A / ex q S a) + t * (b A / ex q S b)) := fun A => by
    have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - t) ht0
      (div_nonneg (ha A) hA.le) (div_nonneg (hb A) hB.le) (by ring)
    rw [Real.div_rpow (ha A) hA.le, Real.div_rpow (hb A) hB.le] at h
    have hp := Real.rpow_pos_of_pos hA (1 - t)
    have hp' := Real.rpow_pos_of_pos hB t
    calc a A ^ (1 - t) * b A ^ t = (ex q S a ^ (1 - t) * ex q S b ^ t) *
          (a A ^ (1 - t) / ex q S a ^ (1 - t) * (b A ^ t / ex q S b ^ t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  refine (ex_mono h0 h1 key).trans (le_of_eq ?_)
  have : ex q S (fun A => (ex q S a ^ (1 - t) * ex q S b ^ t) *
      ((1 - t) * (a A / ex q S a) + t * (b A / ex q S b))) =
      (ex q S a ^ (1 - t) * ex q S b ^ t) * ((1 - t) * (ex q S a / ex q S a) + t * (ex q S b / ex q S b)) := by
    conv_rhs => rw [show ex q S a / ex q S a = ∑ A ∈ S.powerset, wt q S A * (a A / ex q S a) by
      rw [ex, sum_div]; exact sum_congr rfl fun A _ => mul_div_assoc _ _ _,
      show ex q S b / ex q S b = ∑ A ∈ S.powerset, wt q S A * (b A / ex q S b) by
      rw [ex, sum_div]; exact sum_congr rfl fun A _ => mul_div_assoc _ _ _]
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun A _ => by ring
  rw [this, div_self hA.ne', div_self hB.ne']
  ring

/-- Inequality (4.3) of the paper before scaling. -/
theorem four_numbers {p r g₀ g₁ e a R₀₀ R₀₁ R₁₀ R₁₁ : ℝ} (hp : 0 < p) (hr : 0 < r) (hpr : p + r = 1)
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hg : p * g₀ + r * g₁ = p) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha : a = r * (1 - e))
    (h11 : 0 ≤ R₁₁) (h10 : 0 ≤ R₁₀) (h1 : R₁₁ ≤ R₀₁) (h2 : R₀₁ ≤ R₀₀) (h3 : R₁₀ ≤ R₀₀)
    (h4 : R₁₀ - R₁₁ ≤ R₀₀ - R₀₁) :
    p * (g₀ ^ e * (R₀₀ ^ (1 - a) * R₀₁ ^ a)) + r * (g₁ ^ e * (R₁₀ ^ (1 - a) * R₁₁ ^ a)) ≤
      p * R₀₀ + r * R₁₁ := by
  have h01 : 0 ≤ R₀₁ := h11.trans h1
  have h00 : 0 ≤ R₀₀ := h01.trans h2
  rcases eq_or_lt_of_le he1 with rfl | he1'
  · obtain rfl : a = 0 := by rw [ha]; ring
    simp only [Real.rpow_one, sub_zero, Real.rpow_zero, mul_one]
    nlinarith [mul_nonneg hr.le hg₁, mul_nonneg hr.le h11]
  have he : 0 < 1 - e := sub_pos.2 he1'
  -- the weights `r` and `p + e / (1 - e)` of the two factors
  have e1 : a = r * (1 - e) := ha
  have e2 : 1 - a = p * (1 - e) + e := by rw [ha]; linear_combination (e - 1) * hpr
  have h5 : R₀₀ ^ (1 - a) * R₀₁ ^ a = R₀₀ ^ e * (R₀₀ ^ p * R₀₁ ^ r) ^ (1 - e) := by
    rw [e1, ← e1, e2, Real.rpow_add_of_nonneg h00 (by positivity) he0, e1, Real.rpow_mul h00, Real.rpow_mul h01,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have h6 : R₁₀ ^ (1 - a) * R₁₁ ^ a ≤ R₀₀ ^ e * (R₁₀ ^ p * R₁₁ ^ r) ^ (1 - e) := by
    rw [e2, Real.rpow_add_of_nonneg h10 (by positivity) he0, e1, Real.rpow_mul h10, Real.rpow_mul h11,
      Real.mul_rpow (by positivity) (by positivity)]
    have := Real.rpow_le_rpow h10 h3 he0
    calc _ = R₁₀ ^ e * ((R₁₀ ^ p) ^ (1 - e) * (R₁₁ ^ r) ^ (1 - e)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  -- Hölder's inequality for two terms
  have h7 : ∀ u v x y : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ x → 0 ≤ y →
      u ^ e * x ^ (1 - e) + v ^ e * y ^ (1 - e) ≤ (u + v) ^ e * (x + y) ^ (1 - e) := fun u v x y hu hv hx hy => by
    rcases eq_or_lt_of_le he0 with rfl | he0'
    · simp
    rcases eq_or_lt_of_le (add_nonneg hu hv) with huv | huv
    · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨by linarith, by linarith⟩
      simp [Real.zero_rpow he0'.ne']
    rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy | hxy
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
      simp [Real.zero_rpow he.ne']
    have key : ∀ w z : ℝ, 0 ≤ w → 0 ≤ z → w ^ e * z ^ (1 - e) ≤
        ((u + v) ^ e * (x + y) ^ (1 - e)) * (e * (w / (u + v)) + (1 - e) * (z / (x + y))) := fun w z hw hz => by
      have h := Real.geom_mean_le_arith_mean2_weighted he0 he.le (div_nonneg hw huv.le) (div_nonneg hz hxy.le)
        (by ring)
      rw [Real.div_rpow hw huv.le, Real.div_rpow hz hxy.le] at h
      have hp := Real.rpow_pos_of_pos huv e
      have hp' := Real.rpow_pos_of_pos hxy (1 - e)
      calc w ^ e * z ^ (1 - e) = ((u + v) ^ e * (x + y) ^ (1 - e)) *
            (w ^ e / (u + v) ^ e * (z ^ (1 - e) / (x + y) ^ (1 - e))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    refine (add_le_add (key u x hu hx) (key v y hv hy)).trans (le_of_eq ?_)
    have : e * (u / (u + v)) + (1 - e) * (x / (x + y)) + (e * (v / (u + v)) + (1 - e) * (y / (x + y))) = 1 := by
      field_simp
      ring
    rw [← mul_add, this, mul_one]
  have h8 : R₀₀ ^ p * R₀₁ ^ r ≤ p * R₀₀ + r * R₀₁ := Real.geom_mean_le_arith_mean2_weighted hp.le hr.le h00 h01 hpr
  have h9 : R₁₀ ^ p * R₁₁ ^ r ≤ p * R₁₀ + r * R₁₁ := Real.geom_mean_le_arith_mean2_weighted hp.le hr.le h10 h11 hpr
  set X := p * (R₀₀ ^ p * R₀₁ ^ r) + r * (R₁₀ ^ p * R₁₁ ^ r) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ p * R₀₀ + r * R₁₁ := by
    have k1 := mul_le_mul_of_nonneg_left h8 hp.le
    have k2 := mul_le_mul_of_nonneg_left h9 hr.le
    have k3 := mul_le_mul_of_nonneg_left h4 (mul_pos hp hr).le
    have k4 : p * (p * R₀₀ + r * R₀₁) + r * (p * R₁₀ + r * R₁₁) + (p * r * (R₀₀ - R₀₁) - p * r * (R₁₀ - R₁₁)) =
        p * R₀₀ + r * R₁₁ := by linear_combination (p * R₀₀ + r * R₁₁) * hpr
    linarith
  have hp1 : p ^ e * p ^ (1 - e) = p := by rw [← Real.rpow_add hp]; simp
  have hr1 : r ^ e * r ^ (1 - e) = r := by rw [← Real.rpow_add hr]; simp
  have h10' := h7 (p * g₀) (r * g₁) (p * (R₀₀ ^ p * R₀₁ ^ r)) (r * (R₁₀ ^ p * R₁₁ ^ r)) (by positivity) (by positivity)
    (by positivity) (by positivity)
  rw [hg, ← hX, Real.mul_rpow hp.le hg₀, Real.mul_rpow hr.le hg₁, Real.mul_rpow hp.le (by positivity),
    Real.mul_rpow hr.le (by positivity)] at h10'
  calc _ ≤ p * (g₀ ^ e * (R₀₀ ^ e * (R₀₀ ^ p * R₀₁ ^ r) ^ (1 - e))) +
        r * (g₁ ^ e * (R₀₀ ^ e * (R₁₀ ^ p * R₁₁ ^ r) ^ (1 - e))) := by
        rw [h5]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) hr.le) _
    _ = R₀₀ ^ e * ((p ^ e * p ^ (1 - e)) * g₀ ^ e * (R₀₀ ^ p * R₀₁ ^ r) ^ (1 - e) +
        (r ^ e * r ^ (1 - e)) * g₁ ^ e * (R₁₀ ^ p * R₁₁ ^ r) ^ (1 - e)) := by rw [hp1, hr1]; ring
    _ ≤ R₀₀ ^ e * (p ^ e * X ^ (1 - e)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) h10') (by positivity)
    _ = (p * R₀₀) ^ e * X ^ (1 - e) := by rw [Real.mul_rpow hp.le h00]; ring
    _ ≤ (p * R₀₀ + r * R₁₁) ^ e * (p * R₀₀ + r * R₁₁) ^ (1 - e) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) (by nlinarith) he0) (Real.rpow_le_rpow hX0 hX1 he.le)
          (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg (by positivity) he0 he.le]
        simp

/-- **Lemma 4.1.** Here `g i 0` and `g i 1` are written `g₀ i` and `g₁ i`. -/
theorem correlation (h0 : ∀ i, 0 < q i) (h1 : ∀ i, q i < 1) {g₀ g₁ : ι → ℝ} (hg₀ : ∀ i, 0 ≤ g₀ i)
    (hg₁ : ∀ i, 0 ≤ g₁ i) (hg : ∀ i, (1 - q i) * g₀ i + q i * g₁ i = 1 - q i) (S : Finset ι) :
    ∀ (E : Set (Finset ι)), IsLowerSet E → ∅ ∈ E → ∀ f : Finset ι → ℝ, (∀ A, 0 ≤ f A) → Antitone f →
      ex q S (fun A => f A * ∏ i ∈ S, (if i ∈ A then g₁ i else g₀ i) ^ dd q S E i) ≤
        ex q S fun A => f A * ind E A := by
  induction S using Finset.induction_on with
  | empty =>
    intro E _ hE f _ _
    simp [ex, ind, hE]
  | insert j S hj ih =>
    intro E hE hE0 f hf hfa
    have hq0 := h0 j
    have hq1 := h1 j
    set f₁ : Finset ι → ℝ := fun A => f (insert j A) with hf₁
    have hf₁0 : ∀ A, 0 ≤ f₁ A := fun A => hf _
    have hf₁a : Antitone f₁ := fun A B h => hfa (insert_subset_insert j h)
    have hff : ∀ A, f₁ A ≤ f A := fun A => hfa (subset_insert j A)
    set E₁ := sec E j with hE₁
    have hE₁l : IsLowerSet E₁ := sec_lower hE j
    set m₀ := mass q S E with hm₀
    set m₁ := mass q S E₁ with hm₁
    have hm₀0 : 0 < m₀ := mass_pos h0 h1 hE0
    have hm₁0 : 0 ≤ m₁ := mass_nonneg h0 h1 E₁
    have hm₁₀ : m₁ ≤ m₀ := mass_sec_le h0 h1 hE
    have hM : mass q (insert j S) E = (1 - q j) * m₀ + q j * m₁ := mass_insert hj E
    have hM0 : 0 < (1 - q j) * m₀ + q j * m₁ := by nlinarith [mul_pos (sub_pos.2 hq1) hm₀0, mul_nonneg hq0.le hm₁0]
    set e := dd q (insert j S) E j with he
    have he' : e = 1 - m₁ / ((1 - q j) * m₀ + q j * m₁) := by
      rw [he, dd, massAt_insert_self hj, hM, mul_div_mul_left _ _ hq0.ne']
    set a := q j * (1 - e) with ha
    have he0 : 0 ≤ e := dd_nonneg h0 h1 hE (mem_insert_self j S)
    have he1 : e ≤ 1 := by rw [he']; linarith [div_nonneg hm₁0 hM0.le]
    have ha0 : 0 ≤ a := mul_nonneg hq0.le (sub_nonneg.2 he1)
    have ha1 : a ≤ 1 := by nlinarith
    have hne : ∀ i ∈ S, i ≠ j := fun i hi h => hj (h ▸ hi)
    -- the exponents are averages of the exponents of the two sections
    have hd : ∀ i ∈ S, dd q (insert j S) E i = dd q S E i * (1 - a) + dd q S E₁ i * a := fun i hi => by
      have e1 : a = q j * m₁ / ((1 - q j) * m₀ + q j * m₁) := by rw [ha, he']; ring
      have hqi := h0 i
      rw [dd, dd, dd, massAt_insert hj (hne i hi), hM, e1, ← hm₀, ← hE₁, ← hm₁]
      rcases eq_or_lt_of_le hm₁0 with h | h
      · have : massAt q S E₁ i = 0 := le_antisymm (by
          have := massAt_le h0 h1 hE₁l hi; rwa [← hm₁, ← h, mul_zero] at this) (massAt_nonneg h0 h1 E₁ i)
        rw [this, ← h]
        have := sub_pos.2 hq1
        field_simp
        ring
      · field_simp
        ring
    -- the products for the two sections
    set P₀ : Finset ι → ℝ := fun A => ∏ i ∈ S, (if i ∈ A then g₁ i else g₀ i) ^ dd q S E i with hP₀
    set P₁ : Finset ι → ℝ := fun A => ∏ i ∈ S, (if i ∈ A then g₁ i else g₀ i) ^ dd q S E₁ i with hP₁
    have hgi : ∀ (A : Finset ι) i, 0 ≤ if i ∈ A then g₁ i else g₀ i := fun A i => by split_ifs; exacts [hg₁ i, hg₀ i]
    have hP₀0 : ∀ A, 0 ≤ P₀ A := fun A => prod_nonneg fun i _ => Real.rpow_nonneg (hgi A i) _
    have hP₁0 : ∀ A, 0 ≤ P₁ A := fun A => prod_nonneg fun i _ => Real.rpow_nonneg (hgi A i) _
    have hP : ∀ A, ∏ i ∈ S, (if i ∈ A then g₁ i else g₀ i) ^ dd q (insert j S) E i = P₀ A ^ (1 - a) * P₁ A ^ a :=
      fun A => by
        simp only [hP₀, hP₁]
        rw [← prod_rpow (fun i _ => Real.rpow_nonneg (hgi A i) _),
          ← prod_rpow (fun i _ => Real.rpow_nonneg (hgi A i) _),
          ← prod_mul_distrib]
        refine prod_congr rfl fun i hi => ?_
        rw [hd i hi, Real.rpow_add_of_nonneg (hgi A i) (mul_nonneg (dd_nonneg h0 h1 hE hi) (sub_nonneg.2 ha1))
          (mul_nonneg (dd_nonneg h0 h1 hE₁l hi) ha0), Real.rpow_mul (hgi A i), Real.rpow_mul (hgi A i)]
    -- Hölder's inequality and the induction hypothesis
    have step : ∀ F : Finset ι → ℝ, (∀ A, 0 ≤ F A) → Antitone F →
        ex q S (fun A => F A * (P₀ A ^ (1 - a) * P₁ A ^ a)) ≤
          ex q S (fun A => F A * ind E A) ^ (1 - a) * ex q S (fun A => F A * ind E₁ A) ^ a := fun F hF hFa => by
      have hF0 : ∀ A, 0 ≤ F A * P₀ A := fun A => mul_nonneg (hF A) (hP₀0 A)
      have hF1 : ∀ A, 0 ≤ F A * P₁ A := fun A => mul_nonneg (hF A) (hP₁0 A)
      have e1 : (fun A => F A * (P₀ A ^ (1 - a) * P₁ A ^ a)) =
          fun A => (F A * P₀ A) ^ (1 - a) * (F A * P₁ A) ^ a := funext fun A => by
        rw [Real.mul_rpow (hF A) (hP₀0 A), Real.mul_rpow (hF A) (hP₁0 A)]
        have : F A ^ (1 - a) * F A ^ a = F A := by
          rw [← Real.rpow_add_of_nonneg (hF A) (sub_nonneg.2 ha1) ha0]
          simp
        linear_combination (-(P₀ A ^ (1 - a) * P₁ A ^ a)) * this
      rw [e1]
      refine (holder h0 h1 hF0 hF1 ha0 ha1).trans ?_
      refine mul_le_mul (Real.rpow_le_rpow (ex_nonneg h0 h1 hF0) (ih E hE hE0 F hF hFa) (sub_nonneg.2 ha1)) ?_
        (Real.rpow_nonneg (ex_nonneg h0 h1 hF1) _)
        (Real.rpow_nonneg (ex_nonneg h0 h1 fun A => mul_nonneg (hF A) (ind_nonneg E A)) _)
      by_cases hE1 : ∅ ∈ E₁
      · exact Real.rpow_le_rpow (ex_nonneg h0 h1 hF1) (ih E₁ hE₁l hE1 F hF hFa) ha0
      · -- the upper section is empty and `a = 0`
        have h0' : ∀ A, ind E₁ A = 0 := fun A => ite_eq_right fun h => hE1 (hE₁l (empty_subset A) h)
        have : a = 0 := by
          have : m₁ = 0 := sum_eq_zero fun A _ => by rw [h0' A, mul_zero]
          rw [ha, he', this]
          simp
        rw [this, Real.rpow_zero, Real.rpow_zero]
    have hm : ∀ {F F' : Finset ι → ℝ} {C C' : Set (Finset ι)}, (∀ A, 0 ≤ F A) → (∀ A, F A ≤ F' A) → C ⊆ C' →
        ex q S (fun A => F A * ind C A) ≤ ex q S fun A => F' A * ind C' A := fun {F F' C C'} hF hFF hC =>
      ex_mono h0 h1 fun A => by
        unfold ind
        by_cases h : A ∈ C
        · rw [ite_eq_left h, ite_eq_left (hC h), mul_one, mul_one]
          exact hFF A
        · rw [ite_eq_right h, mul_zero]
          exact mul_nonneg ((hF A).trans (hFF A)) (by split_ifs <;> simp)
    have hsub : E₁ ⊆ E := sec_subset hE j
    have h4 : ex q S (fun A => f₁ A * ind E A) - ex q S (fun A => f₁ A * ind E₁ A) ≤
        ex q S (fun A => f A * ind E A) - ex q S (fun A => f A * ind E₁ A) := by
      have : ∀ F : Finset ι → ℝ, ex q S (fun A => F A * ind E A) - ex q S (fun A => F A * ind E₁ A) =
          ex q S fun A => F A * (ind E A - ind E₁ A) := fun F => by
        unfold ex
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun A _ => by ring
      rw [this, this]
      refine ex_mono h0 h1 fun A => mul_le_mul_of_nonneg_right (hff A) ?_
      unfold ind
      by_cases h : A ∈ E₁
      · rw [ite_eq_left h, ite_eq_left (hsub h), sub_self]
      · rw [ite_eq_right h, sub_zero]
        split_ifs <;> simp
    have fin := four_numbers (sub_pos.2 hq1) hq0 (sub_add_cancel 1 (q j)) (hg₀ j) (hg₁ j) (hg j) he0 he1 ha
      (ex_nonneg h0 h1 fun A => mul_nonneg (hf₁0 A) (ind_nonneg E₁ A))
      (ex_nonneg h0 h1 fun A => mul_nonneg (hf₁0 A) (ind_nonneg E A))
      (hm hf₁0 hff subset_rfl) (hm hf (fun _ => le_rfl) hsub) (hm hf₁0 hff subset_rfl) h4
    -- the two sections of the left side
    have l0 : ex q S (fun A => f A * ∏ i ∈ insert j S, (if i ∈ A then g₁ i else g₀ i) ^ dd q (insert j S) E i) =
        g₀ j ^ e * ex q S fun A => f A * (P₀ A ^ (1 - a) * P₁ A ^ a) := by
      unfold ex
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      beta_reduce
      rw [prod_insert hj, hP A, ite_eq_right fun h => hj (mem_powerset.1 hA h)]
      ring
    have l1 : ex q S (fun A => f (insert j A) *
        ∏ i ∈ insert j S, (if i ∈ insert j A then g₁ i else g₀ i) ^ dd q (insert j S) E i) =
        g₁ j ^ e * ex q S fun A => f₁ A * (P₀ A ^ (1 - a) * P₁ A ^ a) := by
      unfold ex
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have : ∏ i ∈ S, (if i ∈ insert j A then g₁ i else g₀ i) ^ dd q (insert j S) E i =
          ∏ i ∈ S, (if i ∈ A then g₁ i else g₀ i) ^ dd q (insert j S) E i :=
        prod_congr rfl fun i hi => by simp only [mem_insert, hne i hi, false_or]
      beta_reduce
      rw [prod_insert hj, this, hP A, ite_eq_left (mem_insert_self j A)]
      ring
    rw [ex_insert hj, ex_insert hj, l0, l1]
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (step f hf hfa) (Real.rpow_nonneg (hg₀ j) _))
        (sub_pos.2 hq1).le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (step f₁ hf₁0 hf₁a) (Real.rpow_nonneg (hg₁ j) _))
        hq0.le)) fin

end WeightedUnionClosed
