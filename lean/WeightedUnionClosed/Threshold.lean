module

public import WeightedUnionClosed.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The threshold

This is Lemma 6.1 of the paper and the claim in one variable from the proof of Theorem 2.1.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

variable {s w : ℝ}

/-- The function `Ψ` of (6.1), for the parameter `s`. -/
noncomputable def Psi (s w : ℝ) : ℝ :=
  Real.log (1 + s) * (1 - w / s) - s * (Real.log (1 + s) - Real.log s) +
    s / (1 + s) * ((1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s))

/-- The number `B` in the proof of Lemma 6.1. -/
noncomputable def critB (s : ℝ) : ℝ := (1 + s) ^ ((1 + s) / s ^ 2)

/-- The minimum `M(s)` of `Ψ` in (6.2). -/
noncomputable def minPsi (s : ℝ) : ℝ :=
  2 * Real.log (1 + s) + s * Real.log s - s * Real.log (1 + s * critB s)

theorem critB_pos (hs : 0 < s) : 0 < critB s := Real.rpow_pos_of_pos (by linarith) _

theorem log_critB (hs : 0 < s) : Real.log (critB s) = (1 + s) / s ^ 2 * Real.log (1 + s) :=
  Real.log_rpow (by linarith) _

/-! ### The equation for `s_*` in terms of `M` -/

theorem crit_eq (s : ℝ) : crit s = s * (1 + s) ^ (2 / s) - s * critB s := by
  unfold crit critB; ring

theorem minPsi_eq (hs : 0 < s) :
    minPsi s = s * (Real.log (s * (1 + s) ^ (2 / s)) - Real.log (1 + s * critB s)) := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos h1 _).ne', Real.log_rpow h1, minPsi]
  field_simp
  ring

theorem one_lt_crit_iff (hs : 0 < s) : 1 < crit s ↔ 0 < minPsi s := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : 0 < 1 + s * critB s := by have := critB_pos hs; positivity
  have h3 : 0 < s * (1 + s) ^ (2 / s) := by positivity
  rw [minPsi_eq hs, mul_pos_iff_of_pos_left hs, sub_pos, Real.log_lt_log_iff h2 h3, crit_eq, lt_sub_iff_add_lt]

theorem crit_lt_one_iff (hs : 0 < s) : crit s < 1 ↔ minPsi s < 0 := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : 0 < 1 + s * critB s := by have := critB_pos hs; positivity
  have h3 : 0 < s * (1 + s) ^ (2 / s) := by positivity
  rw [minPsi_eq hs, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hs, neg_pos, sub_neg, Real.log_lt_log_iff h3 h2,
    crit_eq, sub_lt_iff_lt_add]

/-! ### `M` is the minimum of `Ψ` -/

/-- The log-sum inequality in one term. -/
theorem mul_log_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x * Real.log y + x - y ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (y / x - 1) = y - x := by field_simp
  linarith

/-- An identity behind (6.2): here `C` stands for `(1 + s) / (1 + s B)`. -/
theorem psi_aux (hs : 0 < s) (w : ℝ) :
    Real.log (1 + s) * (1 - w / s) - s * (Real.log (1 + s) - Real.log s) + s / (1 + s) *
      ((1 + s) * (Real.log (1 + s) - Real.log (1 + s * critB s)) +
        (s + w) * ((1 + s) / s ^ 2 * Real.log (1 + s))) = minPsi s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  unfold minPsi
  field_simp
  ring

/-- `M(s) ≤ Ψ(w)`. -/
theorem minPsi_le (hs : 0 < s) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : minPsi s ≤ Psi s w := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hB := critB_pos hs
  have h2 : 0 < 1 + s * critB s := by positivity
  set C := (1 + s) / (1 + s * critB s) with hC
  have hC0 : 0 < C := by positivity
  have hlC : Real.log C = Real.log (1 + s) - Real.log (1 + s * critB s) := Real.log_div h1.ne' h2.ne'
  have a := mul_log_ge (sub_nonneg.2 hw1) hC0
  have b := mul_log_ge (add_nonneg hs.le hw0) (mul_pos (mul_pos hC0 hs) hB)
  rw [Real.log_mul (by positivity) hB.ne', Real.log_mul hC0.ne' hs.ne', log_critB hs] at b
  have e : C + C * s * critB s = 1 + s := by rw [hC]; field_simp
  have k : (1 + s) * Real.log C + (s + w) * ((1 + s) / s ^ 2 * Real.log (1 + s)) ≤
      (1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s) := by linarith
  rw [← psi_aux hs w, ← hlC, Psi]
  linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ s / (1 + s))]

/-- `Ψ` takes the value `M(s)` at the point `w₀` of (6.2). -/
theorem minPsi_eq_Psi (hs : 0 < s) : minPsi s = Psi s (1 - (1 + s) / (1 + s * critB s)) := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hB := critB_pos hs
  have h2 : 0 < 1 + s * critB s := by positivity
  set C := (1 + s) / (1 + s * critB s) with hC
  have hC0 : 0 < C := by positivity
  have hlC : Real.log C = Real.log (1 + s) - Real.log (1 + s * critB s) := Real.log_div h1.ne' h2.ne'
  have e : s + (1 - C) = C * s * critB s := by rw [hC]; field_simp; ring
  have b : Real.log (s + (1 - C)) = Real.log C + Real.log s + (1 + s) / s ^ 2 * Real.log (1 + s) := by
    rw [e, Real.log_mul (by positivity) hB.ne', Real.log_mul hC0.ne' hs.ne', log_critB hs]
  rw [← psi_aux hs (1 - C), Psi, b, ← hlC, sub_sub_cancel]
  ring

/-! ### `M` is increasing -/

/-- The partial derivative of `Ψ` with respect to `s`. -/
theorem hasDerivAt_Psi (hs : 0 < s) (hw0 : 0 ≤ w) : HasDerivAt (fun s => Psi s w)
    (1 / (1 + s) * (1 - w / s) + Real.log (1 + s) * (w / s ^ 2) -
      ((Real.log (1 + s) - Real.log s) + s * (1 / (1 + s) - 1 / s)) +
      (1 / (1 + s) ^ 2 * ((1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s)) +
        s / (1 + s) * ((Real.log (s + w) - Real.log s) + (s + w) * (1 / (s + w) - 1 / s)))) s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have h2 : (s + w) ≠ 0 := by linarith
  have d1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
  have d2 : HasDerivAt (fun s : ℝ => s + w) 1 s := (hasDerivAt_id s).add_const w
  have l0 : HasDerivAt (fun s : ℝ => Real.log s) (1 / s) s := by simpa using Real.hasDerivAt_log hs.ne'
  have l1 := d1.log h1
  have l2 := d2.log h2
  have e1 : HasDerivAt (fun s : ℝ => 1 - w / s) (w / s ^ 2) s := by
    refine (((hasDerivAt_const s w).div (hasDerivAt_id s) hs.ne').const_sub 1).congr_deriv ?_
    simp only [id]
    ring
  have e2 : HasDerivAt (fun s : ℝ => s / (1 + s)) (1 / (1 + s) ^ 2) s := by
    refine ((hasDerivAt_id s).div d1 h1).congr_deriv ?_
    simp only [id]
    ring
  have := ((l1.mul e1).sub ((hasDerivAt_id s).mul (l1.sub l0))).add
    (e2.mul ((d2.mul (l2.sub l0)).const_add ((1 - w) * Real.log (1 - w))))
  refine HasDerivAt.congr_deriv (f := fun s => Psi s w) this ?_
  simp only [Pi.sub_apply, Pi.mul_apply, id, one_mul]

/-- The partial derivative of `Ψ` with respect to `s` is positive. -/
theorem deriv_Psi_pos (hs : 3 / 2 ≤ s) (hw0 : 0 ≤ w) (hw1 : w ≤ 6 / 7) :
    0 < 1 / (1 + s) * (1 - w / s) + Real.log (1 + s) * (w / s ^ 2) -
      ((Real.log (1 + s) - Real.log s) + s * (1 / (1 + s) - 1 / s)) +
      (1 / (1 + s) ^ 2 * ((1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s)) +
        s / (1 + s) * ((Real.log (s + w) - Real.log s) + (s + w) * (1 / (s + w) - 1 / s))) := by
  have hs0 : 0 < s := by linarith
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : 0 < s + w := by linarith
  -- `φ ≥ 0`
  have p1 := mul_log_ge (x := 1 - w) (by linarith) one_pos
  have p2 := mul_log_ge h2.le hs0
  have p3 : 0 ≤ (1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s) := by
    rw [Real.log_one] at p1
    linarith
  have p4 := mul_nonneg (one_div_pos.2 (pow_pos h1 2)).le p3
  -- lower bounds for the logarithms
  have b1 : 2 * s / (s + 2) ≤ Real.log (1 + s) := Real.le_log_one_add_of_nonneg hs0.le
  have b2 : 2 * (w / s) / (w / s + 2) ≤ Real.log (s + w) - Real.log s := by
    rw [← Real.log_div h2.ne' hs0.ne', add_div, div_self hs0.ne']
    exact Real.le_log_one_add_of_nonneg (by positivity)
  have b3 : Real.log (1 + s) - Real.log s ≤ 1 / s := by
    rw [← Real.log_div h1.ne' hs0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have b4 := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ w / s ^ 2)
  have b5 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ s / (1 + s))
  have key : 0 < 1 / (1 + s) * (1 - w / s) + 2 * s / (s + 2) * (w / s ^ 2) -
      (1 / s + s * (1 / (1 + s) - 1 / s)) +
      (s / (1 + s) * (2 * (w / s) / (w / s + 2)) + s / (1 + s) * ((s + w) * (1 / (s + w) - 1 / s))) := by
    have e : 1 / (1 + s) * (1 - w / s) + 2 * s / (s + 2) * (w / s ^ 2) - (1 / s + s * (1 / (1 + s) - 1 / s)) +
        (s / (1 + s) * (2 * (w / s) / (w / s + 2)) + s / (1 + s) * ((s + w) * (1 / (s + w) - 1 / s))) =
        (s - 1) / (s * (1 + s)) + w * (2 * s - w * (1 + s)) / ((1 + s) * (s + 2) * (2 * s + w)) := by
      have h3 : w + 2 * s ≠ 0 := by linarith
      have h4 : 2 * s + w ≠ 0 := by linarith
      have h5 : w / s + 2 = (w + 2 * s) / s := by field_simp
      rw [h5]
      field_simp
      ring
    have h3 : 0 < s - 1 := by linarith
    have h4 : 0 ≤ 2 * s - w * (1 + s) := by nlinarith
    rw [e]
    positivity
  rw [mul_add (s / (1 + s))]
  linarith

theorem Psi_strictMonoOn (hw0 : 0 ≤ w) (hw1 : w ≤ 6 / 7) : StrictMonoOn (fun s => Psi s w) (Set.Ici (3 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun s hs => ?_) fun s hs => ?_
  · have hs : 3 / 2 ≤ s := hs
    exact (hasDerivAt_Psi (by linarith) hw0).continuousAt.continuousWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_Psi (by linarith) hw0).deriv]
    exact deriv_Psi_pos hs.le hw0 hw1

theorem one_le_critB (hs : 0 < s) : 1 ≤ critB s := Real.one_le_rpow (by linarith) (by positivity)

theorem critB_le (hs : 3 / 2 ≤ s) : critB s ≤ 7 := by
  have hs0 : 0 < s := by linarith
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : Real.log (critB s) ≤ 5 / 3 := by
    rw [log_critB hs0]
    calc (1 + s) / s ^ 2 * Real.log (1 + s) ≤ (1 + s) / s ^ 2 * s := by
          gcongr; linarith [Real.log_le_sub_one_of_pos h1]
      _ = 1 + 1 / s := by field_simp; ring
      _ ≤ 1 + 1 / (3 / 2) := by gcongr
      _ = 5 / 3 := by norm_num
  have h3 : Real.exp (5 / 3) ≤ 7 := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * (5 / 3) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 7 ^ 3 := by norm_num
  exact ((Real.log_le_iff_le_exp (critB_pos hs0)).1 h2).trans h3

/-- `M` is increasing for `s ≥ 1.5`. -/
theorem minPsi_strictMonoOn : StrictMonoOn minPsi (Set.Ici (3 / 2)) := by
  intro s' hs' s hs h
  have hs' : 3 / 2 ≤ s' := hs'
  have hs : 3 / 2 ≤ s := hs
  have hs0 : 0 < s := by linarith
  have hB := one_le_critB hs0
  have hB' := critB_le hs
  have h2 : 0 < 1 + s * critB s := by positivity
  have hw0 : 0 ≤ 1 - (1 + s) / (1 + s * critB s) := by
    rw [sub_nonneg, div_le_one h2]
    nlinarith
  have hw1 : 1 - (1 + s) / (1 + s * critB s) ≤ 6 / 7 := by
    rw [sub_le_comm, le_div_iff₀ h2]
    nlinarith
  rw [minPsi_eq_Psi hs0]
  exact (minPsi_le (by linarith) hw0 (by linarith)).trans_lt (Psi_strictMonoOn hw0 hw1 hs' hs h)

/-! ### The numerical bounds -/

/-- Bounds for `ln (2.5 y)` by two terms of the series, with `z = (y - 1) / (y + 1)`. -/
theorem log_bounds {x z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hx : x = 5 / 2 * ((1 + z) / (1 - z))) :
    1.6094379123 - 0.6931471808 + 2 * (z + z ^ 3 / 3) < Real.log x ∧
      Real.log x < 1.6094379126 - 0.6931471803 + 2 * (z + z ^ 3 / 3 + z ^ 5 / (1 - z ^ 2)) := by
  have h1 : 0 < (1 + z) / (1 - z) := div_pos (by linarith) (by linarith)
  have a := Real.sum_range_le_log_div hz0 hz1 2
  have b := Real.log_div_le_sum_range_add hz0 hz1 2
  norm_num [sum_range_succ] at a b
  rw [hx, Real.log_mul (by norm_num) h1.ne', Real.log_div (by norm_num) (by norm_num)]
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- A numerical test for `crit s < 1`. -/
theorem crit_lt_one_of {l u x y a b : ℝ} (hs : 0 < s) (hl : l ≤ Real.log (1 + s)) (hu : Real.log (1 + s) ≤ u)
    (hx : u * (2 / s) ≤ 1 + x) (hy : 1 - y ≤ l * ((1 + s) / s ^ 2)) (ha : Real.exp x ≤ a) (hb : Real.exp y ≤ b)
    (h : s * (2.7182818286 * a - 2.7182818283 / b) < 1) : crit s < 1 := by
  have h0 : (0 : ℝ) < 1 + s := by linarith
  have h1 : (1 + s) ^ (2 / s) ≤ 2.7182818286 * a := by
    rw [Real.rpow_def_of_pos h0]
    calc Real.exp (Real.log (1 + s) * (2 / s)) ≤ Real.exp (1 + x) :=
          Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hx)
      _ = Real.exp 1 * Real.exp x := Real.exp_add _ _
      _ ≤ _ := mul_le_mul Real.exp_one_lt_d9.le ha (Real.exp_pos _).le (by norm_num)
  have h2 : 2.7182818283 / b ≤ (1 + s) ^ ((1 + s) / s ^ 2) := by
    rw [Real.rpow_def_of_pos h0]
    calc 2.7182818283 / b ≤ Real.exp 1 / Real.exp y :=
          div_le_div₀ (Real.exp_pos _).le Real.exp_one_gt_d9.le (Real.exp_pos _) hb
      _ = Real.exp (1 - y) := (Real.exp_sub _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (hy.trans (mul_le_mul_of_nonneg_right hl (by positivity)))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) hs.le).trans_lt h

/-- A numerical test for `1 < crit s`. -/
theorem one_lt_crit_of {l u x y a b : ℝ} (hs : 0 < s) (hl : l ≤ Real.log (1 + s)) (hu : Real.log (1 + s) ≤ u)
    (hx : 1 + x ≤ l * (2 / s)) (hy : u * ((1 + s) / s ^ 2) ≤ 1 - y) (ha0 : 0 ≤ a) (ha : a ≤ Real.exp x) (hb0 : 0 < b)
    (hb : b ≤ Real.exp y) (h : 1 < s * (2.7182818283 * a - 2.7182818286 / b)) : 1 < crit s := by
  have h0 : (0 : ℝ) < 1 + s := by linarith
  have h1 : 2.7182818283 * a ≤ (1 + s) ^ (2 / s) := by
    rw [Real.rpow_def_of_pos h0]
    calc 2.7182818283 * a ≤ Real.exp 1 * Real.exp x :=
          mul_le_mul Real.exp_one_gt_d9.le ha ha0 (Real.exp_pos _).le
      _ = Real.exp (1 + x) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (hx.trans (mul_le_mul_of_nonneg_right hl (by positivity)))
  have h2 : (1 + s) ^ ((1 + s) / s ^ 2) ≤ 2.7182818286 / b := by
    rw [Real.rpow_def_of_pos h0]
    calc Real.exp (Real.log (1 + s) * ((1 + s) / s ^ 2)) ≤ Real.exp (1 - y) :=
          Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hy)
      _ = Real.exp 1 / Real.exp y := Real.exp_sub _ _
      _ ≤ _ := div_le_div₀ (by norm_num) Real.exp_one_lt_d9.le hb0 hb
  exact h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) hs.le)

/-- `M(1.549595) < 0`, see *Numbers* in the proof of Lemma 6.1. -/
theorem crit_left : crit 1.549595 < 1 := by
  obtain ⟨h1, h2⟩ := log_bounds (x := 1 + 1.549595) (z := 9919 / 1009919) (by norm_num) (by norm_num) (by norm_num)
  refine crit_lt_one_of (l := 0.935934522) (u := 0.935934525) (x := 0.2079731) (y := 0.006242882)
    (a := 1.23118006) (b := 1.0062624096) (by norm_num) (le_trans (by norm_num) h1.le) (h2.le.trans (by norm_num))
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · have h3 : Real.exp (1 / 5) ≤ 1.22140276 := by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 7) (by norm_num)).trans ?_
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num
    have h4 : Real.exp 0.0079731 ≤ 1.008004972 := by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num
    rw [show (0.2079731 : ℝ) = 1 / 5 + 0.0079731 by norm_num, Real.exp_add]
    exact (mul_le_mul h3 h4 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  · refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num

/-- `M(1.549596) > 0`, see *Numbers* in the proof of Lemma 6.1. -/
theorem crit_right : 1 < crit 1.549596 := by
  obtain ⟨h1, h2⟩ := log_bounds (x := 1 + 1.549596) (z := 12399 / 1262399) (by norm_num) (by norm_num) (by norm_num)
  refine one_lt_crit_of (l := 0.935934914) (u := 0.935934917) (x := 0.2079728) (y := 0.006243355)
    (a := 1.23117967) (b := 1.0062628852) (by norm_num) (le_trans (by norm_num) h1.le) (h2.le.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_ (by norm_num)
  · have h3 : 1.221402755 ≤ Real.exp (1 / 5) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num
    have h4 : 1.008004667 ≤ Real.exp 0.0079728 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      simp only [sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num
    rw [show (0.2079728 : ℝ) = 1 / 5 + 0.0079728 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h3 h4 (by norm_num) (Real.exp_pos _).le)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num

/-! ### Lemma 6.1 -/

theorem continuousOn_crit : ContinuousOn crit (Set.Ici (3 / 2)) := by
  unfold crit
  intro s hs
  have hs : 3 / 2 ≤ s := hs
  have h0 : s ≠ 0 := by linarith
  have h1 : 1 + s ≠ 0 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  have c1 : ContinuousAt (fun s : ℝ => 1 + s) s := by fun_prop
  refine continuousAt_id.mul ((c1.rpow ?_ (Or.inl h1)).sub (c1.rpow ?_ (Or.inl h1)))
  · exact continuousAt_const.div continuousAt_id h0
  · exact c1.div (continuousAt_id.pow 2) (pow_ne_zero 2 h0)

/-- Lemma 6.1: the left side of (1.1) is larger than `1` to the right of a root. -/
theorem one_lt_crit {s₀ : ℝ} (hs₀ : 3 / 2 ≤ s₀) (h : crit s₀ = 1) (hs : s₀ < s) : 1 < crit s := by
  have h0 : 0 < s₀ := by linarith
  rw [one_lt_crit_iff (h0.trans hs)]
  refine lt_of_le_of_lt ?_ (minPsi_strictMonoOn hs₀ (hs₀.trans hs.le) hs)
  exact not_lt.1 fun h' => h.not_lt ((crit_lt_one_iff h0).2 h')

/-- Lemma 6.1: the equation (1.1) has exactly one root `s_*` in `[1.5, ∞)`. -/
theorem crit_existsUnique : ∃! s : ℝ, 3 / 2 ≤ s ∧ crit s = 1 := by
  have hc : ContinuousOn crit (Set.Icc 1.549595 1.549596) :=
    continuousOn_crit.mono fun s hs => le_trans (by norm_num) hs.1
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc (by norm_num) hc ⟨crit_left.le, crit_right.le⟩
  have hs' : 3 / 2 ≤ s := le_trans (by norm_num) hs.1
  refine ⟨s, ⟨hs', h⟩, fun t ht => ?_⟩
  rcases lt_trichotomy t s with h1 | h1 | h1
  · exact absurd h (one_lt_crit ht.1 ht.2 h1).ne'
  · exact h1
  · exact absurd ht.2 (one_lt_crit hs' h h1).ne'

/-- The root of (1.1) up to six digits: `s_* = 1.549595...`. -/
theorem crit_bounds (hs : 3 / 2 ≤ s) (h : crit s = 1) : 1.549595 < s ∧ s < 1.549596 := by
  constructor
  · by_contra! h1
    rcases h1.eq_or_lt with rfl | h1
    · exact crit_left.ne h
    · exact lt_asymm crit_left (one_lt_crit hs h h1)
  · by_contra! h1
    rcases h1.eq_or_lt with rfl | h1
    · exact crit_right.ne' h
    · have h2 := minPsi_strictMonoOn (by norm_num : (3 / 2 : ℝ) ≤ 1.549596) hs h1
      have h3 := (one_lt_crit_iff (by norm_num)).1 crit_right
      exact ((one_lt_crit_iff (by linarith)).2 (h3.trans h2)).ne' h

/-! ### The claim in the proof of Theorem 2.1 -/

/-- `s (L - k(q (1 - w))) = s L - p φ(w)`, also for `w = 1`, where `term` uses `Real.log 0 = 0`. -/
theorem mul_term_eq (hs : 0 < s) (hw0 : 0 ≤ w) (hw : w ≤ 1) : s * term (1 / (1 + s)) ((1 - w) / (1 + s)) =
    s * (Real.log (1 + s) - Real.log s) -
      s / (1 + s) * ((1 - w) * Real.log (1 - w) + (s + w) * (Real.log (s + w) - Real.log s)) := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have e1 : 1 - (1 - w) / (1 + s) = (s + w) / (1 + s) := by field_simp; ring
  have e2 : (1 - 1 / (1 + s)) * ((1 - w) / (1 + s)) / (1 / (1 + s)) = s * (1 - w) / (1 + s) := by
    field_simp
    ring
  rw [term, e1, e2]
  rcases hw.eq_or_lt with rfl | hw
  · have h2 : (s + 1) / (1 + s) = 1 := by rw [add_comm, div_self h1.ne']
    rw [h2, add_comm s 1]
    simp only [sub_self, zero_mul, mul_zero, zero_div, zero_add, Real.log_one, neg_zero]
    field_simp
    ring
  · have h2 : 0 < 1 - w := by linarith
    have h3 : s + w ≠ 0 := by linarith
    rw [Real.log_div h3 h1.ne', Real.log_div (by positivity) h1.ne', Real.log_mul hs.ne' h2.ne']
    field_simp
    ring

/-- The claim `h c (1 - c) ≥ w (L - k(r))` in the proof of Theorem 2.1. -/
theorem term_le (hs : 3 / 2 ≤ s) (h1 : 1 < crit s) {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / (1 + s)) (ha : 1 / (1 + s) ≤ r + (1 - 1 / (1 + s)) * c) (hb : 1 / (1 + s) * c ≤ r) :
    (1 - r / (1 / (1 + s))) * term (1 / (1 + s)) r ≤ Real.log (1 + s) * (c * (1 - c)) ∧
      ((1 - r / (1 / (1 + s))) * term (1 / (1 + s)) r = Real.log (1 + s) * (c * (1 - c)) →
        c = 0 ∧ r = 1 / (1 + s)) := by
  have hs0 : 0 < s := by linarith
  have h0 : (0 : ℝ) < 1 + s := by linarith
  have hM := (one_lt_crit_iff hs0).1 h1
  have hh : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
  obtain ⟨w, rfl⟩ : ∃ w, r = (1 - w) / (1 + s) := ⟨1 - r * (1 + s), by field_simp; ring⟩
  have hw1 : w ≤ 1 := by
    rw [le_div_iff₀ h0] at hr0
    linarith
  have hw0 : 0 ≤ w := by
    rw [div_le_div_iff_of_pos_right h0] at hr
    linarith
  have ha' : w ≤ s * c := by
    have : 1 / (1 + s) - ((1 - w) / (1 + s) + (1 - 1 / (1 + s)) * c) = (w - s * c) / (1 + s) := by
      field_simp
      ring
    rw [← sub_nonpos, this, div_nonpos_iff] at ha
    rcases ha with ha | ha <;> linarith
  have hb' : c ≤ 1 - w := by
    rwa [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right h0] at hb
  have e1 : 1 - (1 - w) / (1 + s) / (1 / (1 + s)) = w := by field_simp; ring
  rw [e1]
  rcases hw0.eq_or_lt with rfl | hw
  · have h2 : 0 ≤ Real.log (1 + s) * (c * (1 - c)) := by
      have : 0 ≤ 1 - c := by linarith
      positivity
    refine ⟨by linarith, fun h => ⟨?_, by rw [sub_zero]⟩⟩
    rw [zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact absurd h hh.ne'
    · exact h
    · linarith
  · have h2 := minPsi_le hs0 hw0 hw1
    have h3 := mul_term_eq hs0 hw0 hw1
    have h4 : 0 < w / s * Psi s w := mul_pos (div_pos hw hs0) (hM.trans_le h2)
    have h5 : w / s * Psi s w = Real.log (1 + s) * (w / s * (1 - w / s)) -
        w * term (1 / (1 + s)) ((1 - w) / (1 + s)) := by
      have : term (1 / (1 + s)) ((1 - w) / (1 + s)) = 1 / s * (s * term (1 / (1 + s)) ((1 - w) / (1 + s))) := by
        field_simp
      rw [this, h3, Psi]
      ring
    have h6 : w / s ≤ c := by rwa [div_le_iff₀' hs0]
    have h7 : w / s ≤ w := div_le_self hw0 (by linarith)
    have h8 : 0 ≤ (c - w / s) * (1 - c - w / s) := mul_nonneg (by linarith) (by linarith)
    have h9 : Real.log (1 + s) * (w / s * (1 - w / s)) ≤ Real.log (1 + s) * (c * (1 - c)) :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    have h10 : w * term (1 / (1 + s)) ((1 - w) / (1 + s)) < Real.log (1 + s) * (c * (1 - c)) := by linarith
    exact ⟨h10.le, fun h => absurd h h10.ne⟩

end WeightedUnionClosed
