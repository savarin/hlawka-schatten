/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairLogConvexity
public import HlawkaSchatten.AboveExponent.Comparison.LargePairScalarConstants
public import Mathlib.Analysis.Convex.Jensen

/-! # The uniform .95 scalar bound for the angular comparison

Convexity of the actual logarithm reduces the whole closed beta interval
to its two original fixed endpoint bounds.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

private noncomputable def angularScalarLog (x : ℝ) : ℝ :=
  Real.log (x + 2) + x * (Real.log x - Real.log (x + 20 / 11)) -
    x / (x + 2) * Real.log 2

private theorem exp_angularScalarLog {x : ℝ} (hx : 0 < x) :
    Real.exp (angularScalarLog x) =
      (x + 2) * ((x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2))) ^ x := by
  have ha : 0 < x + 2 := by linarith
  have hc : 0 < x + (20 / 11 : ℝ) := by linarith
  have hr : 0 < (x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2)) :=
    div_pos (div_pos hx hc) (Real.rpow_pos_of_pos (by norm_num) _)
  have he : angularScalarLog x = Real.log (x + 2) +
      Real.log ((x / (x + 20 / 11)) / (2 : ℝ) ^ (1 / (x + 2))) * x := by
    rw [Real.log_div (div_pos hx hc).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_div hx.ne' hc.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    dsimp only [angularScalarLog]
    field_simp [ha.ne']
    <;> ring
  rw [he, Real.exp_add, Real.exp_log ha, Real.rpow_def_of_pos hr]

private theorem quotient_le_of_bounds {a b A B : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hA : 0 ≤ A) (ha : a ≤ A) (hBb : B ≤ b) :
    a / b ≤ A / B := by
  apply (div_le_div_iff₀ hb hB).2
  exact (mul_le_mul_of_nonneg_right ha hB.le).trans
    (mul_le_mul_of_nonneg_left hBb hA)

private theorem angularScalarLog_endpoints :
    Real.exp (angularScalarLog (7 / 10)) < (19 / 20 : ℝ) ∧
      Real.exp (angularScalarLog (9 / 4)) < (19 / 20 : ℝ) := by
  constructor
  · rw [exp_angularScalarLog (by norm_num : (0 : ℝ) < 7 / 10)]
    have hk := largePair_angular_endpoint_parameters.1.le
    have hr := largePair_angular_endpoint_parameters.2.2.1.le
    have hdiv : ((7 / 10 : ℝ) / (7 / 10 + 20 / 11)) /
        (2 : ℝ) ^ ((1 : ℝ) / ((7 / 10 : ℝ) + 2)) ≤ (279 / 1000 : ℝ) / (129 / 100) := by
      apply quotient_le_of_bounds
        (b := (2 : ℝ) ^ (1 / ((7 / 10 : ℝ) + 2)))
        (A := (279 / 1000 : ℝ)) (B := (129 / 100 : ℝ))
        (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num) (by norm_num) hr
      convert! hk using 1 <;> norm_num
    have hp := Real.rpow_le_rpow
      (div_nonneg (by norm_num : (0 : ℝ) ≤ (7 / 10 : ℝ) / (7 / 10 + 20 / 11))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / ((7 / 10 : ℝ) + 2))))
      hdiv (by norm_num : (0 : ℝ) ≤ 7 / 10)
    have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 7 / 10 + 2)
    apply hm.trans_lt
    convert! largePair_angular_fixed_endpoint_bounds.1 using 1 <;> norm_num
  · rw [exp_angularScalarLog (by norm_num : (0 : ℝ) < 9 / 4)]
    have hk := largePair_angular_endpoint_parameters.2.1.le
    have hr := largePair_angular_endpoint_parameters.2.2.2.le
    have hdiv : ((9 / 4 : ℝ) / (9 / 4 + 20 / 11)) /
        (2 : ℝ) ^ ((1 : ℝ) / ((9 / 4 : ℝ) + 2)) ≤ (554 / 1000 : ℝ) / (117 / 100) := by
      apply quotient_le_of_bounds
        (b := (2 : ℝ) ^ (1 / ((9 / 4 : ℝ) + 2)))
        (A := (554 / 1000 : ℝ)) (B := (117 / 100 : ℝ))
        (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num) (by norm_num) hr
      convert! hk using 1 <;> norm_num
    have hp := Real.rpow_le_rpow
      (div_nonneg (by norm_num : (0 : ℝ) ≤ (9 / 4 : ℝ) / (9 / 4 + 20 / 11))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / ((9 / 4 : ℝ) + 2))))
      hdiv (by norm_num : (0 : ℝ) ≤ 9 / 4)
    have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 9 / 4 + 2)
    apply hm.trans_lt
    convert! largePair_angular_fixed_endpoint_bounds.2 using 1 <;> norm_num

/-- The original angular scalar expression is below .95 for every beta in the closed range. -/
theorem largePair_angular_scalar {β : ℝ} (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) :
    (β + 2) * ((β / (β + 20 / 11)) / (2 : ℝ) ^ (1 / (β + 2))) ^ β < (19 / 20 : ℝ) := by
  have hc : ConvexOn ℝ (Icc (7 / 10 : ℝ) (9 / 4)) angularScalarLog :=
    largePair_angular_log_convex
  have hm := hc.le_max_of_mem_Icc (by norm_num : (7 / 10 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4))
    (by norm_num : (9 / 4 : ℝ) ∈ Icc (7 / 10 : ℝ) (9 / 4)) ⟨hβ, hβU⟩
  have he := Real.exp_le_exp.mpr hm
  have hmax : Real.exp (max (angularScalarLog (7 / 10)) (angularScalarLog (9 / 4))) <
      (19 / 20 : ℝ) := by
    rcases le_total (angularScalarLog (7 / 10)) (angularScalarLog (9 / 4)) with h | h
    · rw [max_eq_right h]
      exact angularScalarLog_endpoints.2
    · rw [max_eq_left h]
      exact angularScalarLog_endpoints.1
  rw [← exp_angularScalarLog (by linarith only [hβ] : 0 < β)]
  exact he.trans_lt hmax

end HlawkaSchatten.AboveExponent
