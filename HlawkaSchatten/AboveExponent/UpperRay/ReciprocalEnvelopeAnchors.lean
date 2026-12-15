module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Fixed endpoint comparisons for the original Appendix Q3 reciprocal envelope. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem log_two_upper_for_envelope : Real.log 2 ≤ (436 / 625 : ℝ) := by
  have hpower : (2 : ℝ) ≤ (10109 / 10000 : ℝ) ^ 64 := by norm_num
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hpower
  rw [Real.log_pow] at hlog
  have hbase := Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < 10109 / 10000)
  norm_num at hlog hbase
  linarith

theorem fixed_reciprocal_envelope_slope :
    (2121 / 500 : ℝ) * (Real.log 2 / (17 / 4 : ℝ)) ≤
      (639 / 1000 : ℝ) * (109 / 100 : ℝ) := by
  nlinarith only [log_two_upper_for_envelope]

theorem fixed_reciprocal_envelope_value :
    (2121 / 500 : ℝ) * (1 - (2 : ℝ) ^ (-(4 / 17 : ℝ))) ≤ (639 / 1000 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 1) (b := 2) (c := 1699) (d := 2000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  simpa only [Real.rpow_neg_eq_inv_rpow,
    show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] using
      (show (2121 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ (4 / 17 : ℝ)) ≤
        (639 / 1000 : ℝ) by nlinarith only [h])

end HlawkaSchatten.AboveExponent.UpperRay
