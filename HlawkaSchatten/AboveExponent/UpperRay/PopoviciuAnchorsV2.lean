module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Exact fixed comparisons for Appendix Q, section 3; no exponent extrapolation. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem log_two_gt_069 : (69 / 100 : ℝ) < Real.log 2 := by
  have hpower : (100271 / 100000 : ℝ) ^ 256 ≤ 2 := by norm_num
  have hlog := Real.log_le_log
    (by norm_num : (0 : ℝ) < (100271 / 100000 : ℝ) ^ 256) hpower
  rw [Real.log_pow] at hlog
  have hbase := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0 : ℝ) < 100271 / 100000)
  norm_num at hlog hbase
  linarith

theorem fixed_popoviciu_p_baseline :
    (1279 / 1000 : ℝ) ≤ (17 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(4 / 17 : ℝ))) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 84952) (d := 100000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have he : (2 : ℝ) ^ (-(4 / 17 : ℝ)) = (1 / 2 : ℝ) ^ (4 / 17 : ℝ) := by
    simp only [Real.rpow_neg_eq_inv_rpow,
      show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  rw [he]
  nlinarith only [h]

theorem fixed_third_power_upper : (3 : ℝ) ^ (-(17 / 4 : ℝ)) ≤ (1 / 100 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 3) (c := 1) (d := 100) (m := 17) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  simpa only [Real.rpow_neg_eq_inv_rpow,
    show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] using h

theorem fixed_p_lambda_reserve :
    (47 / 25 : ℝ) < (1279 / 1000 : ℝ) * (3 / 2 : ℝ) *
      (1 - (1 / 100 : ℝ) / (69 / 100 : ℝ)) := by norm_num

theorem fixed_sum_length_comparison :
    (2121 / 1000 : ℝ) <
      (1 - ((50 / 83 : ℝ) ^ (17 / 4 : ℝ)) /
        ((17 / 4 : ℝ) * ((2 : ℝ) ^ (4 / 17 : ℝ) - 1))) / (1 - 50 / 83 : ℝ) := by
  have hz := (RationalPower.natRat_rpow_le_iff
    (a := 50) (b := 83) (c := 117) (d := 1000) (m := 17) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hd := (RationalPower.le_natRat_rpow_iff
    (a := 2) (b := 1) (c := 20) (d := 17) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hden : (3 / 4 : ℝ) ≤ (17 / 4 : ℝ) * ((2 : ℝ) ^ (4 / 17 : ℝ) - 1) := by
    norm_num at hd
    nlinarith only [hd]
  have hdenpos : 0 < (17 / 4 : ℝ) * ((2 : ℝ) ^ (4 / 17 : ℝ) - 1) := by
    linarith only [hden]
  have hfrac : ((50 / 83 : ℝ) ^ (17 / 4 : ℝ)) /
      ((17 / 4 : ℝ) * ((2 : ℝ) ^ (4 / 17 : ℝ) - 1)) ≤ (39 / 250 : ℝ) := by
    apply (div_le_iff₀ hdenpos).mpr
    nlinarith only [hz, hden]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 50 / 83)).mpr
  nlinarith only [hfrac]

end HlawkaSchatten.AboveExponent.UpperRay
