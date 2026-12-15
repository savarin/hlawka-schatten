module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The original fixed t=.70, p=17/4 slope test, retaining the 1.13 reserve. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

private theorem a_upper : (3 : ℝ) ^ (-(4 / 17 : ℝ)) ≤ (773 / 1000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 3) (c := 773) (d := 1000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.rpow_neg_eq_inv_rpow]
  norm_num at h ⊢
  exact h

private theorem parameter_power_upper :
    (7 / 10 : ℝ) ^ (13 / 4 : ℝ) ≤ (63 / 200 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 7) (b := 10) (c := 63) (d := 200) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem pair_power_upper :
    (3 / 20 : ℝ) ^ (13 / 4 : ℝ) ≤ (211 / 100000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 20) (c := 211) (d := 100000) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem parameter_power_lower :
    (21 / 100 : ℝ) ≤ (7 / 10 : ℝ) ^ (17 / 4 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 7) (b := 10) (c := 21) (d := 100) (m := 17) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem denominator_lower :
    (183 / 100 : ℝ) ≤ (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 221) (b := 100) (c := 183) (d := 100) (m := 13) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 221 / 100)
    (by linarith only [parameter_power_lower] : (221 / 100 : ℝ) ≤ 2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 13 / 17))

theorem fixed_cyclic_slope_reserve :
    (113 / 100 : ℝ) * (3 * (3 : ℝ) ^ (-(4 / 17 : ℝ))) *
      ((683 / 500 : ℝ) * (7 / 10 : ℝ) ^ (13 / 4 : ℝ) /
          (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) +
        2 * (3 / 20 : ℝ) ^ (13 / 4 : ℝ)) / (317 / 500 : ℝ) < 1 := by
  have hden : 0 < (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) := by positivity
  have hnum := mul_le_mul_of_nonneg_left parameter_power_upper
    (by norm_num : (0 : ℝ) ≤ 683 / 500)
  have hquot := (div_le_div_of_nonneg_right hnum hden.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (683 / 500 : ℝ) * (63 / 200 : ℝ))
      (by norm_num : (0 : ℝ) < 183 / 100) denominator_lower)
  have hinner : (683 / 500 : ℝ) * (7 / 10 : ℝ) ^ (13 / 4 : ℝ) /
      (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) +
        2 * (3 / 20 : ℝ) ^ (13 / 4 : ℝ) ≤
      (683 / 500 : ℝ) * (63 / 200 : ℝ) / (183 / 100 : ℝ) + 2 * (211 / 100000 : ℝ) := by
    linarith only [hquot, pair_power_upper]
  have ha := mul_le_mul_of_nonneg_left a_upper (by norm_num : (0 : ℝ) ≤ 3)
  have hprod := mul_le_mul ha hinner (by positivity)
    (by norm_num : (0 : ℝ) ≤ 3 * (773 / 1000 : ℝ))
  have hscaled := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 113 / 100)
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 317 / 500)).mpr
  nlinarith only [hscaled]

end HlawkaSchatten.AboveExponent.UpperRay
