module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The original fixed p=17/4 Holder constant in Appendix Q6. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

private theorem factor_lower : (215830379447 / 500000000000 : ℝ) ≤ (1 / 3 : ℝ) ^ (13 / 17 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 1) (b := 3)
    (c := 215830379447) (d := 500000000000) (m := 13) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem lambda_power_upper : (317 / 500 : ℝ) ^ (17 / 13 : ℝ) ≤ (275526673729 / 500000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 317) (b := 500)
    (c := 275526673729) (d := 500000000000) (m := 17) (n := 13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem a_power_lower : (375896122881 / 250000000000 : ℝ) ≤ (683 / 500 : ℝ) ^ (17 / 13 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 683) (b := 500)
    (c := 375896122881) (d := 250000000000) (m := 17) (n := 13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem difference_root_lower : (1236455368367 / 1000000000000 : ℝ) ≤ (1979850063557 / 1500000000000 : ℝ) ^ (13 / 17 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 1979850063557) (b := 1500000000000)
    (c := 1236455368367) (d := 1000000000000) (m := 13) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem two_root_lower : (294286673477 / 250000000000 : ℝ) ≤ (2 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (RationalPower.le_natRat_rpow_iff
    (a := 2) (b := 1)
    (c := 294286673477) (d := 250000000000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem quarter_power_upper : (1 / 4 : ℝ) ^ (17 / 4 : ℝ) ≤ (552427173 / 200000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 4)
    (c := 552427173) (d := 200000000000) (m := 17) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem pair_root_upper : (100552427173 / 100000000000 : ℝ) ^ (4 / 17 : ℝ) ≤ (200259418401 / 200000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 100552427173) (b := 100000000000)
    (c := 200259418401) (d := 200000000000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem fixed_lower_trial_constant :
    (2 : ℝ) ^ (4 / 17 : ℝ) *
        ((683 / 500 : ℝ) ^ (17 / 13 : ℝ) - (317 / 500 : ℝ) ^ (17 / 13 : ℝ) / 3) ^ (13 / 17 : ℝ) +
      2 * (317 / 500 : ℝ) * (1 / 3 : ℝ) ^ (13 / 17 : ℝ) >
      2 * (1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ)) ^ (4 / 17 : ℝ) := by
  have hP : (1979850063557 / 1500000000000 : ℝ) ≤
      (683 / 500 : ℝ) ^ (17 / 13 : ℝ) - (317 / 500 : ℝ) ^ (17 / 13 : ℝ) / 3 := by
    nlinarith only [a_power_lower, lambda_power_upper]
  have hRoot := difference_root_lower.trans
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1979850063557 / 1500000000000 : ℝ)) hP
      (by norm_num : (0 : ℝ) ≤ 13 / 17))
  have hProd := mul_le_mul two_root_lower hRoot
    (by norm_num : (0 : ℝ) ≤ (1236455368367 / 1000000000000 : ℝ))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 / 17 : ℝ))
  have hInner : 1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ) ≤ (100552427173 / 100000000000 : ℝ) := by
    nlinarith only [quarter_power_upper]
  have hPair := (Real.rpow_le_rpow
    (by positivity : (0 : ℝ) ≤ 1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ)) hInner
    (by norm_num : (0 : ℝ) ≤ 4 / 17)).trans pair_root_upper
  have hFixed : (294286673477 / 250000000000 : ℝ) * (1236455368367 / 1000000000000 : ℝ) +
      2 * (317 / 500 : ℝ) * (215830379447 / 500000000000 : ℝ) > 2 * (200259418401 / 200000000000 : ℝ) := by norm_num
  nlinarith only [hProd, factor_lower, hPair, hFixed]

end HlawkaSchatten.AboveExponent.UpperRay
