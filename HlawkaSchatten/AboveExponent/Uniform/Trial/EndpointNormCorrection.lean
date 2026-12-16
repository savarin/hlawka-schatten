/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.NormPowerSlope
public import HlawkaSchatten.AboveExponent.Uniform.Trial.MonotoneScalars
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.FixedScalars

/-! The actual endpoint norm corrections used in the two strict bracket tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem scalarTrial_W_endpoint_upper {p r Tlo Tu Wu : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hTlo0 : 0 ≤ Tlo) (hTlo : Tlo ≤ scalarTrialT p r) (hTu : scalarTrialT p r ≤ Tu)
    (hWu : ((2 + scalarTrialParameter r * Tlo) / 3) ^ scalarTrialGamma p ≤ Wu) :
    scalarTrialW p r ≤ Wu + scalarTrialParameter r * (Tu - Tlo) / 3 := by
  have hp1 : 1 < p := by linarith only [hpL]
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have hgamma := uniform_gamma_bounds hpL hpU
  have hM : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r :=
    congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp1 ht0.le)
  have hbase0 : (2 / 3 : ℝ) ≤ (2 + scalarTrialParameter r * Tlo) / 3 := by
    nlinarith only [mul_nonneg ht0.le hTlo0]
  have hbase : (2 + scalarTrialParameter r * Tlo) / 3 ≤ scalarInputBase p r / 3 := by
    rw [hM]
    nlinarith only [mul_le_mul_of_nonneg_left hTlo ht0.le]
  have hd := (normPower_difference_bound hbase0 hbase hgamma.1 hgamma.2).2
  have herr : scalarInputBase p r / 3 - (2 + scalarTrialParameter r * Tlo) / 3 ≤
      scalarTrialParameter r * (Tu - Tlo) / 3 := by
    rw [hM]
    nlinarith only [mul_le_mul_of_nonneg_left hTu ht0.le]
  change (scalarInputBase p r / 3) ^ scalarTrialGamma p ≤ _
  dsimp only [scalarTrialGamma] at hWu ⊢
  linarith only [hd, herr, hWu]

theorem scalarTrial_W_endpoint_lower {p r Td Th Wd : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hTd : Td ≤ scalarTrialT p r) (hTh : scalarTrialT p r ≤ Th)
    (hWd : Wd ≤ ((2 + scalarTrialParameter r * Th) / 3) ^ scalarTrialGamma p) :
    Wd - scalarTrialParameter r * (Th - Td) / 3 ≤ scalarTrialW p r := by
  have hp1 : 1 < p := by linarith only [hpL]
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have hT0 : 0 ≤ scalarTrialT p r := Real.rpow_nonneg ht0.le _
  have hgamma := uniform_gamma_bounds hpL hpU
  have hM : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r :=
    congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp1 ht0.le)
  have hbase0 : (2 / 3 : ℝ) ≤ scalarInputBase p r / 3 := by
    rw [hM]
    nlinarith only [mul_nonneg ht0.le hT0]
  have hbase : scalarInputBase p r / 3 ≤ (2 + scalarTrialParameter r * Th) / 3 := by
    rw [hM]
    nlinarith only [mul_le_mul_of_nonneg_left hTh ht0.le]
  have hd := (normPower_difference_bound hbase0 hbase hgamma.1 hgamma.2).2
  have herr : (2 + scalarTrialParameter r * Th) / 3 - scalarInputBase p r / 3 ≤
      scalarTrialParameter r * (Th - Td) / 3 := by
    rw [hM]
    nlinarith only [mul_le_mul_of_nonneg_left hTd ht0.le]
  change _ ≤ (scalarInputBase p r / 3) ^ scalarTrialGamma p
  dsimp only [scalarTrialGamma] at hWd ⊢
  linarith only [hd, herr, hWd]

end HlawkaSchatten.AboveExponent.Uniform
