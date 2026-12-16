/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceNormalization
public import HlawkaSchatten.AboveExponent.Uniform.Trial.MonotoneScalars
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.RatioBounds

/-! Reference ratios and allocation weights preserve the same W/Y dependence. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def scalarReferenceTheta (p r v : ℝ) : ℝ :=
  v * (1 + 2 * r) * (scalarReferenceU p r / scalarReferenceA p)

theorem scalarTrial_Y_bounds {p lower upper r Tlo Thi : ℝ}
    (hp : 1 < p) (hrL : max 0 lower ≤ r) (hrU : r ≤ upper)
    (hupper : upper ≤ 3 / 20)
    (hTlo : Tlo ≤ scalarTrialT p r) (hThi : scalarTrialT p r ≤ Thi) :
    (2 + (1 - 2 * upper) * Tlo) / 3 ≤ scalarInputBase p r / 3 ∧
      scalarInputBase p r / 3 ≤ (2 + (1 - 2 * lower) * Thi) / 3 := by
  have hr0 : 0 ≤ r := (le_max_left 0 lower).trans hrL
  have hr15 : r ≤ 3 / 20 := hrU.trans hupper
  have ht0 := (scalarTrial_positive (p := p) hr0 hr15).1
  have htL : 0 ≤ 1 - 2 * upper := by linarith only [hupper]
  have ht := scalarTrial_parameter_bracket hrL hrU
  have htH : 0 ≤ 1 - 2 * lower := ht0.le.trans ht.2
  have hT0 : 0 ≤ scalarTrialT p r := Real.rpow_nonneg ht0.le _
  have hL := (mul_le_mul_of_nonneg_left hTlo htL).trans
    (mul_le_mul_of_nonneg_right ht.1 hT0)
  have hH := (mul_le_mul_of_nonneg_right ht.2 hT0).trans
    (mul_le_mul_of_nonneg_left hThi htH)
  have he : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r :=
    congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp ht0.le)
  rw [he]
  constructor <;> linarith only [hL, hH]

theorem scalarReference_ratio_bounds {p r Wlo Wh Ylo Yh : ℝ}
    (hp : 0 < p) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ scalarTrialW p r) (hWh : scalarTrialW p r ≤ Wh)
    (hYlo0 : 0 < Ylo) (hYlo : Ylo ≤ scalarInputBase p r / 3)
    (hYh : scalarInputBase p r / 3 ≤ Yh) :
    Wlo / Yh ≤ scalarReferenceU p r / scalarReferenceA p ∧
      scalarReferenceU p r / scalarReferenceA p ≤ Wh / Ylo := by
  rw [scalarReference_input_ratio hp hr0 hr15]
  exact positive_ratio_enclosure hWlo0 hWlo hWh hYlo0 hYlo hYh

theorem scalarReference_input_lower {p r Wlo Wh Ylo Yh chi : ℝ}
    (hp : 0 < p) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ scalarTrialW p r) (hWh : scalarTrialW p r ≤ Wh)
    (hYlo0 : 0 < Ylo) (hYlo : Ylo ≤ scalarInputBase p r / 3)
    (hYh : scalarInputBase p r / 3 ≤ Yh) (hchi : (3 : ℝ) ^ (1 / p) ≤ chi) :
    Wlo / (chi * Yh) ≤ scalarReferenceU p r := by
  have hY0 : 0 < scalarInputBase p r / 3 := hYlo0.trans_le hYlo
  have hYh0 : 0 < Yh := hY0.trans_le hYh
  have hc0 : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hchi0 : 0 < chi := hc0.trans_le hchi
  have hratio := positive_ratio_enclosure hWlo0 hWlo hWh hYlo0 hYlo hYh
  have hW0 : 0 ≤ scalarTrialW p r / (scalarInputBase p r / 3) :=
    div_nonneg (hWlo0.trans hWlo) hY0.le
  rw [scalarReference_input_value hp hr0 hr15]
  calc
    Wlo / (chi * Yh) = (Wlo / Yh) / chi := by rw [div_div, mul_comm Yh chi]
    _ ≤ (scalarTrialW p r / (scalarInputBase p r / 3)) / chi :=
      div_le_div_of_nonneg_right hratio.1 hchi0.le
    _ ≤ (scalarTrialW p r / (scalarInputBase p r / 3)) / ((3 : ℝ) ^ (1 / p)) :=
      div_le_div_of_nonneg_left hW0 hc0 hchi
    _ = scalarTrialW p r / ((3 : ℝ) ^ (1 / p) * (scalarInputBase p r / 3)) := by
      rw [div_div, mul_comm (scalarInputBase p r / 3)]

theorem scalarReference_theta_bounds {p lower upper r v Wlo Wh Ylo Yh : ℝ}
    (hp : 0 < p) (hrL : max 0 lower ≤ r) (hrU : r ≤ upper)
    (hupper : upper ≤ 3 / 20) (hlower : -(1 / 2 : ℝ) ≤ lower) (hv : 0 ≤ v)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ scalarTrialW p r) (hWh : scalarTrialW p r ≤ Wh)
    (hYlo0 : 0 < Ylo) (hYlo : Ylo ≤ scalarInputBase p r / 3)
    (hYh : scalarInputBase p r / 3 ≤ Yh) :
    v * (1 + 2 * lower) * Wlo / Yh ≤ scalarReferenceTheta p r v ∧
      scalarReferenceTheta p r v ≤ v * (1 + 2 * upper) * Wh / Ylo := by
  have hr0 : 0 ≤ r := (le_max_left 0 lower).trans hrL
  have hrl : lower ≤ r := (le_max_right 0 lower).trans hrL
  unfold scalarReferenceTheta
  rw [scalarReference_input_ratio hp hr0 (hrU.trans hupper)]
  convert positive_product_ratio_enclosure hv
    (show 0 ≤ 1 + 2 * lower by linarith only [hlower])
    (show 1 + 2 * lower ≤ 1 + 2 * r by linarith only [hrl])
    (show 1 + 2 * r ≤ 1 + 2 * upper by linarith only [hrU])
    hWlo0 hWlo hWh hYlo0 hYlo hYh using 1 <;> ring

theorem scalarReference_theta_lower {p r v : ℝ}
    (hp : 1 < p) (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (hv : 0 ≤ v) :
    v ≤ scalarReferenceTheta p r v := by
  have ht := (scalarTrial_positive (p := p) hr0 hr15).1
  have hT0 : 0 ≤ scalarTrialT p r := Real.rpow_nonneg ht.le _
  have ht1 : scalarTrialParameter r ≤ 1 := by dsimp only [scalarTrialParameter]; linarith only [hr0]
  have he : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r :=
    congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp ht.le)
  have hY : scalarInputBase p r / 3 ≤ (2 + scalarTrialT p r) / 3 := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right ht1 hT0]
  have hY0 : 0 < scalarInputBase p r / 3 :=
    div_pos (scalarTrial_positive (p := p) hr0 hr15).2.1 (by norm_num)
  have hratio : 1 ≤ scalarReferenceU p r / scalarReferenceA p := by
    rw [scalarReference_input_ratio (show 0 < p by linarith only [hp]) hr0 hr15]
    apply (le_div_iff₀ hY0).mpr
    simpa only [one_mul] using hY.trans (scalarTrial_lower_moment hp hr0 hr15)
  have hh : 1 ≤ 1 + 2 * r := by linarith only [hr0]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hh hv) hratio
    (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hv (by linarith only [hh]))
  simpa only [mul_one, scalarReferenceTheta] using h

end HlawkaSchatten.AboveExponent.Uniform
