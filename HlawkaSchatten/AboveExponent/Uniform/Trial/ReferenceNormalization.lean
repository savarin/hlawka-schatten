/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms

/-! Actual reference normalizations retain the same positive input base and root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem scalarReference_input_ratio {p r : ℝ} (hp : 0 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarReferenceU p r / scalarReferenceA p = scalarTrialW p r / (scalarInputBase p r / 3) := by
  have hM := (scalarTrial_positive (p := p) hr0 hr15).2.1
  have hY : 0 < scalarInputBase p r / 3 := div_pos hM (by norm_num)
  dsimp only [scalarReferenceU, scalarReferenceA, scalarTrialW]
  rw [← Real.div_rpow hM.le (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_sub_one hY.ne']
  congr 1
  dsimp only [scalarTrialGamma]
  field_simp [hp.ne']
  <;> ring

theorem scalarReference_input_value {p r : ℝ} (hp : 0 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarReferenceU p r =
      scalarTrialW p r / ((3 : ℝ) ^ (1 / p) * (scalarInputBase p r / 3)) := by
  have hY : 0 < scalarInputBase p r / 3 :=
    div_pos (scalarTrial_positive (p := p) hr0 hr15).2.1 (by norm_num)
  have hc : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have ha : scalarReferenceA p = 1 / (3 : ℝ) ^ (1 / p) := by
    dsimp only [scalarReferenceA]
    simp only [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have ha0 : 0 < scalarReferenceA p := by rw [ha]; positivity
  calc
    scalarReferenceU p r = (scalarReferenceU p r / scalarReferenceA p) * scalarReferenceA p := by
      rw [div_mul_cancel₀ _ ha0.ne']
    _ = (scalarTrialW p r / (scalarInputBase p r / 3)) * scalarReferenceA p := by
      rw [scalarReference_input_ratio hp hr0 hr15]
    _ = _ := by
      rw [ha]
      field_simp [hY.ne', hc.ne']
      <;> ring

theorem scalarReference_parameter_beta {p r : ℝ}
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarTrialParameter r ^ (p - 2) = scalarTrialT p r / scalarTrialParameter r := by
  have ht := (scalarTrial_positive (p := p) hr0 hr15).1
  dsimp only [scalarTrialT]
  rw [← Real.rpow_sub_one ht.ne']
  congr 1
  ring

end HlawkaSchatten.AboveExponent.Uniform
