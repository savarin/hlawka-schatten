/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.CoefficientBinding
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowCoefficientBounds

/-! The literal G/J and F/I estimates use the multiplier of the already chosen trial,
not independently selected stationary coefficients. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_trial_coefficient_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x)
      (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    analysisValue MainRows.loG x / analysisValue MainRows.loJ x ≤
        (2 - d.multiplier) * scalarReferenceU (analysisValue Rows.loP x) d.root ^
          (analysisValue Rows.loP x - 1) ∧
      analysisValue MainRows.loF x / analysisValue MainRows.loI x ≤
        d.multiplier * scalarReferenceA (analysisValue Rows.loP x) ^
          (analysisValue Rows.loP x - 1) := by
  have hp : 2 < analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have h := (lower_row_coefficient_bounds hx d.lower_root.le d.root_upper.le).2.2
  have hcoef := d.scalar_coefficient_binding hp
  have hpower := scalarReference_power_bindings (show 0 < analysisValue Rows.loP x by
    linarith only [hp]) d.root_pos.le hr15
  simpa only [hcoef.1, hcoef.2, ← hpower.1, ← hpower.2.1] using h

theorem upper_trial_coefficient_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x)
      (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    analysisValue MainRows.upG x / analysisValue MainRows.upJ x ≤
        (2 - d.multiplier) * scalarReferenceU (analysisValue Rows.upP x) d.root ^
          (analysisValue Rows.upP x - 1) ∧
      analysisValue MainRows.upF x / analysisValue MainRows.upI x ≤
        d.multiplier * scalarReferenceA (analysisValue Rows.upP x) ^
          (analysisValue Rows.upP x - 1) := by
  have hp : 2 < analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have h := (upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le).2.2
  have hcoef := d.scalar_coefficient_binding hp
  have hpower := scalarReference_power_bindings (show 0 < analysisValue Rows.upP x by
    linarith only [hp]) d.root_pos.le hr15
  simpa only [hcoef.1, hcoef.2, ← hpower.1, ← hpower.2.1] using h

end HlawkaSchatten.AboveExponent.Uniform
