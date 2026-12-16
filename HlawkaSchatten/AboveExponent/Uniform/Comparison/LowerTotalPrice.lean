/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.TotalPrice
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerTotalDiscriminant
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoCw

/-! The chosen lower-row multiplier pays the actual total-coordinate curvature price. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_trial_total_coordinate_price {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    analysisValue MainRows.loMW x / scalarReferenceU (analysisValue Rows.loP x) d.root ≤
      d.multiplier * analysisValue MainRows.loTotalK x *
        scalarReferenceA (analysisValue Rows.loP x) ^ (analysisValue Rows.loP x - 2) := by
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have ha : 0 < scalarReferenceA (analysisValue Rows.loP x) := Real.rpow_pos_of_pos (by norm_num) _
  have href := lower_row_reference_bounds hx d.lower_root.le d.root_upper.le
  have hYh : 0 < analysisValue MainRows.loYH x :=
    (href.y_positive.trans_le href.y_lower).trans_le href.y_upper
  have hTlo : 0 < analysisValue MainRows.loTLo x := (lower_row_T_proposals_positive hx).1
  have hI : 0 < analysisValue MainRows.loI x := by
    rw [(lower_row_coefficient_formulas x).2.2.2.2]
    linarith only [hTlo]
  have hk := (lower_row_total_normalized_discriminant hx d.lower_root.le d.root_upper.le).1.le
  have hc := (lower_trial_coefficient_bounds hx d).2
  have hpaid := Certificates.Main.LoCw.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply] at hpaid
  have hpaid' : analysisValue MainRows.loMW x * analysisValue MainRows.loI x <
      analysisValue MainRows.loF x * analysisValue MainRows.loTotalK x *
        (analysisValue MainRows.loWLo x / analysisValue MainRows.loYH x) := by
    rw [show analysisValue MainRows.loF x * analysisValue MainRows.loTotalK x *
      (analysisValue MainRows.loWLo x / analysisValue MainRows.loYH x) =
      (analysisValue MainRows.loF x * analysisValue MainRows.loTotalK x * analysisValue MainRows.loWLo x) /
        analysisValue MainRows.loYH x by ring]
    apply (lt_div_iff₀ hYh).mpr
    nlinarith only [hpaid]
  exact total_coordinate_price hu ha d.multiplier_pos.le (div_nonneg href.w_positive.le hYh.le)
    hI hk hc href.u_ratio.1 hpaid'

end HlawkaSchatten.AboveExponent.Uniform
