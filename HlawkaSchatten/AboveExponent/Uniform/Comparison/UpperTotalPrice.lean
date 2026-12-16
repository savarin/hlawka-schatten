/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.TotalPrice
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperRegimes
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw

/-! The actual upper total zero-endpoint price retains p and the actual reference weight. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_trial_total_coordinate_price {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    analysisValue MainRows.upMW x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      d.multiplier * ((analysisValue Rows.upP x - 1 -
        scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x)) /
          analysisValue Rows.upP x) *
        scalarReferenceA (analysisValue Rows.upP x) ^ (analysisValue Rows.upP x - 2) := by
  have hp3 := (upper_row_input_weight_bounds hx).1
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have ha : 0 < scalarReferenceA (analysisValue Rows.upP x) := Real.rpow_pos_of_pos (by norm_num) _
  have href := upper_row_reference_bounds hx d.lower_root.le d.root_upper.le
  have hYL := href.y_positive
  have hYh : 0 < analysisValue MainRows.upYH x :=
    (hYL.trans_le href.y_lower).trans_le href.y_upper
  have hI : 0 < analysisValue MainRows.upI x := by
    rw [(upper_row_coefficient_formulas x).2.2.2.2]
    have hTlo : 0 < analysisValue MainRows.upTLo x := (upper_row_T_proposals_positive hx).1
    linarith only [hTlo]
  have hF := Certificates.Main.UpF.positive hx
  change 0 < analysisValue MainRows.upF x at hF
  have hMW := (upper_main_row_parameters_positive hx).2.2.2.2
  have hpaid := Certificates.Main.UpCw.positive hx
  simp only [mainCoefficients, Rows.upS, analysisValue_subtract, analysisValue_multiply, value_singleton] at hpaid
  norm_num only [Rat.cast_one] at hpaid
  have hraw : analysisValue MainRows.upMW x * analysisValue Rows.upP x * analysisValue MainRows.upI x *
      analysisValue MainRows.upYH x * analysisValue MainRows.upYL x <
      analysisValue MainRows.upF x * analysisValue MainRows.upWLo x *
        ((analysisValue Rows.upP x - 1) * analysisValue MainRows.upYL x -
          analysisValue MainRows.upWeightHi x) := by linarith only [hpaid]
  have hnum : 0 < (analysisValue Rows.upP x - 1) * analysisValue MainRows.upYL x -
      analysisValue MainRows.upWeightHi x := by
    have hlhs : 0 < analysisValue MainRows.upMW x * analysisValue Rows.upP x * analysisValue MainRows.upI x *
        analysisValue MainRows.upYH x * analysisValue MainRows.upYL x := by positivity
    exact (mul_pos_iff_of_pos_left (mul_pos hF href.w_positive)).mp (hlhs.trans hraw)
  let k : ℝ := ((analysisValue Rows.upP x - 1) -
    analysisValue MainRows.upWeightHi x / analysisValue MainRows.upYL x) / analysisValue Rows.upP x
  have hk : 0 ≤ k := by
    apply div_nonneg _ hp0.le
    have hn : 0 < (analysisValue Rows.upP x - 1) -
        analysisValue MainRows.upWeightHi x / analysisValue MainRows.upYL x := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hYL).mpr (by linarith only [hnum])
    exact hn.le
  have hpaid' : analysisValue MainRows.upMW x * analysisValue MainRows.upI x <
      analysisValue MainRows.upF x * k * (analysisValue MainRows.upWLo x / analysisValue MainRows.upYH x) := by
    have he : analysisValue MainRows.upF x * k * (analysisValue MainRows.upWLo x / analysisValue MainRows.upYH x) =
        (analysisValue MainRows.upF x * analysisValue MainRows.upWLo x *
          ((analysisValue Rows.upP x - 1) * analysisValue MainRows.upYL x - analysisValue MainRows.upWeightHi x)) /
          (analysisValue Rows.upP x * analysisValue MainRows.upYH x * analysisValue MainRows.upYL x) := by
      dsimp only [k]
      field_simp [hp0.ne', hYh.ne', hYL.ne']
      <;> ring
    rw [he]
    apply (lt_div_iff₀ (mul_pos (mul_pos hp0 hYh) hYL)).mpr
    nlinarith only [hraw]
  have hprice := total_coordinate_price hu ha d.multiplier_pos.le
    (div_nonneg href.w_positive.le hYh.le) hI hk (upper_trial_coefficient_bounds hx d).2 href.u_ratio.1 hpaid'
  have hkActual : k ≤ (analysisValue Rows.upP x - 1 -
      scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x)) /
        analysisValue Rows.upP x := by
    apply div_le_div_of_nonneg_right _ hp0.le
    exact sub_le_sub_left href.theta_bounds.2 _
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkActual d.multiplier_pos.le)
    (Real.rpow_nonneg ha.le (analysisValue Rows.upP x - 2))
  exact hprice.trans hscale

end HlawkaSchatten.AboveExponent.Uniform
