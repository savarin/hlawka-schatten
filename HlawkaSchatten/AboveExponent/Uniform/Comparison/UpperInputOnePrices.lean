/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ShortEndpointPrice
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperEndpointTargets
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceMass
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpOned
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpOneo

/-! Both actual short input endpoint-one prices follow from the literal row tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_trial_input_one_prices {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    analysisValue MainRows.upMD x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
        ((2 - d.multiplier) / (19 / 50)) * skewPowerRemainder (analysisValue Rows.upP x)
          (analysisValue MainRows.upV x / (19 / 50)) 1 (analysisValue MainRows.upD0 x) ∧
      analysisValue MainRows.upMO x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
        ((2 - d.multiplier) / (19 / 50)) * skewPowerRemainder (analysisValue Rows.upP x)
          (analysisValue MainRows.upV x / (19 / 50)) 1 (analysisValue MainRows.upO0 x) := by
  have hweights := upper_row_input_weight_bounds hx
  have hp3 := hweights.1
  have hp4 := hweights.2.1
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have hA : 0 ≤ 2 - d.multiplier := by linarith only [d.multiplier_lt_one]
  have href := upper_row_reference_bounds hx d.lower_root.le d.root_upper.le
  have htgt := upper_row_endpoint_targets hx d.lower_root.le d.root_upper.le
  have hcoef := (upper_trial_coefficient_bounds hx d).1
  have hcf := upper_row_coefficient_formulas x
  have hc0 : 0 < analysisValue MainRows.upC0 x := by
    have h := (upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le).1
    linarith only [h]
  have hmax := Certificates.Main.UpPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hmax
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hmax
  have hG : 0 < analysisValue MainRows.upG x := by
    rw [hcf.2.1]
    exact mul_pos hc0 (by linarith only [hmax])
  have hJ : 0 < analysisValue MainRows.upJ x := by
    rw [hcf.2.2.1]
    have htUpper := (scalarTrial_parameter_bracket d.lower_root.le d.root_upper.le).2
    have he : 0 ≤ analysisValue Rows.upP x - 1 := by linarith only [hp3]
    have hactual := Real.rpow_le_rpow hpos.1.le htUpper he
    have hupper := (upper_row_endpoint_power_enclosures hx).t_high_upper
    have hh : 0 < analysisValue MainRows.upTHi x :=
      (Real.rpow_pos_of_pos hpos.1 _).trans_le (hactual.trans hupper)
    linarith only [hh]
  have hsq : analysisValue MainRows.upO0 x ^ 2 ≤ scalarReferenceU (analysisValue Rows.upP x) d.root ^ 2 := by
    have ho0 : 0 ≤ analysisValue MainRows.upO0 x := by linarith only [htgt.2.1]
    have hdiff := mul_nonneg (sub_nonneg.mpr htgt.2.2.2.1) (add_nonneg hu.le ho0)
    nlinarith only [hdiff]
  have hvolume : 3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2 ≤
      scalarInputBase (analysisValue Rows.upP x) d.root * scalarReferenceU (analysisValue Rows.upP x) d.root ^ 2 := by
    apply mul_le_mul _ hsq (sq_nonneg _) hpos.2.1.le
    nlinarith only [href.y_lower]
  have hnorm : scalarReferenceU (analysisValue Rows.upP x) d.root ^ analysisValue Rows.upP x *
      scalarInputBase (analysisValue Rows.upP x) d.root = 1 := by
    have hmass : scalarReferenceU (analysisValue Rows.upP x) d.root ^ analysisValue Rows.upP x =
        1 / scalarInputBase (analysisValue Rows.upP x) d.root := negative_root_mass hp0 hpos.2.1
    rw [hmass]
    field_simp [hpos.2.1.ne']
  have hcoefVolume := input_coefficient_times_lower_volume hu hG.le hJ hcoef hvolume hnorm
  have hH : 0 ≤ 3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2 := by
    have hYL := href.y_positive
    positivity
  have hprices := upper_main_row_parameters_positive hx
  have hd := Certificates.Main.UpOned.positive hx
  have ho := Certificates.Main.UpOneo.positive hx
  have hfml := upper_row_endpoint_one_price_formulas x
  rw [hfml.1] at hd
  rw [hfml.2] at ho
  have hdclear : analysisValue MainRows.upMD x * ((1 + analysisValue MainRows.upD0 x) / 2) *
      analysisValue MainRows.upJ x * (19 / 50) <
      analysisValue MainRows.upG x * (3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2) *
        (((1 + analysisValue MainRows.upD0 x) / 2) - (analysisValue Rows.upP x - 3) *
          (1 - (1 + analysisValue MainRows.upD0 x) / 2)) *
        shortEndpointFactor (analysisValue Rows.upP x) (analysisValue MainRows.upV x / (19 / 50))
          (analysisValue MainRows.upD0 x) := by linarith only [hd]
  have hoclear : analysisValue MainRows.upMO x * ((1 + analysisValue MainRows.upO0 x) / 2) *
      analysisValue MainRows.upJ x * (19 / 50) <
      analysisValue MainRows.upG x * (3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2) *
        (((1 + analysisValue MainRows.upO0 x) / 2) - (analysisValue Rows.upP x - 3) *
          (1 - (1 + analysisValue MainRows.upO0 x) / 2)) *
        shortEndpointFactor (analysisValue Rows.upP x) (analysisValue MainRows.upV x / (19 / 50))
          (analysisValue MainRows.upO0 x) := by linarith only [ho]
  exact ⟨short_endpoint_coordinate_price hp3 hp4 hweights.2.2.2.2.1.le hweights.2.2.2.2.2.le
      htgt.1.le (htgt.2.2.1.trans htgt.2.2.2.2.2) hu hA (by norm_num) hG.le hH hJ
      hprices.2.2.1.le hcoefVolume hdclear,
    short_endpoint_coordinate_price hp3 hp4 hweights.2.2.2.2.1.le hweights.2.2.2.2.2.le
      htgt.2.1 (htgt.2.2.2.1.trans htgt.2.2.2.2.1) hu hA (by norm_num) hG.le hH hJ
      hprices.2.2.2.1.le hcoefVolume hoclear⟩

end HlawkaSchatten.AboveExponent.Uniform
