/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.EndpointPriceTransport
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperInputZeroPrices
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperInputOnePrices

/-! All actual long and short input coordinate curvatures are paid on the closed upper row. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

structure InputEndpointCurvature (p A u t v n md mo : ℝ) : Prop where
  diagonal : ∀ X ∈ Icc (0 : ℝ) 1, md / u ≤ (A / n) * skewPowerRemainder p (v / n) X (t * u)
  off_diagonal : ∀ X ∈ Icc (0 : ℝ) 1, mo / u ≤ (A / n) * skewPowerRemainder p (v / n) X u

theorem upper_trial_input_endpoint_curvature {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    InputEndpointCurvature (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.upV x) 1 (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) ∧
      InputEndpointCurvature (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.upV x) (19 / 50) (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) := by
  have hweights := upper_row_input_weight_bounds hx
  have hp3 := hweights.1
  have hv := hweights.2.2.1.le
  have hvN := hweights.2.2.2.2.1.le
  have hreg := upper_row_direct_regimes hx d.lower_root.le d.root_upper.le
  have htgt := upper_row_endpoint_targets hx d.lower_root.le d.root_upper.le
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have htu := mul_pos hpos.1 hu
  have hA : 0 ≤ 2 - d.multiplier := by linarith only [d.multiplier_lt_one]
  have hzero := upper_trial_input_zero_prices hx d
  have hone := upper_trial_input_one_prices hx d
  have hzeroLongD : analysisValue MainRows.upMD x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      ((2 - d.multiplier) / 1) * ((analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x) *
        (scalarTrialParameter d.root * scalarReferenceU (analysisValue Rows.upP x) d.root) ^
          (analysisValue Rows.upP x - 2) / analysisValue Rows.upP x) := by
    convert hzero.1.diagonal using 1 <;> ring
  have hzeroLongO : analysisValue MainRows.upMO x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      ((2 - d.multiplier) / 1) * ((analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x) *
        scalarReferenceU (analysisValue Rows.upP x) d.root ^ (analysisValue Rows.upP x - 2) /
          analysisValue Rows.upP x) := by
    convert hzero.1.off_diagonal using 1 <;> ring
  have hzeroShortD : analysisValue MainRows.upMD x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      ((2 - d.multiplier) / (19 / 50)) *
        ((analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x / (19 / 50)) *
          (scalarTrialParameter d.root * scalarReferenceU (analysisValue Rows.upP x) d.root) ^
            (analysisValue Rows.upP x - 2) / analysisValue Rows.upP x) := by
    convert hzero.2.diagonal using 1 <;> ring
  have hzeroShortO : analysisValue MainRows.upMO x / scalarReferenceU (analysisValue Rows.upP x) d.root ≤
      ((2 - d.multiplier) / (19 / 50)) *
        ((analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x / (19 / 50)) *
          scalarReferenceU (analysisValue Rows.upP x) d.root ^ (analysisValue Rows.upP x - 2) /
            analysisValue Rows.upP x) := by
    convert hzero.2.off_diagonal using 1 <;> ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X hX
    simpa only [div_one] using zero_endpoint_price_to_curvature hp3 hv hreg.1.le hX.1 htu
      (by simpa only [div_one] using hA) hzeroLongD
  · intro X hX
    simpa only [div_one] using zero_endpoint_price_to_curvature hp3 hv hreg.1.le hX.1 hu
      (by simpa only [div_one] using hA) hzeroLongO
  · intro X hX
    exact mixed_endpoint_prices_to_curvature hp3 hvN (by simpa only [mul_comm] using hreg.2.1) hX
      (by linarith only [htgt.1]) htgt.2.2.1 (div_nonneg hA (by norm_num)) hzeroShortD hone.1
  · intro X hX
    exact mixed_endpoint_prices_to_curvature hp3 hvN (by simpa only [mul_comm] using hreg.2.1) hX
      (by linarith only [htgt.2.1]) htgt.2.2.2.1 (div_nonneg hA (by norm_num)) hzeroShortO hone.2

end HlawkaSchatten.AboveExponent.Uniform
