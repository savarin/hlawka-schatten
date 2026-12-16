/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ActualCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.MonotoneScalars
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowCoefficientFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.UpperSmallPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointPowerEnclosures
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoF
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpF

/-! Both actual coefficient-product lower bounds, with all numerical and power tests
paid internally on each closed row; the same bracket scalar is used throughout. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_coefficient_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r)
    (hrU : r ≤ analysisValue Rows.loB x) :
    (499 / 500 : ℝ) < analysisValue MainRows.loC0 x ∧
      analysisValue MainRows.loC0 x ≤ scalarCPower (analysisValue Rows.loP x) r ∧
      analysisValue MainRows.loG x / analysisValue MainRows.loJ x ≤
        scalarTrialInputCoefficient (analysisValue Rows.loP x) r *
          scalarUPower (analysisValue Rows.loP x) r ∧
      analysisValue MainRows.loF x / analysisValue MainRows.loI x ≤
        scalarTrialMultiplier (analysisValue Rows.loP x) r * scalarAPower (analysisValue Rows.loP x) := by
  have hp := lower_row_exponent x
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by
    rw [hp]
    linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (17 / 4 : ℝ) := by
    rw [hp]
    linarith only [hx.2]
  have hb := (lower_row_bracket_domain hx).2.2
  have hbcap : analysisValue Rows.loB x ≤ (33 / 250 : ℝ) := by linarith only [hb]
  have hb15 : analysisValue Rows.loB x ≤ (3 / 20 : ℝ) := by linarith only [hbcap]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.loL x)).trans hrL
  have hR := lower_row_small_power_bounds hx hrL hrU
  have hmax := Certificates.Main.LoPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hmax
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hmax
  have hRHmax : analysisValue MainRows.loRH x ≤ (3 / 500 : ℝ) := by linarith only [hmax]
  have hTlo : 0 ≤ analysisValue MainRows.loTLo x := by
    have h := (lower_row_T_proposals_positive hx).1
    exact (show 0 < analysisValue MainRows.loTLo x from h).le
  have hE := lower_row_endpoint_power_enclosures hx
  have hT := scalarTrial_T_bounds (show 1 < analysisValue Rows.loP x by linarith only [hpL])
    hrL hrU hb15 hE.t_lower hE.t_high_upper
  have hf := Certificates.Main.LoF.positive hx
  change 0 < analysisValue MainRows.loF x at hf
  have hfml := lower_row_coefficient_formulas x
  rw [hfml.2.2.2.1, hfml.1] at hf
  have h := scalarTrial_coefficient_bounds hpL hpU hr0 hrU hbcap hR.2.1 hRHmax hR.1 hTlo hT.1 hT.2 hf
  simpa only [hfml.1, hfml.2.1, hfml.2.2.1, hfml.2.2.2.1, hfml.2.2.2.2] using h

theorem upper_row_coefficient_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r)
    (hrU : r ≤ analysisValue Rows.upB x) :
    (499 / 500 : ℝ) < analysisValue MainRows.upC0 x ∧
      analysisValue MainRows.upC0 x ≤ scalarCPower (analysisValue Rows.upP x) r ∧
      analysisValue MainRows.upG x / analysisValue MainRows.upJ x ≤
        scalarTrialInputCoefficient (analysisValue Rows.upP x) r *
          scalarUPower (analysisValue Rows.upP x) r ∧
      analysisValue MainRows.upF x / analysisValue MainRows.upI x ≤
        scalarTrialMultiplier (analysisValue Rows.upP x) r * scalarAPower (analysisValue Rows.upP x) := by
  have hp := upper_row_exponent x
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by
    rw [hp]
    linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by
    rw [hp]
    linarith only [hx.2]
  have hb := (upper_row_bracket_domain hx).2.2
  have hbcap : analysisValue Rows.upB x ≤ (33 / 250 : ℝ) := by linarith only [hb]
  have hb15 : analysisValue Rows.upB x ≤ (3 / 20 : ℝ) := by linarith only [hbcap]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.upL x)).trans hrL
  have hR := upper_row_small_power_bounds hx hrL hrU
  have hmax := Certificates.Main.UpPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hmax
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hmax
  have hRHmax : analysisValue MainRows.upRH x ≤ (3 / 500 : ℝ) := by linarith only [hmax]
  have hTlo : 0 ≤ analysisValue MainRows.upTLo x := by
    have h := (upper_row_T_proposals_positive hx).1
    exact (show 0 < analysisValue MainRows.upTLo x from h).le
  have hE := upper_row_endpoint_power_enclosures hx
  have hT := scalarTrial_T_bounds (show 1 < analysisValue Rows.upP x by linarith only [hpL])
    hrL hrU hb15 hE.t_lower hE.t_high_upper
  have hf := Certificates.Main.UpF.positive hx
  change 0 < analysisValue MainRows.upF x at hf
  have hfml := upper_row_coefficient_formulas x
  rw [hfml.2.2.2.1, hfml.1] at hf
  have h := scalarTrial_coefficient_bounds hpL hpU hr0 hrU hbcap hR.2.1 hRHmax hR.1 hTlo hT.1 hT.2 hf
  simpa only [hfml.1, hfml.2.1, hfml.2.2.1, hfml.2.2.2.1, hfml.2.2.2.2] using h

end HlawkaSchatten.AboveExponent.Uniform
