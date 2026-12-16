/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowReferenceFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointPowerEnclosures
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree

/-! Every reference enclosure on a literal row is paid by its actual power roots. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

structure ReferenceEnclosures (p r v Ylo Yh Wlo Wh chi wlo wh tlo Tlo : ℝ) : Prop where
  y_positive : 0 < Ylo
  w_positive : 0 < Wlo
  y_lower : Ylo ≤ scalarInputBase p r / 3
  y_upper : scalarInputBase p r / 3 ≤ Yh
  w_lower : Wlo ≤ scalarTrialW p r
  w_upper : scalarTrialW p r ≤ Wh
  u_ratio : Wlo / Yh ≤ scalarReferenceU p r / scalarReferenceA p ∧
    scalarReferenceU p r / scalarReferenceA p ≤ Wh / Ylo
  u_lower : Wlo / (chi * Yh) ≤ scalarReferenceU p r
  theta_lower : v ≤ scalarReferenceTheta p r v
  theta_bounds : wlo / Yh ≤ scalarReferenceTheta p r v ∧ scalarReferenceTheta p r v ≤ wh / Ylo
  parameter_beta : Tlo / tlo ≤ scalarTrialParameter r ^ (p - 2)

theorem lower_row_reference_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r) (hrU : r ≤ analysisValue Rows.loB x) :
    ReferenceEnclosures (analysisValue Rows.loP x) r (analysisValue MainRows.loV x)
      (analysisValue MainRows.loYL x) (analysisValue MainRows.loYH x)
      (analysisValue MainRows.loWLo x) (analysisValue MainRows.loWHi x)
      (analysisValue MainRows.loThreeHi x)
      (analysisValue MainRows.loWeightLo x) (analysisValue MainRows.loWeightHi x)
      (analysisValue Rows.loTL x) (analysisValue MainRows.loTLo x) := by
  have hp : 2 < analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hdom := lower_row_bracket_domain hx
  have hb15 : analysisValue Rows.loB x ≤ (3 / 20 : ℝ) := by linarith only [hdom.2.2]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.loL x)).trans hrL
  have hr15 := hrU.trans hb15
  have hparam := lower_row_parameter_bounds x
  have htlo : 0 < analysisValue Rows.loTL x := by rw [hparam.1]; linarith only [hb15]
  have hTlo : 0 < analysisValue MainRows.loTLo x := (lower_row_T_proposals_positive hx).1
  have hE := lower_row_endpoint_power_enclosures hx
  have hT := scalarTrial_T_bounds (by linarith only [hp]) hrL hrU hb15 hE.t_lower hE.t_high_upper
  have hfml := lower_row_reference_formulas x
  have hYL : 0 < analysisValue MainRows.loYL x := by rw [hfml.1]; positivity
  have hY := scalarTrial_Y_bounds (by linarith only [hp]) hrL hrU hb15 hT.1 hT.2
  have hY' : analysisValue MainRows.loYL x ≤ scalarInputBase (analysisValue Rows.loP x) r / 3 ∧
      scalarInputBase (analysisValue Rows.loP x) r / 3 ≤ analysisValue MainRows.loYH x := by
    simpa only [hfml.1, hfml.2.1, hparam.1, hparam.2] using hY
  have hW := scalarTrial_W_bounds (by linarith only [hp]) hrL hrU hb15 hT.1 hT.2
    (by simpa only [hfml.1, hparam.1] using hYL.le) hE.w_lower hE.w_high_upper
  have hWlo : 0 < analysisValue MainRows.loWLo x := by
    have h := (powerProposal_positive Data.Powers.LoWlo.data Certificates.Power.LoWlo.checks
      Certificates.Power.LoWlo.approximation_lower hx).1
    change 0 < (1 - (errorConstant .loWlo : ℝ)) *
      analysisValue (approximationCoefficients .loWlo) x at h
    simpa only [MainRows.loWLo, lowerCoefficients, analysisValue_scale,
      Rat.cast_sub, Rat.cast_one] using h
  have hchi := Certificates.Power.LoThree.enclosure hx
  rw [authoredPower_value_eq .loThree x] at hchi
  have hchi' : (3 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loThreeHi x := by
    simpa only [MainRows.loThreeHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hchi.2
  have hv := (lower_main_row_parameters_positive hx).1.le
  have hlower : -(1 / 2 : ℝ) ≤ analysisValue Rows.loL x := by linarith only [hdom.2.1]
  have hw := scalarReference_theta_bounds (by linarith only [hp]) hrL hrU hb15 hlower hv
    hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2
  have ht := scalarTrial_parameter_bracket hrL hrU
  refine ⟨hYL, hWlo, hY'.1, hY'.2, hW.1, hW.2,
    scalarReference_ratio_bounds (by linarith only [hp]) hr0 hr15 hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2,
    scalarReference_input_lower (by linarith only [hp]) hr0 hr15 hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2 hchi',
    scalarReference_theta_lower (by linarith only [hp]) hr0 hr15 hv, ?_, ?_⟩
  · simpa only [hfml.2.2.1, hfml.2.2.2] using hw
  · apply parameter_beta_lower (show 2 ≤ analysisValue Rows.loP x by linarith only [hp]) htlo
    · simpa only [hparam.1] using ht.1
    · simpa only [hparam.1] using hE.t_lower

theorem upper_row_reference_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r) (hrU : r ≤ analysisValue Rows.upB x) :
    ReferenceEnclosures (analysisValue Rows.upP x) r (analysisValue MainRows.upV x)
      (analysisValue MainRows.upYL x) (analysisValue MainRows.upYH x)
      (analysisValue MainRows.upWLo x) (analysisValue MainRows.upWHi x)
      (analysisValue MainRows.upThreeHi x)
      (analysisValue MainRows.upWeightLo x) (analysisValue MainRows.upWeightHi x)
      (analysisValue Rows.upTL x) (analysisValue MainRows.upTLo x) := by
  have hp : 2 < analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hdom := upper_row_bracket_domain hx
  have hb15 : analysisValue Rows.upB x ≤ (3 / 20 : ℝ) := by linarith only [hdom.2.2]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.upL x)).trans hrL
  have hr15 := hrU.trans hb15
  have hparam := upper_row_parameter_bounds x
  have htlo : 0 < analysisValue Rows.upTL x := by rw [hparam.1]; linarith only [hb15]
  have hTlo : 0 < analysisValue MainRows.upTLo x := (upper_row_T_proposals_positive hx).1
  have hE := upper_row_endpoint_power_enclosures hx
  have hT := scalarTrial_T_bounds (by linarith only [hp]) hrL hrU hb15 hE.t_lower hE.t_high_upper
  have hfml := upper_row_reference_formulas x
  have hYL : 0 < analysisValue MainRows.upYL x := by rw [hfml.1]; positivity
  have hY := scalarTrial_Y_bounds (by linarith only [hp]) hrL hrU hb15 hT.1 hT.2
  have hY' : analysisValue MainRows.upYL x ≤ scalarInputBase (analysisValue Rows.upP x) r / 3 ∧
      scalarInputBase (analysisValue Rows.upP x) r / 3 ≤ analysisValue MainRows.upYH x := by
    simpa only [hfml.1, hfml.2.1, hparam.1, hparam.2] using hY
  have hW := scalarTrial_W_bounds (by linarith only [hp]) hrL hrU hb15 hT.1 hT.2
    (by simpa only [hfml.1, hparam.1] using hYL.le) hE.w_lower hE.w_high_upper
  have hWlo : 0 < analysisValue MainRows.upWLo x := by
    have h := (powerProposal_positive Data.Powers.UpWlo.data Certificates.Power.UpWlo.checks
      Certificates.Power.UpWlo.approximation_lower hx).1
    change 0 < (1 - (errorConstant .upWlo : ℝ)) *
      analysisValue (approximationCoefficients .upWlo) x at h
    simpa only [MainRows.upWLo, lowerCoefficients, analysisValue_scale,
      Rat.cast_sub, Rat.cast_one] using h
  have hchi := Certificates.Power.UpThree.enclosure hx
  rw [authoredPower_value_eq .upThree x] at hchi
  have hchi' : (3 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upThreeHi x := by
    simpa only [MainRows.upThreeHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hchi.2
  have hv := (upper_main_row_parameters_positive hx).1.le
  have hlower : -(1 / 2 : ℝ) ≤ analysisValue Rows.upL x := by linarith only [hdom.2.1]
  have hw := scalarReference_theta_bounds (by linarith only [hp]) hrL hrU hb15 hlower hv
    hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2
  have ht := scalarTrial_parameter_bracket hrL hrU
  refine ⟨hYL, hWlo, hY'.1, hY'.2, hW.1, hW.2,
    scalarReference_ratio_bounds (by linarith only [hp]) hr0 hr15 hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2,
    scalarReference_input_lower (by linarith only [hp]) hr0 hr15 hWlo.le hW.1 hW.2 hYL hY'.1 hY'.2 hchi',
    scalarReference_theta_lower (by linarith only [hp]) hr0 hr15 hv, ?_, ?_⟩
  · simpa only [hfml.2.2.1, hfml.2.2.2] using hw
  · apply parameter_beta_lower (show 2 ≤ analysisValue Rows.upP x by linarith only [hp]) htlo
    · simpa only [hparam.1] using ht.1
    · simpa only [hparam.1] using hE.t_lower

end HlawkaSchatten.AboveExponent.Uniform
