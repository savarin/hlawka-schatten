/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.MassDiscriminant
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerDiscriminantFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceMass
public import HlawkaSchatten.AboveExponent.Uniform.Trial.EndpointPowerEnclosures
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ProposalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoLongdisc
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoShortdisc

/-! Both input endpoint discriminants use the actual diagonal reference mass. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_row_input_normalized_discriminants {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r) (hrU : r ≤ analysisValue Rows.loB x) :
    uniformLowerAlpha (analysisValue Rows.loP x) (analysisValue MainRows.loV x) ^ 2 ≤
        4 * analysisValue MainRows.loLongK x *
          (curvatureHalfWeight (analysisValue Rows.loP x) (analysisValue MainRows.loV x) -
            analysisValue MainRows.loLongK x) *
          (scalarTrialParameter r * scalarReferenceU (analysisValue Rows.loP x) r) ^
            analysisValue Rows.loP x ∧
      uniformUpperAlpha (analysisValue Rows.loP x) (analysisValue MainRows.loV x / (19 / 50)) ^ 2 ≤
        4 * analysisValue MainRows.loShortK x *
          (curvatureHalfWeight (analysisValue Rows.loP x)
              (analysisValue MainRows.loV x / (19 / 50)) - analysisValue MainRows.loShortK x) *
          (scalarTrialParameter r * scalarReferenceU (analysisValue Rows.loP x) r) ^
            analysisValue Rows.loP x := by
  have hp : 1 < analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hcap := (lower_row_bracket_domain hx).2.2
  have hb15 : analysisValue Rows.loB x ≤ (3 / 20 : ℝ) := by linarith only [hcap]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.loL x)).trans hrL
  have hr15 := hrU.trans hb15
  have hparam := lower_row_parameter_bounds x
  have htlo : 0 < analysisValue Rows.loTL x := by rw [hparam.1]; linarith only [hb15]
  have hTlo : 0 < analysisValue MainRows.loTLo x := (lower_row_T_proposals_positive hx).1
  have hE := lower_row_endpoint_power_enclosures hx
  have hT := scalarTrial_T_bounds hp hrL hrU hb15 hE.t_lower hE.t_high_upper
  have ht : analysisValue Rows.loTL x ≤ scalarTrialParameter r := by
    simpa only [hparam.1] using (scalarTrial_parameter_bracket hrL hrU).1
  have hm := scalarReference_diagonal_mass_lower hp hr0 hr15 htlo.le ht hTlo.le hT.1
  have hq : 0 < analysisValue Rows.loTL x * analysisValue MainRows.loTLo x := mul_pos htlo hTlo
  have hlong := Certificates.Main.LoLongdisc.positive hx
  have hshort := Certificates.Main.LoShortdisc.positive hx
  rw [(lower_row_input_discriminant_formulas x).1] at hlong
  rw [(lower_row_input_discriminant_formulas x).2] at hshort
  constructor
  · apply normalized_discriminant_of_mass_fraction hq hm
    nlinarith only [hlong]
  · apply normalized_discriminant_of_mass_fraction hq hm
    nlinarith only [hshort]

end HlawkaSchatten.AboveExponent.Uniform
