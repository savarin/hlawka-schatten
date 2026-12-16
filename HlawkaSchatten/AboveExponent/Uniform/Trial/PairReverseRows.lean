/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairResponses
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairGuardRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairEndpointFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoRevQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRevQ

/-! The original Q reverse response is positive by its actual joint numerator test. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_trial_pair_reverse_q_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    0 < largePairR (analysisValue Rows.loP x) d.root (scalarReferenceC (analysisValue Rows.loP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.loP x)) (3 / 10) := by
  have hp : 2 ≤ analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpoint := lower_row_pair_q_enclosures hx
  have hk := Certificates.Power.LoTwo.enclosure hx
  rw [authoredPower_value_eq .loTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loKappaHi x := by
    simpa only [MainRows.loKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hrev := Certificates.Main.LoRevQ.positive hx
  have hfml := lower_row_pair_q_formulas x
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  have hbound := pair_reverse_response_lower hp d.root_pos.le hr15
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    hpoint hk' d.root_upper.le
  have hraw : 0 < 1 - scalarReferenceC (analysisValue Rows.loP x) d.root *
      largePairB (analysisValue Rows.loP x) (3 / 10) ^ (analysisValue Rows.loP x - 1) -
      (2 : ℝ) ^ (1 / analysisValue Rows.loP x) * d.root *
        scalarReferenceC (analysisValue Rows.loP x) d.root *
          (3 / 10 : ℝ) ^ (analysisValue Rows.loP x - 1) := by
    apply (mul_pos_iff_of_pos_right (mul_pos (by norm_num : (0 : ℝ) < 3 / 10) hpoint.base_positive)).mp
    have hrev' := hrev.trans_le hbound
    exact hrev'
  exact div_pos hraw (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 10) _)

theorem upper_trial_pair_reverse_q_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    0 < largePairR (analysisValue Rows.upP x) d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.upP x)) (3 / 10) := by
  have hp : 2 ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpoint := upper_row_pair_q_enclosures hx
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hrev := Certificates.Main.UpRevQ.positive hx
  have hfml := upper_row_pair_q_formulas x
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  have hbound := pair_reverse_response_lower hp d.root_pos.le hr15
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    hpoint hk' d.root_upper.le
  have hraw : 0 < 1 - scalarReferenceC (analysisValue Rows.upP x) d.root *
      largePairB (analysisValue Rows.upP x) (3 / 10) ^ (analysisValue Rows.upP x - 1) -
      (2 : ℝ) ^ (1 / analysisValue Rows.upP x) * d.root *
        scalarReferenceC (analysisValue Rows.upP x) d.root *
          (3 / 10 : ℝ) ^ (analysisValue Rows.upP x - 1) := by
    apply (mul_pos_iff_of_pos_right (mul_pos (by norm_num : (0 : ℝ) < 3 / 10) hpoint.base_positive)).mp
    have hrev' := hrev.trans_le hbound
    exact hrev'
  exact div_pos hraw (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 10) _)

end HlawkaSchatten.AboveExponent.Uniform
