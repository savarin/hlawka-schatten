/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PairEndpointPayment
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairGuardRows
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairEndpointFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameterBindings
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoRevQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoLargeQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoRevV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoLargeV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRevQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLargeQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRevV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLargeV
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRevA
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLargeA

/-! The five original joint endpoint tests pay their actual same-trial large-pair coefficients. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_trial_large_pair_at_q {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    largePairK1 (analysisValue Rows.loP x) d.root (scalarReferenceC (analysisValue Rows.loP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.loP x)) (3 / 10) ≤
      4 * analysisValue MainRows.loV x / analysisValue MainRows.loZ x := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (17 / 4 : ℝ) := by rw [lower_row_exponent x]; linarith only [hx.2]
  have hbcap : analysisValue Rows.loB x ≤ (33 / 250 : ℝ) := by
    linarith only [(lower_row_bracket_domain hx).2.2]
  have hcf := lower_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hR := lower_row_small_power_bounds hx d.lower_root.le d.root_upper.le
  have hpoint := lower_row_pair_q_enclosures hx
  have hguards := lower_trial_large_pair_guards hx d
  have hT : (3 / 10 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hForward := hguards.forward (3 / 10) hT
  have hL := (powerProposal_positive Data.Powers.LoQ.data Certificates.Power.LoQ.checks
    Certificates.Power.LoQ.approximation_lower hx).1
  change 0 < (1 - (errorConstant .loQ : ℝ)) *
    analysisValue (approximationCoefficients .loQ) x at hL
  have hL0 : 0 ≤ analysisValue (lowerCoefficients .loQ) x := by
    have hL' : 0 < analysisValue (lowerCoefficients .loQ) x := by
      simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hL
    exact hL'.le
  have hk := Certificates.Power.LoTwo.enclosure hx
  rw [authoredPower_value_eq .loTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loKappaHi x := by
    simpa only [MainRows.loKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.LoQdomain.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hcap
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap
  have hcap' : analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x < 3 / 10 := by
    linarith only [hcap]
  have hfml := lower_row_pair_q_formulas x
  have hrev := Certificates.Main.LoRevQ.positive hx
  have hlarge := Certificates.Main.LoLargeQ.positive hx
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  rw [hfml.2.2.2.2, hfml.1, hfml.2.1, hfml.2.2.1] at hlarge
  have hA2 : 0 < pairEndpointA2 (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loQ) x) (analysisValue (upperCoefficients .loQ) x)
        (analysisValue (lowerCoefficients .loBQ) x) (3 / 10) := hrev
  have hPaid : analysisValue MainRows.loZ x * (pairEndpointA1 (analysisValue Rows.loP x) (analysisValue MainRows.loC0 x)
        (analysisValue Rows.loB x) (analysisValue MainRows.loRL x)
        (analysisValue (lowerCoefficients .loBQ) x) (3 / 10)) ^ 2 *
      analysisValue (lowerCoefficients .loBQ) x * (3 / 10) <
      4 * analysisValue MainRows.loV x * (pairEndpointA2 (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loQ) x) (analysisValue (upperCoefficients .loQ) x)
        (analysisValue (lowerCoefficients .loBQ) x) (3 / 10)) * (pairEndpointE (analysisValue Rows.loP x) (analysisValue MainRows.loKappaHi x)
        (analysisValue Rows.loB x) (analysisValue (lowerCoefficients .loQ) x) (3 / 10)) ^ 2 := by
    linarith only [hlarge]
  have hparams := lower_main_row_parameters_positive hx
  exact scalar_pair_endpoint_kernel hpL hpU d.root_pos d.root_upper.le hbcap hcf.1.le hcf.2.1
    hR.1 hR.2.1 hT hpoint hL0 hk' hcap' hForward hA2 hparams.1.le hparams.2.1 hPaid

theorem lower_trial_large_pair_at_v {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    largePairK1 (analysisValue Rows.loP x) d.root (scalarReferenceC (analysisValue Rows.loP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.loP x)) (17 / 25) ≤
      4 * analysisValue MainRows.loV x / analysisValue MainRows.loZ x := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (17 / 4 : ℝ) := by rw [lower_row_exponent x]; linarith only [hx.2]
  have hbcap : analysisValue Rows.loB x ≤ (33 / 250 : ℝ) := by
    linarith only [(lower_row_bracket_domain hx).2.2]
  have hcf := lower_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hR := lower_row_small_power_bounds hx d.lower_root.le d.root_upper.le
  have hpoint := lower_row_pair_v_enclosures hx
  have hguards := lower_trial_large_pair_guards hx d
  have hT : (17 / 25 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hForward := hguards.forward (17 / 25) hT
  have hL := (powerProposal_positive Data.Powers.LoV.data Certificates.Power.LoV.checks
    Certificates.Power.LoV.approximation_lower hx).1
  change 0 < (1 - (errorConstant .loV : ℝ)) *
    analysisValue (approximationCoefficients .loV) x at hL
  have hL0 : 0 ≤ analysisValue (lowerCoefficients .loV) x := by
    have hL' : 0 < analysisValue (lowerCoefficients .loV) x := by
      simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hL
    exact hL'.le
  have hk := Certificates.Power.LoTwo.enclosure hx
  rw [authoredPower_value_eq .loTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loKappaHi x := by
    simpa only [MainRows.loKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.LoQdomain.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hcap
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap
  have hcap' : analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x < 3 / 10 := by
    linarith only [hcap]
  have hfml := lower_row_pair_v_formulas x
  have hrev := Certificates.Main.LoRevV.positive hx
  have hlarge := Certificates.Main.LoLargeV.positive hx
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  rw [hfml.2.2.2.2, hfml.1, hfml.2.1, hfml.2.2.1] at hlarge
  have hA2 : 0 < pairEndpointA2 (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loV) x) (analysisValue (upperCoefficients .loV) x)
        (analysisValue (lowerCoefficients .loBV) x) (17 / 25) := hrev
  have hPaid : analysisValue MainRows.loZ x * (pairEndpointA1 (analysisValue Rows.loP x) (analysisValue MainRows.loC0 x)
        (analysisValue Rows.loB x) (analysisValue MainRows.loRL x)
        (analysisValue (lowerCoefficients .loBV) x) (17 / 25)) ^ 2 *
      analysisValue (lowerCoefficients .loBV) x * (17 / 25) <
      4 * analysisValue MainRows.loV x * (pairEndpointA2 (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loV) x) (analysisValue (upperCoefficients .loV) x)
        (analysisValue (lowerCoefficients .loBV) x) (17 / 25)) * (pairEndpointE (analysisValue Rows.loP x) (analysisValue MainRows.loKappaHi x)
        (analysisValue Rows.loB x) (analysisValue (lowerCoefficients .loV) x) (17 / 25)) ^ 2 := by
    linarith only [hlarge]
  have hparams := lower_main_row_parameters_positive hx
  exact scalar_pair_endpoint_kernel hpL hpU d.root_pos d.root_upper.le hbcap hcf.1.le hcf.2.1
    hR.1 hR.2.1 hT hpoint hL0 hk' hcap' hForward hA2 hparams.1.le hparams.2.1 hPaid

theorem upper_trial_large_pair_at_q {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    largePairK1 (analysisValue Rows.upP x) d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.upP x)) (3 / 10) ≤
      4 * analysisValue MainRows.upV x / analysisValue MainRows.upZ x := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hbcap : analysisValue Rows.upB x ≤ (33 / 250 : ℝ) := by
    linarith only [(upper_row_bracket_domain hx).2.2]
  have hcf := upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hR := upper_row_small_power_bounds hx d.lower_root.le d.root_upper.le
  have hpoint := upper_row_pair_q_enclosures hx
  have hguards := upper_trial_large_pair_guards hx d
  have hT : (3 / 10 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hForward := hguards.forward (3 / 10) hT
  have hL := (powerProposal_positive Data.Powers.UpQ.data Certificates.Power.UpQ.checks
    Certificates.Power.UpQ.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upQ : ℝ)) *
    analysisValue (approximationCoefficients .upQ) x at hL
  have hL0 : 0 ≤ analysisValue (lowerCoefficients .upQ) x := by
    have hL' : 0 < analysisValue (lowerCoefficients .upQ) x := by
      simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hL
    exact hL'.le
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.UpQdomain.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hcap
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap
  have hcap' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x < 3 / 10 := by
    linarith only [hcap]
  have hfml := upper_row_pair_q_formulas x
  have hrev := Certificates.Main.UpRevQ.positive hx
  have hlarge := Certificates.Main.UpLargeQ.positive hx
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  rw [hfml.2.2.2.2, hfml.1, hfml.2.1, hfml.2.2.1] at hlarge
  have hA2 : 0 < pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upQ) x) (analysisValue (upperCoefficients .upQ) x)
        (analysisValue (lowerCoefficients .upBQ) x) (3 / 10) := hrev
  have hPaid : analysisValue MainRows.upZ x * (pairEndpointA1 (analysisValue Rows.upP x) (analysisValue MainRows.upC0 x)
        (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBQ) x) (3 / 10)) ^ 2 *
      analysisValue (lowerCoefficients .upBQ) x * (3 / 10) <
      4 * analysisValue MainRows.upV x * (pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upQ) x) (analysisValue (upperCoefficients .upQ) x)
        (analysisValue (lowerCoefficients .upBQ) x) (3 / 10)) * (pairEndpointE (analysisValue Rows.upP x) (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upQ) x) (3 / 10)) ^ 2 := by
    linarith only [hlarge]
  have hparams := upper_main_row_parameters_positive hx
  exact scalar_pair_endpoint_kernel hpL hpU d.root_pos d.root_upper.le hbcap hcf.1.le hcf.2.1
    hR.1 hR.2.1 hT hpoint hL0 hk' hcap' hForward hA2 hparams.1.le hparams.2.1 hPaid

theorem upper_trial_large_pair_at_v {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    largePairK1 (analysisValue Rows.upP x) d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.upP x)) (17 / 25) ≤
      4 * analysisValue MainRows.upV x / analysisValue MainRows.upZ x := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hbcap : analysisValue Rows.upB x ≤ (33 / 250 : ℝ) := by
    linarith only [(upper_row_bracket_domain hx).2.2]
  have hcf := upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hR := upper_row_small_power_bounds hx d.lower_root.le d.root_upper.le
  have hpoint := upper_row_pair_v_enclosures hx
  have hguards := upper_trial_large_pair_guards hx d
  have hT : (17 / 25 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hForward := hguards.forward (17 / 25) hT
  have hL := (powerProposal_positive Data.Powers.UpV.data Certificates.Power.UpV.checks
    Certificates.Power.UpV.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upV : ℝ)) *
    analysisValue (approximationCoefficients .upV) x at hL
  have hL0 : 0 ≤ analysisValue (lowerCoefficients .upV) x := by
    have hL' : 0 < analysisValue (lowerCoefficients .upV) x := by
      simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hL
    exact hL'.le
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.UpQdomain.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hcap
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap
  have hcap' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x < 3 / 10 := by
    linarith only [hcap]
  have hfml := upper_row_pair_v_formulas x
  have hrev := Certificates.Main.UpRevV.positive hx
  have hlarge := Certificates.Main.UpLargeV.positive hx
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  rw [hfml.2.2.2.2, hfml.1, hfml.2.1, hfml.2.2.1] at hlarge
  have hA2 : 0 < pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upV) x) (analysisValue (upperCoefficients .upV) x)
        (analysisValue (lowerCoefficients .upBV) x) (17 / 25) := hrev
  have hPaid : analysisValue MainRows.upZ x * (pairEndpointA1 (analysisValue Rows.upP x) (analysisValue MainRows.upC0 x)
        (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBV) x) (17 / 25)) ^ 2 *
      analysisValue (lowerCoefficients .upBV) x * (17 / 25) <
      4 * analysisValue MainRows.upV x * (pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upV) x) (analysisValue (upperCoefficients .upV) x)
        (analysisValue (lowerCoefficients .upBV) x) (17 / 25)) * (pairEndpointE (analysisValue Rows.upP x) (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upV) x) (17 / 25)) ^ 2 := by
    linarith only [hlarge]
  have hparams := upper_main_row_parameters_positive hx
  exact scalar_pair_endpoint_kernel hpL hpU d.root_pos d.root_upper.le hbcap hcf.1.le hcf.2.1
    hR.1 hR.2.1 hT hpoint hL0 hk' hcap' hForward hA2 hparams.1.le hparams.2.1 hPaid

theorem upper_trial_large_pair_at_a {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxA : (8 / 25 : ℝ) ≤ x)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    largePairK1 (analysisValue Rows.upP x) d.root (scalarReferenceC (analysisValue Rows.upP x) d.root)
      ((2 : ℝ) ^ (1 / analysisValue Rows.upP x)) (7 / 10) ≤
      4 * analysisValue MainRows.upV x / analysisValue MainRows.upZ x := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hbcap : analysisValue Rows.upB x ≤ (33 / 250 : ℝ) := by
    linarith only [(upper_row_bracket_domain hx).2.2]
  have hcf := upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hR := upper_row_small_power_bounds hx d.lower_root.le d.root_upper.le
  have hpoint := upper_row_pair_a_enclosures hx
  have hguards := upper_trial_large_pair_guards hx d
  have hT : (7 / 10 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hForward := hguards.forward (7 / 10) hT
  have hL := (powerProposal_positive Data.Powers.UpA.data Certificates.Power.UpA.checks
    Certificates.Power.UpA.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upA : ℝ)) *
    analysisValue (approximationCoefficients .upA) x at hL
  have hL0 : 0 ≤ analysisValue (lowerCoefficients .upA) x := by
    have hL' : 0 < analysisValue (lowerCoefficients .upA) x := by
      simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hL
    exact hL'.le
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.UpQdomain.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hcap
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap
  have hcap' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x < 3 / 10 := by
    linarith only [hcap]
  have hfml := upper_row_pair_a_formulas x
  have hrev := Certificates.Main.UpRevA.positive hx
  have hlarge := Certificates.Main.UpLargeA.positive ⟨hxA, hx.2⟩
  rw [hfml.2.2.2.1, hfml.2.1] at hrev
  rw [hfml.2.2.2.2, hfml.1, hfml.2.1, hfml.2.2.1] at hlarge
  have hA2 : 0 < pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upA) x) (analysisValue (upperCoefficients .upA) x)
        (analysisValue (lowerCoefficients .upBA) x) (7 / 10) := hrev
  have hPaid : analysisValue MainRows.upZ x * (pairEndpointA1 (analysisValue Rows.upP x) (analysisValue MainRows.upC0 x)
        (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBA) x) (7 / 10)) ^ 2 *
      analysisValue (lowerCoefficients .upBA) x * (7 / 10) <
      4 * analysisValue MainRows.upV x * (pairEndpointA2 (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upA) x) (analysisValue (upperCoefficients .upA) x)
        (analysisValue (lowerCoefficients .upBA) x) (7 / 10)) * (pairEndpointE (analysisValue Rows.upP x) (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upA) x) (7 / 10)) ^ 2 := by
    linarith only [hlarge]
  have hparams := upper_main_row_parameters_positive hx
  exact scalar_pair_endpoint_kernel hpL hpU d.root_pos d.root_upper.le hbcap hcf.1.le hcf.2.1
    hR.1 hR.2.1 hT hpoint hL0 hk' hcap' hForward hA2 hparams.1.le hparams.2.1 hPaid

end HlawkaSchatten.AboveExponent.Uniform
