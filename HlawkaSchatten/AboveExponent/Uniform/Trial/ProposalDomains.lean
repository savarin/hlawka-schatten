/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.ProposalPositivity
public import HlawkaSchatten.AboveExponent.Uniform.Data.PowerDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThi
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThi

/-! The four actual lower T proposals are positive with only the closed chart as a public premise. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_row_T_proposals_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue (lowerCoefficients .loTlo) x ∧
      0 < analysisValue (lowerCoefficients .loThi) x := by
  have hl := (powerProposal_positive Data.Powers.LoTlo.data Certificates.Power.LoTlo.checks
    Certificates.Power.LoTlo.approximation_lower hx).1
  have hh := (powerProposal_positive Data.Powers.LoThi.data Certificates.Power.LoThi.checks
    Certificates.Power.LoThi.approximation_lower hx).1
  change 0 < (1 - (errorConstant .loTlo : ℝ)) *
    analysisValue (approximationCoefficients .loTlo) x at hl
  change 0 < (1 - (errorConstant .loThi : ℝ)) *
    analysisValue (approximationCoefficients .loThi) x at hh
  constructor
  · simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hl
  · simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hh

theorem upper_row_T_proposals_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue (lowerCoefficients .upTlo) x ∧
      0 < analysisValue (lowerCoefficients .upThi) x := by
  have hl := (powerProposal_positive Data.Powers.UpTlo.data Certificates.Power.UpTlo.checks
    Certificates.Power.UpTlo.approximation_lower hx).1
  have hh := (powerProposal_positive Data.Powers.UpThi.data Certificates.Power.UpThi.checks
    Certificates.Power.UpThi.approximation_lower hx).1
  change 0 < (1 - (errorConstant .upTlo : ℝ)) *
    analysisValue (approximationCoefficients .upTlo) x at hl
  change 0 < (1 - (errorConstant .upThi : ℝ)) *
    analysisValue (approximationCoefficients .upThi) x at hh
  constructor
  · simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hl
  · simpa only [lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one] using hh

end HlawkaSchatten.AboveExponent.Uniform
