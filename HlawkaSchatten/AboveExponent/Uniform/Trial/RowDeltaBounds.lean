/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.PowerExpressions
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ActualPhiSigns
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree

/-! Both actual delta enclosures are supplied by the paid three-to-the-reciprocal-power roots. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_delta_enclosure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    analysisValue MainRows.loDeltaLo x ≤ scalarTrialDelta (analysisValue Rows.loP x) ∧
      scalarTrialDelta (analysisValue Rows.loP x) ≤ analysisValue MainRows.loDeltaHi x := by
  have h := Certificates.Power.LoThree.enclosure hx
  rw [authoredPower_value_eq .loThree x] at h
  have hl : analysisValue MainRows.loThreeLo x ≤ (3 : ℝ) ^ (1 / analysisValue Rows.loP x) := by
    simpa only [MainRows.loThreeLo, lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using h.1
  have hh : (3 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loThreeHi x := by
    simpa only [MainRows.loThreeHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using h.2
  simp only [one_div] at hl hh
  constructor <;>
    simp only [MainRows.loDeltaLo, MainRows.loDeltaHi, scalarTrialDelta,
      analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals nlinarith only [hl, hh]

theorem upper_row_delta_enclosure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    analysisValue MainRows.upDeltaLo x ≤ scalarTrialDelta (analysisValue Rows.upP x) ∧
      scalarTrialDelta (analysisValue Rows.upP x) ≤ analysisValue MainRows.upDeltaHi x := by
  have h := Certificates.Power.UpThree.enclosure hx
  rw [authoredPower_value_eq .upThree x] at h
  have hl : analysisValue MainRows.upThreeLo x ≤ (3 : ℝ) ^ (1 / analysisValue Rows.upP x) := by
    simpa only [MainRows.upThreeLo, lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using h.1
  have hh : (3 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upThreeHi x := by
    simpa only [MainRows.upThreeHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using h.2
  simp only [one_div] at hl hh
  constructor <;>
    simp only [MainRows.upDeltaLo, MainRows.upDeltaHi, scalarTrialDelta,
      analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals nlinarith only [hl, hh]

end HlawkaSchatten.AboveExponent.Uniform
