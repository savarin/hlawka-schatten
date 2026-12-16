/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions

/-! The four actual upper input zero-endpoint price tests retain p and the length factor. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_row_zero_price_formulas (x : ℝ) :
    analysisValue (mainCoefficients .upLongcd) x =
        analysisValue MainRows.upG x * analysisValue MainRows.upTLo x *
          (analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x) -
          analysisValue MainRows.upMD x * analysisValue MainRows.upJ x * analysisValue Rows.upTL x *
            analysisValue Rows.upP x ∧
      analysisValue (mainCoefficients .upLongco) x = analysisValue MainRows.upG x *
        (analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x) -
          analysisValue MainRows.upMO x * analysisValue MainRows.upJ x * analysisValue Rows.upP x ∧
      analysisValue (mainCoefficients .upShortcd) x =
        analysisValue MainRows.upG x * analysisValue MainRows.upTLo x *
          (analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x / (19 / 50)) -
          analysisValue MainRows.upMD x * (19 / 50) * analysisValue MainRows.upJ x *
            analysisValue Rows.upTL x * analysisValue Rows.upP x ∧
      analysisValue (mainCoefficients .upShortco) x = analysisValue MainRows.upG x *
        (analysisValue Rows.upP x - 1 - analysisValue MainRows.upV x / (19 / 50)) -
          analysisValue MainRows.upMO x * (19 / 50) * analysisValue MainRows.upJ x * analysisValue Rows.upP x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, Rows.upS, analysisValue_subtract, analysisValue_multiply,
      analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
