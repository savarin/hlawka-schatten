/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.NormalizedDiscriminant
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions

/-! The two input discriminants keep the actual normalized analytic alpha. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_input_discriminant_formulas (x : ℝ) :
    analysisValue (mainCoefficients .loLongdisc) x =
        4 * analysisValue MainRows.loLongK x *
          (curvatureHalfWeight (analysisValue Rows.loP x) (analysisValue MainRows.loV x) -
            analysisValue MainRows.loLongK x) *
          (analysisValue Rows.loTL x * analysisValue MainRows.loTLo x) -
          uniformLowerAlpha (analysisValue Rows.loP x) (analysisValue MainRows.loV x) ^ 2 *
            (2 + analysisValue Rows.loTL x * analysisValue MainRows.loTLo x) ∧
      analysisValue (mainCoefficients .loShortdisc) x =
        4 * analysisValue MainRows.loShortK x *
          (curvatureHalfWeight (analysisValue Rows.loP x)
              (analysisValue MainRows.loV x / (19 / 50)) - analysisValue MainRows.loShortK x) *
          (analysisValue Rows.loTL x * analysisValue MainRows.loTLo x) -
          uniformUpperAlpha (analysisValue Rows.loP x) (analysisValue MainRows.loV x / (19 / 50)) ^ 2 *
            (2 + analysisValue Rows.loTL x * analysisValue MainRows.loTLo x) := by
  constructor <;>
    simp only [mainCoefficients, Rows.loS, Rows.loBeta, uniformLowerAlpha, uniformUpperAlpha,
      curvatureHalfWeight, analysisValue_add, analysisValue_subtract, analysisValue_multiply,
      analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
