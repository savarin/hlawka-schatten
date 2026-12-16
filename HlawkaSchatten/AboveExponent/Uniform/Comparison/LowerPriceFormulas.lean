/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions

/-! All four input endpoint prices use their original cleared polynomial. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_price_formulas (x : ℝ) :
    analysisValue (mainCoefficients .loLongcd) x =
        analysisValue MainRows.loG x * analysisValue MainRows.loTLo x * analysisValue MainRows.loLongK x -
          analysisValue MainRows.loMD x * analysisValue MainRows.loJ x * analysisValue Rows.loTL x ∧
      analysisValue (mainCoefficients .loLongco) x =
        analysisValue MainRows.loG x * analysisValue MainRows.loLongK x -
          analysisValue MainRows.loMO x * analysisValue MainRows.loJ x ∧
      analysisValue (mainCoefficients .loShortcd) x =
        analysisValue MainRows.loG x * analysisValue MainRows.loTLo x * analysisValue MainRows.loShortK x -
          analysisValue MainRows.loMD x * (19 / 50) * analysisValue MainRows.loJ x *
            analysisValue Rows.loTL x ∧
      analysisValue (mainCoefficients .loShortco) x =
        analysisValue MainRows.loG x * analysisValue MainRows.loShortK x -
          analysisValue MainRows.loMO x * (19 / 50) * analysisValue MainRows.loJ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
