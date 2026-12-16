/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings

/-! Literal coefficient-product polynomials, evaluated at the same row argument. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_coefficient_formulas (x : ℝ) :
    analysisValue MainRows.loC0 x =
        1 - 2 * analysisValue Rows.loB x * analysisValue MainRows.loRH x ∧
      analysisValue MainRows.loG x =
        analysisValue MainRows.loC0 x * (1 - analysisValue MainRows.loRH x) ∧
      analysisValue MainRows.loJ x = 1 + analysisValue MainRows.loTHi x ∧
      analysisValue MainRows.loF x = analysisValue MainRows.loC0 x *
        (analysisValue MainRows.loTLo x +
          (2 + analysisValue MainRows.loTLo x) * analysisValue MainRows.loRL x) ∧
      analysisValue MainRows.loI x = 1 + analysisValue MainRows.loTLo x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.loC0, MainRows.loG, MainRows.loJ, MainRows.loF, MainRows.loI,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_coefficient_formulas (x : ℝ) :
    analysisValue MainRows.upC0 x =
        1 - 2 * analysisValue Rows.upB x * analysisValue MainRows.upRH x ∧
      analysisValue MainRows.upG x =
        analysisValue MainRows.upC0 x * (1 - analysisValue MainRows.upRH x) ∧
      analysisValue MainRows.upJ x = 1 + analysisValue MainRows.upTHi x ∧
      analysisValue MainRows.upF x = analysisValue MainRows.upC0 x *
        (analysisValue MainRows.upTLo x +
          (2 + analysisValue MainRows.upTLo x) * analysisValue MainRows.upRL x) ∧
      analysisValue MainRows.upI x = 1 + analysisValue MainRows.upTLo x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.upC0, MainRows.upG, MainRows.upJ, MainRows.upF, MainRows.upI,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
