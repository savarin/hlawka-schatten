/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameterBindings

/-! The three cleared allocation tests are interpreted over the reals. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_allocation_formulas (x : ℝ) :
    analysisValue MainRows.loHPlus x = 1 + 2 * analysisValue Rows.loB x ∧
      analysisValue MainRows.loReserve x =
        2 * analysisValue MainRows.loMO x * analysisValue MainRows.loZ x -
          analysisValue MainRows.loHPlus x ^ 2 ∧
      analysisValue (mainCoefficients .loAllocation1) x =
        2 * analysisValue MainRows.loMD x * analysisValue MainRows.loMO x *
          analysisValue MainRows.loZ x - 2 * analysisValue MainRows.loMO x -
          analysisValue MainRows.loMD x * analysisValue Rows.loTH x ^ 2 ∧
      analysisValue (mainCoefficients .loAllocation2) x =
        (4 * analysisValue MainRows.loZ x * analysisValue MainRows.loMW x - 3) *
          analysisValue MainRows.loReserve x -
          4 * analysisValue MainRows.loZ x * analysisValue MainRows.loMW x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.loHPlus, MainRows.loReserve,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_allocation_formulas (x : ℝ) :
    analysisValue MainRows.upHPlus x = 1 + 2 * analysisValue Rows.upB x ∧
      analysisValue MainRows.upReserve x =
        2 * analysisValue MainRows.upMO x * analysisValue MainRows.upZ x -
          analysisValue MainRows.upHPlus x ^ 2 ∧
      analysisValue (mainCoefficients .upAllocation1) x =
        2 * analysisValue MainRows.upMD x * analysisValue MainRows.upMO x *
          analysisValue MainRows.upZ x - 2 * analysisValue MainRows.upMO x -
          analysisValue MainRows.upMD x * analysisValue Rows.upTH x ^ 2 ∧
      analysisValue (mainCoefficients .upAllocation2) x =
        (4 * analysisValue MainRows.upZ x * analysisValue MainRows.upMW x - 3) *
          analysisValue MainRows.upReserve x -
          4 * analysisValue MainRows.upZ x * analysisValue MainRows.upMW x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.upHPlus, MainRows.upReserve,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
