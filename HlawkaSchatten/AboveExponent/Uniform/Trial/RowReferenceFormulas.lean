/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameterBindings

/-! The literal Y and weight proposals retain their shared row argument. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_reference_formulas (x : ℝ) :
    analysisValue MainRows.loYL x =
        (2 + analysisValue Rows.loTL x * analysisValue MainRows.loTLo x) / 3 ∧
      analysisValue MainRows.loYH x =
        (2 + analysisValue Rows.loTH x * analysisValue MainRows.loTHi x) / 3 ∧
      analysisValue MainRows.loWeightLo x = analysisValue MainRows.loV x *
        (1 + 2 * analysisValue Rows.loL x) * analysisValue MainRows.loWLo x ∧
      analysisValue MainRows.loWeightHi x = analysisValue MainRows.loV x *
        (1 + 2 * analysisValue Rows.loB x) * analysisValue MainRows.loWHi x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.loYL, MainRows.loYH, MainRows.loWeightLo, MainRows.loWeightHi,
      MainRows.loHPlus, analysisValue_add, analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_reference_formulas (x : ℝ) :
    analysisValue MainRows.upYL x =
        (2 + analysisValue Rows.upTL x * analysisValue MainRows.upTLo x) / 3 ∧
      analysisValue MainRows.upYH x =
        (2 + analysisValue Rows.upTH x * analysisValue MainRows.upTHi x) / 3 ∧
      analysisValue MainRows.upWeightLo x = analysisValue MainRows.upV x *
        (1 + 2 * analysisValue Rows.upL x) * analysisValue MainRows.upWLo x ∧
      analysisValue MainRows.upWeightHi x = analysisValue MainRows.upV x *
        (1 + 2 * analysisValue Rows.upB x) * analysisValue MainRows.upWHi x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.upYL, MainRows.upYH, MainRows.upWeightLo, MainRows.upWeightHi,
      MainRows.upHPlus, analysisValue_add, analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
