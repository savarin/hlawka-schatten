/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Data.PowerDefinitions

/-! Literal authored row bindings; the polynomial argument is the same in every field. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem constant_value (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_exponent (x : ℝ) :
    analysisValue Rows.loP x = 5419 / 2000 + (581 / 2000 : ℝ) * x := by
  simp [Rows.loP, analysisValue]
  ring

theorem upper_row_exponent (x : ℝ) :
    analysisValue Rows.upP x = 3 + (5 / 4 : ℝ) * x := by
  simp [Rows.upP, analysisValue]
  ring

theorem lower_row_width (x : ℝ) :
    analysisValue Rows.loB x - analysisValue Rows.loL x = 27 / 10000 := by
  simp only [Rows.loB, Rows.loL, analysisValue_add, analysisValue_subtract, constant_value]
  all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  all_goals ring

theorem upper_row_width (x : ℝ) :
    analysisValue Rows.upB x - analysisValue Rows.upL x = 9 / 10000 := by
  simp only [Rows.upB, Rows.upL, analysisValue_add, analysisValue_subtract, constant_value]
  all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  all_goals ring

theorem lower_row_bracket_order {x : ℝ} (hpos : 0 < analysisValue Rows.loB x) :
    max 0 (analysisValue Rows.loL x) < analysisValue Rows.loB x := by
  apply max_lt_iff.mpr
  exact ⟨hpos, by linarith only [lower_row_width x]⟩

theorem upper_row_bracket_order {x : ℝ} (hpos : 0 < analysisValue Rows.upB x) :
    max 0 (analysisValue Rows.upL x) < analysisValue Rows.upB x := by
  apply max_lt_iff.mpr
  exact ⟨hpos, by linarith only [upper_row_width x]⟩

theorem lower_row_parameter_bounds (x : ℝ) :
    analysisValue Rows.loTL x = 1 - 2 * analysisValue Rows.loB x ∧
      analysisValue Rows.loTH x = 1 - 2 * analysisValue Rows.loL x := by
  constructor
  · rw [Rows.loTL, analysisValue_subtract, analysisValue_scale, constant_value]
    norm_num
  · rw [Rows.loTH, analysisValue_subtract, analysisValue_scale, constant_value]
    norm_num

theorem upper_row_parameter_bounds (x : ℝ) :
    analysisValue Rows.upTL x = 1 - 2 * analysisValue Rows.upB x ∧
      analysisValue Rows.upTH x = 1 - 2 * analysisValue Rows.upL x := by
  constructor
  · rw [Rows.upTL, analysisValue_subtract, analysisValue_scale, constant_value]
    norm_num
  · rw [Rows.upTH, analysisValue_subtract, analysisValue_scale, constant_value]
    norm_num

end HlawkaSchatten.AboveExponent.Uniform
