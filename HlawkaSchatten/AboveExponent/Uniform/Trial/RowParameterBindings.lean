/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameters
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions

/-! The scalar row and certificate row use the same allocation parameters. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_parameter_bindings (x : ℝ) :
    analysisValue MainRows.loV x = analysisValue Rows.loV x ∧
      analysisValue MainRows.loZ x = analysisValue Rows.loZ x ∧
      analysisValue MainRows.loMD x = analysisValue Rows.loMD x ∧
      analysisValue MainRows.loMO x = analysisValue Rows.loMO x ∧
      analysisValue MainRows.loMW x = analysisValue Rows.loMW x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.loV, MainRows.loZ, MainRows.loMD, MainRows.loMO, MainRows.loMW,
      Rows.loV, Rows.loZ, Rows.loMD, Rows.loMO, Rows.loMW,
      analysisValue_add, analysisValue_subtract, analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring

theorem lower_main_row_parameters_positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue MainRows.loV x ∧ 0 < analysisValue MainRows.loZ x ∧
      0 < analysisValue MainRows.loMD x ∧ 0 < analysisValue MainRows.loMO x ∧
      0 < analysisValue MainRows.loMW x := by
  rcases lower_row_parameter_bindings x with ⟨hv, hz, hd, ho, hw⟩
  simpa only [hv, hz, hd, ho, hw] using lower_row_parameters_positive hx

theorem upper_row_parameter_bindings (x : ℝ) :
    analysisValue MainRows.upV x = analysisValue Rows.upV x ∧
      analysisValue MainRows.upZ x = analysisValue Rows.upZ x ∧
      analysisValue MainRows.upMD x = analysisValue Rows.upMD x ∧
      analysisValue MainRows.upMO x = analysisValue Rows.upMO x ∧
      analysisValue MainRows.upMW x = analysisValue Rows.upMW x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [MainRows.upV, MainRows.upZ, MainRows.upMD, MainRows.upMO, MainRows.upMW,
      Rows.upV, Rows.upZ, Rows.upMD, Rows.upMO, Rows.upMW, MainRows.upY,
      analysisValue_add, analysisValue_subtract, analysisValue_scale, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring

theorem upper_main_row_parameters_positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue MainRows.upV x ∧ 0 < analysisValue MainRows.upZ x ∧
      0 < analysisValue MainRows.upMD x ∧ 0 < analysisValue MainRows.upMO x ∧
      0 < analysisValue MainRows.upMW x := by
  rcases upper_row_parameter_bindings x with ⟨hv, hz, hd, ho, hw⟩
  simpa only [hv, hz, hd, ho, hw] using upper_row_parameters_positive hx

end HlawkaSchatten.AboveExponent.Uniform
