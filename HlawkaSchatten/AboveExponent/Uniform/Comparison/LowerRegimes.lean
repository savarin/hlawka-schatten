/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowCoefficientFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings

/-! Strict k and the two different lower-row projected-curvature regimes. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_input_regimes {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    2 < analysisValue Rows.loP x ∧ analysisValue Rows.loP x ≤ 3 ∧
      0 < analysisValue MainRows.loLongK x ∧ 0 < analysisValue MainRows.loShortK x ∧
      analysisValue MainRows.loV x ∈ Icc (1 / 4 : ℝ) (1 / 3) ∧
      analysisValue MainRows.loV x / (19 / 50) ∈ Ico (1 / 2 : ℝ) 1 := by
  have hp := lower_row_exponent x
  have hpL : (5419 / 2000 : ℝ) ≤ analysisValue Rows.loP x := by rw [hp]; linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (3 : ℝ) := by rw [hp]; linarith only [hx.2]
  have hk : 0 < analysisValue MainRows.loLongK x := by
    simp only [MainRows.loLongK, analysisValue_add, analysisValue_subtract, analysisValue_multiply,
      value_singleton]
    norm_num
    nlinarith only [hpL]
  refine ⟨by linarith only [hpL], hpU, hk, ?_, ?_, ?_⟩
  · norm_num [MainRows.loShortK, analysisValue]
  · norm_num [MainRows.loV, analysisValue]
  · norm_num [MainRows.loV, analysisValue]

end HlawkaSchatten.AboveExponent.Uniform
