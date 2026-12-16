/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings

/-! Literal same-row allocation parameters and their positivity on both closed affine charts. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem lower_row_parameters (x : ℝ) :
    analysisValue Rows.loV x = 33 / 125 ∧
      analysisValue Rows.loZ x = 129 / 25 ∧
      analysisValue Rows.loMD x = 293 / 1000 ∧
      analysisValue Rows.loMO x = 147 / 500 +
        (67 / 500 : ℝ) * (analysisValue Rows.loP x - 271 / 100) ∧
      analysisValue Rows.loMW x = 29 / 100 := by
  norm_num [Rows.loV, Rows.loZ, Rows.loMD, Rows.loMO, Rows.loMW,
    analysisValue_add, analysisValue_scale, analysisValue_subtract, analysisValue]

theorem upper_row_parameters (x : ℝ) :
    analysisValue Rows.upV x = 11 / 40 - (39 / 1000 : ℝ) * (analysisValue Rows.upP x - 3) ∧
      analysisValue Rows.upZ x = 11 / 2 + (analysisValue Rows.upP x - 3) ∧
      analysisValue Rows.upMD x = 237 / 1000 ∧
      analysisValue Rows.upMO x = 159 / 500 +
        (23 / 200 : ℝ) * (analysisValue Rows.upP x - 3) ∧
      analysisValue Rows.upMW x = 251 / 1000 -
        (23 / 500 : ℝ) * (analysisValue Rows.upP x - 3) := by
  norm_num [Rows.upV, Rows.upZ, Rows.upMD, Rows.upMO, Rows.upMW,
    analysisValue_add, analysisValue_scale, analysisValue_subtract, analysisValue]

theorem lower_row_parameters_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue Rows.loV x ∧ 0 < analysisValue Rows.loZ x ∧
      0 < analysisValue Rows.loMD x ∧ 0 < analysisValue Rows.loMO x ∧
      0 < analysisValue Rows.loMW x := by
  rcases lower_row_parameters x with ⟨hv, hz, hd, ho, hw⟩
  rw [hv, hz, hd, ho, hw]
  have hp := lower_row_exponent x
  have hpl : (5419 / 2000 : ℝ) ≤ analysisValue Rows.loP x := by
    rw [hp]
    linarith only [hx.1]
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · linarith only [hpl]
  · norm_num

theorem upper_row_parameters_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue Rows.upV x ∧ 0 < analysisValue Rows.upZ x ∧
      0 < analysisValue Rows.upMD x ∧ 0 < analysisValue Rows.upMO x ∧
      0 < analysisValue Rows.upMW x := by
  rcases upper_row_parameters x with ⟨hv, hz, hd, ho, hw⟩
  rw [hv, hz, hd, ho, hw]
  have hp := upper_row_exponent x
  have hpl : (3 : ℝ) ≤ analysisValue Rows.upP x := by
    rw [hp]
    linarith only [hx.1]
  have hpu : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by
    rw [hp]
    linarith only [hx.2]
  constructor
  · linarith only [hpu]
  constructor
  · linarith only [hpl]
  constructor
  · norm_num
  constructor
  · linarith only [hpl]
  · linarith only [hpu]

end HlawkaSchatten.AboveExponent.Uniform
