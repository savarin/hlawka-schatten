/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings

/-! Exact exponent coordinates for the two closed rows.
The overlap at three is retained, and no trial root is selected here. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

noncomputable def lowerExponentCoordinate (p : ℝ) : ℝ :=
  (p - 5419 / 2000) / (581 / 2000)

noncomputable def upperExponentCoordinate (p : ℝ) : ℝ := (p - 3) / (5 / 4)

theorem lower_exponent_coordinate {p : ℝ} (hp : p ∈ Icc (5419 / 2000 : ℝ) 3) :
    lowerExponentCoordinate p ∈ Icc (0 : ℝ) 1 ∧
      analysisValue Rows.loP (lowerExponentCoordinate p) = p := by
  have hd : (0 : ℝ) < 581 / 2000 := by norm_num
  constructor
  · change (p - 5419 / 2000) / (581 / 2000) ∈ Icc (0 : ℝ) 1
    constructor
    · exact div_nonneg (sub_nonneg.mpr hp.1) hd.le
    · apply (div_le_iff₀ hd).mpr
      linarith only [hp.2]
  · rw [lower_row_exponent]
    dsimp only [lowerExponentCoordinate]
    ring

theorem upper_exponent_coordinate {p : ℝ} (hp : p ∈ Icc (3 : ℝ) (17 / 4)) :
    upperExponentCoordinate p ∈ Icc (0 : ℝ) 1 ∧
      analysisValue Rows.upP (upperExponentCoordinate p) = p := by
  have hd : (0 : ℝ) < 5 / 4 := by norm_num
  constructor
  · change (p - 3) / (5 / 4) ∈ Icc (0 : ℝ) 1
    constructor
    · exact div_nonneg (sub_nonneg.mpr hp.1) hd.le
    · apply (div_le_iff₀ hd).mpr
      linarith only [hp.2]
  · rw [upper_row_exponent]
    dsimp only [upperExponentCoordinate]
    ring

end HlawkaSchatten.AboveExponent.Uniform
