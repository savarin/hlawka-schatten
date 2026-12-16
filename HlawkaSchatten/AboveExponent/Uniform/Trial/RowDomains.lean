/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoRPositive
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoRNegative
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoBracketMax
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRPositive
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpRNegative
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpBracketMax

/-! Actual closed-chart bracket domains, with each strict numerical test paid by its certificate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_bracket_domain {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue Rows.loB x ∧ -(1 / 500 : ℝ) < analysisValue Rows.loL x ∧
      analysisValue Rows.loB x < 8 / 125 := by
  have hb := Certificates.Main.LoRPositive.positive hx
  change 0 < analysisValue Rows.loB x at hb
  have hl := Certificates.Main.LoRNegative.positive hx
  simp only [mainCoefficients, analysisValue_add, value_singleton] at hl
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hl
  have hu := Certificates.Main.LoBracketMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hu
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hu
  exact ⟨hb, by linarith only [hl], by linarith only [hu]⟩

theorem upper_row_bracket_domain {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < analysisValue Rows.upB x ∧ 0 < analysisValue Rows.upL x ∧
      analysisValue Rows.upB x < 33 / 250 := by
  have hb := Certificates.Main.UpRPositive.positive hx
  change 0 < analysisValue Rows.upB x at hb
  have hl := Certificates.Main.UpRNegative.positive hx
  simp only [mainCoefficients, analysisValue_add, value_singleton, Rat.cast_zero, add_zero] at hl
  have hu := Certificates.Main.UpBracketMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hu
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hu
  exact ⟨hb, hl, by linarith only [hu]⟩

theorem lower_row_order_and_cap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    max 0 (analysisValue Rows.loL x) < analysisValue Rows.loB x ∧
      analysisValue Rows.loB x < 33 / 250 := by
  have h := lower_row_bracket_domain hx
  exact ⟨lower_row_bracket_order h.1, by linarith only [h.2.2]⟩

theorem upper_row_order_and_cap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    max 0 (analysisValue Rows.upL x) < analysisValue Rows.upB x ∧
      analysisValue Rows.upB x < 33 / 250 := by
  have h := upper_row_bracket_domain hx
  exact ⟨upper_row_bracket_order h.1, h.2.2⟩

end HlawkaSchatten.AboveExponent.Uniform
