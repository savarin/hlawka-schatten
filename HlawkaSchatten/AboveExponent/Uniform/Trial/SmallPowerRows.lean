/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarValues
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LowPowerLower
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LowPowerUpper
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoPowerMax

/-! The lower row pays the actual small-power bounds, including a nonpositive authored lower endpoint. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_small_power_formulas (x : ℝ) :
    analysisValue MainRows.loRB x =
        lowPowerBetaUpper (analysisValue Rows.loP x) (analysisValue Rows.loB x) ∧
      analysisValue MainRows.loRH x = analysisValue Rows.loB x *
        lowPowerBetaUpper (analysisValue Rows.loP x) (analysisValue Rows.loB x) ∧
      analysisValue MainRows.loRL x = analysisValue Rows.loL x ^ 2 *
        (1 + (27 / 10 : ℝ) * (3 - analysisValue Rows.loP x)) - 1 / 100000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [MainRows.loRB, MainRows.loRH, MainRows.loRL, MainRows.loLowChordWeight,
    lowPowerBetaUpper, analysisValue_add, analysisValue_subtract, analysisValue_scale,
    analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals exact Or.inl True.intro

theorem lower_row_small_power_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r) (hrU : r ≤ analysisValue Rows.loB x) :
    analysisValue MainRows.loRL x ≤ scalarTrialR (analysisValue Rows.loP x) r ∧
      scalarTrialR (analysisValue Rows.loP x) r ≤ analysisValue MainRows.loRH x ∧
      scalarTrialR (analysisValue Rows.loP x) r < 3 / 500 ∧
      r ^ (analysisValue Rows.loP x - 2) ≤ analysisValue MainRows.loRB x := by
  have hdom := lower_row_bracket_domain hx
  have hwidth := lower_row_width x
  have hp := lower_row_exponent x
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by
    rw [hp]
    linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (3 : ℝ) := by
    rw [hp]
    linarith only [hx.2]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.loL x)).trans hrL
  have hlU : analysisValue Rows.loL x ≤ (8 / 125 : ℝ) := by
    linarith only [hwidth, hdom.2.2]
  have hl := low_power_lower hpL hpU hdom.2.1.le hlU hrL
  have hu := low_power_upper hpL hpU hr0 hrU hdom.1
  have hb := low_power_beta_upper hpL hpU hr0 hrU hdom.1
  rcases lower_row_small_power_formulas x with ⟨hRB, hRH, hRL⟩
  have hRLo : analysisValue MainRows.loRL x ≤ scalarTrialR (analysisValue Rows.loP x) r := by
    rw [hRL]
    exact hl
  have hRHi : scalarTrialR (analysisValue Rows.loP x) r ≤ analysisValue MainRows.loRH x := by
    rw [hRH]
    exact hu
  have hmax := Certificates.Main.LoPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hmax
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hmax
  exact ⟨hRLo, hRHi, by linarith only [hRHi, hmax], by simpa only [hRB] using hb⟩

end HlawkaSchatten.AboveExponent.Uniform
