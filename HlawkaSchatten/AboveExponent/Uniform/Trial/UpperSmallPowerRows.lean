/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PowerExpressions
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRhi
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRBeta
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpPowerMax

/-! Actual upper-row small powers from three paid power roots and the strict maximum test. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_row_small_power_bounds {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r) (hrU : r ≤ analysisValue Rows.upB x) :
    analysisValue MainRows.upRL x ≤ scalarTrialR (analysisValue Rows.upP x) r ∧
      scalarTrialR (analysisValue Rows.upP x) r ≤ analysisValue MainRows.upRH x ∧
      scalarTrialR (analysisValue Rows.upP x) r < 3 / 500 ∧
      r ^ (analysisValue Rows.upP x - 2) ≤ analysisValue MainRows.upRB x := by
  have hdom := upper_row_bracket_domain hx
  have hp : (3 : ℝ) ≤ analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hr0 : 0 ≤ r := (le_max_left 0 (analysisValue Rows.upL x)).trans hrL
  have hlr : analysisValue Rows.upL x ≤ r := (le_max_right 0 (analysisValue Rows.upL x)).trans hrL
  have hL := Certificates.Power.UpRlo.enclosure hx
  rw [authoredPower_value_eq .upRlo x] at hL
  have hL' : analysisValue MainRows.upRL x ≤
      analysisValue Rows.upL x ^ (analysisValue Rows.upP x - 1) := by
    simpa only [MainRows.upRL, lowerCoefficients, analysisValue_scale, Rat.cast_sub, Rat.cast_one,
      authoredPowerBase, authoredPowerExponent] using hL.1
  have hH := Certificates.Power.UpRhi.enclosure hx
  rw [authoredPower_value_eq .upRhi x] at hH
  have hH' : analysisValue Rows.upB x ^ (analysisValue Rows.upP x - 1) ≤
      analysisValue MainRows.upRH x := by
    simpa only [MainRows.upRH, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hH.2
  have hB := Certificates.Power.UpRBeta.enclosure hx
  rw [authoredPower_value_eq .upRBeta x] at hB
  have hB' : analysisValue Rows.upB x ^ (analysisValue Rows.upP x - 2) ≤
      analysisValue MainRows.upRB x := by
    simpa only [MainRows.upRB, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hB.2
  have hRLo : analysisValue MainRows.upRL x ≤ scalarTrialR (analysisValue Rows.upP x) r :=
    hL'.trans (Real.rpow_le_rpow hdom.2.1.le hlr (by linarith only [hp]))
  have hRHi : scalarTrialR (analysisValue Rows.upP x) r ≤ analysisValue MainRows.upRH x :=
    (Real.rpow_le_rpow hr0 hrU (by linarith only [hp])).trans hH'
  have hmax := Certificates.Main.UpPowerMax.positive hx
  simp only [mainCoefficients, analysisValue_subtract, value_singleton] at hmax
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hmax
  have hBeta := (Real.rpow_le_rpow hr0 hrU (show 0 ≤ analysisValue Rows.upP x - 2 by
    linarith only [hp])).trans hB'
  exact ⟨hRLo, hRHi, by linarith only [hRHi, hmax], hBeta⟩

end HlawkaSchatten.AboveExponent.Uniform
