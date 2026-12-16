/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoFplus
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoFminus
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpFplus
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpFminus

/-! Literal endpoint corrections and both paid strict bracket tests on each entire closed row. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

noncomputable def bracketPlus (b Rh Tu Wplus deltaLo : ℝ) : ℝ :=
  (1 - Wplus) * (1 - Rh) + (1 + Tu) * (deltaLo - 1 - (1 - (53 / 50 : ℝ) * b) * Rh)

noncomputable def bracketMinus (lower Rl Td Wminus deltaHi : ℝ) : ℝ :=
  (1 - Wminus) * (1 - Rl) +
    (1 + Td) * (deltaHi - 1 - (1 - (31 / 20 : ℝ) * lower) * Rl)

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_norm_corrections (x : ℝ) :
    analysisValue MainRows.loWPlus x = analysisValue MainRows.loWU x +
        (1 - 2 * analysisValue Rows.loB x) *
          (analysisValue MainRows.loTU x - analysisValue MainRows.loTLo x) / 3 ∧
      analysisValue MainRows.loWMinus x = analysisValue MainRows.loWD x -
        (1 - 2 * analysisValue Rows.loL x) *
          (analysisValue MainRows.loTHi x - analysisValue MainRows.loTD x) / 3 := by
  constructor <;>
    simp only [MainRows.loWPlus, MainRows.loWMinus, Rows.loTL, Rows.loTH,
      analysisValue_add, analysisValue_subtract, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_norm_corrections (x : ℝ) :
    analysisValue MainRows.upWPlus x = analysisValue MainRows.upWU x +
        (1 - 2 * analysisValue Rows.upB x) *
          (analysisValue MainRows.upTU x - analysisValue MainRows.upTLo x) / 3 ∧
      analysisValue MainRows.upWMinus x = analysisValue MainRows.upWD x -
        (1 - 2 * analysisValue Rows.upL x) *
          (analysisValue MainRows.upTHi x - analysisValue MainRows.upTD x) / 3 := by
  constructor <;>
    simp only [MainRows.upWPlus, MainRows.upWMinus, Rows.upTL, Rows.upTH,
      analysisValue_add, analysisValue_subtract, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem lower_row_plus_identity (x : ℝ) :
    analysisValue (mainCoefficients .loFplus) x = bracketPlus (analysisValue Rows.loB x)
      (analysisValue MainRows.loRH x) (analysisValue MainRows.loTU x)
      (analysisValue MainRows.loWPlus x) (analysisValue MainRows.loDeltaLo x) := by
  simp only [mainCoefficients, bracketPlus, analysisValue_add, analysisValue_subtract,
    analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_plus_identity (x : ℝ) :
    analysisValue (mainCoefficients .upFplus) x = bracketPlus (analysisValue Rows.upB x)
      (analysisValue MainRows.upRH x) (analysisValue MainRows.upTU x)
      (analysisValue MainRows.upWPlus x) (analysisValue MainRows.upDeltaLo x) := by
  simp only [mainCoefficients, bracketPlus, analysisValue_add, analysisValue_subtract,
    analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem lower_row_minus_identity (x : ℝ) :
    analysisValue (mainCoefficients .loFminus) x = -bracketMinus (analysisValue Rows.loL x)
      (analysisValue MainRows.loRL x) (analysisValue MainRows.loTD x)
      (analysisValue MainRows.loWMinus x) (analysisValue MainRows.loDeltaHi x) := by
  simp only [mainCoefficients, bracketMinus, analysisValue_add, analysisValue_subtract,
    analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_minus_identity (x : ℝ) :
    analysisValue (mainCoefficients .upFminus) x = -bracketMinus (analysisValue Rows.upL x)
      (analysisValue MainRows.upRL x) (analysisValue MainRows.upTD x)
      (analysisValue MainRows.upWMinus x) (analysisValue MainRows.upDeltaHi x) := by
  simp only [mainCoefficients, bracketMinus, analysisValue_add, analysisValue_subtract,
    analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem lower_row_plus_paid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < bracketPlus (analysisValue Rows.loB x) (analysisValue MainRows.loRH x)
      (analysisValue MainRows.loTU x) (analysisValue MainRows.loWPlus x)
      (analysisValue MainRows.loDeltaLo x) := by
  simpa only [lower_row_plus_identity] using Certificates.Main.LoFplus.positive hx

theorem upper_row_plus_paid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < bracketPlus (analysisValue Rows.upB x) (analysisValue MainRows.upRH x)
      (analysisValue MainRows.upTU x) (analysisValue MainRows.upWPlus x)
      (analysisValue MainRows.upDeltaLo x) := by
  simpa only [upper_row_plus_identity] using Certificates.Main.UpFplus.positive hx

theorem lower_row_minus_paid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bracketMinus (analysisValue Rows.loL x) (analysisValue MainRows.loRL x)
      (analysisValue MainRows.loTD x) (analysisValue MainRows.loWMinus x)
      (analysisValue MainRows.loDeltaHi x) < 0 := by
  have h := Certificates.Main.LoFminus.positive hx
  rw [lower_row_minus_identity] at h
  linarith only [h]

theorem upper_row_minus_paid {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bracketMinus (analysisValue Rows.upL x) (analysisValue MainRows.upRL x)
      (analysisValue MainRows.upTD x) (analysisValue MainRows.upWMinus x)
      (analysisValue MainRows.upDeltaHi x) < 0 := by
  have h := Certificates.Main.UpFminus.positive hx
  rw [upper_row_minus_identity] at h
  linarith only [h]

end HlawkaSchatten.AboveExponent.Uniform
