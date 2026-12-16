/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.EndpointCurvature

/-! Literal endpoint coordinate guards and the two full endpoint-one payment polynomials. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_row_endpoint_guard_formulas (x : ℝ) :
    analysisValue (mainCoefficients .upD) x =
        analysisValue Rows.upTL x * analysisValue MainRows.upWLo x -
          analysisValue MainRows.upD0 x * analysisValue MainRows.upThreeHi x * analysisValue MainRows.upYH x ∧
      analysisValue (mainCoefficients .upO) x = analysisValue MainRows.upWLo x -
        analysisValue MainRows.upO0 x * analysisValue MainRows.upThreeHi x * analysisValue MainRows.upYH x ∧
      analysisValue (mainCoefficients .upDmin) x = analysisValue MainRows.upD0 x - 59 / 100 ∧
      analysisValue MainRows.upO0 x = 719 / 1000 + (73 / 1000) * (analysisValue Rows.upP x - 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.upO0, MainRows.upY, analysisValue_subtract,
      analysisValue_add, analysisValue_multiply, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_endpoint_one_price_formulas (x : ℝ) :
    analysisValue (mainCoefficients .upOned) x =
      analysisValue MainRows.upG x * (3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2) *
        (((1 + analysisValue MainRows.upD0 x) / 2) - (analysisValue Rows.upP x - 3) *
          (1 - (1 + analysisValue MainRows.upD0 x) / 2)) *
        shortEndpointFactor (analysisValue Rows.upP x) (analysisValue MainRows.upV x / (19 / 50))
          (analysisValue MainRows.upD0 x) -
        analysisValue MainRows.upMD x * ((1 + analysisValue MainRows.upD0 x) / 2) *
          analysisValue MainRows.upJ x * (19 / 50) ∧
      analysisValue (mainCoefficients .upOneo) x =
      analysisValue MainRows.upG x * (3 * analysisValue MainRows.upYL x * analysisValue MainRows.upO0 x ^ 2) *
        (((1 + analysisValue MainRows.upO0 x) / 2) - (analysisValue Rows.upP x - 3) *
          (1 - (1 + analysisValue MainRows.upO0 x) / 2)) *
        shortEndpointFactor (analysisValue Rows.upP x) (analysisValue MainRows.upV x / (19 / 50))
          (analysisValue MainRows.upO0 x) -
        analysisValue MainRows.upMO x * ((1 + analysisValue MainRows.upO0 x) / 2) *
          analysisValue MainRows.upJ x * (19 / 50) := by
  constructor <;>
    simp only [mainCoefficients, MainRows.upY, Rows.upS, Rows.upBeta, shortEndpointFactor,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
