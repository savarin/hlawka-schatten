/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairEndpointExpressions
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions

/-! All five literal endpoint numerators and their original joint budgets, with no product expansion. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_pair_q_formulas (x : ℝ) :
    analysisValue MainRows.loPairQA1 x = pairEndpointA1 (analysisValue Rows.loP x)
        (analysisValue MainRows.loC0 x) (analysisValue Rows.loB x) (analysisValue MainRows.loRL x)
        (analysisValue (lowerCoefficients .loBQ) x) (3 / 10) ∧
      analysisValue MainRows.loPairQA2 x = pairEndpointA2 (analysisValue MainRows.loKappaHi x)
        (analysisValue Rows.loB x) (analysisValue (lowerCoefficients .loQ) x)
        (analysisValue (upperCoefficients .loQ) x) (analysisValue (lowerCoefficients .loBQ) x) (3 / 10) ∧
      analysisValue MainRows.loPairQE x = pairEndpointE (analysisValue Rows.loP x)
        (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loQ) x) (3 / 10) ∧
      analysisValue (mainCoefficients .loRevQ) x = analysisValue MainRows.loPairQA2 x ∧
      analysisValue (mainCoefficients .loLargeQ) x =
        4 * analysisValue MainRows.loV x * (analysisValue MainRows.loPairQA2 x) * (analysisValue MainRows.loPairQE x) ^ 2 -
          analysisValue MainRows.loZ x * (analysisValue MainRows.loPairQA1 x) ^ 2 *
            analysisValue (lowerCoefficients .loBQ) x * (3 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.loPairQA1, MainRows.loPairQA2, MainRows.loPairQE,
      Rows.loS, pairEndpointA1, pairEndpointA2, pairEndpointE,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem lower_row_pair_v_formulas (x : ℝ) :
    analysisValue MainRows.loPairVA1 x = pairEndpointA1 (analysisValue Rows.loP x)
        (analysisValue MainRows.loC0 x) (analysisValue Rows.loB x) (analysisValue MainRows.loRL x)
        (analysisValue (lowerCoefficients .loBV) x) (17 / 25) ∧
      analysisValue MainRows.loPairVA2 x = pairEndpointA2 (analysisValue MainRows.loKappaHi x)
        (analysisValue Rows.loB x) (analysisValue (lowerCoefficients .loV) x)
        (analysisValue (upperCoefficients .loV) x) (analysisValue (lowerCoefficients .loBV) x) (17 / 25) ∧
      analysisValue MainRows.loPairVE x = pairEndpointE (analysisValue Rows.loP x)
        (analysisValue MainRows.loKappaHi x) (analysisValue Rows.loB x)
        (analysisValue (lowerCoefficients .loV) x) (17 / 25) ∧
      analysisValue (mainCoefficients .loRevV) x = analysisValue MainRows.loPairVA2 x ∧
      analysisValue (mainCoefficients .loLargeV) x =
        4 * analysisValue MainRows.loV x * (analysisValue MainRows.loPairVA2 x) * (analysisValue MainRows.loPairVE x) ^ 2 -
          analysisValue MainRows.loZ x * (analysisValue MainRows.loPairVA1 x) ^ 2 *
            analysisValue (lowerCoefficients .loBV) x * (17 / 25) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.loPairVA1, MainRows.loPairVA2, MainRows.loPairVE,
      Rows.loS, pairEndpointA1, pairEndpointA2, pairEndpointE,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_pair_q_formulas (x : ℝ) :
    analysisValue MainRows.upPairQA1 x = pairEndpointA1 (analysisValue Rows.upP x)
        (analysisValue MainRows.upC0 x) (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBQ) x) (3 / 10) ∧
      analysisValue MainRows.upPairQA2 x = pairEndpointA2 (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upQ) x)
        (analysisValue (upperCoefficients .upQ) x) (analysisValue (lowerCoefficients .upBQ) x) (3 / 10) ∧
      analysisValue MainRows.upPairQE x = pairEndpointE (analysisValue Rows.upP x)
        (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upQ) x) (3 / 10) ∧
      analysisValue (mainCoefficients .upRevQ) x = analysisValue MainRows.upPairQA2 x ∧
      analysisValue (mainCoefficients .upLargeQ) x =
        4 * analysisValue MainRows.upV x * (analysisValue MainRows.upPairQA2 x) * (analysisValue MainRows.upPairQE x) ^ 2 -
          analysisValue MainRows.upZ x * (analysisValue MainRows.upPairQA1 x) ^ 2 *
            analysisValue (lowerCoefficients .upBQ) x * (3 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.upPairQA1, MainRows.upPairQA2, MainRows.upPairQE,
      Rows.upS, pairEndpointA1, pairEndpointA2, pairEndpointE,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_pair_v_formulas (x : ℝ) :
    analysisValue MainRows.upPairVA1 x = pairEndpointA1 (analysisValue Rows.upP x)
        (analysisValue MainRows.upC0 x) (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBV) x) (17 / 25) ∧
      analysisValue MainRows.upPairVA2 x = pairEndpointA2 (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upV) x)
        (analysisValue (upperCoefficients .upV) x) (analysisValue (lowerCoefficients .upBV) x) (17 / 25) ∧
      analysisValue MainRows.upPairVE x = pairEndpointE (analysisValue Rows.upP x)
        (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upV) x) (17 / 25) ∧
      analysisValue (mainCoefficients .upRevV) x = analysisValue MainRows.upPairVA2 x ∧
      analysisValue (mainCoefficients .upLargeV) x =
        4 * analysisValue MainRows.upV x * (analysisValue MainRows.upPairVA2 x) * (analysisValue MainRows.upPairVE x) ^ 2 -
          analysisValue MainRows.upZ x * (analysisValue MainRows.upPairVA1 x) ^ 2 *
            analysisValue (lowerCoefficients .upBV) x * (17 / 25) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.upPairVA1, MainRows.upPairVA2, MainRows.upPairVE,
      Rows.upS, pairEndpointA1, pairEndpointA2, pairEndpointE,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_pair_a_formulas (x : ℝ) :
    analysisValue MainRows.upPairAA1 x = pairEndpointA1 (analysisValue Rows.upP x)
        (analysisValue MainRows.upC0 x) (analysisValue Rows.upB x) (analysisValue MainRows.upRL x)
        (analysisValue (lowerCoefficients .upBA) x) (7 / 10) ∧
      analysisValue MainRows.upPairAA2 x = pairEndpointA2 (analysisValue MainRows.upKappaHi x)
        (analysisValue Rows.upB x) (analysisValue (lowerCoefficients .upA) x)
        (analysisValue (upperCoefficients .upA) x) (analysisValue (lowerCoefficients .upBA) x) (7 / 10) ∧
      analysisValue MainRows.upPairAE x = pairEndpointE (analysisValue Rows.upP x)
        (analysisValue MainRows.upKappaHi x) (analysisValue Rows.upB x)
        (analysisValue (lowerCoefficients .upA) x) (7 / 10) ∧
      analysisValue (mainCoefficients .upRevA) x = analysisValue MainRows.upPairAA2 x ∧
      analysisValue (mainCoefficients .upLargeA) x =
        4 * analysisValue MainRows.upV x * (analysisValue MainRows.upPairAA2 x) * (analysisValue MainRows.upPairAE x) ^ 2 -
          analysisValue MainRows.upZ x * (analysisValue MainRows.upPairAA1 x) ^ 2 *
            analysisValue (lowerCoefficients .upBA) x * (7 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, MainRows.upPairAA1, MainRows.upPairAA2, MainRows.upPairAE,
      Rows.upS, pairEndpointA1, pairEndpointA2, pairEndpointE,
      analysisValue_subtract, analysisValue_add, analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

end HlawkaSchatten.AboveExponent.Uniform
