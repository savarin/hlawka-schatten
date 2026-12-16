/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowReferenceBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLong
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallv
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpTotal

/-! The direct zero and two-endpoint analytic regimes are paid by their literal upper-row tests. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem upper_row_input_weight_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    3 ≤ analysisValue Rows.upP x ∧ analysisValue Rows.upP x ≤ 17 / 4 ∧
      0 < analysisValue MainRows.upV x ∧ analysisValue MainRows.upV x ≤ 11 / 40 ∧
      0 < analysisValue MainRows.upV x / (19 / 50) ∧
      analysisValue MainRows.upV x / (19 / 50) < 1 := by
  have hpL : 3 ≤ analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by rw [upper_row_exponent x]; linarith only [hx.2]
  have hv := (upper_row_parameter_bindings x).1.trans (upper_row_parameters x).1
  have hv0 : 0 < analysisValue MainRows.upV x := by nlinarith only [hv, hpU]
  have hvU : analysisValue MainRows.upV x ≤ (11 / 40 : ℝ) := by nlinarith only [hv, hpL]
  refine ⟨hpL, hpU, hv0, hvU, div_pos hv0 (by norm_num), ?_⟩
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 19 / 50)).mpr
  nlinarith only [hvU]

theorem upper_row_direct_test_formulas (x : ℝ) :
    analysisValue (mainCoefficients .upLong) x =
        1 - (analysisValue Rows.upP x - 1) * analysisValue MainRows.upV x ∧
      analysisValue (mainCoefficients .upSmallv) x =
        2 - (analysisValue Rows.upP x - 2) * (analysisValue MainRows.upV x / (19 / 50)) ∧
      analysisValue (mainCoefficients .upTotal) x = analysisValue MainRows.upYL x -
        (analysisValue Rows.upP x - 1) * analysisValue MainRows.upWeightHi x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mainCoefficients, Rows.upS, Rows.upBeta, analysisValue_subtract,
      analysisValue_multiply, analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem upper_row_direct_regimes {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.upL x) ≤ r) (hrU : r ≤ analysisValue Rows.upB x) :
    (analysisValue Rows.upP x - 1) * analysisValue MainRows.upV x < 1 ∧
      (analysisValue Rows.upP x - 2) * (analysisValue MainRows.upV x / (19 / 50)) < 2 ∧
      0 < scalarReferenceTheta (analysisValue Rows.upP x) r (analysisValue MainRows.upV x) ∧
      (analysisValue Rows.upP x - 1) *
        scalarReferenceTheta (analysisValue Rows.upP x) r (analysisValue MainRows.upV x) < 1 := by
  have hweights := upper_row_input_weight_bounds hx
  have href := upper_row_reference_bounds hx hrL hrU
  have hlong := Certificates.Main.UpLong.positive hx
  have hshort := Certificates.Main.UpSmallv.positive hx
  have htotal := Certificates.Main.UpTotal.positive hx
  rcases upper_row_direct_test_formulas x with ⟨hl, hs, ht⟩
  rw [hl] at hlong
  rw [hs] at hshort
  rw [ht] at htotal
  have hs0 : 0 ≤ analysisValue Rows.upP x - 1 := by linarith only [hweights.1]
  have htheta := mul_le_mul_of_nonneg_left href.theta_bounds.2 hs0
  have hratio : (analysisValue Rows.upP x - 1) *
      (analysisValue MainRows.upWeightHi x / analysisValue MainRows.upYL x) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ href.y_positive).mpr
    nlinarith only [htotal]
  exact ⟨by linarith only [hlong], by linarith only [hshort],
    hweights.2.2.1.trans_le href.theta_lower, htheta.trans_lt hratio⟩

end HlawkaSchatten.AboveExponent.Uniform
