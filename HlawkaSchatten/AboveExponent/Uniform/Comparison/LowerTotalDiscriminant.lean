/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.TotalDiscriminant
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowReferenceBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoThirdupper
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoWdisc

/-! The actual lower-row total weight, its regime, and its paid normalized discriminant. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_total_alpha_formula {x : ℝ} (hYh : 0 < analysisValue MainRows.loYH x) :
    analysisValue MainRows.loTotalAlpha x = analysisValue MainRows.loYH x *
      uniformLowerAlpha (analysisValue Rows.loP x)
        (analysisValue MainRows.loWeightLo x / analysisValue MainRows.loYH x) := by
  simp only [MainRows.loTotalAlpha, Rows.loBeta, uniformLowerAlpha,
    analysisValue_add, analysisValue_subtract, analysisValue_multiply, analysisValue_scale, value_singleton]
  norm_num
  field_simp [hYh.ne']
  <;> ring

theorem lower_row_total_test_formulas (x : ℝ) :
    analysisValue (mainCoefficients .loThirdupper) x =
        analysisValue MainRows.loYL x - 3 * analysisValue MainRows.loWeightHi x ∧
      analysisValue (mainCoefficients .loWdisc) x =
        4 * analysisValue MainRows.loTotalK x *
          ((analysisValue Rows.loP x - 1) *
              (analysisValue MainRows.loYL x - analysisValue MainRows.loWeightHi x) / 2 -
            analysisValue MainRows.loTotalK x * analysisValue MainRows.loYL x) *
          analysisValue MainRows.loYH x ^ 2 -
          3 * analysisValue MainRows.loTotalAlpha x ^ 2 * analysisValue MainRows.loYL x := by
  constructor <;>
    simp only [mainCoefficients, Rows.loS, analysisValue_subtract, analysisValue_multiply,
      analysisValue_scale, value_singleton]
  all_goals norm_num
  all_goals ring
  all_goals simp only [true_or]

theorem lower_row_total_normalized_discriminant {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hrL : max 0 (analysisValue Rows.loL x) ≤ r) (hrU : r ≤ analysisValue Rows.loB x) :
    0 < analysisValue MainRows.loTotalK x ∧
      scalarReferenceTheta (analysisValue Rows.loP x) r (analysisValue MainRows.loV x) ∈
        Ico (1 / 4 : ℝ) (1 / 3) ∧
      uniformLowerAlpha (analysisValue Rows.loP x)
          (scalarReferenceTheta (analysisValue Rows.loP x) r (analysisValue MainRows.loV x)) ^ 2 ≤
        4 * analysisValue MainRows.loTotalK x *
          (curvatureHalfWeight (analysisValue Rows.loP x)
            (scalarReferenceTheta (analysisValue Rows.loP x) r (analysisValue MainRows.loV x)) -
              analysisValue MainRows.loTotalK x) * (1 / 3) := by
  have hpL : 2 ≤ analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ 3 := by rw [lower_row_exponent x]; linarith only [hx.2]
  have href := lower_row_reference_bounds hx hrL hrU
  have hYh : 0 < analysisValue MainRows.loYH x :=
    (href.y_positive.trans_le href.y_lower).trans_le href.y_upper
  have hv : (1 / 4 : ℝ) ≤ analysisValue MainRows.loV x := by norm_num [MainRows.loV, analysisValue]
  have hthetaLo := hv.trans href.theta_lower
  have hthird := Certificates.Main.LoThirdupper.positive hx
  rw [(lower_row_total_test_formulas x).1] at hthird
  have hratio : analysisValue MainRows.loWeightHi x / analysisValue MainRows.loYL x < (1 / 3 : ℝ) := by
    apply (div_lt_iff₀ href.y_positive).mpr
    nlinarith only [hthird]
  have hthetaHi := href.theta_bounds.2.trans_lt hratio
  have hk : 0 < analysisValue MainRows.loTotalK x := by
    simp only [MainRows.loTotalK, analysisValue_add, analysisValue_subtract, analysisValue_multiply, value_singleton]
    norm_num
    have hpl : (5419 / 2000 : ℝ) ≤ analysisValue Rows.loP x := by
      rw [lower_row_exponent x]
      linarith only [hx.1]
    nlinarith only [hpl]
  have hdisc := Certificates.Main.LoWdisc.positive hx
  rw [(lower_row_total_test_formulas x).2] at hdisc
  refine ⟨hk, ⟨hthetaLo, hthetaHi⟩, ?_⟩
  apply total_normalized_discriminant hpL hpU hk.le href.y_positive hYh
    href.theta_bounds.1 href.theta_bounds.2 hthetaHi.le (lower_row_total_alpha_formula hYh)
  nlinarith only [hdisc]

end HlawkaSchatten.AboveExponent.Uniform
