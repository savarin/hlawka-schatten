/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.ProjectedCurvature

/-! The normalized polynomial discriminants retain the original analytic alpha and all scale factors. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def uniformLowerAlpha (p w : ℝ) : ℝ :=
  p * (p - 2) * ((1 - 2 * w) / 6 + (3 - p) * (1 - 3 * w) / 24)

noncomputable def uniformUpperAlpha (p w : ℝ) : ℝ := (p - 2) * (2 * w - 1) / 3

theorem uniformLowerAlpha_identity {p w : ℝ} (hp : p ≠ 0) (hw : w ≤ 1 / 3) :
    curvatureLowerAlpha p w = ((p - 1) / p) * uniformLowerAlpha p w := by
  have hmax : max (1 - 3 * w) 0 = 1 - 3 * w := max_eq_left (by linarith only [hw])
  unfold curvatureLowerAlpha uniformLowerAlpha
  rw [hmax]
  field_simp [hp]
  <;> ring

theorem uniformUpperAlpha_identity (p w : ℝ) :
    curvatureUpperAlpha p w = ((p - 1) / 2) * uniformUpperAlpha p w := by
  unfold curvatureUpperAlpha uniformUpperAlpha
  ring

theorem lower_discriminant_of_normalized {p w k m0 : ℝ}
    (hp : p ≠ 0) (hw : w ≤ 1 / 3)
    (hpaid : uniformLowerAlpha p w ^ 2 ≤ 4 * k * (curvatureHalfWeight p w - k) * m0) :
    curvatureLowerAlpha p w ^ 2 ≤
      4 * k * (curvatureHalfWeight p w - k) * ((p - 1) / p) ^ 2 * m0 := by
  have h := mul_le_mul_of_nonneg_left hpaid (sq_nonneg ((p - 1) / p))
  rw [uniformLowerAlpha_identity hp hw]
  convert h using 1 <;> ring

theorem upper_discriminant_of_normalized {p w k m0 : ℝ}
    (hpaid : uniformUpperAlpha p w ^ 2 ≤ 4 * k * (curvatureHalfWeight p w - k) * m0) :
    curvatureUpperAlpha p w ^ 2 ≤
      4 * k * (curvatureHalfWeight p w - k) * ((p - 1) / 2) ^ 2 * m0 := by
  have h := mul_le_mul_of_nonneg_left hpaid (sq_nonneg ((p - 1) / 2))
  rw [uniformUpperAlpha_identity]
  convert h using 1 <;> ring

end HlawkaSchatten.AboveExponent.Uniform
