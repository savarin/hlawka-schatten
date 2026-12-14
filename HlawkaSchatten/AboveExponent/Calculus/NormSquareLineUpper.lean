/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.NormSquareCurvature
public import HlawkaSchatten.AboveExponent.Calculus.QuadraticUpper

/-!
# Original norm-square smoothness on a nonzero line

All coordinate-axis crossings are retained. The actual line's whole
vector condition is explicit and is discharged for the two-point path.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]

/-- The original finite-dimensional smoothness inequality along an actually nonzero line. -/
theorem norm_square_line_upper {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hpath : ∀ t : ℝ, v + t • h ≠ 0) :
    lpNorm p (v + y • h) ^ 2 ≤ lpNorm p v ^ 2 +
      (2 * lpNorm p v * normSlope p v h) * y + (p - 1) * lpNorm p h ^ 2 * y ^ 2 := by
  let f := fun t : ℝ => lpNorm p (v + t • h) ^ 2
  let g := fun t : ℝ => 2 * lpNorm p (v + t • h) * normSlope p (v + t • h) h
  let h2 := fun t : ℝ => 2 * (normSlope p (v + t • h) h ^ 2 +
    lpNorm p (v + t • h) * normHessian p (v + t • h) h)
  let K := 2 * (p - 1) * lpNorm p h ^ 2
  have hf (t : ℝ) : HasDerivAt f (g t) t := hasDerivAt_norm_square_line hp v h t (hpath t)
  have hg (t : ℝ) : HasDerivAt g (h2 t) t := hasDerivAt_norm_square_slope_line hp v h t (hpath t)
  have hbound (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) y) : h2 t ≤ K := by
    have hh := mul_le_mul_of_nonneg_left (norm_square_curvature_le hp (v + t • h) h (hpath t))
      (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [h2, K]
    nlinarith only [hh]
  have hh := quadratic_upper_of_slope_bound hy hf hg hbound
  have hK : K / 2 = (p - 1) * lpNorm p h ^ 2 := by dsimp only [K]; ring
  rw [hK] at hh
  simpa only [f, g, zero_smul, add_zero] using hh

end HlawkaSchatten.AboveExponent.Calculus
