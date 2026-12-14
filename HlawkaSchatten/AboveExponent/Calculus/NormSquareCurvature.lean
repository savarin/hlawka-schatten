/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.PowerQuadHolder

/-!
# The original finite-dimensional norm-square curvature bound

The negative radial square is retained in the exact identity and then
dropped with its genuine sign. The only geometric exclusion is the
whole zero vector, not a zero coordinate.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]

/-- The original norm-square curvature expression is bounded at every nonzero vector. -/
theorem norm_square_curvature_le {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    normSlope p v h ^ 2 + lpNorm p v * normHessian p v h ≤ (p - 1) * lpNorm p h ^ 2 := by
  let S := powerSum p v
  let M := powerPair p v h
  let Q := powerQuad p v h
  let Z := S ^ (2 / p - 2)
  have hp0 : 0 < p := by linarith only [hp]
  have hS : 0 < S := powerSum_pos hp0 hv
  have hN : lpNorm p v = S ^ (1 / p) := by
    simp only [lpNorm, S, powerSum, Real.norm_eq_abs]
  have hproduct : lpNorm p v * S ^ (1 / p - 1) = S * Z := by
    calc
      _ = S ^ (1 / p + (1 / p - 1)) := by rw [hN, Real.rpow_add hS]
      _ = S ^ (1 + (2 / p - 2)) := by congr 1; ring
      _ = S * Z := by rw [Real.rpow_add hS, Real.rpow_one]
  have hSZ : S ^ (2 / p - 1) = S * Z := by
    calc
      _ = S ^ (1 + (2 / p - 2)) := by congr 1; ring
      _ = S * Z := by rw [Real.rpow_add hS, Real.rpow_one]
  have hsq : (S ^ (1 / p - 1)) ^ 2 = Z := by
    rw [pow_two, ← Real.rpow_add hS]
    change S ^ (1 / p - 1 + (1 / p - 1)) = S ^ (2 / p - 2)
    congr 1
    ring
  have hSlope : normSlope p v h ^ 2 = Z * M ^ 2 := by
    simp only [normSlope, mul_pow]
    rw [hsq]
  have hHess : lpNorm p v * normHessian p v h =
      (p - 1) * (lpNorm p v * S ^ (1 / p - 1)) * (Q - M ^ 2 / S) := by
    rw [normHessian, powerResidual_radial hp v h hv]
    change lpNorm p v * ((p - 1) * S ^ (1 / p - 1) * (Q - M ^ 2 / S)) = _
    ring
  have hid : normSlope p v h ^ 2 + lpNorm p v * normHessian p v h =
      (p - 1) * S ^ (2 / p - 1) * Q - (p - 2) * Z * M ^ 2 := by
    rw [hSlope, hHess, hproduct, hSZ]
    field_simp [hS.ne']
    <;> ring
  have hnegative : 0 ≤ (p - 2) * Z * M ^ 2 :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hp).le (Real.rpow_pos_of_pos hS _).le) (sq_nonneg M)
  have hfirst : normSlope p v h ^ 2 + lpNorm p v * normHessian p v h ≤
      (p - 1) * S ^ (2 / p - 1) * Q := by rw [hid]; linarith only [hnegative]
  have hholder := powerQuad_le_holder hp v h
  have hweighted := mul_le_mul_of_nonneg_left hholder
    (mul_nonneg (by linarith only [hp] : 0 ≤ p - 1) (Real.rpow_pos_of_pos hS (2 / p - 1)).le)
  have hexp : S ^ (2 / p - 1) * S ^ ((p - 2) / p) = 1 := by
    rw [← Real.rpow_add hS]
    have he : 2 / p - 1 + (p - 2) / p = 0 := by field_simp [hp0.ne']; ring
    rw [he, Real.rpow_zero]
  have hnorm : powerSum p h ^ (2 / p) = lpNorm p h ^ 2 := by
    rw [powerSum_eq_lpNorm_rpow hp0, ← Real.rpow_mul (lpNorm_nonneg p h)]
    have he : p * (2 / p) = (2 : ℝ) := by field_simp [hp0.ne']
    rw [he, Real.rpow_two]
  have hfinish : (p - 1) * S ^ (2 / p - 1) *
      (S ^ ((p - 2) / p) * powerSum p h ^ (2 / p)) = (p - 1) * lpNorm p h ^ 2 := by
    calc
      _ = (p - 1) * (S ^ (2 / p - 1) * S ^ ((p - 2) / p)) * powerSum p h ^ (2 / p) := by ring
      _ = _ := by rw [hexp, mul_one, hnorm]
  exact hfirst.trans (hweighted.trans_eq hfinish)

/-- First derivative of the norm square along a line, including coordinate-axis crossings. -/
theorem hasDerivAt_norm_square_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun u : ℝ => lpNorm p (v + u • h) ^ 2)
      (2 * lpNorm p (v + t • h) * normSlope p (v + t • h) h) t := by
  have hd := (hasDerivAt_lpNorm_line (by linarith only [hp]) v h t hv).pow 2
  convert! hd using 1 <;> ring

/-- Derivative of the norm-square slope on the same nonzero path point. -/
theorem hasDerivAt_norm_square_slope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun u : ℝ => 2 * lpNorm p (v + u • h) * normSlope p (v + u • h) h)
      (2 * (normSlope p (v + t • h) h ^ 2 +
        lpNorm p (v + t • h) * normHessian p (v + t • h) h)) t := by
  have hn := hasDerivAt_lpNorm_line (by linarith only [hp]) v h t hv
  have hs := hasDerivAt_normSlope_line hp v h t hv
  have hd := (hn.mul hs).const_mul 2
  simp only [Pi.mul_apply] at hd
  convert! hd using 1 <;> ring

end HlawkaSchatten.AboveExponent.Calculus
