/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LogAnchor
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerTransport

/-! Whole-interval logarithm soundness from finite data and a supplied polynomial lower bound. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

namespace LogApproxData

theorem centeredLogValue (d : LogApproxData) (x : ℝ) :
    analysisValue d.centeredLogCoefficients x =
      analysisValue d.rawLogCoefficients x -
        analysisValue d.rawLogCoefficients (1 / 2) + (d.center : ℝ) := by
  simp only [centeredLogCoefficients, analysisValue_add, analysisValue, Rat.cast_sub,
    cast_rationalValue, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem residual_bound (d : LogApproxData) (h : d.Checks)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |analysisValue (derivativeCoefficients d.coefficients) x -
      analysisValue d.coefficients x *
        analysisValue (derivativeCoefficients d.rawLogCoefficients) x| ≤
      (d.residualBound : ℝ) := by
  have hr := analysisValue_abs_le_of_chebyshev_identity h.residual_identity hx
  rw [analysisValue_subtract, analysisValue_multiply] at hr
  exact hr.trans ((Rat.cast_le (K := ℝ)).mpr h.residual_norm)

/-- The finite checks do not assume this error estimate. Its only real premise is the lower bound. -/
theorem log_error (d : LogApproxData) (h : d.Checks)
    (hLower : PolynomialLowerBound d.coefficients d.lower)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.log (analysisValue d.coefficients x) -
      analysisValue d.centeredLogCoefficients x| ≤ (d.error : ℝ) := by
  have hmid : analysisValue d.coefficients (1 / 2) = (d.anchor.argument : ℝ) := by
    have hc := congrArg (fun q : ℚ => (q : ℝ)) h.midpoint
    simpa only [cast_rationalValue, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  have hanchor := d.anchor.log_bounds h.anchor
  rw [← hmid] at hanchor
  have herr := log_error_of_center_and_residual
    (H := analysisValue d.coefficients) (L := analysisValue d.rawLogCoefficients)
    (DH := analysisValue (derivativeCoefficients d.coefficients))
    (DL := analysisValue (derivativeCoefficients d.rawLogCoefficients))
    (b := (d.lower : ℝ)) (R := (d.residualBound : ℝ))
    (i := (d.anchor.lower : ℝ)) (j := (d.anchor.upper : ℝ)) (c := (d.center : ℝ))
    (d := (1 : ℝ) / (10 ^ 14))
    ((Rat.cast_pos (K := ℝ)).mpr h.lower_pos)
    ((Rat.cast_nonneg (K := ℝ)).mpr h.residual_nonneg)
    hLower
    (fun y _hy => analysisValue_hasDerivAt d.coefficients y)
    (fun y _hy => analysisValue_hasDerivAt d.rawLogCoefficients y)
    (fun _y hy => d.residual_bound h hy) hanchor.1 hanchor.2
    (by
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr h.center_lower)
    (by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr h.center_upper) hx
  rw [centeredLogValue]
  exact herr.trans (by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr h.error_paid)

end LogApproxData
end HlawkaSchatten.AboveExponent.Uniform
