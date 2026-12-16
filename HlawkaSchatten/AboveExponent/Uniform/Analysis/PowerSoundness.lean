/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LogApprox

/-! Generic soundness for exact power witnesses; every concrete case pays all finite fields. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

namespace PowerApproxData

theorem numerator_bound (d : PowerApproxData) (h : d.Checks)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |analysisValue d.numerator x| ≤ (d.numeratorMagnitude : ℝ) :=
  (analysisValue_abs_le_of_chebyshev_identity h.numerator_identity hx).trans
    ((Rat.cast_le (K := ℝ)).mpr h.numerator_norm)

theorem denominator_bound (d : PowerApproxData) (h : d.Checks)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |analysisValue d.denominator x| ≤ (d.denominatorMagnitude : ℝ) :=
  (analysisValue_abs_le_of_chebyshev_identity h.denominator_identity hx).trans
    ((Rat.cast_le (K := ℝ)).mpr h.denominator_norm)

theorem signed_residual_bound (d : PowerApproxData) (h : d.Checks)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |analysisValue d.numerator x * analysisValue d.base.centeredLogCoefficients x -
      analysisValue d.denominator x *
        analysisValue d.approximation.centeredLogCoefficients x| ≤
      (d.signedResidualBound : ℝ) := by
  have hr := analysisValue_abs_le_of_chebyshev_identity h.residual_identity hx
  rw [analysisValue_subtract, analysisValue_multiply, analysisValue_multiply] at hr
  exact hr.trans ((Rat.cast_le (K := ℝ)).mpr h.residual_norm)

/-- Only the three explicit polynomial lower bounds remain analytic premises of this generic rule. -/
theorem enclosure (d : PowerApproxData) (h : d.Checks)
    (hBase : PolynomialLowerBound d.base.coefficients d.base.lower)
    (hApprox : PolynomialLowerBound d.approximation.coefficients d.approximation.lower)
    (hDenominator : PolynomialLowerBound d.denominator d.denominatorLower)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - (d.error : ℝ)) * analysisValue d.approximation.coefficients x ≤
        (analysisValue d.base.coefficients x) ^
          (analysisValue d.numerator x / analysisValue d.denominator x) ∧
      (analysisValue d.base.coefficients x) ^
          (analysisValue d.numerator x / analysisValue d.denominator x) ≤
        (d.upperMultiplier : ℝ) * analysisValue d.approximation.coefficients x := by
  have hb : (0 : ℝ) < (d.base.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr h.base.lower_pos
  have hj : (0 : ℝ) < (d.approximation.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr h.approximation.lower_pos
  have hf : (0 : ℝ) < (d.denominatorLower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr h.denominator_pos
  have heB : (0 : ℝ) ≤ (d.base.error : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr h.base.error_nonneg
  have heJ : (0 : ℝ) ≤ (d.approximation.error : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr h.approximation.error_nonneg
  have hpaid : ((d.signedResidualBound : ℝ) +
      (d.base.error : ℝ) * |analysisValue d.numerator x| +
      (d.approximation.error : ℝ) * |analysisValue d.denominator x|) /
      (d.denominatorLower : ℝ) ≤ (d.error : ℝ) := by
    have hmag := add_le_add
      (add_le_add (le_refl (d.signedResidualBound : ℝ))
        (mul_le_mul_of_nonneg_left (d.numerator_bound h hx) heB))
      (mul_le_mul_of_nonneg_left (d.denominator_bound h hx) heJ)
    refine (div_le_div_of_nonneg_right hmag hf.le).trans ?_
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div]
      using (Rat.cast_le (K := ℝ)).mpr h.error_paid
  have he1 : (d.error : ℝ) < 1 := by
    have he := (Rat.cast_lt (K := ℝ)).mpr h.error_upper
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at he
    linarith only [he]
  have hjpos := hj.trans_le (hApprox x hx)
  have hr := rpow_enclosure_of_approximations
    (hb.trans_le (hBase x hx)) hjpos hf (hDenominator x hx) heB heJ
    ((Rat.cast_nonneg (K := ℝ)).mpr h.residual_nonneg)
    ((Rat.cast_nonneg (K := ℝ)).mpr h.error_nonneg) he1
    (d.base.log_error h.base hBase hx)
    (d.approximation.log_error h.approximation hApprox hx)
    (d.signed_residual_bound h hx) hpaid
  have hu : 1 / (1 - (d.error : ℝ)) ≤ (d.upperMultiplier : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      using (Rat.cast_le (K := ℝ)).mpr h.upper_paid
  exact ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hu hjpos.le)⟩

end PowerApproxData
end HlawkaSchatten.AboveExponent.Uniform
