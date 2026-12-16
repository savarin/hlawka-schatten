/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerData
/-! Positivity supplied by the actual finite fields and quantitative polynomial certificate. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialPositiveProposals

theorem lower_value_pos (d : PowerApproxData) (hc : d.Checks)
    (hb : PolynomialLowerBound d.approximation.coefficients d.approximation.lower)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (scaleCoefficients (1-d.error) d.approximation.coefficients) x := by
  have hfactorQ : (0 : ℚ) < 1-d.error := by linarith [hc.error_upper]
  have hfactor : (0 : ℝ) < ((1-d.error : ℚ) : ℝ) := by exact_mod_cast hfactorQ
  have hlower : (0 : ℝ) < (d.approximation.lower : ℝ) := by
    exact_mod_cast hc.approximation.lower_pos
  have hvalue : 0 < analysisValue d.approximation.coefficients x := lt_of_lt_of_le hlower (hb x hx)
  rw [analysisValue_scale]
  exact mul_pos hfactor hvalue

end HlawkaSchatten.AboveExponent.Uniform.PolynomialPositiveProposals
