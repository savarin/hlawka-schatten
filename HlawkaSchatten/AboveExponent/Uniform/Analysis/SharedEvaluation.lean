/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Coefficients
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.Bernstein

/-! One unconditional all-list identification with the shared Bernstein evaluation API. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem sharedEvaluation_eq_analysisValue (cs : List ℚ) (x : ℝ) :
    PolynomialBernstein.evalPowerCoeffs cs x = analysisValue cs x := by
  induction cs with
  | nil => simp only [PolynomialBernstein.evalPowerCoeffs_nil, analysisValue]
  | cons q qs ih =>
      simp only [PolynomialBernstein.evalPowerCoeffs_cons, analysisValue, ih]


end HlawkaSchatten.AboveExponent.Uniform
