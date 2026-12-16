/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.LoBV
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBV
open Data.Powers.LoBV (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(8103643378018217 / 12500000000000000), (65814238029071191 / 100000000000000000), (4172658856279961 / 6250000000000000), (67676115638380579 / 100000000000000000), (2142399995087 / 3125000000000)]
def baseCoefficient (i : Fin 5) : ℚ := baseBernsteinList[i.val]?.getD 0
theorem base_identity : ofPowerCoeffs data.base.coefficients =
    PolynomialBernstein.bernsteinPolynomial 4 baseCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 4 baseCoefficient,
    ← of_bernstein_from 4 0 (List.ofFn baseCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem base_coefficient_bounds : ∀ i : Fin 5,
    data.base.lower ≤ baseCoefficient i := by decide +kernel
theorem base_lower : PolynomialLowerBound data.base.coefficients data.base.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.base.coefficients 4 baseCoefficient data.base.lower base_identity base_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def approximationBernsteinList : List ℚ := [(852176849 / 1000000000), (858923149 / 1000000000), (865209377 / 1000000000), (4355424497 / 5000000000), (4382950613 / 5000000000), (176351913 / 200000000)]
def approximationCoefficient (i : Fin 6) : ℚ := approximationBernsteinList[i.val]?.getD 0
theorem approximation_identity : ofPowerCoeffs data.approximation.coefficients =
    PolynomialBernstein.bernsteinPolynomial 5 approximationCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 5 approximationCoefficient,
    ← of_bernstein_from 5 0 (List.ofFn approximationCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem approximation_coefficient_bounds : ∀ i : Fin 6,
    data.approximation.lower ≤ approximationCoefficient i := by decide +kernel
theorem approximation_lower : PolynomialLowerBound data.approximation.coefficients data.approximation.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.approximation.coefficients 5 approximationCoefficient data.approximation.lower approximation_identity approximation_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def denominatorBernsteinList : List ℚ := [(5419 / 2000), 3]
def denominatorCoefficient (i : Fin 2) : ℚ := denominatorBernsteinList[i.val]?.getD 0
theorem denominator_identity : ofPowerCoeffs data.denominator =
    PolynomialBernstein.bernsteinPolynomial 1 denominatorCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 1 denominatorCoefficient,
    ← of_bernstein_from 1 0 (List.ofFn denominatorCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem denominator_coefficient_bounds : ∀ i : Fin 2,
    data.denominatorLower ≤ denominatorCoefficient i := by decide +kernel
theorem denominator_lower : PolynomialLowerBound data.denominator data.denominatorLower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.denominator 1 denominatorCoefficient data.denominatorLower denominator_identity denominator_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBV
