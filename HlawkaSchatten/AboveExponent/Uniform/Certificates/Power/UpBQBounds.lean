/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.UpBQ
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQ
open Data.Powers.UpBQ (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(1945999990500001 / 2000000000000000), (2740653581163399 / 2800000000000000), (41292458099114569 / 42000000000000000), (69053926431481667 / 70000000000000000), (69235019244754859 / 70000000000000000), (41626385254596337 / 42000000000000000), (2779606198901551 / 2800000000000000), (397602131400533 / 400000000000000)]
def baseCoefficient (i : Fin 8) : ℚ := baseBernsteinList[i.val]?.getD 0
theorem base_identity : ofPowerCoeffs data.base.coefficients =
    PolynomialBernstein.bernsteinPolynomial 7 baseCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 7 baseCoefficient,
    ← of_bernstein_from 7 0 (List.ofFn baseCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem base_coefficient_bounds : ∀ i : Fin 8,
    data.base.lower ≤ baseCoefficient i := by decide +kernel
theorem base_lower : PolynomialLowerBound data.base.coefficients data.base.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.base.coefficients 7 baseCoefficient data.base.lower base_identity base_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def approximationBernsteinList : List ℚ := [(247729441 / 250000000), (3476992599 / 3500000000), (52242037 / 52500000), (17434596517 / 17500000000), (8724742501 / 8750000000), (498872989 / 500000000), (873444427 / 875000000), (499293123 / 500000000)]
def approximationCoefficient (i : Fin 8) : ℚ := approximationBernsteinList[i.val]?.getD 0
theorem approximation_identity : ofPowerCoeffs data.approximation.coefficients =
    PolynomialBernstein.bernsteinPolynomial 7 approximationCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 7 approximationCoefficient,
    ← of_bernstein_from 7 0 (List.ofFn approximationCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem approximation_coefficient_bounds : ∀ i : Fin 8,
    data.approximation.lower ≤ approximationCoefficient i := by decide +kernel
theorem approximation_lower : PolynomialLowerBound data.approximation.coefficients data.approximation.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.approximation.coefficients 7 approximationCoefficient data.approximation.lower approximation_identity approximation_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def denominatorBernsteinList : List ℚ := [3, (17 / 4)]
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQ
