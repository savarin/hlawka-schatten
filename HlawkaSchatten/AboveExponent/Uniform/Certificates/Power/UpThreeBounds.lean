/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.UpThree
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree
open Data.Powers.UpThree (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [3]
def baseCoefficient (i : Fin 1) : ℚ := baseBernsteinList[i.val]?.getD 0
theorem base_identity : ofPowerCoeffs data.base.coefficients =
    PolynomialBernstein.bernsteinPolynomial 0 baseCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 0 baseCoefficient,
    ← of_bernstein_from 0 0 (List.ofFn baseCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem base_coefficient_bounds : ∀ i : Fin 1,
    data.base.lower ≤ baseCoefficient i := by decide +kernel
theorem base_lower : PolynomialLowerBound data.base.coefficients data.base.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.base.coefficients 0 baseCoefficient data.base.lower base_identity base_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def approximationBernsteinList : List ℚ := [(1442249493 / 1000000000), (2108359733 / 1500000000), (20641807297 / 15000000000), (844550011 / 625000000), (6649925133 / 5000000000), (1967085923 / 1500000000), (1294982339 / 1000000000)]
def approximationCoefficient (i : Fin 7) : ℚ := approximationBernsteinList[i.val]?.getD 0
theorem approximation_identity : ofPowerCoeffs data.approximation.coefficients =
    PolynomialBernstein.bernsteinPolynomial 6 approximationCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 6 approximationCoefficient,
    ← of_bernstein_from 6 0 (List.ofFn approximationCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem approximation_coefficient_bounds : ∀ i : Fin 7,
    data.approximation.lower ≤ approximationCoefficient i := by decide +kernel
theorem approximation_lower : PolynomialLowerBound data.approximation.coefficients data.approximation.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.approximation.coefficients 6 approximationCoefficient data.approximation.lower approximation_identity approximation_coefficient_bounds hx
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree
