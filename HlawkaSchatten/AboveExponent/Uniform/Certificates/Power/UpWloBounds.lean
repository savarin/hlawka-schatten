/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.UpWlo
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWlo
open Data.Powers.UpWlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(333560044325264317924171 / 375000000000000000000000), (4214105419371969190547899 / 4875000000000000000000000), (1902095795122580728466743 / 2250000000000000000000000), (29685408930977923890632791 / 35750000000000000000000000), (13709704908829338652093523 / 16757812500000000000000000), (64976803698876638070949189 / 80437500000000000000000000), (7789089574920975464156659 / 9750000000000000000000000), (16968014460078755975231531 / 21450000000000000000000000), (15137166098722545363867347 / 19305000000000000000000000), (208582915949455200248162311 / 268125000000000000000000000), (16568786064258161527798291 / 21450000000000000000000000), (22450297865536327034982881 / 29250000000000000000000000), (620006032370713949120943 / 812500000000000000000000), (3557313078150549226991 / 4687500000000000000000)]
def baseCoefficient (i : Fin 14) : ℚ := baseBernsteinList[i.val]?.getD 0
theorem base_identity : ofPowerCoeffs data.base.coefficients =
    PolynomialBernstein.bernsteinPolynomial 13 baseCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 13 baseCoefficient,
    ← of_bernstein_from 13 0 (List.ofFn baseCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem base_coefficient_bounds : ∀ i : Fin 14,
    data.base.lower ≤ baseCoefficient i := by decide +kernel
theorem base_lower : PolynomialLowerBound data.base.coefficients data.base.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.base.coefficients 13 baseCoefficient data.base.lower base_identity base_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def approximationBernsteinList : List ℚ := [(462450427 / 500000000), (894789233 / 1000000000), (3060629653 / 3500000000), (6013522271 / 7000000000), (2961383729 / 3500000000), (5844711903 / 7000000000), (2888880161 / 3500000000), (163456413 / 200000000), (404896067 / 500000000)]
def approximationCoefficient (i : Fin 9) : ℚ := approximationBernsteinList[i.val]?.getD 0
theorem approximation_identity : ofPowerCoeffs data.approximation.coefficients =
    PolynomialBernstein.bernsteinPolynomial 8 approximationCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 8 approximationCoefficient,
    ← of_bernstein_from 8 0 (List.ofFn approximationCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem approximation_coefficient_bounds : ∀ i : Fin 9,
    data.approximation.lower ≤ approximationCoefficient i := by decide +kernel
theorem approximation_lower : PolynomialLowerBound data.approximation.coefficients data.approximation.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.approximation.coefficients 8 approximationCoefficient data.approximation.lower approximation_identity approximation_coefficient_bounds hx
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWlo
