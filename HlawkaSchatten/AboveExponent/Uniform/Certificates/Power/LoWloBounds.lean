/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.LoWlo
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWlo
open Data.Powers.LoWlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(730689986028872699381 / 732421875000000000000), (4435952615973666513980677 / 4500000000000000000000000), (535792343163796130079007 / 550000000000000000000000), (79446619346507276964895691 / 82500000000000000000000000), (176778474088394361354497189 / 185625000000000000000000000), (139930975386478205782226569 / 148500000000000000000000000), (161622491950116668618161247 / 173250000000000000000000000), (45743629473415146576512441 / 49500000000000000000000000), (85011986534586553960146293 / 92812500000000000000000000), (74939461273635178906409177 / 82500000000000000000000000), (225312686236036284885013 / 250000000000000000000000), (4025440192241220808530671 / 4500000000000000000000000), (333045062983177806298913 / 375000000000000000000000)]
def baseCoefficient (i : Fin 13) : ℚ := baseBernsteinList[i.val]?.getD 0
theorem base_identity : ofPowerCoeffs data.base.coefficients =
    PolynomialBernstein.bernsteinPolynomial 12 baseCoefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 12 baseCoefficient,
    ← of_bernstein_from 12 0 (List.ofFn baseCoefficient)]
  all_goals (congr 1)
  all_goals (decide +kernel)
theorem base_coefficient_bounds : ∀ i : Fin 13,
    data.base.lower ≤ baseCoefficient i := by decide +kernel
theorem base_lower : PolynomialLowerBound data.base.coefficients data.base.lower := by
  intro x hx
  have h := PolynomialBernstein.eval_lower_bound data.base.coefficients 12 baseCoefficient data.base.lower base_identity base_coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue] using h
def approximationBernsteinList : List ℚ := [(249626863 / 250000000), (3949016017 / 4000000000), (13665614807 / 14000000000), (27034031989 / 28000000000), (6689685379 / 7000000000), (26507757427 / 28000000000), (13139889621 / 14000000000), (3724288391 / 4000000000), (461974311 / 500000000)]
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWlo
