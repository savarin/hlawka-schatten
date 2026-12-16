/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.LoWhi
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhi
open Data.Powers.LoWhi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(25062828756861410016019 / 25000000000000000000000), (1783041717492599421881333 / 1800000000000000000000000), (3230404985329621349286613 / 3300000000000000000000000), (53221425522289528613899877 / 55000000000000000000000000), (10765637335485689195333039 / 11250000000000000000000000), (31245451820063268243594053 / 33000000000000000000000000), (36088214933635575643563751 / 38500000000000000000000000), (91923628286037751076287637 / 99000000000000000000000000), (42707790622274826574146871 / 46406250000000000000000000), (50195721741720851875374063 / 55000000000000000000000000), (8964348524317574108504107 / 9900000000000000000000000), (8088568652130532636506851 / 9000000000000000000000000), (669192853214333149993711 / 750000000000000000000000)]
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
def approximationBernsteinList : List ℚ := [(1001584883 / 1000000000), (792250499 / 800000000), (13708088703 / 14000000000), (3874023141 / 4000000000), (16776265529 / 17500000000), (26590227229 / 28000000000), (13180748617 / 14000000000), (3735861393 / 4000000000), (926815641 / 1000000000)]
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhi
