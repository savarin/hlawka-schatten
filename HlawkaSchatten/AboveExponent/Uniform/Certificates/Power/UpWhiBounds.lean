/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.UpWhi
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! All three quantitative polynomial lower bounds, with every coefficient paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhi
open Data.Powers.UpWhi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PolynomialBernstein PolynomialCoefficientArithmetic
def baseBernsteinList : List ℚ := [(111359075552108887840173 / 125000000000000000000000), (2110256163570193921846229 / 2437500000000000000000000), (3095512815522286137891749 / 3656250000000000000000000), (44593261541757364766222419 / 53625000000000000000000000), (73223571017362861481349061 / 89375000000000000000000000), (32534365221910220426556701 / 40218750000000000000000000), (64349485126463547063687521 / 80437500000000000000000000), (127434640989732619177312027 / 160875000000000000000000000), (15157615277781277197999709 / 19305000000000000000000000), (104430302364982064027904913 / 134062500000000000000000000), (1728181199063245323509107 / 2234375000000000000000000), (2247939019707073390015483 / 2925000000000000000000000), (3724796620463205144517333 / 4875000000000000000000000), (11872686005788445012469 / 15625000000000000000000)]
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
def approximationBernsteinList : List ℚ := [(925856641 / 1000000000), (716567573 / 800000000), (12254980761 / 14000000000), (24078405493 / 28000000000), (14821772837 / 17500000000), (23402058059 / 28000000000), (11566878031 / 14000000000), (3272317271 / 4000000000), (810574107 / 1000000000)]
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
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhi
