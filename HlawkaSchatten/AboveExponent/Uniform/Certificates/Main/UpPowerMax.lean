/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpPowerMax
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upPowerMax
def bernsteinList : List ℚ := [(16049195201649 / 7812500000000000), (8192751895263 / 7812500000000000), (38355893379321 / 39062500000000000), (59103093738327 / 39062500000000000), (568943714458347 / 273437500000000000), (144918532839009 / 54687500000000000), (872663301132423 / 273437500000000000), (142128979936431 / 39062500000000000), (158217882771909 / 39062500000000000), (171371158619019 / 39062500000000000), (7290302496369 / 1562500000000000)]
def coefficient (i : Fin 11) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 1 (0 : ℚ) =
      bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 10 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 10 coefficient,
    ← of_bernstein_from 10 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 1 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 1).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 11,
    ((38355893379321 / 39062500000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((38355893379321 / 39062500000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 10 coefficient
    (38355893379321 / 39062500000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((38355893379321 / 39062500000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upPowerMax) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upPowerMax) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (38355893379321 / 39062500000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpPowerMax
