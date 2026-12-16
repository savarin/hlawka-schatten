/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpDmin
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upDmin
def bernsteinList : List ℚ := [(37 / 1000), (171 / 8000), (81 / 8000), (13 / 4000), (3 / 4000), (21 / 8000), (71 / 8000)]
def coefficient (i : Fin 7) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 4 (0 : ℚ) =
      bernsteinCoefficientsFrom 6 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 6 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 6 coefficient,
    ← of_bernstein_from 6 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 4 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 4).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 6 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 6 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 6 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 7,
    ((3 / 4000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((3 / 4000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 6 coefficient
    (3 / 4000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((3 / 4000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upDmin) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upDmin) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (3 / 4000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpDmin
