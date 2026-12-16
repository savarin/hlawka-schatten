/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoM
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loM
def bernsteinList : List ℚ := [(15844794333 / 7812500000), (127419798783 / 62500000000), (512372746289 / 250000000000), (103088964299 / 50000000000), (9085073345577 / 4375000000000), (1832684461581 / 875000000000), (105775963667 / 50000000000), (534772011929 / 250000000000), (135251331551 / 62500000000)]
def coefficient (i : Fin 9) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 8 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 8 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 8 coefficient,
    ← of_bernstein_from 8 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 8 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 8 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 8 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 9,
    ((15844794333 / 7812500000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((15844794333 / 7812500000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 8 coefficient
    (15844794333 / 7812500000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((15844794333 / 7812500000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loM) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loM) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (15844794333 / 7812500000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoM
