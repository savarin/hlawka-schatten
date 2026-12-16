/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation1
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upAllocation1
def bernsteinList : List ℚ := [(692903903787 / 62500000000000), (1060938961567 / 19531250000000), (10982578442761 / 117187500000000), (41235827067121 / 312500000000000), (372441785840923 / 2187500000000000), (137383329242359 / 656250000000000), (272930713675477 / 1093750000000000), (18185541725227 / 62500000000000), (312849201805433 / 937500000000000), (29521283585463 / 78125000000000), (6621460215197 / 15625000000000)]
def coefficient (i : Fin 11) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 10 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 10 coefficient,
    ← of_bernstein_from 10 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 10 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 11,
    ((692903903787 / 62500000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((692903903787 / 62500000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 10 coefficient
    (692903903787 / 62500000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((692903903787 / 62500000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upAllocation1) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upAllocation1) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (692903903787 / 62500000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation1
