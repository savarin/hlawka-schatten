/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQdomain
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loQdomain
def bernsteinList : List ℚ := [(233051190344454761399 / 781250000000000000000), (53806064018096506111489 / 187500000000000000000000), (3234081666027076668613 / 11718750000000000000000), (116196445510637532283407 / 437500000000000000000000), (125993412598617900741077 / 492187500000000000000000), (973523196929823041042921 / 3937500000000000000000000), (523612394664699580781 / 2187500000000000000000), (130653088827139605918109 / 562500000000000000000000), (441024297637097192867 / 1953125000000000000000), (549313474748003902203 / 2500000000000000000000)]
def coefficient (i : Fin 10) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 9 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 9 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 9 coefficient,
    ← of_bernstein_from 9 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 9 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 9 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 9 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 10,
    ((549313474748003902203 / 2500000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((549313474748003902203 / 2500000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 9 coefficient
    (549313474748003902203 / 2500000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((549313474748003902203 / 2500000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loQdomain) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loQdomain) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (549313474748003902203 / 2500000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQdomain
