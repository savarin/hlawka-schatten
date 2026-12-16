/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoPowerMax
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loPowerMax
def bernsteinList : List ℚ := [(23282361713063 / 3906250000000000), (3565761167848091 / 625000000000000000), (19675425872019227 / 3750000000000000000), (46526706624158813 / 10000000000000000000), (210304476148753541 / 52500000000000000000), (213206521313079563 / 63000000000000000000), (149421034349315347 / 52500000000000000000), (72760617474073189 / 30000000000000000000), (2669179485437663 / 1250000000000000000), (4939302852680013 / 2500000000000000000), (485131551 / 250000000000)]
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
    ((485131551 / 250000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((485131551 / 250000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 10 coefficient
    (485131551 / 250000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((485131551 / 250000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loPowerMax) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loPowerMax) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (485131551 / 250000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoPowerMax
