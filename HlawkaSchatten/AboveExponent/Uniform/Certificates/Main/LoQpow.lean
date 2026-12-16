/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQpow
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loQpow
def bernsteinList : List ℚ := [(423648703133119 / 250000000000000000), (170862956859253 / 39062500000000000), (8524111714247503 / 1250000000000000000), (113218988009789 / 12500000000000000), (13889155880563867 / 1250000000000000000), (12999999163 / 1000000000000)]
def coefficient (i : Fin 6) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 5 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 5 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 5 coefficient,
    ← of_bernstein_from 5 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 5 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 5 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 5 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 6,
    ((423648703133119 / 250000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((423648703133119 / 250000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 5 coefficient
    (423648703133119 / 250000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((423648703133119 / 250000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loQpow) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loQpow) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (423648703133119 / 250000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQpow
