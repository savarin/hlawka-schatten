/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoAllocation2
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loAllocation2
def bernsteinList : List ℚ := [(169911862689 / 2441406250000), (1976422264539 / 19531250000000), (10418772287637 / 78125000000000), (2657003690967 / 15625000000000), (292935931423341 / 1367187500000000), (73207102655073 / 273437500000000), (5163974101311 / 15625000000000), (31317287129757 / 78125000000000), (9283242337083 / 19531250000000)]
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
    ((169911862689 / 2441406250000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((169911862689 / 2441406250000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 8 coefficient
    (169911862689 / 2441406250000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((169911862689 / 2441406250000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loAllocation2) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loAllocation2) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (169911862689 / 2441406250000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoAllocation2
