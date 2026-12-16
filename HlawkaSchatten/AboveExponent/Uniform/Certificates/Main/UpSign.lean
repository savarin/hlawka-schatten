/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSign
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upSign
def bernsteinList : List ℚ := [(83306621620159952314857 / 125000000000000000000000), (239210915359852945930253 / 412500000000000000000000), (3588298401548131316904787 / 6875000000000000000000000), (14925242635445581070913659 / 30937500000000000000000000), (9376448907463258993531453 / 20625000000000000000000000), (18807419481243672586075273 / 43312500000000000000000000), (36284418650041439160235849 / 86625000000000000000000000), (12603915743673145345286431 / 30937500000000000000000000), (24710217783892670625480839 / 61875000000000000000000000), (4067197014185381785504093 / 10312500000000000000000000), (1615907502754042860654533 / 4125000000000000000000000), (73054932478814939652247 / 187500000000000000000000)]
def coefficient (i : Fin 12) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 11 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 11 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 11 coefficient,
    ← of_bernstein_from 11 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 11 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 11 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 11 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 12,
    ((73054932478814939652247 / 187500000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((73054932478814939652247 / 187500000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 11 coefficient
    (73054932478814939652247 / 187500000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((73054932478814939652247 / 187500000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upSign) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upSign) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (73054932478814939652247 / 187500000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSign
