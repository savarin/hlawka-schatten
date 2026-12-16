/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallJ
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upSmallJ
def bernsteinList : List ℚ := [(69490167524871306919745611000231 / 840000000000000000000000000000000), (3510111723831840152980258061433943 / 36000000000000000000000000000000000), (4417924269321152377250799550982581 / 35280000000000000000000000000000000), (403875635174797083495669249108971281 / 2548000000000000000000000000000000000), (556023954344000936115469100454033553 / 2866500000000000000000000000000000000), (1289397412298428222890754335497462401 / 5605600000000000000000000000000000000), (21265395963767795758581746324715043 / 80080000000000000000000000000000000), (32394658694215533587299138002096847411 / 108108000000000000000000000000000000000), (8965536321645757874109210501275739443 / 27027000000000000000000000000000000000), (2764373090295850845119022606988133809 / 7644000000000000000000000000000000000), (893270398951737672639762838402832113 / 2293200000000000000000000000000000000), (9526154179003714673418694462342158769 / 22932000000000000000000000000000000000), (6990996923727319772188957935922673 / 15925000000000000000000000000000000), (162343675183711984283394551955416447 / 352800000000000000000000000000000000), (805558514540200098712452745855891 / 1680000000000000000000000000000000), (111201825885600609017236090740763 / 224000000000000000000000000000000)]
def coefficient (i : Fin 16) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 15 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 15 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 15 coefficient,
    ← of_bernstein_from 15 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 15 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 15 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 15 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 16,
    ((69490167524871306919745611000231 / 840000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((69490167524871306919745611000231 / 840000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 15 coefficient
    (69490167524871306919745611000231 / 840000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((69490167524871306919745611000231 / 840000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upSmallJ) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upSmallJ) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (69490167524871306919745611000231 / 840000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallJ
