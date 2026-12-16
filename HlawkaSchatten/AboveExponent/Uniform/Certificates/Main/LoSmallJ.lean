/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallJ
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loSmallJ
def bernsteinList : List ℚ := [(185443208784620571123315192651861813 / 1953125000000000000000000000000000000), (2792220238833976000929369139090444101 / 25390625000000000000000000000000000000), (1350799277191420477167610247746431981 / 10910034179687500000000000000000000000), (17949296622585044953000446819474383237 / 130920410156250000000000000000000000000), (209942266958492790184975672729938275431 / 1396484375000000000000000000000000000000), (320403426411534264371493942765556848289 / 1955078125000000000000000000000000000000), (7907686337333374238512938326934424573 / 44433593750000000000000000000000000000), (201809596910077518627586983801492436327 / 1047363281250000000000000000000000000000), (871453608070198333491573319697084128381 / 4189453125000000000000000000000000000000), (24043510185454529876070231294673510487 / 107421875000000000000000000000000000000), (16751153295253016034735078282073 / 69824218750000000000000000000000), (103987670303998506483181601 / 406250000000000000000000000)]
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
    ((185443208784620571123315192651861813 / 1953125000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((185443208784620571123315192651861813 / 1953125000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 11 coefficient
    (185443208784620571123315192651861813 / 1953125000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((185443208784620571123315192651861813 / 1953125000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loSmallJ) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loSmallJ) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (185443208784620571123315192651861813 / 1953125000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallJ
