/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpTotal
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upTotal
def bernsteinList : List ℚ := [(4744497367216938651826141 / 15000000000000000000000000), (274618791156516447092003683 / 1000000000000000000000000000), (60302987596104603230452359631 / 252000000000000000000000000000), (18995961680952247889023389709 / 91000000000000000000000000000), (49644892492120645682063442889 / 273000000000000000000000000000), (81246414244255759977023517071 / 514800000000000000000000000000), (326988236967108400719680678119 / 2402400000000000000000000000000), (299422429758493760509956580237 / 2574000000000000000000000000000), (94794982483195680938777909213 / 965250000000000000000000000000), (1093660366818540986255066539 / 13406250000000000000000000000), (22760554327905272531962760881 / 343200000000000000000000000000), (1648737225444557176266990683 / 31500000000000000000000000000), (3600540538710885802207390819 / 91000000000000000000000000000), (55807932198976185082260783 / 2000000000000000000000000000), (620227894679220986217775913 / 36000000000000000000000000000), (8835304706796839072291039 / 1200000000000000000000000000)]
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
    ((8835304706796839072291039 / 1200000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((8835304706796839072291039 / 1200000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 15 coefficient
    (8835304706796839072291039 / 1200000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((8835304706796839072291039 / 1200000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upTotal) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upTotal) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (8835304706796839072291039 / 1200000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpTotal
