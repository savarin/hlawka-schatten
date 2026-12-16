/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpQdomain
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upQdomain
def bernsteinList : List ℚ := [(13803707388405595671129 / 62500000000000000000000), (137464527835559690209527 / 687500000000000000000000), (63789107980177271056803 / 343750000000000000000000), (452209992135426681868661 / 2578125000000000000000000), (577248748214094870885577 / 3437500000000000000000000), (212876120883995989585003 / 1312500000000000000000000), (142262435098180289187313 / 902343750000000000000000), (264798333541891389641109 / 1718750000000000000000000), (520057820325622770222563 / 3437500000000000000000000), (102604570884617422144771 / 687500000000000000000000), (50788785300474706321893 / 343750000000000000000000), (228810703271367792531 / 1562500000000000000000)]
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
    ((228810703271367792531 / 1562500000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((228810703271367792531 / 1562500000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 11 coefficient
    (228810703271367792531 / 1562500000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((228810703271367792531 / 1562500000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upQdomain) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upQdomain) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (228810703271367792531 / 1562500000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpQdomain
