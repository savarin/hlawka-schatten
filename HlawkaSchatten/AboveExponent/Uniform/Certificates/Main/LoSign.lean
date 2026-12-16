/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSign
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loSign
def bernsteinList : List ℚ := [(387549336414346691863 / 390625000000000000000), (118631264365749958331079 / 125000000000000000000000), (34012906617616189604731 / 37500000000000000000000), (21671640033113145257267 / 25000000000000000000000), (5182692502537857914099 / 6250000000000000000000), (1251314960328754809806069 / 1575000000000000000000000), (1001142647000138703164743 / 1312500000000000000000000), (275254976582603459594077 / 375000000000000000000000), (99546126752637604205819 / 140625000000000000000000), (85480365742587198752231 / 125000000000000000000000), (1652805739439795431617 / 2500000000000000000000)]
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
    ((1652805739439795431617 / 2500000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1652805739439795431617 / 2500000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 10 coefficient
    (1652805739439795431617 / 2500000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1652805739439795431617 / 2500000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loSign) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loSign) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1652805739439795431617 / 2500000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSign
