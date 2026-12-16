/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation2
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upAllocation2
def bernsteinList : List ℚ := [(3265161542611 / 31250000000000), (159144990963199 / 375000000000000), (2181847430071061 / 2750000000000000), (8251232581989733 / 6875000000000000), (5051527620456547 / 3093750000000000), (12877079538730177 / 6187500000000000), (146515427050673869 / 57750000000000000), (2058461485279967 / 687500000000000), (277707220592347 / 80566406250000), (26746662255618141 / 6875000000000000), (7126578056862707 / 1650000000000000), (118167720973009 / 25000000000000), (19943410959543 / 3906250000000)]
def coefficient (i : Fin 13) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 12 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 12 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 12 coefficient,
    ← of_bernstein_from 12 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 12 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 12 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 12 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 13,
    ((3265161542611 / 31250000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((3265161542611 / 31250000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 12 coefficient
    (3265161542611 / 31250000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((3265161542611 / 31250000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upAllocation2) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upAllocation2) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (3265161542611 / 31250000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpAllocation2
