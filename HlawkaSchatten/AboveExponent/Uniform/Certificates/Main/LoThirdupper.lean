/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoThirdupper
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loThirdupper
def bernsteinList : List ℚ := [(592671845088438990167087 / 2929687500000000000000000), (209188597995699538396026337 / 1125000000000000000000000000), (116997147659305816230862241 / 687500000000000000000000000), (3200627756424825037986241043 / 20625000000000000000000000000), (6547146020390245034176621499 / 46406250000000000000000000000), (950039560836924116382086729 / 7425000000000000000000000000), (5015969694879575566542805589 / 43312500000000000000000000000), (1294891570576340268639098153 / 12375000000000000000000000000), (2190056309714266532396235539 / 23203125000000000000000000000), (350512529001864655813341841 / 4125000000000000000000000000), (953601452282297037291923 / 12500000000000000000000000), (3068915288791022614917503 / 45000000000000000000000000), (5676110483132664073252271 / 93750000000000000000000000)]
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
    ((5676110483132664073252271 / 93750000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((5676110483132664073252271 / 93750000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 12 coefficient
    (5676110483132664073252271 / 93750000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((5676110483132664073252271 / 93750000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loThirdupper) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loThirdupper) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (5676110483132664073252271 / 93750000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoThirdupper
