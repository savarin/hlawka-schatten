/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallR
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loSmallR
def bernsteinList : List ℚ := [(7216425920239698931946774372788603227147 / 3906250000000000000000000000000000000000), (4208805098961138177406938487673412230331 / 2685546875000000000000000000000000000000), (70218354445911009789218661468990711741147 / 53710937500000000000000000000000000000000), (14447744080137808284206094579214359721823 / 13427734375000000000000000000000000000000), (188994236119235133315920475716911286349519 / 214843750000000000000000000000000000000000), (13599043549891866329853452995127189484593 / 18798828125000000000000000000000000000000), (8343459436614403559178054553760915939319 / 13671875000000000000000000000000000000000), (581948026497516395697818061756617660527 / 1074218750000000000000000000000000000000), (111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000), (57699140325699198838525441872774491961 / 107421875000000000000000000000000000000), (51376600862511310094465754147933 / 85937500000000000000000000000000), (21808993338748602069356331 / 31250000000000000000000000)]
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
    ((111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 11 coefficient
    (111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loSmallR) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loSmallR) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (111240869450573177967431168287121581007601 / 214843750000000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSmallR
