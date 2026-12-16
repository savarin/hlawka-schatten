/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpGuard
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upGuard
def bernsteinList : List ℚ := [(97630454449946737533743898828571882419 / 2500000000000000000000000000000000000000), (5415531634224417857259202374304707804579 / 190000000000000000000000000000000000000000), (5774831285079930297816672406662772814057 / 285000000000000000000000000000000000000000), (11286198316832184083706946071397488506617 / 807500000000000000000000000000000000000000), (2658481973248296644018083499715038833003 / 285000000000000000000000000000000000000000), (114723205582735413861683096763350159873 / 19000000000000000000000000000000000000000), (131183613451292721161029408587963222683497 / 33915000000000000000000000000000000000000000), (19401237532862061367224919662104713660189 / 7410000000000000000000000000000000000000000), (50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000), (1048211877114630919125602892377543746158291 / 461890000000000000000000000000000000000000000), (681649641439185216715345966324976288956061 / 230945000000000000000000000000000000000000000), (258796749368529610206452624405293126483717 / 62985000000000000000000000000000000000000000), (18892312278728862787633439570305310086171 / 3315000000000000000000000000000000000000000), (130502705160870657825872030782052299929739 / 16957500000000000000000000000000000000000000), (146532962958403186678276196757206215069517 / 14535000000000000000000000000000000000000000), (124390255117951263849235995459912203412271 / 9690000000000000000000000000000000000000000), (38598441261189707259137040374400646223597 / 2422500000000000000000000000000000000000000), (1321434202363910788168427684135109146231 / 68400000000000000000000000000000000000000), (435276903652630134208174148160756718551 / 19000000000000000000000000000000000000000), (1328529212170892918831741721075083277 / 50000000000000000000000000000000000000)]
def coefficient (i : Fin 20) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 19 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 19 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 19 coefficient,
    ← of_bernstein_from 19 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 19 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 19 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 19 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 20,
    ((50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 19 coefficient
    (50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upGuard) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upGuard) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (50244639283490454387272509502460006627781 / 23619375000000000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpGuard
