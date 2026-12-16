/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoGuard
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loGuard
def bernsteinList : List ℚ := [(861350055870868944093131345825122823364929 / 7812500000000000000000000000000000000000000), (975517995202623598554236352417008690487082837 / 9375000000000000000000000000000000000000000000), (401425580089871003210346321940771357814515199 / 4101562500000000000000000000000000000000000000), (1864093369493341315366590581733452265251300909 / 20312500000000000000000000000000000000000000000), (3050429909276873115331793326476959030335506033 / 35546875000000000000000000000000000000000000000), (21464444946309160141224905169383068365062018281 / 268125000000000000000000000000000000000000000000), (3642891538238192711515213887710676318661634011 / 48876953125000000000000000000000000000000000000), (69659693802237525450786770012526813232946755169 / 1005468750000000000000000000000000000000000000000), (734938282430003230253929123476694924219197883 / 11425781250000000000000000000000000000000000000), (186652816595433693233812746574797383633013611939 / 3128125000000000000000000000000000000000000000000), (309015592649151098595845137123456514082305269 / 5585937500000000000000000000000000000000000000), (7289165820713270684130024277335787535154824593 / 142187500000000000000000000000000000000000000000), (1687703603903001826036273549912089829790539511 / 35546875000000000000000000000000000000000000000), (115304675787669482496538863239912088289486769 / 2625000000000000000000000000000000000000000000), (19803444180129611896227017852675337029 / 488281250000000000000000000000000000000), (1865571610130434647333837072416979 / 50000000000000000000000000000000000)]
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
    ((1865571610130434647333837072416979 / 50000000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1865571610130434647333837072416979 / 50000000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 15 coefficient
    (1865571610130434647333837072416979 / 50000000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1865571610130434647333837072416979 / 50000000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loGuard) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loGuard) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1865571610130434647333837072416979 / 50000000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoGuard
