/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallR
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .upSmallR
def bernsteinList : List ℚ := [(7499545456515124834249373000033 / 40000000000000000000000000000000), (407881650688213540816995148217439 / 6400000000000000000000000000000000), (21330159086497129022740735233342277 / 384000000000000000000000000000000000), (105931193838326623157864525863289523 / 896000000000000000000000000000000000), (1318993961638394774779557278483083639 / 5824000000000000000000000000000000000), (1280587585052797753018227272565172649 / 3494400000000000000000000000000000000), (13550380696636004183390529382024823293 / 25625600000000000000000000000000000000), (12899794845054960315776627152888706821 / 18304000000000000000000000000000000000), (36511553594109309361264219647470566631 / 41184000000000000000000000000000000000), (2446046974137750168002145381574952217 / 2288000000000000000000000000000000000), (6410904930455067886929544208048844763 / 5125120000000000000000000000000000000), (667288351748680739468417615255182723 / 465920000000000000000000000000000000), (9384362651357619294192507908130061693 / 5824000000000000000000000000000000000), (6391948787086710147509637607090857 / 3584000000000000000000000000000000), (49818475923022258072821910662701593 / 25600000000000000000000000000000000), (86226290831059775467979218422827 / 40960000000000000000000000000000), (288081974541895262656787648941853 / 128000000000000000000000000000000)]
def coefficient (i : Fin 17) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 16 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 16 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 16 coefficient,
    ← of_bernstein_from 16 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 16 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 16 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 16 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 17,
    ((21330159086497129022740735233342277 / 384000000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((21330159086497129022740735233342277 / 384000000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 16 coefficient
    (21330159086497129022740735233342277 / 384000000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((21330159086497129022740735233342277 / 384000000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upSmallR) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upSmallR) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (21330159086497129022740735233342277 / 384000000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSmallR
