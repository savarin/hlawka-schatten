/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SharedEvaluation
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoShortdisc
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def checkedCoefficients : List ℚ := Data.mainCoefficients .loShortdisc
def bernsteinList : List ℚ := [(11086575962301579438339414979 / 8813476562500000000000000000000), (403810352021266369423724916737689 / 189525000000000000000000000000000000), (109190141268292564164348461735971 / 38902500000000000000000000000000000), (6964881298037342364586200627791603 / 2111850000000000000000000000000000000), (49031717427230766388311013113863033 / 13551037500000000000000000000000000000), (153780095284822107949356230388034919 / 40653112500000000000000000000000000000), (232121138025510468358212182582184017 / 60979668750000000000000000000000000000), (258150248947724580638182703600167493 / 69691050000000000000000000000000000000), (212752997330331911903243435418127003 / 60979668750000000000000000000000000000), (1508145193484833690894127046540837 / 475475000000000000000000000000000000), (112279077467030619781539378251669777 / 40653112500000000000000000000000000000), (33482526957417683991352279421695681 / 14782950000000000000000000000000000000), (2074355874267979079910358486538981 / 1231912500000000000000000000000000000), (1808540611675090433863916934431 / 1776796875000000000000000000000000), (1665363249189293525164023007 / 6345703125000000000000000000000)]
def coefficient (i : Fin 15) : ℚ := bernsteinList[i.val]?.getD 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 14 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by decide +kernel
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 14 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 14 coefficient,
    ← of_bernstein_from 14 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 14 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 14 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 14 0 (List.ofFn coefficient)) 0
theorem coefficient_bounds : ∀ i : Fin 15,
    ((1665363249189293525164023007 / 6345703125000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1665363249189293525164023007 / 6345703125000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 14 coefficient
    (1665363249189293525164023007 / 6345703125000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((1665363249189293525164023007 / 6345703125000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .loShortdisc) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .loShortdisc) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1665363249189293525164023007 / 6345703125000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoShortdisc
