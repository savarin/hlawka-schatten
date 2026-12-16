/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.ListBlocks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Data
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Identity0
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Identity1
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Identity2
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Bounds
/-! A quantitative closed-interval sign with all coefficient/identity obligations paid. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem identity_coefficients :
    checkedCoefficients ++ List.replicate 0 (0 : ℚ) =
      bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient) ++
        List.replicate 0 (0 : ℚ) := by
  have h := PolynomialListBlocks.eq_of_three_blocks
    checkedCoefficients (bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient)) 18 18
    identity_block0 identity_block1
    (by simpa only [List.drop_drop] using identity_block2)
  simpa only [List.replicate_zero, List.append_nil] using h
theorem identity_polynomial : ofPowerCoeffs checkedCoefficients =
    PolynomialBernstein.bernsteinPolynomial 53 coefficient := by
  rw [← polynomial_bernstein_from_ofFn_self 53 coefficient,
    ← of_bernstein_from 53 0 (List.ofFn coefficient)]
  calc
    ofPowerCoeffs checkedCoefficients =
        ofPowerCoeffs (checkedCoefficients ++ List.replicate 0 (0 : ℚ)) :=
      (of_append_zeros checkedCoefficients 0).symm
    _ = ofPowerCoeffs
        (bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient) ++
          List.replicate 0 (0 : ℚ)) := congrArg ofPowerCoeffs identity_coefficients
    _ = ofPowerCoeffs (bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient)) :=
      of_append_zeros (bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient)) 0
theorem checked_lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((251703743881244850430610009258320885781083277633952477717589948994416289543108169750824853243603 / 15258789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ analysisValue checkedCoefficients x := by
  have h := PolynomialBernstein.eval_lower_bound checkedCoefficients 53 coefficient
    (251703743881244850430610009258320885781083277633952477717589948994416289543108169750824853243603 / 15258789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) identity_polynomial coefficient_bounds hx
  simpa only [sharedEvaluation_eq_analysisValue, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h
theorem lower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((251703743881244850430610009258320885781083277633952477717589948994416289543108169750824853243603 / 15258789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ analysisValue (Data.mainCoefficients .upCw) x := by
  exact checked_lower hx
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upCw) x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (251703743881244850430610009258320885781083277633952477717589948994416289543108169750824853243603 / 15258789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (lower hx)
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
