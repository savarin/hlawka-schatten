/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.CoefficientArithmetic
/-! Unconditional zero padding and exact substitution; neither operation changes a domain by rounding. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialCoefficientArithmetic
open PolynomialBernstein

theorem of_replicate_zero (n : ℕ) :
    ofPowerCoeffs (List.replicate n (0 : ℚ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ofPowerCoeffs, ih]

theorem of_append_zeros (cs : List ℚ) (n : ℕ) :
    ofPowerCoeffs (cs ++ List.replicate n (0 : ℚ)) = ofPowerCoeffs cs := by
  induction cs with
  | nil => simpa only [List.nil_append, ofPowerCoeffs] using of_replicate_zero n
  | cons q qs ih => simp only [List.cons_append, ofPowerCoeffs, ih]

def composeCoefficients : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | q :: qs, inner => addCoefficients [q] (multiplyCoefficients inner (composeCoefficients qs inner))

theorem analysisValue_compose (cs inner : List ℚ) (x : ℝ) :
    analysisValue (composeCoefficients cs inner) x = analysisValue cs (analysisValue inner x) := by
  induction cs with
  | nil => rfl
  | cons q qs ih =>
      simp only [composeCoefficients, analysisValue_add, analysisValue_multiply, analysisValue, ih,
        mul_zero, add_zero]

end HlawkaSchatten.AboveExponent.Uniform.PolynomialCoefficientArithmetic
