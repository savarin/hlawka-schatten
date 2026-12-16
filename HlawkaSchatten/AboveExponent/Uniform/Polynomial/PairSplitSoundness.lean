/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Coefficients
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.QuadraticBarrier
/-! The reviewed split rule, composed over the reals; no expanded final-product certificate. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialPairSplit

theorem large_positive {v A1 A2 E W d : ℝ}
    (hA1 : 0 ≤ A1) (hE : 0 < E) (hd : 0 < d)
    (hfirst : 0 < W * E - A1) (hsecond : 0 < 4*v*A2-d*W^2) :
    0 < 4*v*A2*E^2-d*A1^2 := by
  exact quadratic_barrier_positive hA1 hE hd hfirst hsecond

/-- Interpretation of the EXISTING original product expression, with abstract coefficient inputs.
The proof never computes a closed expanded product or tests its high-degree coefficient array. -/
theorem original_product_value (v z a1 a2 e b : List ℚ) (T : ℚ) (x : ℝ) :
    analysisValue
      (subtractCoefficients
        (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients v [4]) a2)
          (multiplyCoefficients e (multiplyCoefficients e [1])))
        (multiplyCoefficients
          (multiplyCoefficients
            (multiplyCoefficients z (multiplyCoefficients a1 (multiplyCoefficients a1 [1]))) b) [T])) x =
      4*analysisValue v x*analysisValue a2 x*(analysisValue e x)^2-
        (analysisValue z x*analysisValue b x*(T : ℝ))*(analysisValue a1 x)^2 := by
  simp only [analysisValue_subtract, analysisValue_multiply, analysisValue,
    Rat.cast_ofNat, Rat.cast_one, mul_zero, add_zero]
  ring

theorem first_value (w e a1 : List ℚ) (x : ℝ) :
    analysisValue (subtractCoefficients (multiplyCoefficients w e) a1) x =
      analysisValue w x*analysisValue e x-analysisValue a1 x := by
  rw [analysisValue_subtract, analysisValue_multiply]

theorem second_value (v a2 z b w : List ℚ) (T : ℚ) (x : ℝ) :
    analysisValue
      (subtractCoefficients (scaleCoefficients 4 (multiplyCoefficients v a2))
        (scaleCoefficients T (multiplyCoefficients (multiplyCoefficients z b)
          (multiplyCoefficients w w)))) x =
      4*analysisValue v x*analysisValue a2 x-
        (analysisValue z x*analysisValue b x*(T : ℝ))*(analysisValue w x)^2 := by
  simp only [analysisValue_subtract, analysisValue_scale, analysisValue_multiply, Rat.cast_ofNat]
  ring

end HlawkaSchatten.AboveExponent.Uniform.PolynomialPairSplit
