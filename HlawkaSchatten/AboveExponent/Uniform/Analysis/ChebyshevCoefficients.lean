/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Coefficients
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Chebyshev

/-! Computable ordinary-Rat coefficient identities, interpreted in the existing Chebyshev basis. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

def shiftedChebyshevCoefficientPair : ℕ → List ℚ × List ℚ
  | 0 => ([1], [-1, 2])
  | n+1 =>
      let p := shiftedChebyshevCoefficientPair n
      (p.2, subtractCoefficients (multiplyCoefficients [-2, 4] p.2) p.1)

def chebyshevSumCoefficientsFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, q :: qs =>
      addCoefficients (scaleCoefficients q (shiftedChebyshevCoefficientPair n).1)
        (chebyshevSumCoefficientsFrom (n+1) qs)

theorem shiftedChebyshevValue_recurrence (n : ℕ) (x : ℝ) :
    shiftedChebyshevValue (n+2) x =
      (4*x-2)*shiftedChebyshevValue (n+1) x - shiftedChebyshevValue n x := by
  simp only [shiftedChebyshevValue, Nat.cast_add, Nat.cast_ofNat]
  rw [Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

theorem analysisValue_shiftedChebyshevCoefficientPair (n : ℕ) (x : ℝ) :
    analysisValue (shiftedChebyshevCoefficientPair n).1 x = shiftedChebyshevValue n x ∧
      analysisValue (shiftedChebyshevCoefficientPair n).2 x = shiftedChebyshevValue (n+1) x := by
  induction n with
  | zero =>
      simp [shiftedChebyshevCoefficientPair, shiftedChebyshevValue, analysisValue]
      ring
  | succ n ih =>
      constructor
      · exact ih.2
      · simp only [shiftedChebyshevCoefficientPair, analysisValue_subtract,
          analysisValue_multiply, ih.1, ih.2]
        rw [shiftedChebyshevValue_recurrence]
        simp only [analysisValue, Rat.cast_neg, Rat.cast_ofNat]
        ring

theorem analysisValue_chebyshevSumCoefficientsFrom (n : ℕ) (cs : List ℚ) (x : ℝ) :
    analysisValue (chebyshevSumCoefficientsFrom n cs) x = chebyshevSumFrom n cs x := by
  induction cs generalizing n with
  | nil => rfl
  | cons q qs ih =>
      simp only [chebyshevSumCoefficientsFrom, analysisValue_add, analysisValue_scale,
        (analysisValue_shiftedChebyshevCoefficientPair n x).1, ih, chebyshevSumFrom]

/-- A paid finite coefficient-list identity supplies the whole-interval real residual bound. -/
theorem analysisValue_abs_le_of_chebyshev_identity
    {ps cs : List ℚ} (h : ps = chebyshevSumCoefficientsFrom 0 cs)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |analysisValue ps x| ≤ (rationalCoefficientNorm cs : ℝ) := by
  rw [h, analysisValue_chebyshevSumCoefficientsFrom]
  exact chebyshevSumFrom_abs_le cs 0 hx

end HlawkaSchatten.AboveExponent.Uniform
