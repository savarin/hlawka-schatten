/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Rat.Cast.Order

/-! The exact shifted-Chebyshev coefficient norm used for uniform residual bounds. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

noncomputable def shiftedChebyshevValue (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2*x-1)

noncomputable def chebyshevSumFrom : ℕ → List ℚ → ℝ → ℝ
  | _, [], _ => 0
  | n, q :: qs, x => (q : ℝ)*shiftedChebyshevValue n x + chebyshevSumFrom (n+1) qs x

def rationalCoefficientNorm : List ℚ → ℚ
  | [] => 0
  | q :: qs => |q| + rationalCoefficientNorm qs

theorem shiftedChebyshevValue_abs_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |shiftedChebyshevValue n x| ≤ 1 := by
  exact Polynomial.Chebyshev.abs_eval_T_real_le_one (n : ℤ)
    (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- No trigonometric evaluation or sampled bound enters the residual certificate. -/
theorem chebyshevSumFrom_abs_le (cs : List ℚ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |chebyshevSumFrom n cs x| ≤ (rationalCoefficientNorm cs : ℝ) := by
  induction cs generalizing n with
  | nil => simp [chebyshevSumFrom, rationalCoefficientNorm]
  | cons q qs ih =>
      calc
        _ ≤ |(q : ℝ)*shiftedChebyshevValue n x| + |chebyshevSumFrom (n+1) qs x| :=
          abs_add_le _ _
        _ = |(q : ℝ)| * |shiftedChebyshevValue n x| + |chebyshevSumFrom (n+1) qs x| := by
          rw [abs_mul]
        _ ≤ |(q : ℝ)| * 1 + (rationalCoefficientNorm qs : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (shiftedChebyshevValue_abs_le_one hx n)
            (abs_nonneg _)) (ih (n+1))
        _ = (rationalCoefficientNorm (q :: qs) : ℝ) := by
          simp [rationalCoefficientNorm]

end HlawkaSchatten.AboveExponent.Uniform
