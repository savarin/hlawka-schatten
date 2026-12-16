/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalPayment
public import HlawkaSchatten.AboveExponent.Comparison.Reflection

/-! Reflection preserves each weighted square and both actual norm-support costs. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem reflected_projection_square (i : Fin 3) (c X Y : Fin 3 → ℝ) (n f : ℝ) :
    (∑ j, c j * (n * (reflectCoordinate i X j - reflectCoordinate i Y j) -
      f * reflectCoordinate i Y j) ^ 2) =
      ∑ j, c j * (n * (X j - Y j) - f * Y j) ^ 2 := by
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hji : j = i
  · simp only [reflectCoordinate, if_pos hji]
    ring
  · simp only [reflectCoordinate, if_neg hji]

theorem uniformPhysicalPayment_reflect (p A theta m n : ℝ) (i : Fin 3) (c X Y : Fin 3 → ℝ) :
    uniformPhysicalPayment p A theta m n c (reflectCoordinate i X) (reflectCoordinate i Y) ↔
      uniformPhysicalPayment p A theta m n c X Y := by
  simp only [uniformPhysicalPayment, reflected_projection_square,
    ← reflectCoordinate_smul, reflectCoordinate_support]

end HlawkaSchatten.AboveExponent.Uniform
