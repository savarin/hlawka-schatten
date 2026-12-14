/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection

/-! # Putting the actual complementary pair diagonal first preserves the physical costs -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

def cyclicCoordinates (i : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v i, v (projectionNext i), v (projectionPrev i)]

theorem cyclicCoordinates_powerSum (p : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) :
    powerSum p (cyclicCoordinates i v) = powerSum p v := by
  change (∑ m : Fin 3, |cyclicCoordinates i v m|^p) = ∑ m : Fin 3, |v m|^p
  fin_cases i <;> simp [cyclicCoordinates, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem cyclicCoordinates_norm (p : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) :
    lpNorm p (cyclicCoordinates i v) = lpNorm p v := by
  change powerSum p (cyclicCoordinates i v)^(1/p) = powerSum p v^(1/p)
  rw [cyclicCoordinates_powerSum]

theorem cyclicCoordinates_support (p : ℝ) (i : Fin 3) (v w : Fin 3 → ℝ) :
    normSupportDefect p (cyclicCoordinates i v) (cyclicCoordinates i w) = normSupportDefect p v w := by
  unfold normSupportDefect
  rw [cyclicCoordinates_norm, cyclicCoordinates_norm]
  congr 1
  fin_cases i <;> simp [cyclicCoordinates, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem cyclicCoordinates_smul (i : Fin 3) (a : ℝ) (v : Fin 3 → ℝ) :
    cyclicCoordinates i (a • v) = a • cyclicCoordinates i v := by
  ext m
  fin_cases m <;> rfl

end HlawkaSchatten.AboveExponent
