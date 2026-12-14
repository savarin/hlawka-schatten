/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalProjection

/-! # Reflecting the negative input diagonal preserves the actual physical costs -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

def reflectCoordinate (i : Fin 3) (x : Fin 3 → ℝ) (m : Fin 3) : ℝ :=
  if m=i then -x m else x m

theorem reflectCoordinate_powerSum (p : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    powerSum p (reflectCoordinate i x) = powerSum p x := by
  unfold powerSum
  apply Finset.sum_congr rfl
  intro m _hm
  by_cases h : m=i <;> simp [reflectCoordinate, h]

theorem reflectCoordinate_norm (p : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    lpNorm p (reflectCoordinate i x) = lpNorm p x := by
  change powerSum p (reflectCoordinate i x)^(1/p) = powerSum p x^(1/p)
  rw [reflectCoordinate_powerSum]

theorem reflectCoordinate_support (p : ℝ) (i : Fin 3) (x y : Fin 3 → ℝ) :
    normSupportDefect p (reflectCoordinate i x) (reflectCoordinate i y) = normSupportDefect p x y := by
  unfold normSupportDefect
  rw [reflectCoordinate_norm, reflectCoordinate_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _hm
  by_cases h : m=i
  · simp only [reflectCoordinate, if_pos h, neg_div, powerGradient_neg, neg_mul_neg]
  · simp only [reflectCoordinate, if_neg h]

theorem reflectCoordinate_smul (i : Fin 3) (n : ℝ) (x : Fin 3 → ℝ) :
    reflectCoordinate i (n • x) = n • reflectCoordinate i x := by
  ext m
  by_cases h : m=i <;> simp [reflectCoordinate, h, mul_neg]

theorem reflectCoordinate_involutive (i : Fin 3) (x : Fin 3 → ℝ) :
    reflectCoordinate i (reflectCoordinate i x) = x := by
  ext m
  by_cases h : m=i <;> simp [reflectCoordinate, h]

end HlawkaSchatten.AboveExponent
