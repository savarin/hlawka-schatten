/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.FiniteRange
public import HlawkaSchatten.AboveExponent.UpperRay.RayActualCloseV2

/-! # Sharp diagonal Hlawka constants for every finite real exponent
The finite range and the analytic upper ray meet at the included exponent `17 / 4`.
The least-constant statement also includes the constant-one range below the threshold.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.FullRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem reciprocal_lower {p : ℝ} (hp : criticalExponent < p) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  by_cases hfinite : p ≤ (17 / 4 : ℝ)
  · exact FiniteRange.reciprocal_lower hp hfinite
  · exact UpperRay.ray_actual_reciprocal_lower (le_of_not_ge hfinite)

theorem cyclic_hlawka {p : ℝ} (hp : criticalExponent ≤ p) (n : ℕ) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  rcases lt_or_eq_of_le hp with hstrict | heq
  · exact cyclic_hlawka_of_reciprocal_lower hstrict (reciprocal_lower hstrict)
  · rw [← heq, cyclicConstant_criticalExponent]
    exact hlawka_at_criticalExponent n

theorem least_constant {p : ℝ} (hp : 2 ≤ p) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {C : ℝ | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
      (max 1 (cyclicConstant p)) := by
  by_cases hbelow : p ≤ criticalExponent
  · exact isLeast_max_one_cyclicConstant_below hp hbelow hn
  · exact isLeast_max_one_cyclicConstant_of_admissible (by linarith only [hp]) hn
      (cyclic_hlawka (le_of_not_ge hbelow) n)

end HlawkaSchatten.AboveExponent.FullRange
