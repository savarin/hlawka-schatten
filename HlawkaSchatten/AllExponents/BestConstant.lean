/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AllExponents.ConstantOne
public import HlawkaSchatten.AboveExponent.FullRange

/-!
# The least real Hlawka constant for every exponent at least one

Up to `log 3 / log (3 / 2)` the constant is one: it is admissible, and the triple `u, -u, 0`
forces every admissible constant to be at least one. Above the threshold the existing
above-exponent theorem applies.
-/

@[expose] public section

namespace HlawkaSchatten.AllExponents

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- Target 3: `best_constant_every_exponent` with `2 ≤ p` weakened to `1 ≤ p`. -/
theorem best_constant_every_exponent :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
        (max 1 (cyclicConstant p)) := by
  intro p hp n hn
  by_cases hW : p ≤ Real.log 3 / Real.log (3 / 2)
  · rw [cyclicConstant_eq_one_of_le_pW p hp hW, max_self]
    exact ⟨hlawka_one_le_of_le_pW p hp hW n,
      fun C hC => AboveExponent.one_le_of_real_constant (by linarith) hn hC⟩
  · exact AboveExponent.FullRange.least_constant (by linarith [two_lt_pW, not_le.mp hW]) hn

/-- The cyclic constant is at least one for every exponent at least one. -/
theorem one_le_cyclicConstant_of_one_le {p : ℝ} (hp : 1 ≤ p) : 1 ≤ cyclicConstant p := by
  rcases hp.eq_or_lt with rfl | hp1
  · rw [cyclicConstant_one]
  · exact one_le_cyclicConstant hp1

/-- `best_constant_every_exponent` with `max 1 (cyclicConstant p)` written as `cyclicConstant p`. -/
theorem real_hlawka_least :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C} (cyclicConstant p) := by
  intro p hp n hn
  have h := best_constant_every_exponent p hp n hn
  rwa [max_eq_right (one_le_cyclicConstant_of_one_le hp)] at h

end HlawkaSchatten.AllExponents
