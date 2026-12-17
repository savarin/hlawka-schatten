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

end HlawkaSchatten.AllExponents
