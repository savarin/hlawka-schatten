/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AllExponents.FromCritical
public import HlawkaSchatten.BelowExponent.Complete

/-!
# Constant one from `p = 1` to the critical exponent

The library's critical endpoint discharges the hypothesis `hW` of `FromCritical`.
-/

@[expose] public section

namespace HlawkaSchatten.AllExponents

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.BelowExponent

/-- Hlawka with constant one at `p = log 3 / log (3 / 2)`, every real dimension. -/
theorem hlawka_at_pW (n : ℕ) :
    HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1 :=
  hlawka_holds_below_exponent _ two_lt_pW.le le_rfl n

/-- Target 1: real constant-one Hlawka for `1 ≤ p ≤ log 3 / log (3 / 2)`, every dimension. -/
theorem hlawka_one_le_of_le_pW :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 :=
  hlawka_one_le_of_le_pW_of_critical hlawka_at_pW

/-- Target 2: the cyclic constant is one for `1 ≤ p ≤ log 3 / log (3 / 2)`. -/
theorem cyclicConstant_eq_one_of_le_pW :
    ∀ p : ℝ, 1 ≤ p → p ≤ Real.log 3 / Real.log (3 / 2) → cyclicConstant p = 1 :=
  cyclicConstant_eq_one_of_le_pW_of_critical hlawka_at_pW

/-- Target 4: the complex least constant is the cyclic constant for every `p ≥ 1`, given the
public complex theorem for `p ≥ 2` (`H2`) and the public real-to-complex transfer (`HR`). -/
theorem complex_isLeast_of_public
    (H2 : ∀ p : ℝ, 2 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p))
    (HR : ∀ p : ℝ, 1 < p → HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) →
      IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p)) :
    ∀ p : ℝ, 1 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) :=
  complex_isLeast_of_public_of_critical hlawka_at_pW H2 HR

end HlawkaSchatten.AllExponents
