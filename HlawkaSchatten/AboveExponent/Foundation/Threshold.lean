/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.CriticalExponent
public import HlawkaSchatten.AboveExponent.Optimality.LowerBounds
public import HlawkaSchatten.BelowExponent.Complete

/-!
# The registered closed endpoint

The registered lower-range theorem supplies constant one at the critical
exponent in every finite real dimension. The cyclic witness bounds its
maximum by one, while the existing cyclic lower bound gives the reverse.
No maximizer branch is selected at this endpoint.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The registered constant-one inequality at the closed critical endpoint. -/
theorem hlawka_at_criticalExponent :
    ∀ n : ℕ, HasHlawkaConstant (lpNorm criticalExponent : (Fin n → ℝ) → ℝ) 1 := by
  intro n
  exact BelowExponent.hlawka_holds_below_exponent criticalExponent two_lt_criticalExponent.le
    (by unfold criticalExponent; exact le_rfl) n

/-- At the critical endpoint the cyclic maximum is exactly one. -/
theorem cyclicConstant_criticalExponent : cyclicConstant criticalExponent = 1 := by
  have hp : 1 < criticalExponent := by linarith [two_lt_criticalExponent]
  exact le_antisymm
    (cyclicConstant_le_of_real_constant hp (n := 3) (by norm_num) (hlawka_at_criticalExponent 3))
    (one_le_cyclicConstant hp)

end HlawkaSchatten.AboveExponent
