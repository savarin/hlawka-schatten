/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyVarianceReduction
public import HlawkaSchatten.AboveExponent.Calculus.EntropyTwoSize

/-!
# The original full closed-simplex three-point variance bound

The domination point and its two-size comparison are supplied internally
by the actual preceding theorems, without an additional variance premise.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

/-- The three-point logarithmic variance bound includes the whole closed probability simplex. -/
theorem threeEntropy_logVariance_le (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∑ i, r i * (Real.log (r i) + threeEntropy r) ^ 2 ≤ (4 / 5 : ℝ) := by
  obtain ⟨s, hsnonneg, hssum, htwo, hdom⟩ := threeEntropy_variance_dominated_by_two_values r hr hs
  exact hdom.trans (threeEntropy_logVariance_le_of_two_values s hsnonneg hssum htwo)

end HlawkaSchatten.AboveExponent
