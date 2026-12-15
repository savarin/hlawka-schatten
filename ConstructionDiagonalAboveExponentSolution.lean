/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent

/-! # Sharp Hlawka constants for finite real coordinate norms (Solution)
The two statements are the approved Challenge statements. The library proof includes
the critical exponent, every finite real exponent above it, and dimension zero.
The least-constant statement includes every exponent at least two and dimension at least three.
-/
@[expose] public section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.LpThreshold

/-- The cyclic constant bounds the Hlawka deficit above the critical exponent,
including the endpoint, in every finite real dimension. -/
theorem hlawka_cyclic_above_exponent :
    ∀ p : ℝ, Real.log 3 / Real.log (3 / 2) ≤ p → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp n
  exact AboveExponent.FullRange.cyclic_hlawka hp n

/-- For every finite real exponent at least two and real dimension at least
three, the least Hlawka constant is the maximum of one and the cyclic constant. -/
theorem best_constant_every_exponent :
    ∀ p : ℝ, 2 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
        (max 1 (cyclicConstant p)) := by
  intro p hp n hn
  exact AboveExponent.FullRange.least_constant hp hn

end HlawkaSchatten.LpThreshold
