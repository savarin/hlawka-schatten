/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Optimality.LowerBounds

/-! # An admissible cyclic constant is already the least constant

The opposite-vector and cyclic witnesses supply both necessary lower bounds.
Only admissibility remains to be supplied by the exponent-range proofs.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem isLeast_max_one_cyclicConstant_of_admissible {p : ℝ} (hp : 1 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (h : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p)) :
    IsLeast {C : ℝ | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
      (max 1 (cyclicConstant p)) := by
  constructor
  · simpa only [Set.mem_setOf_eq, max_eq_right (one_le_cyclicConstant hp)] using h
  · intro C hC
    exact max_one_cyclicConstant_le_of_real_constant hp hn hC

end HlawkaSchatten.AboveExponent
