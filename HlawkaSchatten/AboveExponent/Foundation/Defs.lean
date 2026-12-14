/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The cost form of the Hlawka inequality

Write `S` for the sum of the three input sizes, `T` for the total size and
`P` for the sum of the pair sizes. The two deficits are `S - T` and `2S - P`.
For a positive reciprocal constant `l`, the Hlawka inequality is therefore
equivalent to the cost bound `P ≤ (2 - l) S + l T`.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

section CostForm

variable {E : Type*} [Add E]

/-- The sum of the three input sizes. -/
def inputSizeSum (size : E → ℝ) (x y z : E) : ℝ :=
  size x + size y + size z

/-- The sum of the three pair sizes. -/
def pairSizeSum (size : E → ℝ) (x y z : E) : ℝ :=
  size (x + y) + size (x + z) + size (y + z)

/-- The triple deficit in cost notation. -/
theorem tripleGap_eq_cost (size : E → ℝ) (x y z : E) :
    tripleGap size x y z = inputSizeSum size x y z - size (x + y + z) := rfl

/-- Each input occurs twice in the sum of the pair deficits. -/
theorem pairGapSum_eq_cost (size : E → ℝ) (x y z : E) :
    pairGapSum size x y z = 2 * inputSizeSum size x y z - pairSizeSum size x y z := by
  unfold pairGapSum pairGap inputSizeSum pairSizeSum
  ring

/-- A positive reciprocal constant converts the deficit inequality into a cost bound. -/
theorem hlawka_iff_cost (size : E → ℝ) {l : ℝ} (hl : 0 < l) :
    HasHlawkaConstant size (1 / l) ↔
      ∀ x y z, pairSizeSum size x y z ≤
        (2 - l) * inputSizeSum size x y z + l * size (x + y + z) := by
  constructor
  · intro h x y z
    have ht := h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost] at ht
    have hd : inputSizeSum size x y z - size (x + y + z) ≤
        (2 * inputSizeSum size x y z - pairSizeSum size x y z) / l := by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using ht
    have hm := (le_div_iff₀ hl).mp hd
    nlinarith
  · intro h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost]
    have hm : (inputSizeSum size x y z - size (x + y + z)) * l ≤
        2 * inputSizeSum size x y z - pairSizeSum size x y z := by
      nlinarith [h x y z]
    have hd := (le_div_iff₀ hl).mpr hm
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hd

end CostForm

/-- Nonnegative pair deficits allow an admissible constant to be enlarged. -/
theorem hasHlawkaConstant_mono {p C D : ℝ} (hp : 1 ≤ p) {n : ℕ} (hCD : C ≤ D)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) D := by
  intro x y z
  exact (hC x y z).trans
    (mul_le_mul_of_nonneg_right hCD (pairGapSum_nonneg hp x y z))

end HlawkaSchatten.AboveExponent
