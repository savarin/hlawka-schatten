/-
The finite coordinate norm and Hlawka deficit definitions are adapted from
Ezzeri Esa's HlawkaSchatten sources. Copyright (c) 2026 Ezzeri Esa.
Released under the Apache License 2.0. See LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sharp Hlawka constants for finite real coordinate norms (Challenge)

For every real `p ≥ log 3 / log (3 / 2)` and every finite real dimension,
the cyclic ratio supremum bounds the triple deficit by the sum of pair deficits.
Both the threshold and dimension zero are included.

For every real `p ≥ 2` and dimension at least three, the least admissible
constant is `max 1 (cyclicConstant p)`. This includes both the constant-one
range and the range above the threshold. The exponent is finite and real;
no assertion about the infinity norm or complex coordinate norms is made here.
-/

@[expose] public section

namespace HlawkaSchatten

variable {E : Type*} [Add E]

/-- The triangle-inequality deficit of a size functional at two vectors. -/
def pairGap (size : E → ℝ) (x y : E) : ℝ :=
  size x + size y - size (x + y)

/-- The triangle-inequality deficit of a size functional at three vectors. -/
def tripleGap (size : E → ℝ) (x y z : E) : ℝ :=
  size x + size y + size z - size (x + y + z)

/-- The sum of all three pair deficits associated to a triple. -/
def pairGapSum (size : E → ℝ) (x y z : E) : ℝ :=
  pairGap size x y + pairGap size x z + pairGap size y z

/-- A size functional satisfies the three-vector Hlawka inequality with constant `C`. -/
def HasHlawkaConstant (size : E → ℝ) (C : ℝ) : Prop :=
  ∀ x y z, tripleGap size x y z ≤ C * pairGapSum size x y z

end HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The finite coordinate `p`-norm, with a real exponent. -/
noncomputable def lpNorm (p : ℝ) (x : ι → E) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

/-- The norm of one vector in the three-dimensional cyclic family. -/
noncomputable def cyclicA (p t : ℝ) : ℝ := (t ^ p + 2) ^ (1 / p)

/-- The norm of a pair sum in the three-dimensional cyclic family. -/
noncomputable def cyclicB (p t : ℝ) : ℝ :=
  (2 * |1 - t| ^ p + (2 : ℝ) ^ p) ^ (1 / p)

/-- The triple deficit divided by the pair-deficit sum for the cyclic family. -/
noncomputable def cyclicRatio (p t : ℝ) : ℝ :=
  (3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * |2 - t|) /
    (6 * cyclicA p t - 3 * cyclicB p t)

/-- The supremum of the cyclic ratio on the closed parameter interval `[1/2, 2]`. -/
noncomputable def cyclicConstant (p : ℝ) : ℝ :=
  sSup (cyclicRatio p '' Set.Icc (1 / 2) 2)

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.LpThreshold

/-- The cyclic constant bounds the Hlawka deficit above the critical exponent,
including the endpoint, in every finite real dimension. -/
theorem hlawka_cyclic_above_exponent :
    ∀ p : ℝ, Real.log 3 / Real.log (3 / 2) ≤ p → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) (cyclicConstant p) := by
  sorry

/-- For every finite real exponent at least two and real dimension at least
three, the least Hlawka constant is the maximum of one and the cyclic constant. -/
theorem best_constant_every_exponent :
    ∀ p : ℝ, 2 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C}
        (max 1 (cyclicConstant p)) := by
  sorry

end HlawkaSchatten.LpThreshold
