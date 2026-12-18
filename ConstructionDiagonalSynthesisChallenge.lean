/-
The finite coordinate norm and Hlawka deficit definitions are adapted from
Ezzeri Esa's HlawkaSchatten sources. Copyright (c) 2026 Ezzeri Esa.
Released under the Apache License 2.0. See LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The sharp cyclic Hlawka constant for diagonal Schatten norms, p ≥ 1 (Challenge)

For every real exponent `p ≥ 1`, the cyclic constant `cyclicConstant p` is a Hlawka
constant for the Schatten `p`-norm on complex diagonal `n × n` matrices of every size `n`,
and no smaller constant works once `n ≥ 3`. For each `p ≥ 1`, some `t ∈ [1/2, 2]`
satisfies `cyclicRatio p t = cyclicConstant p`. In every dimension at least three,
`cyclicConstant p` is also the least Hlawka constant for the real coordinate `p`-norm.

The cyclic family is the triple `(-t, 1, 1), (1, -t, 1), (1, 1, -t)` for `t > 0`. The
ratio `cyclicRatio p t` encodes its deficit quotient; the constant `cyclicConstant p` is the
supremum over `t ∈ [1/2, 2]`. The Schatten norm is defined from the singular values of the
diagonal linear operator, as in the construction Challenge.

The exponent is finite, and all three matrices are diagonal in the same fixed basis;
nothing is asserted about arbitrary operators.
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

/-- The Schatten norm of the operator with diagonal `d`. -/
noncomputable def diagonalSchattenNorm {n : ℕ} (p : ℝ) (d : Fin n → ℂ) : ℝ :=
  let T := Matrix.toEuclideanLin (Matrix.diagonal d)
  (∑ i ∈ T.singularValues.support, (T.singularValues i) ^ p) ^ (1 / p)

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.LpThreshold

/-- The explicit cyclic constant is admissible in every finite dimension. -/
theorem diagonal_hlawka_bound :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) (cyclicConstant p) := by
  sorry

/-- Every dimension at least three requires at least the cyclic constant. -/
theorem diagonal_hlawka_sharp :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n → ∀ C : ℝ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) C → cyclicConstant p ≤ C := by
  sorry

/-- An actual cyclic parameter attains the constant on the stated interval. -/
theorem cyclic_maximum_attained :
    ∀ p : ℝ, 1 ≤ p →
      ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  sorry

/-- For every real exponent at least one and real dimension at least three, the cyclic
constant is the least Hlawka constant of the real coordinate `p`-norm. -/
theorem real_hlawka_least :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C} (cyclicConstant p) := by
  sorry

end HlawkaSchatten.LpThreshold
