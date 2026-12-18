/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AllExponents.BestConstant
public import HlawkaSchatten.AllExponents.ComplexDiagonal

/-! # The sharp cyclic Hlawka constant for diagonal Schatten norms, p ≥ 1 (Solution)
The four statements are the Challenge statements. The three diagonal statements are the
construction Challenge's with `256 ≤ p` weakened to `1 ≤ p`; the last is the least real
constant for every exponent at least one and dimension at least three.
-/
@[expose] public section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.LpThreshold

/-- The explicit cyclic constant is admissible in every finite dimension. -/
theorem diagonal_hlawka_bound :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) (cyclicConstant p) :=
  HlawkaSchatten.AllExponents.diagonal_hlawka_bound

/-- Every dimension at least three requires at least the cyclic constant. -/
theorem diagonal_hlawka_sharp :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n → ∀ C : ℝ,
      HasHlawkaConstant (diagonalSchattenNorm (n := n) p) C → cyclicConstant p ≤ C :=
  HlawkaSchatten.AllExponents.diagonal_hlawka_sharp

/-- An actual cyclic parameter attains the constant on the stated interval. -/
theorem cyclic_maximum_attained :
    ∀ p : ℝ, 1 ≤ p →
      ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p :=
  HlawkaSchatten.AllExponents.cyclic_maximum_attained

/-- For every real exponent at least one and real dimension at least three, the cyclic
constant is the least Hlawka constant of the real coordinate `p`-norm. -/
theorem real_hlawka_least :
    ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 3 ≤ n →
      IsLeast {C | HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C} (cyclicConstant p) :=
  HlawkaSchatten.AllExponents.real_hlawka_least

end HlawkaSchatten.LpThreshold
