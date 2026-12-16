/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.List.TakeDrop
/-! Exact whole-list reconstruction from two prefixes and the entire remaining tail. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialListBlocks

theorem eq_of_three_blocks {α : Type*} (xs ys : List α) (n m : ℕ)
    (h0 : xs.take n = ys.take n)
    (h1 : (xs.drop n).take m = (ys.drop n).take m)
    (h2 : (xs.drop n).drop m = (ys.drop n).drop m) : xs = ys := by
  calc
    xs = xs.take n ++ ((xs.drop n).take m ++ (xs.drop n).drop m) := by
      rw [List.take_append_drop, List.take_append_drop]
    _ = ys.take n ++ ((ys.drop n).take m ++ (ys.drop n).drop m) := by
      rw [h0, h1, h2]
    _ = ys := by rw [List.take_append_drop, List.take_append_drop]

end HlawkaSchatten.AboveExponent.Uniform.PolynomialListBlocks
