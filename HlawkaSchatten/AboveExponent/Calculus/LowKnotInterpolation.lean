/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.LowKnotChord
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Original strict two-knot low support interpolation

Both closed knots retain strict acceptance. The original target chord
reserve pays the whole reciprocal-exponent segment without a mesh.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Strict endpoint bounds survive a closed convex combination, including a zero weight. -/
theorem original_strict_weighted_bounds {a b x y X Y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x < X) (hy : y < Y) :
    a * x + b * y < a * X + b * Y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith only [hab, ha0]
    simpa only [ha0, hb1, zero_mul, one_mul, zero_add] using hy
  · have ha1 : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha1)
      (mul_le_mul_of_nonneg_left hy.le hb)

/-- The original two closed-knot tests pay the entire low reciprocal-exponent target. -/
theorem original_low_two_knot_strict {F : ℝ → ℝ} {t S B : ℝ}
    (hF : ConvexOn ℝ (Set.Ici (1 / 2 : ℝ)) F)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (10 / 17 : ℝ)) (hS : 1 ≤ S)
    (hlo : F (10 / 17 : ℝ) <
      (2 - (20057 / 20000 : ℝ) - 9 / 2500) * S + 20057 / 20000 + 9 / 2500 + B)
    (hhi : F (1 / 2 : ℝ) <
      (2 - (18347 / 20000 : ℝ) - 9 / 2500) * S + 18347 / 20000 + 9 / 2500 + B) :
    F t < (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) * S +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) + B := by
  let a : ℝ := (34 / 3 : ℝ) * (t - 1 / 2)
  let b : ℝ := 1 - a
  have ha : 0 ≤ a := by dsimp only [a]; nlinarith only [ht.1]
  have hb : 0 ≤ b := by dsimp only [b, a]; nlinarith only [ht.2]
  have hab : a + b = 1 := by dsimp only [b]; ring
  have hrep : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ) := by dsimp only [a, b]; ring
  have hconv := hF.2 (show (10 / 17 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) by norm_num) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [← hrep] at hconv
  have hstrict := original_strict_weighted_bounds ha hb hab hlo hhi
  have hpaid := low_trial_target_chord (by linarith only [ht.1] : 0 < t) hab hrep hS (B := B)
  exact hconv.trans_lt (hstrict.trans_le hpaid)

end HlawkaSchatten.AboveExponent
