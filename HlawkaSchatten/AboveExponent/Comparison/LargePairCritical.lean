/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Critical-point algebra for the large-pair endpoint theorem

These are the exact algebraic steps after logarithmic differentiation.
Their use for the actual large-pair function still requires its derivative
identities and the stated scalar lower bound on the high-L region.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Completing the square at a zero of the logarithmic derivative. -/
theorem largePair_critical_expansion {β N M L a y : ℝ}
    (hcritical : 2 * N = M + 2 * L - β) :
    2 * (β + 2 + N) * ((β + 1) * a + (β + 1) * y - N) -
        (β + 2 + M) * (a + L - M) - 2 * L * ((β + 1) * a - 1 - L) =
      (M + β - 3 * L) ^ 2 / 2 +
        (2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2) +
        ((β + 2) ^ 2 - 2 + β * M) * a +
        (β + 4 + M + 2 * L) * (β + 1) * y := by
  have hN : N = (M + 2 * L - β) / 2 := by linarith only [hcritical]
  rw [hN]
  ring

private theorem largePair_low_quadratic {β L : ℝ} (hβ : 0 < β)
    (hL : 0 ≤ L) (hLu : L ≤ 4 * β / 9) :
    0 < 2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2 := by
  have hh := mul_nonneg hL (sub_nonneg.mpr hLu)
  nlinarith only [hh, hLu, hβ]

/-- The negative part of the critical quadratic has the original rational repair constant. -/
theorem largePair_critical_quadratic_repair {β L : ℝ}
    (hβ : 0 < β) (hβu : β ≤ 9 / 4) (hL : 0 ≤ L) (hLu : L ≤ 11 * β / 20) :
    -(122 / 85 : ℝ) * L < 2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2 := by
  by_cases hL0 : L = 0
  · subst L
    nlinarith only [hβ]
  have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hLL := mul_nonneg hL (sub_nonneg.mpr hLu)
  have hβL := mul_nonneg hL (sub_nonneg.mpr hβu)
  have hδ : 0 < (87 / 29920 : ℝ) * L := mul_pos (by norm_num) hLp
  nlinarith only [hLu, hLL, hβL, hδ]

/-- The original scalar repair rules out a nonpositive critical-point second derivative. -/
theorem largePair_critical_positive {β M L a y : ℝ}
    (hβ : 0 < β) (hβu : β ≤ 9 / 4) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hLu : L ≤ 11 * β / 20) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hrepair : 4 * β / 9 ≤ L →
      (122 / 85 : ℝ) * L * (1 - β * a) ≤
        (β + 4 + M + 2 * L) * (β + 1) * y) :
    0 < (M + β - 3 * L) ^ 2 / 2 +
      (2 * β + (2 * β - 4) * L - (9 / 2 : ℝ) * L ^ 2) +
      ((β + 2) ^ 2 - 2 + β * M) * a +
      (β + 4 + M + 2 * L) * (β + 1) * y := by
  have hsq : 0 ≤ (M + β - 3 * L) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have hβM := mul_nonneg hβ.le hM
  have hco : 0 ≤ (β + 2) ^ 2 - 2 + β * M := by nlinarith only [hβM, hβ]
  have hY : 0 ≤ (β + 4 + M + 2 * L) * (β + 1) * y := by positivity
  by_cases hlow : L ≤ 4 * β / 9
  · have hq := largePair_low_quadratic hβ hL hlow
    have hA := mul_nonneg hco ha
    linarith only [hsq, hq, hA, hY]
  have hq := largePair_critical_quadratic_repair hβ hβu hL hLu
  have hr := hrepair (le_of_lt (lt_of_not_ge hlow))
  have hLL := mul_nonneg hβ.le (sub_nonneg.mpr hLu)
  have hcoef : 0 ≤ (β + 2) ^ 2 - 2 + β * M - (122 / 85 : ℝ) * L * β := by
    nlinarith only [hLL, hβM, sq_nonneg β, hβ]
  have hA := mul_nonneg hcoef ha
  nlinarith only [hsq, hq, hr, hA]

end HlawkaSchatten.AboveExponent
