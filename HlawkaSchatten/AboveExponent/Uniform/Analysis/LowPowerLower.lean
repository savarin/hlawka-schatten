/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The lower small-power enclosure never evaluates a negative proposed lower root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem log_inverse_small_lower {x : ℝ} (hx : 0 < x) (hx64 : x ≤ 8 / 125) :
    (27 / 10 : ℝ) < Real.log (1 / x) := by
  have hsmall : (27 / 10 : ℝ) < Real.log (125 / 8 : ℝ) := by
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 243 / 16)
      (by norm_num : (243 / 16 : ℝ) < 125 / 8)
    have he : Real.log (243 / 16 : ℝ) = 5 * Real.log 3 - 4 * Real.log 2 := by
      rw [show (243 / 16 : ℝ) = (3 : ℝ) ^ (5 : ℕ) / (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [he] at hlog
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have hinv : (125 / 8 : ℝ) ≤ 1 / x :=
    (le_div_iff₀ hx).mpr (by linarith only [hx64])
  exact hsmall.trans_le (Real.log_le_log (by norm_num : (0 : ℝ) < 125 / 8) hinv)

theorem low_power_lower_positive {p x : ℝ}
    (hp3 : p ≤ 3) (hx : 0 < x) (hx64 : x ≤ 8 / 125) :
    x ^ 2 * (1 + (27 / 10 : ℝ) * (3 - p)) ≤ x ^ (p - 1) := by
  have hfactor : x ^ (p - 1) = x ^ 2 * Real.exp ((3 - p) * Real.log (1 / x)) := by
    rw [show p - 1 = (2 : ℝ) + (-(3 - p)) by ring, Real.rpow_add hx,
      Real.rpow_two, Real.rpow_def_of_pos hx]
    have hlog : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
    rw [hlog]
    congr 2
    ring
  have hl := mul_le_mul_of_nonneg_left (log_inverse_small_lower hx hx64).le
    (sub_nonneg.mpr hp3)
  have he := Real.add_one_le_exp ((3 - p) * Real.log (1 / x))
  have hp : 1 + (27 / 10 : ℝ) * (3 - p) ≤ Real.exp ((3 - p) * Real.log (1 / x)) := by
    nlinarith only [hl, he]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg x)

/-- The subtraction remains essential on the negative-lower-bound branch. -/
theorem low_power_lower {p lower r : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 3)
    (hlLo : -(1 / 500 : ℝ) ≤ lower) (hlHi : lower ≤ 8 / 125)
    (hr : max 0 lower ≤ r) :
    lower ^ 2 * (1 + (27 / 10 : ℝ) * (3 - p)) - 1 / 100000 ≤ r ^ (p - 1) := by
  have hr0 : 0 ≤ r := (le_max_left 0 lower).trans hr
  by_cases hl : 0 < lower
  · have h := (low_power_lower_positive hpU hl hlHi).trans
      (Real.rpow_le_rpow hl.le ((le_max_right 0 lower).trans hr)
        (show 0 ≤ p - 1 by linarith))
    linarith only [h]
  · have hln : lower ≤ 0 := le_of_not_gt hl
    have hsq : lower ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ lower + 1 / 500 by linarith only [hlLo])
        (show 0 ≤ 1 / 500 - lower by linarith only [hln])]
    have hf0 : 0 ≤ 1 + (27 / 10 : ℝ) * (3 - p) := by linarith only [hpU]
    have hf1 : 1 + (27 / 10 : ℝ) * (3 - p) ≤ 181 / 100 := by linarith only [hpL]
    have hm := mul_le_mul hsq hf1 hf0 (by norm_num : (0 : ℝ) ≤ (1 / 500 : ℝ) ^ 2)
    have hn : lower ^ 2 * (1 + (27 / 10 : ℝ) * (3 - p)) - 1 / 100000 ≤ 0 := by
      nlinarith only [hm]
    exact hn.trans (Real.rpow_nonneg hr0 _)

end HlawkaSchatten.AboveExponent.Uniform
