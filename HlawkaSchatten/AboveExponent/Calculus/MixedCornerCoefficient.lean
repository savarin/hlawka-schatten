/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The original mixed-corner coefficient1.415 and its2.83 product bound -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open Checks.RationalInterval Checks.RationalPower

/-- The original fixed rational comparison above sqrt2 is kernel-paid. -/
theorem mixed_corner_two_power_upper {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    (2 : ℝ) ^ (1 - 1 / s) ≤ (283 / 200 : ℝ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hinv := one_div_le_one_div_of_le hs0 hs2
  have he : 1 - 1 / s ≤ (1 / 2 : ℝ) := by linarith only [hinv]
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
  have hf : rootFence (RatBounds.point 2) 1 2 0 (283 / 200) = true := by decide +kernel
  have hroot := (rootFence_sound hf
    (show Contains (RatBounds.point 2) (2 : ℝ) from ⟨by norm_num [RatBounds.point], by norm_num [RatBounds.point]⟩)).2
  have hfixed : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (283 / 200 : ℝ) := by
    convert! hroot using 1 <;> norm_num
  exact hmono.trans hfixed

/-- The original coefficient lies in the whole bootstrap domain for every1<s<=2. -/
theorem mixed_corner_coefficient_domain {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    s * (2 : ℝ) ^ (1 - 1 / s) ∈ Set.Icc (0 : ℝ) (283 / 100) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine ⟨mul_nonneg hs0.le (Real.rpow_pos_of_pos (by norm_num) _).le, ?_⟩
  have hp := mul_le_mul_of_nonneg_left (mixed_corner_two_power_upper hs hs2) hs0.le
  nlinarith only [hp, hs2]

end HlawkaSchatten.AboveExponent
