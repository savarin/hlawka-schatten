/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Exact exponent-row domains, the restricted large-pair chart, and the scalar growth constants. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem uniform_gamma_bounds {p : ℝ} (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4) :
    17 / 27 ≤ (p - 1) / p ∧ (p - 1) / p ≤ 13 / 17 := by
  have hp0 : 0 < p := by linarith
  constructor
  · apply (le_div_iff₀ hp0).mpr
    linarith only [hpL]
  · apply (div_le_iff₀ hp0).mpr
    linarith only [hpU]

theorem uniform_three_fixed_lower : (129 / 100 : ℝ) < (3 : ℝ) ^ (4 / 17 : ℝ) := by
  apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 129 / 100)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) (by norm_num : (0 : ℝ) < 17)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num [Real.rpow_natCast]

theorem uniform_delta_lower {p : ℝ} (hp : 0 < p) (hpU : p ≤ 17 / 4) :
    (43 / 50 : ℝ) < 2 * (3 : ℝ) ^ (1 / p) / 3 := by
  have hinv : (4 / 17 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith only [hpU])
  have hpow := uniform_three_fixed_lower.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hinv)
  linarith only [hpow]

theorem uniform_lower_affine {p : ℝ} (hpL : 5419 / 2000 ≤ p) (hpU : p ≤ 3) :
    (p - 5419 / 2000) / (581 / 2000) ∈ Icc (0 : ℝ) 1 ∧
      p = 5419 / 2000 + (581 / 2000) * ((p - 5419 / 2000) / (581 / 2000)) := by
  constructor
  · constructor <;> linarith only [hpL, hpU]
  · ring

theorem uniform_upper_affine {p : ℝ} (hpL : 3 ≤ p) (hpU : p ≤ 17 / 4) :
    (4 / 5 : ℝ) * (p - 3) ∈ Icc (0 : ℝ) 1 ∧
      p = 3 + (5 / 4 : ℝ) * ((4 / 5 : ℝ) * (p - 3)) := by
  constructor
  · constructor <;> linarith only [hpL, hpU]
  · ring

/-- The `.70` large-pair check is available only from the actual upper cut `p >= 17/5`. -/
theorem uniform_upper_largeA_domain {p : ℝ} (hpL : 17 / 5 ≤ p) (hpU : p ≤ 17 / 4) :
    (4 / 5 : ℝ) * (p - 3) ∈ Icc (8 / 25 : ℝ) 1 := by
  constructor <;> linarith only [hpL, hpU]

theorem uniform_largeA_reparam {x : ℝ} (hx : x ∈ Icc (8 / 25 : ℝ) 1) :
    (25 * x - 8) / 17 ∈ Icc (0 : ℝ) 1 ∧
      x = 8 / 25 + (17 / 25 : ℝ) * ((25 * x - 8) / 17) := by
  constructor
  · constructor <;> linarith only [hx.1, hx.2]
  · ring

end HlawkaSchatten.AboveExponent.Uniform
