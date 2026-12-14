/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Fixed exact constants in the endpoint scalar estimates

The logarithm uses a finite series with an explicit remainder. The
fixed powers reduce to integer comparisons after clearing their exponents.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem fixed_rational_power_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n d : ℕ) (hd : 0 < d) (h : a ^ n < b ^ d) : a ^ ((n : ℝ) / d) < b := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) hb (Nat.cast_pos.mpr hd)).mp
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hd0, Real.rpow_natCast, Real.rpow_natCast]
  exact h

/-- The written logarithmic tangent bounds, including explicit series remainders. -/
theorem largePair_log_thirteen_quarters_bounds :
    (47 / 40 : ℝ) < Real.log (13 / 4 : ℝ) ∧
      Real.log (13 / 4 : ℝ) < 59 / 50 := by
  have hlo := Real.sum_range_le_log_div (x := (9 / 17 : ℝ)) (by norm_num) (by norm_num) 6
  have hhi := Real.log_div_le_sum_range_add (x := (9 / 17 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

/-- The two fixed kappa lower bounds and ratio upper bounds used at the angular endpoints. -/
theorem largePair_angular_endpoint_parameters :
    (129 / 100 : ℝ) < (2 : ℝ) ^ (10 / 27 : ℝ) ∧
      (117 / 100 : ℝ) < (2 : ℝ) ^ (4 / 17 : ℝ) ∧
      (7 / 10 : ℝ) / (7 / 10 + 20 / 11) < 279 / 1000 ∧
      (9 / 4 : ℝ) / (9 / 4 + 20 / 11) < 554 / 1000 := by
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 129 / 100)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 27)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 117 / 100)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 17)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  norm_num

/-- Both original fixed angular endpoint expressions are below .95. -/
theorem largePair_angular_fixed_endpoint_bounds :
    (27 / 10 : ℝ) * ((279 / 1000 : ℝ) / (129 / 100)) ^ (7 / 10 : ℝ) < 19 / 20 ∧
      (17 / 4 : ℝ) * ((554 / 1000 : ℝ) / (117 / 100)) ^ (9 / 4 : ℝ) < 19 / 20 := by
  constructor
  · have hh := fixed_rational_power_lt
      (by norm_num : (0 : ℝ) ≤ (279 / 1000 : ℝ) / (129 / 100))
      (by norm_num : (0 : ℝ) ≤ 19 / 54) 7 10 (by decide) (by norm_num)
    nlinarith only [hh]
  · have hh := fixed_rational_power_lt
      (by norm_num : (0 : ℝ) ≤ (554 / 1000 : ℝ) / (117 / 100))
      (by norm_num : (0 : ℝ) ≤ 19 / 85) 9 4 (by decide) (by norm_num)
    nlinarith only [hh]

end HlawkaSchatten.AboveExponent
