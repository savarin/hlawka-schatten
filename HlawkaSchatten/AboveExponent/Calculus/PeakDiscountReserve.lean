/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Reduction.TrialUpperBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Original peak-discount curvature reserve
The original .68 base and .39 logarithmic upper bound are unchanged.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The original decimal logarithmic bound follows from an exact rational64th-power comparison. -/
theorem peak_discount_log_bound : -Real.log (17/25:ℝ) < 39/100 := by
  have hp : (25/17:ℝ) < (6439/6400:ℝ)^64 := by norm_num
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<25/17) hp
  rw [Real.log_pow] at hl
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6439/6400)
  have he : Real.log (25/17:ℝ) = -Real.log (17/25:ℝ) := by
    rw [show (25/17:ℝ)=(17/25:ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [he] at hl
  norm_num at hl hu
  linarith only [hl,hu]

/-- One exact whole-interval bound also pays each of the original four knot guards. -/
theorem peak_discount_power_lower_exponent : (17/25:ℝ)^(65/24:ℝ) < 293/800 := by
  have h0 : 0 ≤ (17/25:ℝ)^(65/24:ℝ) := Real.rpow_nonneg (by norm_num) _
  apply (Real.rpow_lt_rpow_iff h0 (by norm_num : (0:ℝ)≤293/800) (by norm_num : (0:ℝ)<24)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤17/25)]
  norm_num

/-- The reserve holds at EVERY original closed knot, including the first knot below pW. -/
theorem peak_discount_curvature_reserve_closed {p : ℝ} (hp0 : (65/24:ℝ) ≤ p) (hp4 : p ≤ 17/4) :
    0 < 2*(1-(17/25:ℝ)^p)-(-Real.log (17/25:ℝ))*(p-1) := by
  have hc := peak_discount_log_bound
  have hpower := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<17/25)
    (by norm_num : (17/25:ℝ)≤1) hp0
  have hb := hpower.trans_lt peak_discount_power_lower_exponent
  have hs : 0 ≤ p-1 := by linarith only [hp0]
  have hmul := mul_le_mul_of_nonneg_right hc.le hs
  nlinarith only [hb,hmul,hp4]

/-- The actual finite-interval specialization follows without changing the original discount. -/
theorem peak_discount_curvature_reserve {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4) :
    0 < 2*(1-(17/25:ℝ)^p)-(-Real.log (17/25:ℝ))*(p-1) :=
  peak_discount_curvature_reserve_closed (criticalExponent_gt_65_24.trans hp).le hp4

end HlawkaSchatten.AboveExponent
