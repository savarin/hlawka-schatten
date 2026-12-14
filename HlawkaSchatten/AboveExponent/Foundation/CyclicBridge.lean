/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.CriticalExponent
public import HlawkaSchatten.DiagonalConstruction.Cyclic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A strict cyclic comparison above the critical exponent

The single trial at parameter one already has ratio greater than one
above the threshold. No maximizing branch needs to be selected.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten.DiagonalConstruction

/-- The trial with parameter one has an explicit quotient. -/
theorem cyclicRatio_one {p : ℝ} (hp : 1 < p) :
    cyclicRatio p 1 = (3 : ℝ) ^ (1 / p) / (3 * ((3 : ℝ) ^ (1 / p) - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by norm_num [cyclicA]
  have hB : cyclicB p 1 = 2 := by
    simp only [cyclicB, sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add]
    simpa only [one_div] using Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hp0.ne'
  have hd := cyclic_denominator_pos hp (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hA, hB] at hd
  have hA1 : 0 < (3 : ℝ) ^ (1 / p) - 1 := by linarith
  rw [cyclicRatio, hA, hB]
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, abs_one, mul_one]
  have hd' : 0 < 6 * (3 : ℝ) ^ (1 / p) - 6 := by nlinarith [hd]
  apply (div_eq_div_iff hd'.ne'
    (show 3 * ((3 : ℝ) ^ (1 / p) - 1) ≠ 0 by positivity)).mpr
  ring

/-- The cyclic root lies strictly below three halves above the exact logarithmic threshold. -/
theorem rpow_three_lt_three_halves {p : ℝ} (hp : criticalExponent < p) :
    (3 : ℝ) ^ (1 / p) < 3 / 2 := by
  have hp0 : 0 < p := by linarith [two_lt_criticalExponent]
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have h := (div_lt_iff₀ hlog).mp hp
  have hd : Real.log 3 / p < Real.log (3 / 2 : ℝ) :=
    (div_lt_iff₀ hp0).mpr (by simpa only [mul_comm] using h)
  apply (Real.rpow_lt_iff_lt_log (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 3 / 2)).mpr
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hd

/-- The cyclic maximum is strictly greater than one above the threshold. -/
theorem one_lt_cyclicConstant_above {p : ℝ} (hp : criticalExponent < p) :
    1 < cyclicConstant p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hA1 : 1 < (3 : ℝ) ^ (1 / p) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3) (one_div_pos.mpr hp0)
  have hA := rpow_three_lt_three_halves hp
  have ht : 1 < cyclicRatio p 1 := by
    rw [cyclicRatio_one hp1]
    apply (lt_div_iff₀ (show 0 < 3 * ((3 : ℝ) ^ (1 / p) - 1) by positivity)).mpr
    nlinarith
  exact ht.trans_le (cyclicRatio_le_constant hp1 (by norm_num))

end HlawkaSchatten.AboveExponent
