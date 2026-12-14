/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Fixed rational power comparisons in the large-pair endpoint proof

All fixed comparisons are integer or rational power calculations after
raising to a positive integer exponent. No floating arithmetic is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem rational_power_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n d : ℕ) (hd : 0 < d) (h : a ^ n < b ^ d) : a ^ ((n : ℝ) / d) < b := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) hb (Nat.cast_pos.mpr hd)).mp
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hd0, Real.rpow_natCast, Real.rpow_natCast]
  exact h

/-- The original endpoint constants for kappa and eta hold on the entire closed exponent range. -/
theorem largePair_kappa_eta_bounds {p : ℝ} (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) :
    (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 / p) ∧
      2 / (2 : ℝ) ^ (1 / p) ≤ 17 / 10 := by
  have hp0 : 0 < p := by linarith
  have hfixed : (20 / 17 : ℝ) < (2 : ℝ) ^ (4 / 17 : ℝ) := by
    apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 20 / 17)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) < 17)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  have hrec : (4 / 17 : ℝ) ≤ 1 / p := by
    apply (le_div_iff₀ hp0).2
    linarith only [hpU]
  have hlow : (20 / 17 : ℝ) ≤ (2 : ℝ) ^ (1 / p) :=
    hfixed.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrec)
  constructor
  · linarith only [hlow]
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).2
    nlinarith only [hlow]

/-- The fixed power bounds used for the complementary coordinate. -/
theorem largePair_fixed_power_bounds :
    (7 / 10 : ℝ) ^ (27 / 10 : ℝ) < 2 / 5 ∧
      (3 / 10 : ℝ) ^ (27 / 10 : ℝ) < 1 / 25 ∧
      (3 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 / 50 := by
  constructor
  · exact rational_power_lt (by norm_num) (by norm_num) 27 10 (by decide) (by norm_num)
  constructor
  · exact rational_power_lt (by norm_num) (by norm_num) 27 10 (by decide) (by norm_num)
  · exact rational_power_lt (by norm_num) (by norm_num) 13 4 (by decide) (by norm_num)

end HlawkaSchatten.AboveExponent
