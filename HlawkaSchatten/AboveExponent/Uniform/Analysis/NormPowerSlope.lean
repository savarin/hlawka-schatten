/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LowPowerUpper

/-! The norm-base power has slope at most one above two thirds on the whole exponent range. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem normPower_slope_bound {x gamma : ℝ}
    (hx : 2 / 3 ≤ x) (hgL : 17 / 27 ≤ gamma) (hgU : gamma ≤ 13 / 17) :
    gamma * x ^ (gamma - 1) ≤ 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) hx
  have hg0 : 0 ≤ gamma := le_trans (by norm_num) hgL
  have hpow : x ^ (gamma - 1) ≤ 5 / 4 := by
    by_cases hx1 : x ≤ 1
    · have hmono : x ^ (gamma - 1) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith only [hgL])
      have hinv : 1 / x ≤ (3 / 2 : ℝ) :=
        (div_le_iff₀ hx0).mpr (by linarith only [hx])
      have hs : (x ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) ≤ (5 / 4 : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hx0.le]
        norm_num only [show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
          Real.rpow_neg_one, Real.rpow_two]
        rw [← one_div]
        linarith only [hinv]
      exact hmono.trans ((Real.rpow_le_rpow_iff (Real.rpow_nonneg hx0.le _)
        (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num : (0 : ℝ) < 2)).mp hs)
    · have h := Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hx1).le
        (show gamma - 1 ≤ 0 by linarith only [hgU])
      rw [Real.rpow_zero] at h
      exact h.trans (by norm_num)
  have hm := mul_le_mul hgU hpow (Real.rpow_nonneg hx0.le _) (by norm_num : (0 : ℝ) ≤ 13 / 17)
  norm_num at hm
  linarith only [hm]

/-- Both endpoint corrections use this one-sided difference, without a differentiability oracle. -/
theorem normPower_difference_bound {a b gamma : ℝ}
    (ha : 2 / 3 ≤ a) (hab : a ≤ b)
    (hgL : 17 / 27 ≤ gamma) (hgU : gamma ≤ 13 / 17) :
    0 ≤ b ^ gamma - a ^ gamma ∧ b ^ gamma - a ^ gamma ≤ b - a := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hg0 : 0 ≤ gamma := le_trans (by norm_num) hgL
  have ht := concave_power_tangent ha0 hb0 hg0 (show gamma ≤ 1 by linarith only [hgU])
  have hscale : a ^ gamma = a ^ (gamma - 1) * a := by
    rw [← Real.rpow_add_one ha0.ne']
    congr 1
    ring
  have he : a ^ (gamma - 1) * (gamma * b + (1 - gamma) * a) =
      a ^ gamma + (gamma * a ^ (gamma - 1)) * (b - a) := by
    rw [hscale]
    ring
  rw [he] at ht
  have hm := mul_le_mul_of_nonneg_right (normPower_slope_bound ha hgL hgU)
    (sub_nonneg.mpr hab)
  exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow ha0.le hab hg0), by linarith only [ht, hm]⟩

end HlawkaSchatten.AboveExponent.Uniform
