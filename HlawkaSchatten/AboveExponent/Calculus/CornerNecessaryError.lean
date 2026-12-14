/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.CornerPowerTools

/-!
# The original corner necessary error lower bound

The same common-row remainder is retained through the reciprocal
normalization, positive power and Bernoulli comparison.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Original necessary inequality(4) pays inequality(5), including the mixed error denominator. -/
theorem corner_necessary_error_lower {s ell R E : ℝ} (hs : 1 < s)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1) (hR : 0 ≤ R) (hE : E ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hnecessary :
      1 + (1 - E / (1 - E)) ^ (s / (s + 1)) *
        (1 + (ell / (2 - ell)) * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + ell / (2 - ell)) :
    ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤ E / (1 - 2 * E) := by
  let k := ell / (2 - ell)
  let W := E / (1 - E)
  let q := (s + 1) / s
  let B := (1 - W) ^ (s / (s + 1))
  let H := 1 / k + (2 : ℝ) ^ (1 - s) * R ^ s
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hp0 : 0 < s + 1 := by linarith only [hs]
  have hk : 0 < k := div_pos hell.1 (by linarith only [hell.2])
  have hq : 1 ≤ q := by dsimp only [q]; apply (le_div_iff₀ hs0).mpr; linarith
  have hq0 := zero_lt_one.trans_le hq
  have hE1 : 0 < 1 - E := by linarith only [hE.2]
  have hE2 : 0 < 1 - 2 * E := by linarith only [hE.2]
  have hW1 : 0 < 1 - W := by
    apply sub_pos.mpr
    exact (div_lt_one hE1).mpr (by linarith only [hE.2])
  have hB : 0 < B := Real.rpow_pos_of_pos hW1 _
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact add_nonneg (one_div_pos.mpr hk).le
      (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_nonneg hR s))
  have hrepr : 1 + k * (2 : ℝ) ^ (1 - s) * R ^ s = k * H := by
    dsimp only [H]
    field_simp [hk.ne']
  have hprod : B * H ≤ 1 := by
    change 1 + B * (1 + k * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + k at hnecessary
    rw [hrepr] at hnecessary
    apply (mul_le_mul_iff_right₀ hk).mp
    nlinarith only [hnecessary]
  have hpower := Real.rpow_le_rpow (mul_nonneg hB.le hH) hprod hq0.le
  rw [Real.mul_rpow hB.le hH, Real.one_rpow] at hpower
  have hBq : B ^ q = 1 - W := by
    dsimp only [B]
    rw [← Real.rpow_mul hW1.le]
    have he : (s / (s + 1)) * q = 1 := by dsimp only [q]; field_simp [hs0.ne', hp0.ne']
    rw [he, Real.rpow_one]
  rw [hBq] at hpower
  have hupper : H ^ q - 1 ≤ W / (1 - W) := by
    apply (le_div_iff₀ hW1).mpr
    nlinarith only [hpower]
  have hratio : W / (1 - W) = E / (1 - 2 * E) := by
    dsimp only [W]
    field_simp [hE1.ne', hE2.ne']
    <;> ring
  rw [hratio] at hupper
  have hber := corner_rpow_deficit hq hH
  have hrecip : 1 + 2 * (1 - ell) ≤ 1 / k := by
    change 1 + 2 * (1 - ell) ≤ 1 / (ell / (2 - ell))
    rw [one_div_div]
    apply (le_div_iff₀ hell.1).mpr
    nlinarith only [sq_nonneg (1 - ell)]
  have htwo : (2 : ℝ) ^ (1 - s) * R ^ s = 2 * (R / 2) ^ s := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.div_rpow hR (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hbase : 2 * (1 - ell) + 2 * (R / 2) ^ s ≤ H - 1 := by
    dsimp only [H]
    rw [htwo]
    linarith only [hrecip]
  have hbound := mul_le_mul_of_nonneg_left hbase hq0.le
  change q * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤ E / (1 - 2 * E)
  nlinarith only [hbound, hber, hupper]

end HlawkaSchatten.AboveExponent
