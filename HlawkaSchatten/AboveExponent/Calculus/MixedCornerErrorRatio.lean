/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.MixedCornerBootstrap

/-!
# The original short-corner error fraction

The original cubic upper estimate also bounds E/(1-E) strictly below R.
This retains the already paid common-row remainder in either long column.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original variable power bound pays the common row-error fraction, not only E itself. -/
theorem mixed_corner_error_fraction_lt_length {s R c E : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (hc : c ∈ Set.Icc (0 : ℝ) (283 / 100))
    (hE : 0 ≤ E)
    (hupper : E ≤ (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1))) :
    E / (1 - E) ∈ Set.Ico (0 : ℝ) R := by
  let B := c * R / (23 / 25 : ℝ)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hc.1 hR.1.le) (by norm_num)
  have hprod := mul_le_mul hc.2 hR.2 hR.1.le (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have hB1 : B ≤ 1 := by dsimp only [B]; norm_num; nlinarith only [hprod]
  have hq : (3 : ℝ) ≤ (s + 1) / (s - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    linarith only [hs2]
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hB hB1 (by norm_num : (0 : ℝ) ≤ 3) hq
  rw [Real.rpow_ofNat] at hpow
  have hbase : B ≤ (283 / 92 : ℝ) * R := by
    have hm := mul_le_mul_of_nonneg_right hc.2 hR.1.le
    dsimp only [B]
    norm_num
    nlinarith only [hm]
  have hcube := pow_le_pow_left₀ hB hbase 3
  have hEcube : E ≤ ((283 / 92 : ℝ) * R) ^ 3 := hupper.trans (hpow.trans hcube)
  have hR2 := pow_le_pow_left₀ hR.1.le hR.2 2
  have hR3 := mul_le_mul hR2 (show 1 + R ≤ (29 / 25 : ℝ) by linarith only [hR.2])
    (by linarith only [hR.1] : 0 ≤ 1 + R) (by norm_num : (0 : ℝ) ≤ (4 / 25) ^ 2)
  have hratio : (283 / 92 : ℝ) ^ 3 * (R ^ 2 * (1 + R)) < 1 := by
    nlinarith only [hR3]
  have hprodE := mul_le_mul_of_nonneg_right hEcube (by linarith only [hR.1] : 0 ≤ 1 + R)
  have hstrict := mul_pos hR.1 (sub_pos.mpr hratio)
  have hwinning : E * (1 + R) < R := by nlinarith only [hprodE, hstrict]
  have hE1 : E < 1 := by nlinarith only [hwinning, hE, hR.1]
  refine ⟨div_nonneg hE (sub_pos.mpr hE1).le, ?_⟩
  apply (div_lt_iff₀ (sub_pos.mpr hE1)).mpr
  nlinarith only [hwinning]

end HlawkaSchatten.AboveExponent
