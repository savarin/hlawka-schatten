/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPowerPhi
/-! # Original Q4 same-sign upper bound from the exact stationarity power budget -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

/-- All analytic tangent estimates are internal. The scalar budget and actual domain are supplied separately. -/
theorem separation_same_upper {s ell n W Y C t : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell2 : ell < 2) (hn : 0 ≤ n)
    (hW : 0 ≤ W) (hY : 0 ≤ Y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hWC : W ≤ C)
    (hmono : (127 / 100 : ℝ) * ell * n ≤ 2 - ell)
    (hbudget : ell * W ^ s + (2 - ell) * Y ^ s = 1 + t ^ s) :
    W + n * Y ≤ C + n * (1 - (ell * separationPowerPhi C +
      ((13 / 4 : ℝ) / s) * separationF t) / (2 - ell)) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hA : 0 < 2 - ell := sub_pos.mpr hell2
  have hphi := (le_div_iff₀ hs0).mp (separation_power_phi hs hW)
  have hphiL := mul_le_mul_of_nonneg_left hphi hell0
  have hy := rpow_positive_tangent (by linarith only [hs] : (1 : ℝ) ≤ s) hY
    (by norm_num : (0 : ℝ) < 1)
  norm_num at hy
  have hyA := mul_le_mul_of_nonneg_left hy hA.le
  have hf := (le_div_iff₀ hs0).mp (separation_f_exponent hs ht0 ht1)
  have hsg : 0 ≤ s * (-(ell * separationPowerPhi W +
      (2 - ell) * (Y - 1) + ((13 / 4 : ℝ) / s) * separationF t)) := by
    nlinarith only [hphiL, hyA, hf, hbudget]
  have hg := nonneg_of_mul_nonneg_right hsg hs0
  have hng := mul_nonneg hn hg
  have hcm := mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hWC)
  have he : (2 - ell) * (C + n * (1 - (ell * separationPowerPhi C +
      ((13 / 4 : ℝ) / s) * separationF t) / (2 - ell)) - (W + n * Y)) =
      n * (-(ell * separationPowerPhi W + (2 - ell) * (Y - 1) +
        ((13 / 4 : ℝ) / s) * separationF t)) +
      ((2 - ell) - (127 / 100 : ℝ) * ell * n) * (C - W) := by
    unfold separationPowerPhi
    field_simp
    <;> ring
  have hpos : 0 ≤ (2 - ell) * (C + n * (1 - (ell * separationPowerPhi C +
      ((13 / 4 : ℝ) / s) * separationF t) / (2 - ell)) - (W + n * Y)) := by
    rw [he]
    exact add_nonneg hng hcm
  have hfinal := nonneg_of_mul_nonneg_right hpos hA
  linarith only [hfinal]

end HlawkaSchatten.AboveExponent.UpperRay
