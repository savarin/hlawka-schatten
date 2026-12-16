/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.ShortPower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact centered moments of the beta density and the short-row moment estimate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

/-- This single identity pays mass, centered mean and centered variance with their exact units. -/
theorem beta_quadratic_integral (a b : ℝ) :
    (∫ q in (0 : ℝ)..1, q * (1 - q) *
      (1 + a * (q - 1 / 2) + b * (q - 1 / 2) ^ 2)) = 1 / 6 + b / 120 := by
  let F : ℝ → ℝ := fun q => q ^ 2 / 2 - q ^ 3 / 3 +
    a * (-q ^ 4 / 4 + q ^ 3 / 2 - q ^ 2 / 4) +
    b * (-q ^ 5 / 5 + q ^ 4 / 2 - 5 * q ^ 3 / 12 + q ^ 2 / 8)
  have hd (q : ℝ) : HasDerivAt F
      (q * (1 - q) * (1 + a * (q - 1 / 2) + b * (q - 1 / 2) ^ 2)) q := by
    have h0 := ((hasDerivAt_pow 2 q).div_const 2).sub ((hasDerivAt_pow 3 q).div_const 3)
    have h1 := ((((hasDerivAt_pow 4 q).neg.div_const 4).add
      ((hasDerivAt_pow 3 q).div_const 2)).sub ((hasDerivAt_pow 2 q).div_const 4)).const_mul a
    have h2 := (((((hasDerivAt_pow 5 q).neg.div_const 5).add
      ((hasDerivAt_pow 4 q).div_const 2)).sub
      (((hasDerivAt_pow 3 q).const_mul 5).div_const 12)).add
      ((hasDerivAt_pow 2 q).div_const 8)).const_mul b
    dsimp only [F]
    convert! (h0.add h1).add h2 using 1 <;> norm_num <;> ring
  have hint : IntervalIntegrable
      (fun q : ℝ => q * (1 - q) *
        (1 + a * (q - 1 / 2) + b * (q - 1 / 2) ^ 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _hq => hd q) hint
  convert ht using 1 <;> norm_num [F] <;> ring

/-- Uniform for the entire upper exponent row and the entire positive chord. -/
theorem shortRow_moment_upper {y Y : ℝ}
    (hy0 : 0 ≤ y) (hy5 : y ≤ 5 / 4) (hY : 59 / 100 ≤ Y) (hY1 : Y ≤ 1) :
    6 * (∫ q in (0 : ℝ)..1, q * (1 - q) * (Y + (1 - Y) * q) ^ y) ≤
      (201 / 200 : ℝ) * ((1 + Y) / 2) ^ y := by
  let M : ℝ := (1 + Y) / 2
  let d : ℝ := (1 - Y) / M
  let X : ℝ → ℝ := fun q => 1 + d * (q - 1 / 2)
  have hY0 : 0 < Y := by linarith
  have hM : 0 < M := by dsimp only [M]; linarith
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hY1) hM.le
  have hd3 : d ≤ 3 / 5 := by
    apply (div_le_iff₀ hM).mpr
    dsimp only [M]
    linarith only [hY]
  have hd2 : d ^ 2 ≤ 9 / 25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd3) (show 0 ≤ 3 / 5 + d by linarith)]
  have hratio : (118 / 159 : ℝ) ≤ Y / M := by
    apply (le_div_iff₀ hM).mpr
    dsimp only [M]
    linarith only [hY]
  have hX (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : 118 / 159 ≤ X q := by
    have heq : X q = Y / M + d * q := by
      dsimp only [X, d, M]
      field_simp [show 1 + Y ≠ 0 by linarith]
      <;> ring
    rw [heq]
    linarith only [hratio, mul_nonneg hd0 hq.1]
  have hXpos (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : 0 < X q :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 118 / 159) (hX q hq)
  have hPoint (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      X q ^ y ≤ 1 + (y * d) * (q - 1 / 2) + (d ^ 2 / 4) * (q - 1 / 2) ^ 2 := by
    have hp := shortPower_quadratic_upper hy0 hy5 (hX q hq)
    convert hp using 1 <;> dsimp only [X] <;> ring
  have hXI : IntervalIntegrable (fun q : ℝ => q * (1 - q) * X q ^ y)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.mul
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.rpow_const
        (fun q hq => Or.inl (hXpos q hq).ne'))
  have hQI : IntervalIntegrable (fun q : ℝ => q * (1 - q) *
      (1 + (y * d) * (q - 1 / 2) + (d ^ 2 / 4) * (q - 1 / 2) ^ 2))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1) hXI hQI
    (fun q hq => mul_le_mul_of_nonneg_left (hPoint q ⟨hq.1.le, hq.2.le⟩)
      (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le)))
  rw [beta_quadratic_integral] at hi
  have hbound : 6 * (∫ q in (0 : ℝ)..1, q * (1 - q) * X q ^ y) ≤ 201 / 200 := by
    linarith only [hi, hd2]
  have hchord (q : ℝ) : Y + (1 - Y) * q = M * X q := by
    dsimp only [X, d]
    field_simp [hM.ne']
    dsimp only [M]
    ring
  have hfactor : (∫ q in (0 : ℝ)..1, q * (1 - q) * (Y + (1 - Y) * q) ^ y) =
      M ^ y * (∫ q in (0 : ℝ)..1, q * (1 - q) * X q ^ y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
    change q * (1 - q) * (Y + (1 - Y) * q) ^ y = M ^ y * (q * (1 - q) * X q ^ y)
    rw [hchord, Real.mul_rpow hM.le (hXpos q hq).le]
    ring
  rw [hfactor]
  have hm := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hM.le y)
  convert hm using 1 <;> dsimp only [M] <;> ring

end HlawkaSchatten.AboveExponent.Uniform
