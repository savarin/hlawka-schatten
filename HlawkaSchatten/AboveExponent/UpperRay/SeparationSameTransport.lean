/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameScalar
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameUpper
/-! # Original Q4 exact reciprocal replacement in the same-sign upper bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def separationSameUpperValue (ell H n C t : ℝ) : ℝ :=
  C + n * (1 - (ell * separationPowerPhi C + H * separationF t) / (2 - ell))

theorem separation_same_upper_difference {ell Lam H n C t : ℝ} (hell : ell < 2) (hLam : Lam < 2) :
    separationSameUpperValue ell H n C t - separationSameUpperValue Lam H n C t =
      n * (Lam - ell) * (2 * separationPowerPhi C + H * separationF t) / ((2 - ell) * (2 - Lam)) := by
  have hA : 2 - ell ≠ 0 := (sub_pos.mpr hell).ne'
  have hB : 2 - Lam ≠ 0 := (sub_pos.mpr hLam).ne'
  unfold separationSameUpperValue
  field_simp
  <;> ring

/-- The original .69*1.11 reserve pays the full reciprocal change, with no derivative hypothesis. -/
theorem separation_same_upper_lambda_transport {ell Lam H n C t : ℝ}
    (hell : ell ≤ Lam) (hLam : Lam ≤ (639 / 1000 : ℝ))
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hC : C ≤ 1 + (37 / 125 : ℝ)) (ht : 0 ≤ t) :
    separationSameUpperValue ell H n C t ≤ separationSameUpperValue Lam H n C t +
      (69 / 100 : ℝ) * (111 / 100 : ℝ) * (Lam - ell) := by
  have hA : (1361 / 1000 : ℝ) ≤ 2 - ell := by linarith only [hell, hLam]
  have hB : (1361 / 1000 : ℝ) ≤ 2 - Lam := by linarith only [hLam]
  have hA0 : 0 < 2 - ell := by linarith only [hA]
  have hB0 : 0 < 2 - Lam := by linarith only [hB]
  have hD : (1361 / 1000 : ℝ) ^ 2 ≤ (2 - ell) * (2 - Lam) := by
    have h := mul_le_mul hA hB (by norm_num) hA0.le
    nlinarith only [h]
  have hf : separationF t ≤ (4 / 13 : ℝ) := by
    have hp := Real.rpow_nonneg ht (13 / 4 : ℝ)
    unfold separationF
    linarith only [hp]
  have hHf := mul_le_mul_of_nonneg_left hf hH0
  let M := 2 * (127 / 100 : ℝ) * (37 / 125 : ℝ) + (4 / 13 : ℝ)
  have hcoef : 2 * separationPowerPhi C + H * separationF t ≤ M := by
    unfold separationPowerPhi
    dsimp only [M]
    nlinarith only [hC, hHf, hH1]
  have hnum1 := mul_le_mul_of_nonneg_left hcoef hn0
  have hnum2 : n * M ≤ M := mul_le_of_le_one_left (by norm_num [M] : (0 : ℝ) ≤ M) hn1
  have hnum : n * (2 * separationPowerPhi C + H * separationF t) ≤ M := hnum1.trans hnum2
  have hgain : M ≤ (69 / 100 : ℝ) * (111 / 100 : ℝ) * ((2 - ell) * (2 - Lam)) := by
    dsimp only [M]
    nlinarith only [hD]
  have hd0 := sub_nonneg.mpr hell
  have hm1 := mul_le_mul_of_nonneg_left hnum hd0
  have hm2 := mul_le_mul_of_nonneg_left hgain hd0
  have hb : n * (Lam - ell) * (2 * separationPowerPhi C + H * separationF t) /
      ((2 - ell) * (2 - Lam)) ≤ (69 / 100 : ℝ) * (111 / 100 : ℝ) * (Lam - ell) := by
    apply (div_le_iff₀ (mul_pos hA0 hB0)).mpr
    convert! hm1.trans hm2 using 1 <;> ring
  have he := separation_same_upper_difference (H := H) (n := n) (C := C) (t := t)
    (by linarith only [hA0] : ell < 2) (by linarith only [hB0] : Lam < 2)
  linarith only [he, hb]

end HlawkaSchatten.AboveExponent.UpperRay
