/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeadPower
/-! # Original Q5 initial 1.087 off-input power coefficient -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem entry_initial_root_upper {s : ℝ} (hs : (13 / 4 : ℝ) ≤ s) :
    (1 + (69 / 100 : ℝ) ^ s) ^ (1 / s) ≤ (1087 / 1000 : ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hu : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (3 / 10 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 69) (b := 100) (c := 3) (d := 10) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hpow := (Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 69 / 100) (by norm_num : (69 / 100 : ℝ) ≤ 1) hs).trans hu
  have hb : 1 + (69 / 100 : ℝ) ^ s ≤ (13 / 10 : ℝ) := by linarith only [hpow]
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 + (69 / 100 : ℝ) ^ s)
    hb (one_div_nonneg.mpr hs0.le)
  have hrec : 1 / s ≤ (4 / 13 : ℝ) := (div_le_iff₀ hs0).mpr (by linarith only [hs])
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13 / 10) hrec
  have hf : (13 / 10 : ℝ) ^ (4 / 13 : ℝ) ≤ (1087 / 1000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 13) (b := 10) (c := 1087) (d := 1000) (m := 4) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact (hroot.trans he).trans hf

theorem entry_initial_input_upper {s A u : ℝ} (hs : (13 / 4 : ℝ) ≤ s) (hA : 0 < A)
    (hu : 0 ≤ u) (hbudget : A * u ^ s ≤ 1 + (69 / 100 : ℝ) ^ s) :
    u ≤ (1087 / 1000 : ℝ) / A ^ (1 / s) := by
  have hs0 : 0 < s := by linarith only [hs]
  have h := Real.rpow_le_rpow
    (mul_nonneg hA.le (Real.rpow_nonneg hu s)) hbudget (one_div_nonneg.mpr hs0.le)
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hu s), ← Real.rpow_mul hu,
    mul_one_div_cancel hs0.ne', Real.rpow_one] at h
  have hm := h.trans (entry_initial_root_upper hs)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hA _)).mpr
  nlinarith only [hm]

end HlawkaSchatten.AboveExponent.UpperRay
