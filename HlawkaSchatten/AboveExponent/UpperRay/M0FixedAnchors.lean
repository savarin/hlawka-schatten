/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.M0Concavity
public import HlawkaSchatten.AboveExponent.Checks.Powers
/-! # Original fixed endpoint comparisons for Q3 equation 10 -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem upperRayM0_lower_of_scaled {m Y Z : ℝ} (hm : 0 < m) (hY : 0 < Y) (hZ : 0 < Z)
    (hscaled : (39/25:ℝ)*(m/Y)^(13/4:ℝ)+(m/Z)^(13/4:ℝ) ≤ 1) : m ≤ upperRayM0 Y Z := by
  let B := (39/25:ℝ)/Y^(13/4:ℝ)+1/Z^(13/4:ℝ)
  have hB : 0 < B := by dsimp only [B];positivity
  have he : m^(13/4:ℝ)*B=(39/25:ℝ)*(m/Y)^(13/4:ℝ)+(m/Z)^(13/4:ℝ) := by
    rw [Real.div_rpow hm.le hY.le,Real.div_rpow hm.le hZ.le]
    dsimp only [B]
    ring
  have hb : m^(13/4:ℝ)*B ≤ 1 := he.trans_le hscaled
  have ht := Real.rpow_le_rpow_of_nonpos
    (mul_pos (Real.rpow_pos_of_pos hm (13/4:ℝ)) hB) hb (by norm_num : -(4/13:ℝ)≤0)
  rw [Real.one_rpow,Real.mul_rpow (Real.rpow_nonneg hm.le _) hB.le,←Real.rpow_mul hm.le] at ht
  norm_num at ht
  simp only [Real.rpow_neg_one,zpow_neg_one] at ht
  calc
    m = m*1 := by ring
    _ ≤ m*(m⁻¹*B^(-(4/13:ℝ))) := mul_le_mul_of_nonneg_left ht hm.le
    _ = upperRayM0 Y Z := by
      change m*(m⁻¹*B^(-(4/13:ℝ)))=B^(-(4/13:ℝ))
      field_simp

theorem upperRayM0_anchor_small_sum : (57/100:ℝ) ≤ upperRayM0 (33/50:ℝ) (2/1:ℝ) := by
  apply upperRayM0_lower_of_scaled (by norm_num) (by norm_num) (by norm_num)
  have hfirst : (19/22:ℝ)^(13/4:ℝ) ≤ (310488483/500000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=19) (b:=22) (c:=310488483) (d:=500000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hsecond : (57/200:ℝ)^(13/4:ℝ) ≤ (845699/50000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=57) (b:=200) (c:=845699) (d:=50000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  norm_num at hfirst hsecond ⊢
  nlinarith only [hfirst,hsecond]

theorem upperRayM0_anchor_large_sum : (7473/5000:ℝ) ≤ upperRayM0 (2/1:ℝ) (2/1:ℝ) := by
  apply upperRayM0_lower_of_scaled (by norm_num) (by norm_num) (by norm_num)
  have hfirst : (7473/10000:ℝ)^(13/4:ℝ) ≤ (388024093/1000000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=7473) (b:=10000) (c:=388024093) (d:=1000000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hsecond : (7473/10000:ℝ)^(13/4:ℝ) ≤ (388024093/1000000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=7473) (b:=10000) (c:=388024093) (d:=1000000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  norm_num at hfirst hsecond ⊢
  nlinarith only [hfirst,hsecond]

theorem upperRayM0_anchor_relative : (24/25:ℝ) ≤ upperRayM0 (121/100:ℝ) (3/2:ℝ) := by
  apply upperRayM0_lower_of_scaled (by norm_num) (by norm_num) (by norm_num)
  have hfirst : (96/121:ℝ)^(13/4:ℝ) ≤ (47133431/100000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=96) (b:=121) (c:=47133431) (d:=100000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hsecond : (16/25:ℝ)^(13/4:ℝ) ≤ (117234361/500000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=16) (b:=25) (c:=117234361) (d:=500000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  norm_num at hfirst hsecond ⊢
  nlinarith only [hfirst,hsecond]

theorem upperRayM0_anchor_chord : (57/100:ℝ) ≤ upperRayM0 (17/25:ℝ) (3/2:ℝ) := by
  apply upperRayM0_lower_of_scaled (by norm_num) (by norm_num) (by norm_num)
  have hfirst : (57/68:ℝ)^(13/4:ℝ) ≤ (563558903/1000000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=57) (b:=68) (c:=563558903) (d:=1000000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hsecond : (19/50:ℝ)^(13/4:ℝ) ≤ (43082083/1000000000:ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a:=19) (b:=50) (c:=43082083) (d:=1000000000) (m:=13) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  norm_num at hfirst hsecond ⊢
  nlinarith only [hfirst,hsecond]

end HlawkaSchatten.AboveExponent.UpperRay
