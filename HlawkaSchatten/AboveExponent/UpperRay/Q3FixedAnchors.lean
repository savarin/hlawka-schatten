/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.Powers
public import HlawkaSchatten.AboveExponent.UpperRay.ActualTwoTangent
/-! # Exact original Q3 eight fixed endpoint comparisons -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

theorem q3_x8_power_upper : (12/25:ℝ)^(17/13:ℝ) ≤ (76593447/200000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=12) (b:=25) (c:=76593447) (d:=200000000) (m:=17) (n:=13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

theorem q3_y8_power_upper : (4/5:ℝ)^(17/13:ℝ) ≤ (373457793/500000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=4) (b:=5) (c:=373457793) (d:=500000000) (m:=17) (n:=13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

theorem q3_x9_power_upper : (17/20:ℝ)^(17/13:ℝ) ≤ (404270151/500000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=17) (b:=20) (c:=404270151) (d:=500000000) (m:=17) (n:=13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

theorem q3_y9_power_upper : (11/20:ℝ)^(17/13:ℝ) ≤ (228793821/500000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=11) (b:=20) (c:=228793821) (d:=500000000) (m:=17) (n:=13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

theorem q3_V166_power_upper : (83/50:ℝ)^(-(13/4:ℝ)) ≤ (48149161/250000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=50) (b:=83) (c:=48149161) (d:=250000000) (m:=13) (n:=4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.rpow_neg_eq_inv_rpow,show (83/50:ℝ)⁻¹=(50/83:ℝ) by norm_num]
  convert! h using 1 <;> norm_num

theorem q3_V300_power_upper : (3/1:ℝ)^(-(13/4:ℝ)) ≤ (28142063/1000000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=1) (b:=3) (c:=28142063) (d:=1000000000) (m:=13) (n:=4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.rpow_neg_eq_inv_rpow,show (3/1:ℝ)⁻¹=(1/3:ℝ) by norm_num]
  convert! h using 1 <;> norm_num

theorem q3_V211_power_upper : (211/100:ℝ)^(-(13/4:ℝ)) ≤ (8832467/100000000:ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a:=100) (b:=211) (c:=8832467) (d:=100000000) (m:=13) (n:=4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.rpow_neg_eq_inv_rpow,show (211/100:ℝ)⁻¹=(100/211:ℝ) by norm_num]
  convert! h using 1 <;> norm_num

noncomputable def q3LowerPairScore (V t : ℝ) : ℝ :=
  V-t+(upperRayTangentRemainder (17/4:ℝ) (12/25:ℝ) (4/5:ℝ) V t-
    (17/4:ℝ)*(639/1000:ℝ)*(4/5:ℝ)*(V-1))/((17/4:ℝ)*((4/5:ℝ)-(12/25:ℝ)))-
      ((7/5:ℝ)-(87/100:ℝ)*t)

noncomputable def q3UpperPairScore (V t : ℝ) : ℝ :=
  V+(upperRayTangentRemainder (17/4:ℝ) (17/20:ℝ) (11/20:ℝ) V t-
    (17/4:ℝ)*(639/1000:ℝ)*(17/20:ℝ)*(V-1))/((17/4:ℝ)*((17/20:ℝ)-(11/20:ℝ)))-
      ((7/5:ℝ)-(53/500:ℝ)*t)

theorem q3_score8_corner000 : 0 ≤ q3LowerPairScore (83/50:ℝ) (0/1:ℝ) := by
  have hx := q3_x8_power_upper
  have hy := q3_y8_power_upper
  have hv := q3_V166_power_upper
  norm_num [q3LowerPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score8_corner001 : 0 ≤ q3LowerPairScore (83/50:ℝ) (1/1:ℝ) := by
  have hx := q3_x8_power_upper
  have hy := q3_y8_power_upper
  have hv := q3_V166_power_upper
  norm_num [q3LowerPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score8_corner002 : 0 ≤ q3LowerPairScore (3/1:ℝ) (0/1:ℝ) := by
  have hx := q3_x8_power_upper
  have hy := q3_y8_power_upper
  have hv := q3_V300_power_upper
  norm_num [q3LowerPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score8_corner003 : 0 ≤ q3LowerPairScore (3/1:ℝ) (1/1:ℝ) := by
  have hx := q3_x8_power_upper
  have hy := q3_y8_power_upper
  have hv := q3_V300_power_upper
  norm_num [q3LowerPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score9_corner000 : 0 ≤ q3UpperPairScore (83/50:ℝ) (0/1:ℝ) := by
  have hx := q3_x9_power_upper
  have hy := q3_y9_power_upper
  have hv := q3_V166_power_upper
  norm_num [q3UpperPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score9_corner001 : 0 ≤ q3UpperPairScore (83/50:ℝ) (1/1:ℝ) := by
  have hx := q3_x9_power_upper
  have hy := q3_y9_power_upper
  have hv := q3_V166_power_upper
  norm_num [q3UpperPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score9_corner002 : 0 ≤ q3UpperPairScore (211/100:ℝ) (0/1:ℝ) := by
  have hx := q3_x9_power_upper
  have hy := q3_y9_power_upper
  have hv := q3_V211_power_upper
  norm_num [q3UpperPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

theorem q3_score9_corner003 : 0 ≤ q3UpperPairScore (211/100:ℝ) (1/1:ℝ) := by
  have hx := q3_x9_power_upper
  have hy := q3_y9_power_upper
  have hv := q3_V211_power_upper
  norm_num [q3UpperPairScore,upperRayTangentRemainder,upperRayTangentValue] at *
  nlinarith only [hx,hy,hv]

end HlawkaSchatten.AboveExponent.UpperRay
