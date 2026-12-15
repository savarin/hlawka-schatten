/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.Powers
/-! # Original Q4 fixed Holder endpoint enclosures -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Checks

noncomputable def separationHolderU0 (t z : ℝ) : ℝ :=
  (((1 + t ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ)) *
    ((1 + z ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ)) / (1 + z)

private theorem separation_t69_inner : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (149702671043 / 500000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 149702671043) (d := 500000000000) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

private theorem separation_t69_root : ((1 + (69 / 100 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) ≤ (492925450569 / 500000000000 : ℝ) := by
  have hi := separation_t69_inner
  have hbase : ((1 + (69 / 100 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ≤ (649702671043 / 680500000000 : ℝ) := by
    norm_num at hi ⊢ <;> nlinarith only [hi]
  have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((1 + (69 / 100 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ))) hbase (by norm_num : (0 : ℝ) ≤ 4 / 13)
  have hbound : (649702671043 / 680500000000 : ℝ) ^ (4 / 13 : ℝ) ≤ (492925450569 / 500000000000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 649702671043) (b := 680500000000) (c := 492925450569) (d := 500000000000) (m := 4) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact hmono.trans hbound

private theorem separation_t100_inner : (1 / 1 : ℝ) ^ (13 / 4 : ℝ) ≤ (1 / 1 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 1) (c := 1) (d := 1) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

private theorem separation_t100_root : ((1 + (1 / 1 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) ≤ (1125738446831 / 1000000000000 : ℝ) := by
  have hi := separation_t100_inner
  have hbase : ((1 + (1 / 1 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ≤ (2000 / 1361 : ℝ) := by
    norm_num at hi ⊢ <;> nlinarith only [hi]
  have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((1 + (1 / 1 : ℝ) ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ))) hbase (by norm_num : (0 : ℝ) ≤ 4 / 13)
  have hbound : (2000 / 1361 : ℝ) ^ (4 / 13 : ℝ) ≤ (1125738446831 / 1000000000000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 2000) (b := 1361) (c := 1125738446831) (d := 1000000000000) (m := 4) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact hmono.trans hbound

private theorem separation_z21_inner : (21 / 100 : ℝ) ^ (13 / 9 : ℝ) ≤ (104950237503 / 1000000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 21) (b := 100) (c := 104950237503) (d := 1000000000000) (m := 13) (n := 9)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

private theorem separation_z21_root : (1 + (21 / 100 : ℝ) ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ) ≤ (1071535338083 / 1000000000000 : ℝ) := by
  have hi := separation_z21_inner
  have hbase : (1 + (21 / 100 : ℝ) ^ (13 / 9 : ℝ)) ≤ (1104950237503 / 1000000000000 : ℝ) := by
    norm_num at hi ⊢ <;> nlinarith only [hi]
  have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 + (21 / 100 : ℝ) ^ (13 / 9 : ℝ))) hbase (by norm_num : (0 : ℝ) ≤ 9 / 13)
  have hbound : (1104950237503 / 1000000000000 : ℝ) ^ (9 / 13 : ℝ) ≤ (1071535338083 / 1000000000000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 1104950237503) (b := 1000000000000) (c := 1071535338083) (d := 1000000000000) (m := 9) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact hmono.trans hbound

private theorem separation_z35_inner : (7 / 20 : ℝ) ^ (13 / 9 : ℝ) ≤ (219498531787 / 1000000000000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 7) (b := 20) (c := 219498531787) (d := 1000000000000) (m := 13) (n := 9)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

private theorem separation_z35_root : (1 + (7 / 20 : ℝ) ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ) ≤ (229453116071 / 200000000000 : ℝ) := by
  have hi := separation_z35_inner
  have hbase : (1 + (7 / 20 : ℝ) ^ (13 / 9 : ℝ)) ≤ (1219498531787 / 1000000000000 : ℝ) := by
    norm_num at hi ⊢ <;> nlinarith only [hi]
  have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 + (7 / 20 : ℝ) ^ (13 / 9 : ℝ))) hbase (by norm_num : (0 : ℝ) ≤ 9 / 13)
  have hbound : (1219498531787 / 1000000000000 : ℝ) ^ (9 / 13 : ℝ) ≤ (229453116071 / 200000000000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 1219498531787) (b := 1000000000000) (c := 229453116071) (d := 200000000000) (m := 9) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  exact hmono.trans hbound

theorem separation_holder_endpoint_0 : separationHolderU0 (69 / 100 : ℝ) (21 / 100 : ℝ) ≤ (873036429 / 1000000000 : ℝ) := by
  have hfirst := separation_t69_root
  have hsecond := separation_z21_root
  have hm := mul_le_mul hfirst hsecond (by positivity) (by norm_num)
  unfold separationHolderU0
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + (21 / 100 : ℝ))).mpr
  nlinarith only [hm]

theorem separation_holder_endpoint_1 : separationHolderU0 (69 / 100 : ℝ) (7 / 20 : ℝ) ≤ (837802079 / 1000000000 : ℝ) := by
  have hfirst := separation_t69_root
  have hsecond := separation_z35_root
  have hm := mul_le_mul hfirst hsecond (by positivity) (by norm_num)
  unfold separationHolderU0
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + (7 / 20 : ℝ))).mpr
  nlinarith only [hm]

theorem separation_holder_endpoint_2 : separationHolderU0 (1 / 1 : ℝ) (21 / 100 : ℝ) ≤ (996916139 / 1000000000 : ℝ) := by
  have hfirst := separation_t100_root
  have hsecond := separation_z21_root
  have hm := mul_le_mul hfirst hsecond (by positivity) (by norm_num)
  unfold separationHolderU0
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + (21 / 100 : ℝ))).mpr
  nlinarith only [hm]

theorem separation_holder_endpoint_3 : separationHolderU0 (1 / 1 : ℝ) (7 / 20 : ℝ) ≤ (478341101 / 500000000 : ℝ) := by
  have hfirst := separation_t100_root
  have hsecond := separation_z35_root
  have hm := mul_le_mul hfirst hsecond (by positivity) (by norm_num)
  unfold separationHolderU0
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + (7 / 20 : ℝ))).mpr
  nlinarith only [hm]

end HlawkaSchatten.AboveExponent.UpperRay
