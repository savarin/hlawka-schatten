/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! # The first negative-entry scalar bound

The initial constants in the upper-ray bootstrap give the original
fifty-four hundredths bound. A rational root fence and one quadratic
identity cover every real argument, without a sampled subdivision.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.NegativeEntryFirstBound

theorem inner_power_bound : (121 / 200 : ℝ) ^ (13 / 4 : ℝ) ≤ (49 / 250 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 121) (b := 200) (c := 49) (d := 250) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

theorem root_factor_bound :
    (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
      (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) ≤ (1043 / 1000 : ℝ) := by
  have hi : (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) ≤ (49 / 250 : ℝ) := by
    convert! inner_power_bound using 1 <;> norm_num
  have hb : 1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
      (1361 / 1000 : ℝ) ≤ (1557 / 1361 : ℝ) := by
    linarith only [hi]
  have hr := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1557) (b := 1361) (c := 1043) (d := 1000) (m := 4) (n := 13)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp := Real.rpow_le_rpow
    (show (0 : ℝ) ≤ 1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
      (1361 / 1000 : ℝ) by positivity) hb (by norm_num : (0 : ℝ) ≤ 4 / 13)
  exact hp.trans (by convert! hr using 1 <;> norm_num)

theorem quadratic_reserve (x : ℝ) :
    (1043 / 1000 : ℝ) * ((119 / 100 : ℝ) * x * (1087 / 1000 : ℝ) -
      (29 / 100 : ℝ) * (21 / 100 : ℝ)) ≤
    (27 / 50 : ℝ) * ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ))) := by
  nlinarith only [sq_nonneg ((3213 / 2500 : ℝ) * x - (67420579 / 100000000 : ℝ))]

theorem negative_entry_bound {x : ℝ} (hx : (21 / 100 : ℝ) ≤ x) (_hx1 : x ≤ 1) :
    (((119 / 100 : ℝ) * x * (1087 / 1000 : ℝ) -
      (29 / 100 : ℝ) * (21 / 100 : ℝ)) /
      ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) *
    (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
      (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) ≤ (27 / 50 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hn : 0 ≤ (119 / 100 : ℝ) * x * (1087 / 1000 : ℝ) -
      (29 / 100 : ℝ) * (21 / 100 : ℝ) := by linarith only [hx]
  have hd : 0 < (1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)) := by positivity
  calc
    _ ≤ (((119 / 100 : ℝ) * x * (1087 / 1000 : ℝ) -
      (29 / 100 : ℝ) * (21 / 100 : ℝ)) /
      ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) * (1043 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left root_factor_bound (div_nonneg hn hd.le)
    _ ≤ (27 / 50 : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      simpa only [mul_comm] using quadratic_reserve x

end HlawkaSchatten.AboveExponent.UpperRay.NegativeEntryFirstBound
