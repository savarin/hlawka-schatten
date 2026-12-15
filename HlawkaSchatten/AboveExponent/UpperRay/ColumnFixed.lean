module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixedRules
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! Original Q5 column and later negative-entry fixed comparisons, own exact integer fences. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

private theorem column_power_000 : (849511794217 / 1000000000000 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 1) (b := 2) (c := 849511794217) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_001 : (1 / 2 : ℝ) ^ (13 / 17 : ℝ) ≤ (117714669391 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 117714669391) (d := 200000000000)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_002 : (50162735261 / 190000000000 : ℝ) ^ (13 / 4 : ℝ) ≤ (13191364719 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 50162735261) (b := 190000000000) (c := 13191364719) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_half_break_power : entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) ≤ (13191364719 / 1000000000000 : ℝ) := by
  exact entry_column_break_power_upper (by norm_num) column_power_000 (by norm_num) column_power_002

private theorem column_power_003 : (113 / 200 : ℝ) ^ (13 / 4 : ℝ) ≤ (78185723579 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 113) (b := 200) (c := 78185723579) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_004 : (27 / 50 : ℝ) ^ (13 / 4 : ℝ) ≤ (134983199947 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 27) (b := 50) (c := 134983199947) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_005 : (3461 / 5000 : ℝ) ^ (13 / 4 : ℝ) ≤ (302519019143 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 3461) (b := 5000) (c := 302519019143) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_565_endpoint_0_0 :
    (0 / 1 : ℝ) * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + (0 : ℝ) + (2 - (0 / 1 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_001, column_power_003]

theorem original_column_565_endpoint_0_1 :
    (0 / 1 : ℝ) * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) + (2 - (0 / 1 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_001, original_column_half_break_power, column_power_003]

theorem original_column_565_endpoint_0_2 :
    (0 / 1 : ℝ) * (3461 / 5000 : ℝ) ^ (13 / 4 : ℝ) + (27 / 50 : ℝ) ^ (13 / 4 : ℝ) + (2 - (0 / 1 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_005, column_power_004, column_power_003]

theorem original_column_565_endpoint_1_0 :
    (639 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + (0 : ℝ) + (2 - (639 / 1000 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_001, column_power_003]

theorem original_column_565_endpoint_1_1 :
    (639 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) + (2 - (639 / 1000 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_001, original_column_half_break_power, column_power_003]

theorem original_column_565_endpoint_1_2 :
    (639 / 1000 : ℝ) * (3461 / 5000 : ℝ) ^ (13 / 4 : ℝ) + (27 / 50 : ℝ) ^ (13 / 4 : ℝ) + (2 - (639 / 1000 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [column_power_005, column_power_004, column_power_003]

private theorem column_power_006 : (58591582269 / 50000000000 : ℝ) ≤ (21 / 20 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 21) (b := 20) (c := 58591582269) (d := 50000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_007 : (4700933385873 / 1000000000000 : ℝ) ≤ (161 / 100 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 161) (b := 100) (c := 4700933385873) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_008 : (257 / 300 : ℝ) ^ (13 / 4 : ℝ) ≤ (604837309687 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 257) (b := 300) (c := 604837309687) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_rho765_M0_061 :
    (257 / 300 : ℝ) ≤ ((39 / 25 : ℝ) / (21 / 20 : ℝ) ^ (13 / 4 : ℝ) + 1 / (161 / 100 : ℝ) ^ (13 / 4 : ℝ)) ^ (-(4 / 13 : ℝ)) := by
  exact entry_M0_lower_of_fences (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) column_power_006 column_power_007 column_power_008 (by norm_num)

private theorem column_power_009 : (64782514241 / 250000000000 : ℝ) ≤ (33 / 50 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 33) (b := 50) (c := 64782514241) (d := 250000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_010 : (9513656920021 / 1000000000000 : ℝ) ≤ (2 / 1 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 2) (b := 1) (c := 9513656920021) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_011 : (29 / 51 : ℝ) ^ (13 / 4 : ℝ) ≤ (159657903019 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 29) (b := 51) (c := 159657903019) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_rho765_M0_100 :
    (29 / 51 : ℝ) ≤ ((39 / 25 : ℝ) / (33 / 50 : ℝ) ^ (13 / 4 : ℝ) + 1 / (2 / 1 : ℝ) ^ (13 / 4 : ℝ)) ^ (-(4 / 13 : ℝ)) := by
  exact entry_M0_lower_of_fences (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) column_power_009 column_power_010 column_power_011 (by norm_num)

private theorem column_power_012 : (153 / 200 : ℝ) ^ (17 / 4 : ℝ) ≤ (64060613727 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 153) (b := 200) (c := 64060613727) (d := 200000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_013 : (27 / 50 : ℝ) ^ (17 / 4 : ℝ) ≤ (18222731993 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 27) (b := 50) (c := 18222731993) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_loss_mass_cap :
    (153 / 200 : ℝ) ^ (17 / 4 : ℝ) + (27 / 50 : ℝ) ^ (17 / 4 : ℝ) < (2 / 5 : ℝ) ∧
      2 * (27 / 50 : ℝ) ^ (17 / 4 : ℝ) < (2 / 5 : ℝ) := by
  constructor <;> nlinarith only [column_power_012, column_power_013]

private theorem column_power_014 : (886748156371 / 1000000000000 : ℝ) ≤ (3 / 5 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 3) (b := 5) (c := 886748156371) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_loss_root_lower : (17 / 20 : ℝ) ≤ (3 / 5 : ℝ) ^ (4 / 17 : ℝ) := by
  linarith only [column_power_014]

theorem original_negative_448_quadratic (x : ℝ) :
    (1043 / 1000 : ℝ) * ((119 / 100 : ℝ) * x - (113 / 200 : ℝ) * (21 / 100 : ℝ)) ≤
      (56 / 125 : ℝ) * ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ))) := by
  nlinarith only [sq_nonneg ((3332 / 3125 : ℝ) * x + (-1703037 / 2500000 : ℝ))]

theorem original_negative_440_quadratic (x : ℝ) :
    (1043 / 1000 : ℝ) * ((119 / 100 : ℝ) * x - (5 / 8 : ℝ) * (21 / 100 : ℝ)) ≤
      (11 / 25 : ℝ) * ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ))) := by
  nlinarith only [sq_nonneg ((1309 / 1250 : ℝ) * x + (-345607 / 500000 : ℝ))]

theorem original_column_rho765_linear : {n : ℝ} → n ≤ (61 / 100 : ℝ) →
    1 - (113 / 200 : ℝ) * n ≤ (153 / 200 : ℝ) * ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n) := by
  intro n hn
  linarith only [hn]

theorem original_column_rho714_linear : {n : ℝ} → (21 / 100 : ℝ) ≤ n →
    1 - (5 / 8 : ℝ) * n ≤ (357 / 500 : ℝ) * ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n) := by
  intro n hn
  linarith only [hn]

end HlawkaSchatten.AboveExponent.UpperRay
